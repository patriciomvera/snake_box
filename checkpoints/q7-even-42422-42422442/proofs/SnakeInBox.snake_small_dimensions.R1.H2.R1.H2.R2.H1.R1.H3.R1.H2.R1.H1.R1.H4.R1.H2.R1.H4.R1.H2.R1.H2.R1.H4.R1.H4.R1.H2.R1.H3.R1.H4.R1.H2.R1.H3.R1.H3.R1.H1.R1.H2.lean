import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186097745982) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 1144001175226662936) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356146207) (lf 8265042159511796252716) (lf 35738356146207) (lf 35738356146207)) (node (lf 679963) (lf 738668408241160206) (lf 679963) (lf 679963))) (node (node (lf 900812293645844612) (lf 3162419) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61027123601455) (lf 1116998268757737496) (lf 61027123601455) (lf 61027123601455)) (node (lf 12953567416) (lf 9371810780636921724982) (lf 12953567416) (lf 12953567416)) (node (lf 16443613413) (lf 6494019616045590200356) (lf 16443613413) (lf 16443613413))) (node (node (lf 10182836929063844724740) (lf 3228003) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816619585683) (lf 6863008537417445982238) (lf 102816619585683) (lf 102816619585683)) (node (lf 8560262142083443769540) (lf 1004403881100640264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941739) (lf 828753599491670054) (lf 1941739) (lf 1941739))) (node (node (lf 88255274414894044227608610) (lf 918841536971112478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 66524816023607) (lf 1008898681950601256) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085556937) (lf 738665109706276872) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 828760191998033970) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 819749693805658136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691405487) (lf 837765192095268910) (lf 106115691405487) (lf 106115691405487)) (node (lf 778319) (lf 882783596854083598) (lf 778319) (lf 778319))) (node (node (lf 1679499) (lf 3391803) (lf 1679499) (lf 1679499)) (node (lf 97318524510351) (lf 1144027563506122776) (lf 97318524510351) (lf 97318524510351)) (node (lf 125907840344261) (lf 9150449853951027707962) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 8781442902787499622436) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677893641) (lf 3342703) (lf 1677893641) (lf 1677893641)) (node (lf 64324987412501) (lf 7600923336363444011038) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939109294114947140) (lf 1071979316391034894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 9002803834970951778346) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88859811084653856798556166) (lf 1008913530458210348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115288719529) (lf 9150449844055423057960) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771141) (lf 765686707470549000) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 1098976174204158002) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1220741) (lf 3375385) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 954858784151683096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 140200551833759) (lf 7600977388355065577518) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 9002749779680795328532) (lf 876645) (lf 876645))) (node (node (lf 113811198697611) (lf 3457353) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 8264898036627138740254) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165191) (lf 7600977398250670227520) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 9002839860469435924516) (lf 15638257833) (lf 15638257833))) (node (node (lf 12550627475) (lf 3416479) (lf 12550627475) (lf 12550627475)) (node (lf 31339772796967) (lf 9371873817837565493278) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465414) (lf 1071979318270083114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 8560145027595900534826) (lf 16040960233) (lf 16040960233))) (node (node (lf 26940786663461) (lf 900825483422728227) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124558541550665754) (lf 783720896652492844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 828737102253850632) (lf 1777863) (lf 1777863)) (node (lf 136905775554745) (lf 1071961172301299772) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 918834384642424856) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362592305) (lf 1144019866924613684) (lf 4362592305) (lf 4362592305)) (node (lf 1089999768121016514) (lf 9002839851673342902292) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 5436219407) (lf 3539285) (lf 5436219407) (lf 5436219407)) (node (lf 106114751783085) (lf 6715398556030482104350) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912455614661) (lf 8265069196502723313736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8781695104366632828964) (lf 16040960235) (lf 16040960235))) (node (node (lf 6509813785) (lf 105557613084696) (lf 6509813785) (lf 6509813785)) (node (lf 105015642841255) (lf 9371720700947792756776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712209) (lf 14966325308) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 828759092486406192) (lf 1990771) (lf 1990771))) (node (node (lf 31339370061833) (lf 1117015865977405536) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738222026797) (lf 7822239236948668891180) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120967257) (lf 7674701293364533772296) (lf 8120967257) (lf 8120967257)) (node (lf 2056379) (lf 1071986461069115452) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 90119) (lf 140204310388927) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 819747494782369816) (lf 101716705222793) (lf 101716705222793)) (node (lf 34638576148511) (lf 9150503889449974857772) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 6494019603950962294798) (lf 2056415) (lf 2056415))) (node (node (lf 1138699) (lf 3375413) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 954873077803057176) (lf 61026049810471) (lf 61026049810471)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7674611236765148987428) (lf 16443547813) (lf 16443547813))) (node (node (lf 116558232961156) (lf 3228009) (lf 116558232961156) (lf 116558232961156)) (node (lf 133053122240658) (lf 7822239229252087496734) (lf 133053122240658) (lf 133053122240658)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941733) (lf 1044926379994873894) (lf 1941733) (lf 1941733))) (node (node (lf 95119098552453) (lf 1116999920575774750) (lf 95119098552453) (lf 95119098552453)) (node (lf 35737953542185) (lf 7084369471799921393704) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008921229322191048) (lf 8781388844198808289288) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 828760196561436722) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 873778601320824964) (lf 3318163) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 90068884532267569981440010) (lf 918828887084204056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691372703) (lf 7084369475098456277038) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 1071934784022216718) (lf 1827023) (lf 1827023))) (node (node (lf 112161729888388) (lf 3211583) (lf 112161729888388) (lf 112161729888388)) (node (lf 131403519221927) (lf 1117015860944044056) (lf 131403519221927) (lf 131403519221927)) (node (lf 7822338331541218279556) (lf 9150503897146556252218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 801730897652367396) (lf 16577781927) (lf 16577781927))) (node (node (lf 84628054252196339615170568) (lf 3277173) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 9371810767442782191646) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082885) (lf 1004399484933111844) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 828755793951522858) (lf 16040943823) (lf 16040943823))) (node (node (lf 127005338443943) (lf 107214866432052) (lf 127005338443943) (lf 127005338443943)) (node (lf 105565532897448) (lf 8265042157312772997160) (lf 105565532897448) (lf 105565532897448)) (node (lf 1098997070630109380) (lf 8560054936911655288840) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781943) (lf 1044936275599523896) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 100059182432280) (lf 59926672416811) (lf 59926672416811)) (node (lf 9371810785588751548574) (lf 8265096203806836424750) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942187) (lf 765693304540315668) (lf 942187) (lf 942187))) (node (node (lf 113811198828687) (lf 3457357) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 774706000816341022) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 936838887815741476) (lf 15638241481) (lf 15638241481))) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (node (lf 34638307581975) (lf 9150593953745941037086) (lf 34638307581975) (lf 34638307581975)) (node (lf 100949364644899552838074382) (lf 1044951123838697520) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927409) (lf 8560226092389193351210) (lf 16040927409) (lf 16040927409))) (node (node (lf 31339370061863) (lf 927848738507571264) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911276699) (lf 7600842279266732589100) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023635) (lf 8707691939896383438856) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933528) (lf 1044942872669356092) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 1144014369366392856) (lf 15906250925) (lf 15906250925)) (node (lf 70922862567481) (lf 1008919572671742004) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258181) (lf 936830091722719252) (lf 7047258181) (lf 7047258181))) (node (node (lf 663601) (lf 3473751) (lf 663601) (lf 663601)) (node (lf 12953460911) (lf 8264925058224903012382) (lf 12953460911) (lf 12953460911)) (node (lf 114912455614601) (lf 8265096220299510841420) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 1098968477622763556) (lf 16846282987) (lf 16846282987))) (node (node (lf 532505) (lf 109964249595928) (lf 532505) (lf 532505)) (node (lf 7010591510958326464662) (lf 7084333443002902364200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750412361) (lf 6272532570977943535624) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 882802288551755824) (lf 16443662515) (lf 16443662515))) (node (node (lf 97318121824421) (lf 774706000279355416) (lf 97318121824421) (lf 97318121824421)) (node (lf 11658630518499585720364) (lf 7084387488397454164012) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8120901657) (lf 8707745983091911983112) (lf 8120901657) (lf 8120901657)) (node (lf 16846315707) (lf 134149009473596) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 548883) (lf 1148553160883421374) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 918826688060915736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216705567) (lf 9150512896649229615148) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 6567833601843698991118) (lf 2056395) (lf 2056395))) (node (node (lf 1400971) (lf 3359031) (lf 1400971) (lf 1400971)) (node (lf 34637770711055) (lf 927853678659469336) (lf 34637770711055) (lf 34637770711055)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9002776810074652622884) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671546515) (lf 3195245) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579237) (lf 7084387480700872769566) (lf 31339638579237) (lf 31339638579237)) (node (lf 7181279307) (lf 116007604584456) (lf 7181279307) (lf 7181279307)) (node (lf 1941677) (lf 855775197255942182) (lf 1941677) (lf 1941677))) (node (node (lf 125355869667493) (lf 878307491728326696) (lf 125355869667493) (lf 125355869667493)) (node (lf 66524279119913) (lf 7084387486198430908456) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990867) (lf 747672308961034248) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 1071954575231516722) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 1116987273641295896) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200686117023) (lf 9371783754641110941742) (lf 140200686117023) (lf 140200686117023)) (node (lf 8657838161) (lf 8707908115977032499214) (lf 8657838161) (lf 8657838161))) (node (node (lf 5301723143) (lf 3178821) (lf 5301723143) (lf 5301723143)) (node (lf 105015105904807) (lf 6420223629252828135454) (lf 105015105904807) (lf 105015105904807)) (node (lf 1630279) (lf 9371954898024021098554) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 8781451909986754379812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3959644171) (lf 3408249) (lf 3959644171) (lf 3959644171)) (node (lf 64325524299813) (lf 9150485867354883948574) (lf 64325524299813) (lf 64325524299813)) (node (lf 15906480331) (lf 1044957720103157796) (lf 15906480331) (lf 15906480331)) (node (lf 16040911023) (lf 882798990016872490) (lf 16040911023) (lf 16040911023))) (node (node (lf 127005875364007) (lf 927848737836482614) (lf 127005875364007) (lf 127005875364007)) (node (lf 1116998273120780456) (lf 8265060171711282511912) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778329) (lf 792708305234821128) (lf 778329) (lf 778329)) (node (lf 70926621122665) (lf 101163660181560) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350181) (lf 112155286732824) (lf 33538393350181) (lf 33538393350181)) (node (lf 1581121) (lf 837769590141796404) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 792714902304587796) (lf 1990885) (lf 1990885))) (node (node (lf 927837191354310794) (lf 3457359) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288719405) (lf 7379472335485979164702) (lf 3288719405) (lf 3288719405)) (node (lf 44535120437257) (lf 9371873836529263165504) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016041) (lf 1098968476816998436) (lf 16712016041) (lf 16712016041))) (node (node (lf 105014031999119) (lf 3211649) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107957927) (lf 6715389554328785485864) (lf 101717107957927) (lf 101717107957927)) (node (lf 113813078204559) (lf 1044957721445335096) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906513073) (lf 1044928580629102634) (lf 15906513073) (lf 15906513073))) (node (node (lf 57728185999399) (lf 1144021520621748288) (lf 57728185999399) (lf 57728185999399)) (node (lf 102816351084699) (lf 9371729710346070769708) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 855758700152324104) (lf 1630359) (lf 1630359)) (node (lf 1121530463204868280) (lf 1044949469739221052) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 2751668233) (lf 3244331) (lf 2751668233) (lf 2751668233)) (node (lf 26941189349415) (lf 954865381221548056) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362543153) (lf 1144050653250650164) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 855765301651292180) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 864777994169122846) (lf 12953460905) (lf 12953460905)) (node (lf 114912455598217) (lf 9371954909019137376334) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 6789194543922755797030) (lf 15772246187) (lf 15772246187))) (node (node (lf 303139) (lf 136352529055768) (lf 303139) (lf 303139)) (node (lf 9076653869361651826838) (lf 8264925063722461151272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5436448841) (lf 7674485120582419595272) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1071953475719888944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101716705222823) (lf 837756396002066456) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 8781587002582412951560) (lf 15101272265) (lf 15101272265)) (node (lf 2048244) (lf 1044939575745380414) (lf 2048244) (lf 2048244))))) (node (node (node (node (lf 1204357) (lf 70927023611969) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1116985074618007576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216607263) (lf 9150593961442522431532) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 8781451897892126474254) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3522871) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1144026463994478616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 97926681079912863791333380) (lf 7527136375461634375738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 792723698397610020) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282159239) (lf 3162479) (lf 12282159239) (lf 12282159239)) (node (lf 33538661834773) (lf 8264979101420431556638) (lf 33538661834773) (lf 33538661834773)) (node (lf 13893197963) (lf 116008006680590) (lf 13893197963) (lf 13893197963)) (node (lf 69826438324303) (lf 792726996932493354) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1368103) (lf 900827139401121836) (lf 1368103) (lf 1368103)) (node (lf 66524816023577) (lf 7527136365566029725736) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632900) (lf 8781397851398063046664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 8560145031993947045938) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1122437) (lf 3457297) (lf 1122437) (lf 1122437)) (node (lf 837765199746654346) (lf 837765192095219736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 105015911243935) (lf 9150449847353957941294) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101313240) (lf 6789140490831622602772) (lf 15101313240) (lf 15101313240))) (node (node (lf 43433863667727) (lf 3342661) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746027) (lf 7379454321087469649950) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893181639) (lf 7822320312737077985344) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757367775272) (lf 7010591500505180471332) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1532059) (lf 3506553) (lf 1532059) (lf 1532059)) (node (lf 93091568025198314593337364) (lf 9150503881753393463326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15906480325) (lf 122606687060006) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 1071950177185005610) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1035923583082487942) (lf 954870335869190202) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638710399019) (lf 9150539916047970631720) (lf 34638710399019) (lf 34638710399019)) (node (lf 974871) (lf 6789203534629336137736) (lf 974871) (lf 974871)) (node (lf 113643749955258445950943320) (lf 882809985133166652) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292645) (lf 139646432870424) (lf 97318390292645) (lf 97318390292645)) (node (lf 70922862583869) (lf 864793387331960884) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892547) (lf 7231925398996240449556) (lf 1892547) (lf 1892547))) (node (node (lf 3288457225) (lf 3391829) (lf 3288457225) (lf 3288457225)) (node (lf 3288703017) (lf 8264916051025648255006) (lf 3288703017) (lf 3288703017)) (node (lf 99135754527527676485877828) (lf 9150593972437638709312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 8560226089090658467876) (lf 1925227) (lf 1925227))) (node (node (lf 999903581552427150) (lf 107213926793240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015777091735) (lf 7527046293573482151976) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191291231262545068174) (lf 129757338239036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1071986469257216176) (lf 6789203556619568693296) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 57727649128485) (lf 1008919579315667022) (lf 57727649128485) (lf 57727649128485)) (node (lf 1126004372998078618) (lf 900814488306352172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 1062924286098374664) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 1062977062656868412) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79791760605869319544422404) (lf 3178801) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637904994343) (lf 918839882200645656) (lf 34637904994343) (lf 34637904994343)) (node (lf 96718788228421268288241712) (lf 9371783759039157452854) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 747687702123823140) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 954849988058710046) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 128107668971721) (lf 950349690455752712) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 9002812839971183280166) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1351717) (lf 878297595452440606) (lf 1351717) (lf 1351717)) (node (lf 31339772813337) (lf 864783491727261736) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709085573325) (lf 6125057697579801018376) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724918087124272316468) (lf 882802292578353200) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 128105521160359) (lf 927828389891653656) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 778333) (lf 8781695088973470040072) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 8707908145663846449220) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 115457138711701987074490430) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 774711497837576216) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823350956079) (lf 9150485875051465343020) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007691) (lf 8707601871202370748430) (lf 1007691) (lf 1007691))) (node (node (lf 900812293645844612) (lf 3195187) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 1144019866924613656) (lf 61026184060943) (lf 61026184060943)) (node (lf 12953567408) (lf 9150485880549023481910) (lf 12953567408) (lf 12953567408)) (node (lf 15906676933) (lf 6567806592340562624548) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182981059645083369476) (lf 3309923) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 133603213631667) (lf 7084369466302363254814) (lf 133603213631667) (lf 133603213631667)) (node (lf 7969930299079227113608) (lf 116007604027400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726093) (lf 855775192826740774) (lf 15906726093) (lf 15906726093))) (node (node (lf 88255274378863047984037892) (lf 927848736225869854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 31339772715033) (lf 1116985074618105896) (lf 31339772715033) (lf 31339772715033)) (node (lf 14027432137) (lf 7674584199774221926408) (lf 14027432137) (lf 14027432137)) (node (lf 16712114405) (lf 8560118010396182773810) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 837764092583575576) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691405471) (lf 864786790262145070) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 936826793187835918) (lf 1040479) (lf 1040479))) (node (node (lf 1417349) (lf 3178813) (lf 1417349) (lf 1417349)) (node (lf 131403519221931) (lf 1008922871206674456) (lf 131403519221931) (lf 131403519221931)) (node (lf 125908377215173) (lf 9371810782835944980538) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 9002803831672416895012) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 7822284265248361283614) (lf 33538930286629) (lf 33538930286629)) (node (lf 12249052440094493458500) (lf 801722103908155412) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503584176538449985582) (lf 792727001495896106) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88859811120682653817520134) (lf 878307492130979886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136902151184567) (lf 9371810772940340330536) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307415701) (lf 7010528434717234380808) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 855785088431390776) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1351813) (lf 3408153) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1008901980485435416) (lf 1417261) (lf 1417261)) (node (lf 140200551768223) (lf 8265060175009817395246) (lf 140200551768223) (lf 140200551768223)) (node (lf 942181) (lf 738671711339446292) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 3375437) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 9150341752166807830558) (lf 131404458745999) (lf 131404458745999)) (node (lf 15503777927) (lf 7822338327135587500096) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 828752499980042276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12550627467) (lf 3359103) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930791) (lf 8265096195010743402526) (lf 34638441930791) (lf 34638441930791)) (node (lf 100948774286038799349235726) (lf 801737496265637936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 855777396279197738) (lf 16040960209) (lf 16040960209))) (node (node (lf 31338833174565) (lf 900825483422752832) (lf 31338833174565) (lf 31338833174565)) (node (lf 94905178124558541550600218) (lf 7084333445201925619756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 7010591485112017682440) (lf 2023641) (lf 2023641)) (node (lf 136905641238713) (lf 1098982770468175932) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 954863182198259736) (lf 15906218155) (lf 15906218155)) (node (lf 70922862583857) (lf 1008916274136809524) (lf 70922862583857) (lf 70922862583857)) (node (lf 1876069) (lf 828743703887020052) (lf 1876069) (lf 1876069))) (node (node (lf 401417) (lf 3359063) (lf 401417) (lf 401417)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 1044925282094219300) (lf 16846266603) (lf 16846266603))) (node (node (lf 532511) (lf 107215269134360) (lf 532511) (lf 532511)) (node (lf 100617327796375) (lf 783718697629237288) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535523156041) (lf 1071979319612260414) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 8560118009296671146032) (lf 7852679219) (lf 7852679219))) (node (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 33539064504365) (lf 8264961094718503436332) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288921) (lf 8560145008904202862600) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 1099008059235991612) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 155655) (lf 155655)) (node (lf 128105521225897) (lf 837761893560287256) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823216705591) (lf 9371864818334892130348) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 765690006005432334) (lf 1826971) (lf 1826971))) (node (node (lf 2885804043) (lf 3391797) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743823) (lf 1008916274136809496) (lf 34637770743823) (lf 34637770743823)) (node (lf 1614019) (lf 9150512902146787754038) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 8560054952304818077732) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080579607) (lf 3309929) (lf 2080579607) (lf 2080579607)) (node (lf 133053390676114) (lf 8264961087021922041886) (lf 133053390676114) (lf 133053390676114)) (node (lf 8560262142083443753096) (lf 1044951121154342920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676941) (lf 1062940778772791334) (lf 15906676941) (lf 15906676941))) (node (node (lf 125905692598437) (lf 1144021518340046878) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953542169) (lf 8264961092519480180776) (lf 35737953542169) (lf 35737953542169)) (node (lf 696403) (lf 738665114269679624) (lf 696403) (lf 696403)) (node (lf 1117027414004498644) (lf 855781789896507442) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 927836086473162776) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117047) (lf 8264961095818015064110) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 78073915998222) (lf 2089183) (lf 2089183))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1144037459110920216) (lf 105015240155279) (lf 105015240155279)) (node (lf 8412634141899923931268) (lf 8265069188806141919290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 7010564478907416199204) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269787) (lf 3309941) (lf 1269787) (lf 1269787)) (node (lf 64325255864357) (lf 7527172388865490616350) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432139) (lf 1004403882979688484) (lf 14027432139) (lf 14027432139)) (node (lf 16040943791) (lf 8707691958588081111082) (lf 16040943791) (lf 16040943791))) (node (node (lf 100616656707719) (lf 107215269134388) (lf 100616656707719) (lf 100616656707719)) (node (lf 1116998273120780456) (lf 9150485872852442087464) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 972894631594852500) (lf 8707628889501600137224) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9372063017957968363702) (lf 1062950674377441336) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 102258474123288) (lf 33538124898341) (lf 33538124898341)) (node (lf 9371810785588751483038) (lf 9150593962542034059310) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 106994141370981130044981282) (lf 765693309103718420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783713206178758790) (lf 3359055) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 6715389548831227346974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 40136939708425) (lf 7822347334334842257472) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 1044925280483246116) (lf 15638241449) (lf 15638241449))) (node (node (lf 4228112399) (lf 3473791) (lf 4228112399) (lf 4228112399)) (node (lf 93696104730989123407855638) (lf 9371954882630858309662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858300559) (lf 1044957720908464176) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040730801) (lf 8707800044979138199594) (lf 16040730801) (lf 16040730801))) (node (node (lf 26940786663433) (lf 954870336271843392) (lf 26940786663433) (lf 26940786663433)) (node (lf 138001528610995) (lf 7822203208151649861676) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 8781478916191355863048) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933496) (lf 1062957271447273532) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 864793387331960856) (lf 15906218149) (lf 15906218149)) (node (lf 4362575921) (lf 1008922871206674484) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 1062930883168141332) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023082331226120) (lf 3490135) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 106114751766697) (lf 9371729702649489375262) (lf 106114751766697) (lf 106114751766697)) (node (lf 128106595147913) (lf 9150539935839179931724) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 6494019617145101828134) (lf 16040943819) (lf 16040943819))) (node (node (lf 794649) (lf 112163272884248) (lf 794649) (lf 794649)) (node (lf 9076653869361651925158) (lf 7379481348182792060968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5436465225) (lf 6789041405042750504968) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 936845484885508144) (lf 16846348531) (lf 16846348531))) (node (node (lf 101716168335525) (lf 783713199668314136) (lf 101716168335525) (lf 101716168335525)) (node (lf 1423172670715281452) (lf 7379535393577343860780) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272277) (lf 882780302345797640) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 7674728344649111994430) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 927833887449874456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 34638307647519) (lf 8265096202707324796972) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 792711603769704462) (lf 1663131) (lf 1663131))) (node (node (lf 1663115) (lf 3408183) (lf 1663115) (lf 1663115)) (node (lf 61027123585063) (lf 954875276826345496) (lf 61027123585063) (lf 61027123585063)) (node (lf 46734412161093) (lf 9150593966940080570422) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 765702105196740644) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282159251) (lf 3244397) (lf 12282159251) (lf 12282159251)) (node (lf 31339638579221) (lf 7379535385880762466334) (lf 31339638579221) (lf 31339638579221)) (node (lf 5167996939) (lf 122604674351112) (lf 5167996939) (lf 5167996939)) (node (lf 15906676941) (lf 8781695105466144456742) (lf 15906676941) (lf 15906676941))) (node (node (lf 1026915284316102788) (lf 927848736896958504) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 66524279119897) (lf 8264979106917989695528) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728659) (lf 7674593206973476683784) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 1098976173398392882) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1144008871808172056) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911309487) (lf 7527136368864564609070) (lf 105015911309487) (lf 105015911309487)) (node (lf 106390194929471084095537232) (lf 6272631656766815633428) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3154370575) (lf 3195205) (lf 3154370575) (lf 3154370575)) (node (lf 96218744414351) (lf 756691602306826270) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198343) (lf 9372062984415078187066) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 9002812838871671652388) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1302683) (lf 3424633) (lf 1302683) (lf 1302683)) (node (lf 64325524299797) (lf 9371846796239801221150) (lf 64325524299797) (lf 64325524299797)) (node (lf 130306155323589) (lf 1062972118612672548) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 936842186350624810) (lf 17114718415) (lf 17114718415))) (node (node (lf 127005875298439) (lf 1008913531129298998) (lf 127005875298439) (lf 127005875298439)) (node (lf 136352328261800) (lf 9371864816135868874792) (lf 136352328261800) (lf 136352328261800)) (node (lf 729111) (lf 7674638242969750470664) (lf 729111) (lf 729111)) (node (lf 70926621122617) (lf 8707718987882426777656) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 116553870114840) (lf 59926672416805) (lf 59926672416805)) (node (lf 35738356260921) (lf 864791188308672564) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 6789203541226405904404) (lf 1876163) (lf 1876163))) (node (node (lf 927837191354310790) (lf 3490127) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719401) (lf 7527046288075924013086) (lf 3288719401) (lf 3288719401)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638012073) (lf 90168543903780) (lf 15638012073) (lf 15638012073))) (node (node (lf 999886538786652302) (lf 3342721) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107957911) (lf 6862963506918730334248) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405532717199) (lf 116011630624828) (lf 131405532717199) (lf 131405532717199)) (node (lf 15638077617) (lf 8781713122063677227050) (lf 15638077617) (lf 15638077617))) (node (node (lf 57727112241161) (lf 1117002671837872200) (lf 57727112241161) (lf 57727112241161)) (node (lf 138001260109995) (lf 819749693805723692) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 882780298319200264) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 1062963868517138492) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4899151881) (lf 3260715) (lf 4899151881) (lf 4899151881)) (node (lf 34637904994347) (lf 1008908577555300376) (lf 34637904994347) (lf 34637904994347)) (node (lf 70922862534705) (lf 7084387493895012302902) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564549) (lf 6272640672762163413028) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544936) (lf 900806791724957726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668906181) (lf 9150593983432754987092) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 792724797909237798) (lf 1941613) (lf 1941613))) (node (node (lf 319523) (lf 139651063988248) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 6510223437) (lf 639585922467348488) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1098975073886765104) (lf 2007157) (lf 2007157))) (node (node (lf 97318121824393) (lf 864777994168942616) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356244535) (lf 7527136367765052981292) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 9002947931467330224136) (lf 16711950553) (lf 16711950553)) (node (lf 2048236) (lf 1071961173509652542) (lf 2048236) (lf 2048236))))) (node (node (node (node (lf 1597573) (lf 70926620958785) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 1144006672784883736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96111964126363120197550110) (lf 9371954890327439704108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 828740400788733966) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476885643) (lf 3178809) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 954876376337989656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 97926681115941660810297348) (lf 7600923351756606799930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7674638258362913259556) (lf 16040927463) (lf 16040927463))) (node (node (lf 819742003734659206) (lf 3211631) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 64325524299827) (lf 9371783745845017919518) (lf 64325524299827) (lf 64325524299827)) (node (lf 8634004080183119200394) (lf 122605076447246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 7674638261661448142890) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30239724216359) (lf 927848737165393964) (lf 30239724216359) (lf 30239724216359)) (node (lf 66524279021593) (lf 7600923341861002149928) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762089264516544363790356) (lf 747672313524437000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114800375) (lf 855781794325708850) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064430763) (lf 864786790262095896) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 140200551866543) (lf 9371810776238875213870) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313232) (lf 738671706776043540) (lf 15101313232) (lf 15101313232))) (node (node (lf 81605370723245044522893318) (lf 3375433) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384971407) (lf 7527028273677414498334) (lf 131403384971407) (lf 131403384971407)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 8560118002699601379364) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10671579283) (lf 3539321) (lf 10671579283) (lf 10671579283)) (node (lf 93091568007182266614972436) (lf 9371864810638310735902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1062963875027697860) (lf 1004399485335765034) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773452463) (lf 1098971775351881770) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1035927981128999046) (lf 1008913531397734458) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 33539064487979) (lf 9150593959243499175976) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038938879508502) (lf 801715504489578504) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950812216) (lf 936853181466918972) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 4765048839) (lf 4765048839)) (node (lf 11879686315) (lf 837769590141796376) (lf 11879686315) (lf 11879686315)) (node (lf 35738356228145) (lf 1008908577555300404) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 7674647256766074994708) (lf 1990891) (lf 1990891))) (node (node (lf 5435940873) (lf 3424597) (lf 5435940873) (lf 5435940873)) (node (lf 4362477613) (lf 9150359766565317345310) (lf 4362477613) (lf 4362477613)) (node (lf 99135164195684672269221896) (lf 9371954901322555981888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 8707800041680603316260) (lf 7449976939) (lf 7449976939))) (node (node (lf 8191210140077751713934) (lf 107214061027352) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802505339063) (lf 7822194198753371848744) (lf 135802505339063) (lf 135802505339063)) (node (lf 8781650092566125297806) (lf 8590614588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130857723101360) (lf 801737494722134064) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 31338833158153) (lf 1117005970372755534) (lf 31338833158153) (lf 31338833158153)) (node (lf 1126004372998013082) (lf 1008900880973856812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 1071931485487333384) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 1071984262045827132) (lf 2089211) (lf 2089211)))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 927847081589604376) (lf 26941189316623) (lf 26941189316623)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 8560036937906308562980) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 92487031319406406334308386) (lf 1008893184392462366) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311039013001) (lf 1004392885984198664) (lf 119311039013001) (lf 119311039013001)) (node (lf 1639370194860736556) (lf 828753594928267302) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 29140078370853) (lf 878304192522305566) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279136309) (lf 900812289283096616) (lf 66524279136309) (lf 66524279136309)) (node (lf 14027448525) (lf 6272631650169745866760) (lf 14027448525) (lf 14027448525)) (node (lf 13724904574675183108148) (lf 8707908134668730171440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 128104447402121) (lf 954849988058529816) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356211759) (lf 9150449846254446313516) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007709) (lf 1044909888931430408) (lf 1007709) (lf 1007709)) (node (lf 70927023726655) (lf 1044942874280263748) (lf 70927023726655) (lf 70927023726655)))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 783718697226534936) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823350956063) (lf 9371846803936382615596) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 747675607495917582) (lf 1007643) (lf 1007643))) (node (node (lf 109962438189190) (lf 3227955) (lf 109962438189190) (lf 109962438189190)) (node (lf 34637770743847) (lf 918844280247222296) (lf 34637770743847) (lf 34637770743847)) (node (lf 106115624272048) (lf 8265060179407863906358) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 6789167521225479897124) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295408787) (lf 3178857) (lf 14295408787) (lf 14295408787)) (node (lf 102266796662930) (lf 7379517371482252951582) (lf 102266796662930) (lf 102266796662930)) (node (lf 8560226109437932765320) (lf 122604673794056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 882796790993616934) (lf 15906726061) (lf 15906726061))) (node (node (lf 88255274414891845003001860) (lf 954870333990141982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524279136297) (lf 1144006672784982056) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101206733) (lf 8560027915313891016712) (lf 15101206733) (lf 15101206733)) (node (lf 16712114389) (lf 8781478939281100046386) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 864785690750451736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200686117051) (lf 1008901980485484590) (lf 140200686117051) (lf 140200686117051)) (node (lf 778271) (lf 1044913185855340558) (lf 778271) (lf 778271))) (node (node (lf 1679493) (lf 3195197) (lf 1679493) (lf 1679493)) (node (lf 105015240155303) (lf 1117009263874179096) (lf 105015240155303) (lf 105015240155303)) (node (lf 117111478853765) (lf 9150485882748046737466) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 792723702961012772) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759285257) (lf 3391859) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286613) (lf 8265006123018195828766) (lf 33538930286613) (lf 33538930286613)) (node (lf 12249124504285802504266) (lf 1004396186398179364) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584176538181550126) (lf 801734196187250730) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88859811120685952352403462) (lf 927848737299611694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 136901614297257) (lf 7527172394363048755240) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704738771093) (lf 7231889363602151653384) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 882806686598266936) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1613957) (lf 3424537) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 1116988373152940056) (lf 26941055131685) (lf 26941055131685)) (node (lf 7084410014100092207262) (lf 8265069182209072152622) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876647) (lf 6494019607249497178132) (lf 876647) (lf 876647))) (node (node (lf 113810124955783) (lf 3391821) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651750) (lf 9371702681051725103134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 855774093315112996) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1269909) (lf 3383707) (lf 1269909) (lf 1269909)) (node (lf 34638307680295) (lf 9150539910550412492830) (lf 34638307680295) (lf 34638307680295)) (node (lf 100949364644900102929465358) (lf 116010288382000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960177) (lf 7674728333653995716650) (lf 16040960177) (lf 16040960177))) (node (node (lf 22542605918217) (lf 900827140743299136) (lf 22542605918217) (lf 22542605918217)) (node (lf 94905178124557991190806554) (lf 7379481350381815316524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777815) (lf 7674674271766769500168) (lf 1777815) (lf 1777815)) (node (lf 136905641107641) (lf 104462195081276) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 10134610055) (lf 10134610055)) (node (lf 11879686309) (lf 1008906378532012056) (lf 11879686309) (lf 11879686309)) (node (lf 35738222010417) (lf 1117002666804314164) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315726437) (lf 855765297222090772) (lf 7315726437) (lf 7315726437))) (node (node (lf 663561) (lf 3408215) (lf 663561) (lf 663561)) (node (lf 106114751783081) (lf 7084333437505344225310) (lf 106114751783081) (lf 106114751783081)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 8781713118765142343716) (lf 15906726091) (lf 15906726091))) (node (node (lf 794655) (lf 109955994902552) (lf 794655) (lf 794655)) (node (lf 105015642742935) (lf 6715398561528040243240) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412365) (lf 127557509841000) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395719213236274) (lf 8707691961886615994416) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727649128457) (lf 1144050657881211000) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738221977645) (lf 9150404810258172526636) (lf 35738221977645) (lf 35738221977645)) (node (lf 8120901705) (lf 7674728314962298044424) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 129750962896956) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 155659) (lf 1148555360443547838) (lf 155659) (lf 155659)) (node (lf 128104984289417) (lf 864783491727163416) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576082975) (lf 7822347323339725979692) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 8560054940210190172174) (lf 2056403) (lf 2056403))) (node (node (lf 1171595) (lf 3506485) (lf 1171595) (lf 1171595)) (node (lf 61027123585067) (lf 1117002666804314136) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630403) (lf 8265096208204882935862) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8707628904894762926116) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 3342697) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376620322962) (lf 9150404802561591132190) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1071947978161750054) (lf 15906676909) (lf 15906676909))) (node (node (lf 125905424130181) (lf 878296496611885096) (lf 125905424130181) (lf 125905424130181)) (node (lf 66524816023605) (lf 9150404808059149271080) (lf 66524816023605) (lf 66524816023605)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 936846584397135922) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 96218878664843) (lf 954857684640038936) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691307167) (lf 7084387489496965791790) (lf 106115691307167) (lf 106115691307167)) (node (lf 1826975) (lf 7231979438893234110478) (lf 1826975) (lf 1826975))) (node (node (lf 5301723147) (lf 3375425) (lf 5301723147) (lf 5301723147)) (node (lf 131404458762415) (lf 1144050653250650136) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670170696942895236) (lf 8265096210403906191418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 7674647265562168016932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3959676955) (lf 3252619) (lf 3959676955) (lf 3959676955)) (node (lf 64325255864341) (lf 7822320294045380313118) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871749) (lf 122606552842276) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 828755798514925610) (lf 17114718439) (lf 17114718439))) (node (node (lf 127005875314855) (lf 113262784528436) (lf 127005875314855) (lf 127005875314855)) (node (lf 136352328261814) (lf 9371846801737359360040) (lf 136352328261814) (lf 136352328261814)) (node (lf 1098997070630109332) (lf 8781415865796572561416) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 1071957873766400056) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 105557411659800) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588483047582) (lf 9371954891426951331886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 6567833605142233874452) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3408207) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 6862963501421172195358) (lf 1450033) (lf 1450033)) (node (lf 57729259986953) (lf 8265069192104676802624) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1062939679261163556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86441664369572064459407374) (lf 3506559) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407757334) (lf 9372062969021915398174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858267791) (lf 1062972119417978928) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906709713) (lf 936842189572014122) (lf 15906709713) (lf 15906709713))) (node (node (lf 57727649128487) (lf 1008913531800387648) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911211163) (lf 8264925065921484406828) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 9002839845076273135624) (lf 1827015) (lf 1827015)) (node (lf 1121531563521802424) (lf 1071964470836232252) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693907620) (lf 900822184887795736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 70922862567473) (lf 1117015860944044084) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852630117) (lf 1098959680723976212) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 819741997224329246) (lf 11879686313) (lf 11879686313)) (node (lf 119311039013061) (lf 9150593979034708475980) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 765703200144965670) (lf 16040943787) (lf 16040943787))) (node (node (lf 6510092313) (lf 113262784528408) (lf 6510092313) (lf 6510092313)) (node (lf 9076653869361651925142) (lf 7527055300772736909352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223439) (lf 639585917903945736) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1044931877553012784) (lf 16577880243) (lf 16577880243))) (node (node (lf 92919941079177) (lf 86864908501016) (lf 92919941079177) (lf 92919941079177)) (node (lf 1423171021246464044) (lf 8264979109117012951084) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14564368585) (lf 8560226073697495678984) (lf 14564368585) (lf 14564368585)) (node (lf 16846332141) (lf 8560172060188781084734) (lf 16846332141) (lf 16846332141))))) (node (node (node (node (lf 1106053) (lf 70927023808609) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 954855485616750616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672815) (lf 9150539918246993887276) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 7674638246268285353998) (lf 2056347) (lf 2056347))) (node (node (lf 10403045515) (lf 3424567) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 1008918473160097816) (lf 61026049777679) (lf 61026049777679)) (node (lf 55531042086981) (lf 9371954895824997842998) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 6567833613938326896676) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 64325255864371) (lf 7527109338470707314718) (lf 64325255864371) (lf 64325255864371)) (node (lf 13893214411) (lf 1004392886386851854) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 1044926381605847078) (lf 15906676909) (lf 15906676909))) (node (node (lf 125355601207428) (lf 1008913530189774888) (lf 125355601207428) (lf 125355601207428)) (node (lf 35737953443865) (lf 9371783751342576058408) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 97865125298226) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 95661001654296) (lf 102816082649227) (lf 102816082649227)) (node (lf 105015911309471) (lf 7600923345159537033262) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958062288) (lf 6493992585651732906004) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 5301854223) (lf 3227973) (lf 5301854223) (lf 5301854223)) (node (lf 131403384971431) (lf 6862945487022662680606) (lf 131403384971431) (lf 131403384971431)) (node (lf 6912860231) (lf 7527172407557188288576) (lf 6912860231) (lf 6912860231)) (node (lf 13282128667113555558440) (lf 801730902215770148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269907) (lf 3449251) (lf 1269907) (lf 1269907)) (node (lf 64324987297813) (lf 7822338308443889827870) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432133) (lf 116009483632676) (lf 14027432133) (lf 14027432133)) (node (lf 17114718383) (lf 1044928579018129450) (lf 17114718383) (lf 17114718383))) (node (node (lf 819750800968704134) (lf 878307492936286266) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1531963) (lf 8265069178910537269288) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 8560081958509419560968) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 882806690624864312) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 123151745187864) (lf 59927477755949) (lf 59927477755949)) (node (lf 35738356260913) (lf 1008906378532012084) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 801722101559345172) (lf 1925351) (lf 1925351))) (node (node (lf 7600842271574514024582) (lf 3539279) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362477615) (lf 7600833264370896437278) (lf 4362477615) (lf 4362477615)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 855774097744314404) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 999903581552459926) (lf 107212987154456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 135802102669491) (lf 7084324435803647606824) (lf 135802102669491) (lf 135802102669491)) (node (lf 131405532684431) (lf 127557509644348) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857723298000) (lf 1062942979138617386) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 31339370061861) (lf 1008918479804039244) (lf 31339370061861) (lf 31339370061861)) (node (lf 855786745484361882) (lf 837764092583641132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 936823494652952584) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833459) (lf 1071971067906097212) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4899282953) (lf 3326251) (lf 4899282953) (lf 4899282953)) (node (lf 26941189349391) (lf 1144016568389681176) (lf 26941189349391) (lf 26941189349391)) (node (lf 8657575993) (lf 7822257256844736544822) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 6494001601647080685604) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 918821190502875166) (lf 32439284441139) (lf 32439284441139)) (node (lf 119310502109321) (lf 9371954912317672259668) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639370194860933196) (lf 8560081975002093977638) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 352291) (lf 878294296917508126) (lf 352291) (lf 352291)) (node (lf 35737953558581) (lf 9371729708147047514152) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510223433) (lf 6789068426640514777096) (lf 6510223433) (lf 6510223433)) (node (lf 66528306045013) (lf 96765613670448) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 128104984289447) (lf 900806791724777496) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244527) (lf 7600923344060025405484) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885001) (lf 936823497874341896) (lf 16711885001) (lf 16711885001)) (node (lf 16779215084) (lf 8707800059272789360708) (lf 16779215084) (lf 16779215084))))) (node (node (node (node (lf 1138823) (lf 1729453183464112192) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 783720896249823256) (lf 1400875) (lf 1400875)) (node (lf 96114251527134608856891438) (lf 9372062976718496792620) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241820749) (lf 8781478919489890746382) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 3211577) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510375) (lf 1008919572671741976) (lf 97318524510375) (lf 97318524510375)) (node (lf 97926681115943859833552900) (lf 7822284280641524072506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 8560081973902582349860) (lf 16577798375) (lf 16577798375))) (node (node (lf 13745439023113) (lf 3244399) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 7379562407478526738462) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 1004407180038225934) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182222) (lf 8560081977201117233194) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 88858040197222780681601030) (lf 1008900880973791267) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94298575369917379513745432) (lf 7822284270745919422504) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400632852) (lf 6494019600652427411464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 9003056040948131495986) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 918829986595848216) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 105015642808479) (lf 7600959373956556062766) (lf 105015642808479) (lf 105015642808479)) (node (lf 123709958062288) (lf 7010501419716539875348) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 96217938911371) (lf 3408201) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 7600815249972386922526) (lf 105015105872015) (lf 105015105872015)) (node (lf 13490512007) (lf 9150485886046581620800) (lf 13490512007) (lf 13490512007)) (node (lf 16712016103) (lf 8707691955289546227748) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671579275) (lf 3187075) (lf 10671579275) (lf 10671579275)) (node (lf 1499191) (lf 7822347315643144585246) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 122606955495466) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 93467078787114) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1035927981531652230) (lf 1116999922454822970) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638576115755) (lf 9371954888128416448552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 7010564463514253410312) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 1044939574134423612) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 864791188308672536) (lf 130304007577771) (lf 130304007577771)) (node (lf 4362592313) (lf 1008911876090232884) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 801722106122747924) (lf 1925315) (lf 1925315))) (node (node (lf 401423) (lf 3473749) (lf 401423) (lf 401423)) (node (lf 4362477609) (lf 9371720695450234617886) (lf 4362477609) (lf 4362477609)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 936838891037130788) (lf 7315742763) (lf 7315742763))) (node (node (lf 253977) (lf 107214866432024) (lf 253977) (lf 253977)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 8781650092566125265038) (lf 14161018940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857454665904) (lf 7674647272159237783600) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 57728185999397) (lf 1144027568137027662) (lf 57728185999397) (lf 57728185999397)) (node (lf 1126002723126591642) (lf 1116987273641361452) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901717) (lf 74775381114888) (lf 8120901717) (lf 8120901717)) (node (lf 2056435) (lf 1099005860212703292) (lf 2056435) (lf 2056435)))) (node (node (node (lf 92368171745412) (lf 3244337) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026184060967) (lf 954868679756480536) (lf 61026184060967) (lf 61026184060967)) (node (lf 106115624272048) (lf 8265006136212335362102) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 8781397866791225835556) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801155093) (lf 3162467) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 1116979577059967006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 128107132035209) (lf 950356287525617672) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 8560118003799113007142) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 55528894308389) (lf 878307491057238046) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953558569) (lf 918826688061014056) (lf 35737953558569) (lf 35737953558569)) (node (lf 14027448521) (lf 6493992579054663139336) (lf 14027448521) (lf 14027448521)) (node (lf 13724918087123332661300) (lf 9003074054247129382960) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 101716705222821) (lf 1008893184392282136) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356211743) (lf 7527172396562072010796) (lf 35738356211743) (lf 35738356211743)) (node (lf 778315) (lf 6272631653468280750094) (lf 778315) (lf 778315)) (node (lf 115457138711704186634747998) (lf 8707908152260916215888) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 548869) (lf 140204578824383) (lf 548869) (lf 548869)) (node (lf 128104447385737) (lf 92362466721816) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638576148527) (lf 8265060173910305767468) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 8781397854696597929998) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 109962438189188) (lf 3277107) (lf 109962438189188) (lf 109962438189188)) (node (lf 25841409253391) (lf 927851479636181016) (lf 25841409253391) (lf 25841409253391)) (node (lf 12953518256) (lf 9150503894947532996662) (lf 12953518256) (lf 12953518256)) (node (lf 16443547845) (lf 765702100633337892) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408773) (lf 3211625) (lf 14295408773) (lf 14295408773)) (node (lf 133053390700723) (lf 7527091324072197799966) (lf 133053390700723) (lf 133053390700723)) (node (lf 8560262138234951729288) (lf 950373879711924232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 936839987327369254) (lf 15906726061) (lf 15906726061))) (node (node (lf 88255274414894044026257412) (lf 1008913529518686238) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 66524279136281) (lf 6863008542915004121128) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101206729) (lf 8707601867903835865096) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 9002839868166017318962) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 900814488306286616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691372719) (lf 6863008546213539004462) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843423) (lf 1062927584633257998) (lf 1843423) (lf 1843423))) (node (node (lf 1679533) (lf 3244349) (lf 1679533) (lf 1679533)) (node (lf 97318524477583) (lf 1144030862041055256) (lf 97318524477583) (lf 97318524477583)) (node (lf 8412670172896167502018) (lf 8265060181606887161914) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 6789203550022498926628) (lf 16040911015) (lf 16040911015))) (node (node (lf 3825410057) (lf 3195253) (lf 3825410057) (lf 3825410057)) (node (lf 64325524332597) (lf 9150449838557864919070) (lf 64325524332597) (lf 64325524332597)) (node (lf 12249124504285802504260) (lf 950356289404665892) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 17114718443) (lf 801734200750653482) (lf 17114718443) (lf 17114718443))) (node (node (lf 100617059377319) (lf 1008913530592428078) (lf 100617059377319) (lf 100617059377319)) (node (lf 136902151184553) (lf 7600959370658021179432) (lf 136902151184553) (lf 136902151184553)) (node (lf 134704470204565) (lf 7674611221371986198536) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 936849882932019256) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 1144009971319816216) (lf 33538393350187) (lf 33538393350187)) (node (lf 9371810785588751548590) (lf 9371873826633658515502) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 942183) (lf 6567806583544469602324) (lf 942183) (lf 942183))) (node (node (lf 113811198697607) (lf 3440973) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 6420241643651337650206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 882795691481989156) (lf 16712016101) (lf 16712016101))) (node (node (lf 1261716) (lf 3408255) (lf 1261716) (lf 1261716)) (node (lf 30239992635415) (lf 9371900839435329765406) (lf 30239992635415) (lf 30239992635415)) (node (lf 100949364644900102929432590) (lf 122607358148656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040927441) (lf 8560172049193664806954) (lf 16040927441) (lf 16040927441))) (node (node (lf 57727112241189) (lf 918841539252813888) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911276715) (lf 7527055302971760164908) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 8560117987306438590472) (lf 1728711) (lf 1728711)) (node (lf 136904835801273) (lf 936856480001851452) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 1116992771199516696) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362575929) (lf 1008918473160097844) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 882786895388966932) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219401) (lf 3424599) (lf 5436219401) (lf 5436219401)) (node (lf 11879702697) (lf 7379481342685233922078) (lf 11879702697) (lf 11879702697)) (node (lf 128107132035271) (lf 9371954905720602493000) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1062939680603734052) (lf 15906726059) (lf 15906726059))) (node (node (lf 6510092319) (lf 109955995164696) (lf 6510092319) (lf 6510092319)) (node (lf 135802505322663) (lf 6862972514117985091624) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436465229) (lf 127558315147368) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 828759097049808944) (lf 16577896691) (lf 16577896691))) (node (node (lf 57728185999369) (lf 756691601501437976) (lf 57728185999369) (lf 57728185999369)) (node (lf 11658630518499585720364) (lf 9371765739143089799212) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 5973286937) (lf 8560172030501967134728) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 130850474541116) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548875) (lf 1148555359906676926) (lf 548875) (lf 548875)) (node (lf 128105521160329) (lf 900812289282998296) (lf 128105521160329) (lf 128105521160329)) (node (lf 69823216705583) (lf 8265069181109560524844) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 8707628892800135020558) (lf 1728667) (lf 1728667))) (node (node (lf 1269899) (lf 3522869) (lf 1269899) (lf 1269899)) (node (lf 61026049810447) (lf 1144024264971190296) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663171) (lf 9150539923744552026166) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 8781415881189735350308) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691241495) (lf 3178861) (lf 3691241495) (lf 3691241495)) (node (lf 33538930286643) (lf 9371765731446508404766) (lf 33538930286643) (lf 33538930286643)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 91268055531558) (lf 1941709) (lf 1941709))) (node (node (lf 94569275629700) (lf 92363473453096) (lf 94569275629700) (lf 94569275629700)) (node (lf 31339638497305) (lf 9371765736944066543656) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728707) (lf 6789149491433807593480) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 1062947375842558002) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 1008900880973791256) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200686117039) (lf 8264979110216524578862) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 936826796409225230) (lf 1843297) (lf 1843297))) (node (node (lf 2080497671) (lf 3547567) (lf 2080497671) (lf 2080497671)) (node (lf 131403519221903) (lf 6346436652957855711262) (lf 131403519221903) (lf 131403519221903)) (node (lf 8412670172895966150788) (lf 9150593969139103825978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 8707664933691781955620) (lf 1908841) (lf 1908841))) (node (node (lf 3959644179) (lf 3375481) (lf 3959644179) (lf 3959644179)) (node (lf 33538661720085) (lf 8265042151815214858270) (lf 33538661720085) (lf 33538661720085)) (node (lf 13758980293) (lf 1044951123033391140) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 855777391849996330) (lf 16040911055) (lf 16040911055))) (node (node (lf 127004935774343) (lf 123158389325876) (lf 127004935774343) (lf 127004935774343)) (node (lf 136351858475176) (lf 7600977385056530694184) (lf 136351858475176) (lf 136351858475176)) (node (lf 1098995421161226388) (lf 6789194527430081380360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926621139049) (lf 1098979471933276216) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 109955995041816) (lf 59927477723179) (lf 59927477723179)) (node (lf 9371806279240076607646) (lf 9372062977818008420398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925349) (lf 6789194534027151147028) (lf 1925349) (lf 1925349))) (node (node (lf 927837190347636870) (lf 3440975) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622125) (lf 7084324430306089467934) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729796874309) (lf 9150512907644345892928) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 1071946878650122276) (lf 16712016073) (lf 16712016073))) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015777091763) (lf 774711498374479912) (lf 105015777091763) (lf 105015777091763)) (node (lf 131405666967695) (lf 122607492366386) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906709681) (lf 8707908131370195288106) (lf 15906709681) (lf 15906709681))) (node (node (lf 31338833174537) (lf 1116999922857476160) (lf 31338833174537) (lf 31338833174537)) (node (lf 138001528610987) (lf 9150368781461153497132) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 828737106817253384) (lf 2023623) (lf 2023623)) (node (lf 1121531562716496056) (lf 107760730013756) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 918836583665713176) (lf 1433647) (lf 1433647)) (node (lf 8657575997) (lf 1144037459110920244) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 81372450881556) (lf 7315693637) (lf 7315693637))) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (node (lf 12953460909) (lf 837756396002246686) (lf 12953460909) (lf 12953460909)) (node (lf 128107132035269) (lf 9150593980134220103758) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 6567833615037838524454) (lf 16846250155) (lf 16846250155))) (node (node (lf 794689) (lf 123158389325848) (lf 794689) (lf 794689)) (node (lf 9076626847213796245654) (lf 7600842277067709333544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750395977) (lf 7010402333927667777544) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 1062946276330930224) (lf 16846315699) (lf 16846315699))) (node (node (lf 128104447402149) (lf 819741997224149016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1423172670715232300) (lf 9150422824656682041388) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 16711885013) (lf 8707800026287440527368) (lf 16711885013) (lf 16711885013)) (node (lf 16779215084) (lf 8560226103384309628990) (lf 16779215084) (lf 16779215084))))) (node (node (node (node (lf 1138821) (lf 70927023808577) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1008898681950502936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823216672799) (lf 9371900847131911159852) (lf 69823216672799) (lf 69823216672799)) (node (lf 1126021966727823514) (lf 792711608333107214) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585039) (lf 1117004865827602456) (lf 61027123585039) (lf 61027123585039)) (node (lf 46734412128261) (lf 7379562422871689527354) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 6789194542823244169252) (lf 7986798631) (lf 7986798631))) (node (node (lf 12282224791) (lf 3342701) (lf 12282224791) (lf 12282224791)) (node (lf 33538661834789) (lf 7822257243650597011486) (lf 33538661834789) (lf 33538661834789)) (node (lf 15772278987) (lf 1004396184921784334) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 6789194546121779052586) (lf 1957999) (lf 1957999))) (node (node (lf 125355869642884) (lf 878307491996762156) (lf 125355869642884) (lf 125355869642884)) (node (lf 66524816023593) (lf 7379562412976084877352) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7231979458684443410482) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 819750793317302296) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866551) (lf 8265006131814288850990) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958062288) (lf 6567779561946705330196) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 5301985295) (lf 3293509) (lf 5301985295) (lf 5301985295)) (node (lf 105015105904783) (lf 7084306415907579953182) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302181895) (lf 7600959383852160712768) (lf 5302181895) (lf 5302181895)) (node (lf 108807751456828358694338600) (lf 828752495416639524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 93089501971846011145191444) (lf 8265060166213724373022) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15906513101) (lf 122606553399332) (lf 15906513101) (lf 15906513101)) (node (lf 16040714415) (lf 1062942977796046890) (lf 16040714415) (lf 16040714415))) (node (node (lf 1035927981531660455) (lf 927848738104918074) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 34638710399027) (lf 9150512894450206359592) (lf 34638710399027) (lf 34638710399027)) (node (lf 581655) (lf 792708309798223880) (lf 581655) (lf 581655)) (node (lf 70926621024313) (lf 1044936277210497080) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 136347495333912) (lf 59927477723173) (lf 59927477723173)) (node (lf 4362592317) (lf 1116992771199516724) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 7010564470111323176980) (lf 1990887) (lf 1990887))) (node (node (lf 122889) (lf 3375445) (lf 122889) (lf 122889)) (node (lf 35737416605737) (lf 7822194193255813709854) (lf 35737416605737) (lf 35737416605737)) (node (lf 57729796874249) (lf 9371900858127027437632) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150634525732254580904) (lf 7674728330355460833316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 999903581552459918) (lf 107213658325016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015777091751) (lf 7379472340983537303592) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092566125297862) (lf 129756532932668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857723297968) (lf 1071950178393374762) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 26940786647049) (lf 954876383787122766) (lf 26940786647049) (lf 26940786647049)) (node (lf 1126004372998078634) (lf 864785690750517292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 1044909887320457224) (lf 1777753) (lf 1777753)) (node (lf 8523833451) (lf 114357799878716) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 900825483422728216) (lf 61026184060971) (lf 61026184060971)) (node (lf 8657575985) (lf 8264979114614571089974) (lf 8657575985) (lf 8657575985)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 3440993) (lf 12013756563) (lf 12013756563)) (node (lf 63225878454323) (lf 927828389891833886) (lf 63225878454323) (lf 63225878454323)) (node (lf 128106595131529) (lf 9372062998708729348180) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860933164) (lf 6789203551122010554406) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 417827) (lf 878296495940796446) (lf 417827) (lf 417827)) (node (lf 31339772813353) (lf 837761893560385576) (lf 31339772813353) (lf 31339772813353)) (node (lf 114912858317001) (lf 7674512142180183867400) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305913909) (lf 855780694814081072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101716168335497) (lf 918821190502694936) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356244511) (lf 7822284272944942678060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454554312) (lf 8707908112678497615880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1999084) (lf 936856483223175236) (lf 1999084) (lf 1999084))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 94561490010136) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691405495) (lf 819750793317351470) (lf 106115691405495) (lf 106115691405495)) (node (lf 794719) (lf 855761998687207438) (lf 794719) (lf 794719))) (node (node (lf 1417355) (lf 3277113) (lf 1417355) (lf 1417355)) (node (lf 105015240155307) (lf 1117005965339246616) (lf 105015240155307) (lf 105015240155307)) (node (lf 117111747322053) (lf 8265006138411358617658) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 8707655926492527198244) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677910025) (lf 3285391) (lf 1677910025) (lf 1677910025)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162629) (lf 1062972117136277518) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 8707655929791062081578) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 88859811120685952419553314) (lf 1008900880973979692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94300641436780481776877608) (lf 8265006128515753967656) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 102762974708232082422267924) (lf 6789167505832317108232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 1044932978675613746) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204810) (lf 927837185984806936) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 140200551833775) (lf 8265042160611307880494) (lf 140200551833775) (lf 140200551833775)) (node (lf 843877) (lf 7674584206371291693076) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 3424585) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 7822176178857304195102) (lf 131404458746023) (lf 131404458746023)) (node (lf 15503843527) (lf 9371846814931498893376) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 8781478931584518651940) (lf 15638257865) (lf 15638257865))) (node (node (lf 12550660251) (lf 3219847) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930803) (lf 8265069173412979130398) (lf 34638441930803) (lf 34638441930803)) (node (lf 61028331806735) (lf 1004407181917274154) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372022478413690945710) (lf 7231979454286396899370) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 94902964506261946789871642) (lf 9372062974519473537064) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 7674647250169005228040) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445145505848) (lf 1062953972912341052) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 11611234469) (lf 900819985864507416) (lf 11611234469) (lf 11611234469)) (node (lf 70922862583865) (lf 1116998268757737524) (lf 70922862583865) (lf 70922862583865)) (node (lf 1990851) (lf 828743699323617300) (lf 1990851) (lf 1990851))) (node (node (lf 663567) (lf 3490133) (lf 663567) (lf 663567)) (node (lf 11215908654132681343016) (lf 783713200071098398) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 99135754527527676485861384) (lf 9371864833728054919240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 8707908128071660404772) (lf 7449960491) (lf 7449960491))) (node (node (lf 4362330137) (lf 105557411520536) (lf 4362330137) (lf 4362330137)) (node (lf 135802102669479) (lf 9150359772062875484200) (lf 135802102669479) (lf 135802102669479)) (node (lf 8781650092016033906830) (lf 8590712892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 129757943038128) (lf 9002812845468741419056) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222026805) (lf 7379517379178834346028) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 127551939608636) (lf 2056427) (lf 2056427)))) (node (node (node (lf 109960357789828) (lf 3326257) (lf 109960357789828) (lf 109960357789828)) (node (lf 34637904994319) (lf 1008911876090232856) (lf 34637904994319) (lf 34637904994319)) (node (lf 106115624272048) (lf 9150449851752004452406) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241445) (lf 747687706687225892) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801122309) (lf 3195235) (lf 46732801122309) (lf 46732801122309)) (node (lf 92487031319405306755432466) (lf 1144001175226843166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 128107668906121) (lf 1004399483054063624) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639370194458083372) (lf 8707691956389057855526) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 88253503491431971867082756) (lf 900827138461597726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35737953558553) (lf 927833887449972776) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101206735) (lf 6789140484234552836104) (lf 15101206735) (lf 15101206735)) (node (lf 16712114419) (lf 1062946277673500720) (lf 16712114419) (lf 16712114419))) (node (node (lf 97318121808009) (lf 1116979577059786776) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 6493992582353198022670) (lf 680011) (lf 680011)) (node (lf 115457138711704186634616894) (lf 1044949471350030416) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))))
set_option maxRecDepth 524288 in
private def p31066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d46d3866d84be425a0c6c18d0cda429612190968cdb06343be8db30cda1a140c8819504c200640238dd51b4e35dc19983191be636fc3b48309215a4294850466d831a428c0c690b91be6425c12f8da71bde19b43be86511baa0c6c1998dbf1aee406c801890f215a208443690a0a17f012c3458194a1731a24851c043032906360c6825f217206346d390a110da208485b877d1b66428c6ea418d808606346df81970d1237cc18d8dd4a17b21f40cf8825904a219285bc2430efa36cc02181970d0a42dc6f750bb86260c546bb88a51be542e60c68dbf0efa42e482381eb2076371285cc26f0efa36cc81d8dc503d6364c13e827b1be235c43768097215f097c11e503b861e3752452c0470aab1a240cb44c3891a01a42aa86a5098906363be8db3031a35dc02380f30986401c0cb86510d0a400c6f790af216e229413790ad047a40ec04b8de104fe35c285bc2551ba922960df82df10f6208c45283eb1ba942d636e8222a15f06346bb80470986065c32890030d1237cc3be8db31baa0c9c22a8dc5069e3782261c1bf0efa36cc12184c31b4e42bc6e281eb208e4284436882110f2375423582dea15f06346bb90b520061da4372d0af1be51b8e37186e50c2d42d62618da70efa42b4850886d104221e46ea8243216706fc3be8db32163119416f50a184864282856cda7215a36ca857c3271ba942b6823827306c23782855cde108b60b7a261c18d1aee03cc13084c320ee0c2c854c76f0fe9130e1308dd50316090c0798047037e1df46d983c707a60f4411582310466378422a84c30cbe1da40148df3009a0c9c6e281eb040a364c6f682790d260684853c2df10c224f443c44c38efa36cc6ea8de108aa1fd40d9d0031bc203cc0238d071a12130c0d989a3891e185a0d9c661005206cc33080290f5204641b844c3a00603cc023877d1b66341c68481eb07420d4c1aa8d93021209e42d289a30baa19842618028831b06346d3825f2103423c3448df3066637520c6c77d1b6642040c6824920e737bc82dc04321090636839833d2102429c6f9832d1b8a08743be81eb208e423c328818d20b60c2428e80230151429e3448769032e00641845081843a1df412190811b8a07ac10290471bda09ac6f786dd0cca088c4368821121e406a852c86d1042428e45183eb08da37d2839c21d037e1df48398243210237140f582051b26411c6f68693033e218c411886f2143088c84ac6dd04d637ba840c3251ba941ce83990951b8941ce10e81bf0efa36cc0f582051b26411c6f68693033e218c411886f0086065c3428def0dba0924111477d84ca41cc6e290811aee1df484ac32d2129427e49f886e8efb1df484cc1e9213141f60f4829d213e064c326864f20f9427e00a80170372427632a823ca1370a7411d509984ca425e021818ea0bf0a146d3826f05260a4482f50959be6424e344908ea1230f9c11090871145040609181008efb1df46f9868904ca423e02181968efb364c132877d1bda42361009088a063119c512477d84ca41cc6e287b50cce0744349877d0d65249e245804b0d1612aa3bec26520e637143da8667210235dc4838823124e1df42cb9030a1171b9c11f50319bca20fe0259030905320a441f50898cfe0642843c93d10d942061328047210237bc842c685032d420e431893f110542060238265032e1a2483fc6f30fed41f60dc801d047941ee2f685aca0f324b445a50778ed20c2a839c04320e541d614f8238a0e707f40c7507180961a2c0c9506f879a185a836c91320d724b442c50698ce200cc0c350678de2027411f50658d121da41858019032d418e079830aa0c309ec13e905f9ae237c404b905d8dda08f282dc6630d0a37bc36e822320b31be482bc86d127a243a82ac305060e006432881968c6f17ac31b484d82ea015c14381a081a7251442640d181a2007406950539b0637541978d769fff3fbc7ff84591fa141461cb838107322822234cdd51bea11a46e2504f826a04e4185504d80a61a4c0d04c65997a2a341c58c64a09716fc2de81371183027430b482f8b7e16f404a80990c2d20b604b86e7048116de49b8939105a20bc460884909ba16dc094504992462302823cd931b6609c46d35045839a07046c250438c4e41062f98638a07f04cc0a950278c52409a81ec4f309c6175281dc3c70616196c11d50398dde08f281bc3dd0fd71fac3f48660a02f405c0ad9035827a00a2285c6930345141628585c10a0940ce24585a70d0e12ba818c68b032d27e613780b313f11bae37586e90c2d27e64f580b713f140be09a8137005140b647a86bb9282236235cc6bb0c7e1ae2815c50f0a45234e41788d2a0531f8411583daa04f12e42ae50258fce203a811c7e10fe9408628a853aa03f36346d781d11b694076376824087af08e411e81390dde1bc430b43d587ae18541ea501b8dba1bda80cc68f0dbe1c8280bc1110276056a38ac2c103791c1e38387150cc1405609f8154a0270dd41f9901185ea0d2a807c10d01fa04a2806c2f507be0ce2805c5e9070e1eea2fcc5f902de058c5a445f9964e059466c45b18b1616c42fc859c98ff04cc0aa4c57a016315c63f837918bd402e5408a6706ea295a62bc38b06fe315a091cd7702463712804c08f0126185a803c64f008e065a802c175051a0ee4111500381e60c22800c1710305) (ReplayFast.packedGroup 6 0x9141104b778c821b640a08d8301e635dc01980f501ee008c6d981711a120c1c3b7876d0ed237cc19a818510b224b44538bd51bde415410a8b6316ee31646d386df1be20b0c6f0840902aa2aca5eac6d90dba2f5482dc2411b4d41560a08d83066a1b6482a82411b4e1b7c3a08df0a0ab05046c1803302e219040c28859125a229c36c8d0918b2369c36f82451be208841618de10812102c406815515fd316615b823f1bc2090c6ea845507dd2f5636e86db1b4e0aec6f84bc18282360c0b8833d06a2364c0e0819e9357007c182484b86a603d418448238bda17523e8c06d03751df6024903288e305046c18dd520a60c5c1988dbf1be60d44235c769200505063be8db3109611ac0f58dc51baa11940a087d103de37b482d8da7216e06fc1358def0dba199484041778ed20c1a0a0d05b1b4e1df441190ad1b7e20ac238905b1b4e1df46d982731bc2212c2358823035609d46b8826f02ee050462c842903130234065414188e2212c2358823035606b43be905b215a369c6d982751ae209cc6f087d10312062c0bb841f135602340a0903688e31df46d9884b08d607ac2388dc48fa3416c6d3907317811f2e3e585c30fa12f065e08dd4801f0894007864a921324b4484482388d6416c6d3877d104636ca0a1c143028305040144bc18efa36cc425846b03d63714232905b1b4e42dc0bb8bd720aa36fc1dd8bd507aa107c2108823178141563be8db3109611ac0f58dc508ca416c6d38175216e05dc82a8de104e60ee48628222a0ab11ac82d8da7216e05dc3be8db320aa0d84411c27704ea37c46b888218d4e019c38a446b8efa36cc6ea846b109606fc85b905b1b4e364c3be9047104608146f68693212a435441088792161425682d8da70dba37bc342908f20b642546d350738dba41ca411d05b0efa411c6c98da702ea212c0df8dc5043219fc85590b31b7e0d040cf8863104621bc847905b1b4e05d441590a0a0ab41545eb50b3a16643a286ac17510c221b40d08009044941565e0842708424152859c84b21561df46e2905b208e364c6d38175037e42cc19e819f10c2208443c884b20b61df482390b7037e4352859c77d20b6411c875877d1b8a416c82390b2a1ab36cc23882dea1571df46e2905b208e364c6d990e921560cf41a08dbf21d621b4410887921aa11946ea50eba0b6369c0ba90a1076a0c1c3b4826b0fed4356425905b0efa411c85b81bf21630b7c6d950ab9096364c3be8dc520b6411c6d38175216e06fc6d990ab0012067443088211baa21e485850ab9096364c34a8df10c8a371482d877d208e369c0ba90b7037e36cc112886d10de2084411887910c6067402680571ae242ac86a905b0efa411c0bb8db30586307c2388c230852032a874c0430efa212c10c867f032d439e6f882c31ae143964388825109943563be90d51b65438e3f083dca1c31b7c6f850b390da208443c8dd5216e42cc425481f903e004a86ec28105bd416e12f905b20c319fc847505ba0c2416c425877d04320ad43ae506184be212c3be90611b2607bc048823d0dce1bb43ac50cb84de436c02b8de121ba068282dc25f21c21bb4865905aa1c3212c102877d20b60ed412f87590d0a1b9c0cb8017047d42be3b48df2a0b7212c85782050efa416c1308758a0b7212c102877d215e416c3ac50af909608146f681eb1b261a4c0b990b7037e05dc3be8db3215e35c402b827b0342218441088a321c20ae46f08dd508aa0fa2857c6ed012e0aec85750e184be418685b81770efa36cc8308bc082a3054406550df82e609bc0cf81a1068a015c6f082b71ae1437634a82b91be1436e13781730686067c0ce869500ae37c415d8d70a1b31bbc30b50d7925a244a86ac08d21a703746b850d18b2a165c6f290cd891624ae29c84ae8ce712243398597093914b629686169097010c866483187720f9a414c83110951dee3bd8103105224aa85dc77b0a3a42ea867c67f032943363be81950cfe1a143af50c7857e3782862c86d1042228c1f350bb8b2a165c2578de4a147122c25750818dee0b7c8038910a0cb019c0dc5007927e21ea336cdf11ae20bde04b901c84631a846f6418d8d1206420bbc231214608c40bb818d0d1219b46f98da71baa0eec1938dbf218a3712118c177031a0ed411882f71b8a42ec6df90651be60cb486342f78462424c6f982f7210236fa17bc2051bda199c0f58d930d2608c40df8177031a1df417b82f5064235dc02381970d0a1a2c6f78de50912401c6d390470dba067c3258863127e23fa803d00702ee0634865c3b52193024411f5081846205dc0c683b52102431e6bb804701e6065c328830aa18b0ed41dc8de1069e0c1c182876901e637cc1998d76a18735dc860cdf3217b03cc83b4231a17a36fc12182311ba942f60bb825f031a369c415c3bb1ba91bfe37f86e59056245a118c177031a0f7c0df83b50efa36cc37280f31aee0ccc1928df31b8a1da40f58205060e364c6f6833d069e08c2372c177031a0f7c0df83b50efa36cc83b83051be60cf41938dc503d608141a78d931bda08c66f0869304f242f416f41b3927a21820bbc77d1b6605cc0ba81771b26369c6df90c103d63714372818b1baa0c9419384651aee37cc07990770ed208c4119822b078e0f4c1e881b28dcb05cc6c990c103d637148408d77008e065c34486e4a183)) (q (ReplayFast.packedGroup 6 0x40f401580151b4e03dc1da84af001d43be0a08d8302e209bc15690e1044512be0a08d8302e21d3c3a28ded1be2165c36f8855127a21b4111826f051212ba2cbc1411b0619ac0b88596a07b02a46838d092011165e0c3818308e2165a3bdc5310c2d1c5625d850887db216449688a707d9165e0e38d92895f364c0f881b48207082c87e40f7a1de003c0a08d830206114423d8de11baa1c546f680f706a2364c2cb8df3066212ba2cbc76920ee413c2cb44af87de43cc45140f78282360c18383050ec21da407680f701e637cc6bb90530cea00cc257877a8e2b37d48778141207a0c1c182876901e637cc6bb90530f621c5281ec1411b0619ac00781031baa11ec6f090ef02e20cf41a88d930d26071c87a8855127a2184436903d034642c402b8da7012e35c287ac1411b0605c40c090f5030540f60a08d8302e22184436819f216209bc1498da7203a37c2081d0ef0282360c0b88103067a0d3c1a88de11b2640f487a90fb1bda19ac34981c70306215449e88610346067c02b826f050a0a4c6b88da705ee37c287dc00f041643ec87fcdf321fb1f0c1d950fba07a05046c183311ba943d60a08d83006635dc07990771baa0cc46f9503d82060d446c9834f1bc20d541a9833d21de003c0a08d8302e2341c68486b7061641dc328865f0ede37cc33a90f5030e060401580370066071c6f28d771bda40f40a284ab21f314bc30b50f58cb605046c1817110aa24f443090f51bda1a4c0e3850b033e015c13782851ae2369c87bc097048143d642a90f3927a24643a4874f1be237bc6fa86950db60a4c878c7fb0e3d1ade07b859781e6051a081d0ef001e05046c18171060e0c14328865f0ed2006407680f31be635dc33a8033066a061c42b885b127e247c483883d020616542cb8de5075a0ea425687ad037e082c0f884c71bda364c34986b6a1df003c875c1411b06431c6d390e984963752863cdd50282360c12b90c6a1a3092c12b8da7218f37bc04886e70f8d42ee02b81a4a1630a141dc82230442191400481a4895f008c6838d09216212bc6d350b184b61f1c83390d8895f165c6f281411b0605c433a8033030e21644968913095e1a0c80d8dee895f165c6f28595004e00640a08d830cea12bc868851d1bde2dde36e86fc93571a7433047c784b608fa38ac7610282360c0b886750066061c42d891f12521de2007cdb30282360c00781c11b2606fc1a881d91bda1a840dd806b00da007c6838d0906121db42ea87c7075d003e6d98b7706a2003c1da90b104de42ec6d389ab218e1c546ea50c78282360c32b86a70d4237c46f6866b21d526ae1da8067135635c285dcdb316ee003c858826f21d142c61da83510282360c85890bb036a06f40fc86a71bda37c433590eb1b4e0f1c6ea8de104a20a0486350eb8282360c0b8824504ee1b7c1118871125a21640c18033200635da85dc351003e0c22858c3b506a2342432b81bd00d6019c6b889ab1b4e0f1c1e884711bc2056c13f814b15bd26ae0a08d8302e209d4122808b044221c449688592161003e5bb8351001e42ec32b89ab037942ee1a88306a15b1fe42234bd58caa196c0de801f0619003e5bb835117aa26ac0074bd596ee0d4432b8306801f36cc5bb835120b605046c181711a1206ec0fc8ded0cd643ac6d38245060e0c143b0876901ee03d40798df31aee00cc19a817f10aa215c49e893f10da23f443d800f1be20afc1608de102b635c40458bd505be0fdc1f98aec801f1b7c347800e8e2b05046c1824506a242b442a893d10da42ec0458d710e2a0af4876cdf11bc2401636f9004a1d736cc5bb835120b643a60a08d83056237846ea8251218f42b422a90c590ae401c16f50bb8282360c1288171044a2f5436f83b9218e37c282dc26f20b642de00e8023037a195c186505b84de42dc0de801f00ce0c346b8865b04ea416a85bc26f0caa1a9c1208df104ee369a5bbcdb31b262ddc137827b208e09f413c8d711be2378404b90b38dda0f1c1204b779b662ddc49e885521633754856c1411b0605c41288bc11be642b46f786710302060c829802b006e03cc6f285a7021142b63b4884b0282360c0b88d071a121a04495817f0306414c33b866b200637946f68355091601242d3903d095924ae34081411b0600ac01b80331bca35dc24585a712552f060b88675066206025bbcd931b662f045bb50ab9bde37c4850c6db0ded2f0643081411b0605c419e8bc1069e067431f8de1000242040c18857127e21ec6ea845505bd42060a090951b052dde6c98db30282360c5bb830506121da46f990950282360c33a83b502e242046d383c71bc2375422a833120e60602840c86d10c2088c1108645001206825bbc86d1b6605046c181710046006401380ed01ee03cc6bb803316ee420418386510cb61d843b787691be619d419a818510b2216c496891f122620f449490a10282360c19a8675215637bc85d86fca15705046c183350066341c68481030b2a165c6f2852d095d42860a08d830486091411f8da6a10305046c19081212b09446ea5081876a05046c18d77006605c41118da7078e37846ea905308aa41cc0bf4b778282360c0798d77006621b44308d931b6605c43208645033e068400480571ae22ddc1da8bd51b4e0f1c6f08dd520a6094422a818520e7216482ac92d18b3229c1f34bd582e2) (ReplayFast.packedGroup 6 0x340078dc508ba2f5c229c3231ba90e766f0800d001e37140a08d0907da1adc0df839d042e3754229889f02fe215449e886105e22fa44cb83b91b4e03dc84d823917862f5400e8017012e10341b19017159d0e760df83ed001a003c6e281411b0607d46c9834320be226c6fa845f07391db6376823a8d6f3784006800f1b8a05046c181710eda070c0ee883d1b2637b46d385971ae20a2c0458dd508a6227c1dc8a2304420e0c437893f11521ada3b6cde1001a1db46d38dd5113e0ee45a9476d801a003c6e2876d01ee1de23b6c00d20ce0fb400781411b06218c49f88ff140e048c07990bd061637cc32d87610ede1db433a823b131e05046c181711a120a7415082a31b2637c42ad869516fe204c3258719170920f6006800f1b8a05046c181c303ba364c6f686a1107940f603381bc913f05048688d82913705c444d889f127a247c430885b033e067431f8001030920f614e8239003a06e23bcc09104710fb60078dc50282360c194832b21850fae1b086a103ea0a940db43d18f661de21cfc6df07d908c634987491bd904066f88d7101db1b7c147808b044900361cf8d9307d6019c153823104b6369c121800f1b8a05046c18dd5064605fc42c892d114e0f44033903d0462003c6e281411b060c8c0bf885b123e20f442a893d10da195c32c81ad0d4e37c436f80ed001e05046c18171061a0ed41138089001a00a40208100a07b08c40078dc50282360c191817f10aa24f443681b9036a1a9c1b090ec8b2f0a9c35081f520c908c60078dc50282360c0df81dd046206e21f5c39f1b26096c6d38d710b2e0a2c1478de11be21a9c17683ea8b2f096c6d3808b0486003c6e281411b0605c46ea83230b2e05fc42a893d10da089436e86df1bde22763a28df082ff05046c1817102fd165e0078dc50282360c6ea8323073e364c12d8da7048605c40df81dd1bda1a841f58de108a60ee4848446980ae0a1c0b88469034218fc322818121f6106a234c17110c2218c49e893f10aa21bc0c08641083505fe0c08bc102fe19c46f9892b1bdd0e7e0078dc50282360c0e1839f1bea090c0078dc50282360c0b88dd508d20c8c1348def0ce2060442b8859127e24b444e88a707d20ed41ce441d80ca17521cfcdf5073e0cf40078dc50282360c0e1824308ea10741bc8123095e0ed46ea8597106311ac6f94597a0e62f02257c0f3060910766e284750282360c0e182ed14190e7e0078dc50282360c0e182eb1baa0c8c503800f1b8a05046c18dd50646342431d800f1b8a05046c181c302d62e021cec00f1b8a0e7c1ce87b32182048a20dc08b050e08921f6c28907d903b607680f302010fb634a90d4820305046c18d7700663714191810087d70a941b081b687a306f41b08de108a620c21a9c17103860a4c0cf40f78282360c14e829f1b2637840e190da801f003c1e8835307da12bc1a780f708a237541a88d93067a0ed41f5825b1b4d0fae6f081411b0605c4858893d11460faa1a9c3ed1a1212bc1a780f706a6003c1e890151bea11446ea83511b26378419e83b520be165c6d3903d200a21bc49f88a9083610740a587fb1ae20abc6f8503d943a2b1c0b0863b1799165e25783511b260d3c6f0905f07da342407b8353001e40546fa835507a6203481e814b1ae20a842968bd10dda165a81ecac715ba0a8c2cbc7fb1be114b604b90f487db003c1e88dd50282360c1218257049637bc6d380910dce0ba411e43d19baa12bc1a88d93069e378407b833d001e05046c183d10a5a369c1f6824304ae37bc04886e7047a0a8c81e4457927a21540c243ed8282414c6ea83b507da05046c18d770066414c0b884568a5b05046c18d770066414c6ea8171049642c449e885508af165c0c343d1801e115c13484571baa03dc0a08d831a0e34248838de507a2369c1258d091a0e003c07b8457220e37941e88da7095e0d446c9834f1bc2417c6ea833d076a05046c18171216224f442a852d21fe165e2cb86751bda040c6f9452d8282360c0b88003044221bc29c893f115242a21e8c04907a20f4c29690330fe143fe6ea81411b0605c40c381830b2e0cc40df90ff1bd9441e22b8dd5095e0d446c9834f1bc20cf400781411b0605c401b91071b4e092c8858855127a42c6430886d2161442e2cb91098e9e37b2802c1411b06092c0b89005044237c404582af1ae1441e22b80f71a0e34241e883d30ef60104857445788ae37ba882c6450349115e25780f7069e0d4c0078dd508ae440e12d910182721f841ed44578282360c12b8de11a12405422b8acf02ba2892857c091015142a602080a9011a35c422b86b78296106a257c1411b0612bc6f786b704ae375235bc4af0d6e43f40a08d83215e00cc6bb90a9200542be35b9101215e3752880c1411b061adc87e8df30cea03dc1da8171030e216449688a72202369c1e38dd51bc2115c1f4510190b224b448984af1bde05046c186b721fa37cc33a901aa1f7421c42a44af81ee43ec09c84aea1fb1da418450fb8d6e1dbc18444af9a0e34243bd84ae916f23c445b50f5854208f2257c00f04d212ba857c1411b060cc48578308895f341c68484af0dce43d4460823ca1eb03dc6ea83c7001e0a74151903d1b2543ce0d98854a07b37c46f081411b0634243a782e905ce37b46fa9025038e11643fd8ba2895f05046c18da721d2))) (q (q (ReplayFast.packedGroup 6 0x37c43478ded05d208820bec17d1be20aa41188d9282fb191c0038de104de00346df81411b0605c434a8d93053a0a9c6d38d71077a022c1148871125a22140a5c00f05f504060808def02fa052c6f8417d800e3784137800d1b7e05046c1817105460aa41578da71b2635c40bf834500ae21c441281a4829704046f780071bc209bc0068dbf0282360c0b8817d127e21bc0bf8da705420a746b88d9300ae0d140d28865125a24740a5417f82e20ef412690b482fb001c6f0826f1236052e8788df4820324ac3a78ded1baa001c6f0800d1b7e05046c18171062e04041258da705420a746b88d9300ae0d140e3850b21e60612080c00d1b7e05046c18317000e37841db826f02e2061c42a893d10c221b411183631b4e364c1508345217635c2044c1a5001208a2003c1411b0602246d390e9000d02260a581411b060a7c1588db30382364a003c14b0282360c0b88007125a21c40448db30382364c15f82bd0201001e0a581bf04de00346df81411b0605c442c8865120205f40bf82a505560ab46c98d711be2070c0e380570dbe1a546e28ded034a11ec19e8007044237ca003c171063e1d8c003818684431f0c1d5417f82fa221442c814b0282360c0b88db303aa07046e28d93057e0af46f88d7101da21d44558917215600346df81411b0605c40bf8df3063e1d8c0c38005044105fe0a08d8302e224ac238818682fb22140a5800d1b7e05046c181710c8605f40bf8d7701de088641582fe82ff05046c186751be619c46f786771bca012429c9032829700346df81411b0605c40bf8d93054a0ac415f82bd1b66369c6f88d71048a03b4438892d10b2052a0bfcdd502fe369c0068dbf0282360c18b824b02fe369c0a08d830ede11a442a8d71127a0b0c1cf8df0800f001c325417f801a36fc0a08d83053e0ae46d98df10d2a437c430893d10aa42540068dbf0282360c0a5c76f001f0c5c6ea400d8282360c0b8800f1b8a00346d981d502960fb4140822110aa24f443083cb1b2605fc13f8de107a2369c15b90cb1ae10f4613f8de102fe0f2c6c9814b07da0a041108855127a003c6e281411b0600346d981d5073e11a4873417f801e37140a08d83001a36cc0ea83cb042205fc823814b07da2d8a0bfc3d11ae20f2c6c9814b07da0a041108855127a2464430800f1b8a05046c1800d1b6607540b8817f012e3784120901d0db237c413e869507a6067c38f8451067a42b21e8c3cb1b26052c1f682810442215449e8861001e37140a08d83001a36cc0ea817104f611a402b8da703421a546f8809120390f2e0a583ed0502088442d891f1252215449e886d001a36cc0078dc50282360c0b8827f1bc20d8482d83eb17aa42dc1e582411ae2369c04580ed044a37c432086490d4e06f400f830d0ed237d41e88df287d709fc6f0814b07da0a041108855127a21b40a08d8302e20ac415f82bd0202369a1e5c0670792086c0da4281801a42046d9427f801e37140068db308b6052c1f681411b0607540b883cb04de0a046d383e71bde19c412982df04fe06021f3c6e70122098c11f4281879609bc0078dc5001a36cc22d814b07da05046c181d5048a0a021e5c00f1b8a00346d9845b02960fb40a08d8303aa05fc6d3824504e60a020bfc00f1b8a00346d9845b02fe02440a583ed001e37140a08d83001a36cc0ea83ca87a7052c1f6800f1b8a05046c1800d1b66075404b83cb8472090c140d0c5044109fe803885682ff052c0068db3050209fc336414b801e37140a08d83001a36cc1da814b1bc2116c6ea832304a241cc0bf435386861a541a943c98d4240f21cec87b05bd08860078dc50282360c0068db303aa1dba0bfc00f1b8a05046c1800d1b660754191817e82970ed41e3800f1b8a05046c18dd5064600346d98da7048a11940ea907302fd00ae373823a801b0034875802b1ba9048e048907481130ab487081411b0605c413782ab044a022c6b8402b801e0e7400683ed02fe216449688a71b8a119c1f7400d873a00ac006800f1b8a05046c18171076a0f1c6d38dd50646092c0bf885510b224f4496886d122643bc0a58def0ce21b741138089011635c4091851d0df9052e01583c71b4e05046c18dd504960ed40078dc506460e740bf8855127a21b487783c9079600340b88d071a121dec0a582210112022c0918d70873b00ac0078dc50282360c0e181dd1b260fac6f6414b9a12341c01583cb07921dec1e38da7001a003c137814b003a02346b8828f050e37c46c986a706c206f20a5c26f0282360c6ea824b0246052c6b841239b8a02a400a80410196108c091903082970a3c44e40f7812208f2015c39d029605046c18d071a1204e46ea8257049637bc6d383d30ef6052c006800f1b8a05046c1817101223754054832304ae00ac0228def1bca1b9c33b823d053a03dc6c988610386115a0a5c00f1b8a05046c1845302950d8e137829d200a369a0a5c39d0d6e117422883b51bc200340078dc50282360c68481391baa0f9c453892d10b21dbc0e181dd1b2637b41b185971ae2056c0a58ac88d6f11741ce8813037e11441da86b70ede21644968c591ba91ade0078dc502821adc6c1481388ba0034409800f1b8a05046c186b7169d204e0078dc50282360c0e181dd1b2637b435082e9036d1dbe0bf8dd48d6f0ca419588311aed11760a08d831bc2) (ReplayFast.packedGroup 6 0x1efc4978943928a188c4a187fe969f1f64311840b0f2e1ffa567c3850f221efa044c62d08820222557c8cb1175166e2c5859a9407189c31c4827896613722d6c5ef0b591f363cd87cc8027004c4788826932f1f8421d892882fb18ac0be498f83ce362a3e8c4b90fa1211e824884691bf23ec46f483b915e20ea4c6cdf91b12071c6cc48cb928a232a496c07100ea289a46dc41511b524a631589288b5b16342d646498b1a1922495c6b10bca01d4259856b09b924a639a880e923f1c3c3f7491b8c2e1fbc429870f0a35245e3ce86bd0f9116a625185a8920318ac3cd880c8b5b1e142d648f98c5a4052471cef503ce407a46dc19b069923662be902690ef248c43b486790ce1eea468c62d022e04fc0ad48bd85d211fa456c7730fed0dae28a861686d30da42e9836a90b7216c3dc450b8f4e10de315850a85fb18b417e417d886e05f2454c54f01a10f2e1e58aaf02ba280a433c6bb12610f2e1e5886110cd229e1c688a38eee1eea450c58d20f5227e1a5889d8782224c44dc941114122662c584930b31225601c80a89123251444847398e722202439c08d00510f2e44a8b5d16a20f2c5af86270c72280c1c385f116ae21cc0428073075e373a44ac16b1405221e1f7892e910b12cc441c94511c616ea440c7a10f4a1982439ca0310e60574557487390e62d7431386390b8a18ec099903f028e02340208585015121ce43383cb16be20545b087db0ee2059455747718c561dc421885d3101918d631385870be218d2437c94b10db248c468486796aa05a450148658f220dec80842378fd608da430c13308c921662c88616846f10cc1ec83db060608da1e8c0bd00510f2e1e583d10f96263435e88590fba1fc242dc5b509b92166363866110a71c043ef87ee909318b42119014908b18543f8446986623ad21e8c3d11406410c5ae85e307462d44086846916c21e5c5a783730796263440987f70fe22d4c38787010e121f7420582f516b219841a5861b0f3a1af444887c9128a17bc2fa88d716b62d5c2c580fd0926166a421c935112920f649a884490631e74415c7990cc1204e3f087f0846308c44a147d18e66155a3b7c62b0862203430a815488d3280c82184690ede2d72234c4690c6e2d523b8c62b086231fa3b7c161155d1d8e3f287e30cc11cee2c887e30ee11ade1478f708cdb16342d64649893e16a2323c58d0b51190e47d88f88c8318ac82044698c5605bc23440878c56110c39a8810810b021400a808688ab1ce439d866087d31e6c315877f0f061f6c22a43cb87962d8431583e908d341045ae43e988d22abc1f483cb16c218de3cd862b0862142e3ed880c88e30bd47c5446982c2280a22ac80b07a71c9c3968660879711543c28b5b0ee60f4c5a98b4f0796162c31681332082051c5ae80f90bb2167446c8941112605bc5aa846516a20bd43cb840b14060434233c379069511963168429022e055222ec8af1131115e2fa86cf0f9d0bee17d88d887a70f4c22acaaf208605945ae44538dce08f21f7c94512850fb63f083eb8e1e1fca1e9c62d0fc21dfc8208b5d07a6108c1f4c16f16a90f4e09f862d202a0f640888117061108de11b866087a32d54821816f16b90f2e30c904316b90eae25c8508873f0bd419c436389be0d1646c833f928222f217fc93511b50bf621a811720290bee4a0894685f323644a08842855f1dfc3c18660850323ec429427f91f223ec49c4231928a22b2111c6270c6d060e01b8182844317b42d541a581220ad482e417f8d561aa42ea417d8fce02263d3880c802343f43b480270cc1003e35587d080171954003c061037100160a08d83002236cc84a80111b66003c0bf80071bc2375422a800b1b260224137800d1b7e05046c18171034a00141f488a3127a21b4111817c800b05c43208649000906960088db3001e001c6f08dd508aa022482a888482ff003c0038de1002236cc6ea8455011241ca0becda70566434a0a5c8fb1091003e0068dbf0282003c6c1400b802236cc0a08d83038200346df80071bc20d14044826f02e21dbc42a893d10c222040ce800b05f100160c3800505fd040642c892d12261bda044c0071bc200340bf8dbe8023001c6f0826f001a36fc0a08d8302e204046f9831f0cea1d8c00883b5077a369c150829d054635c46c98df100ae0d1434a81a510c2218c49e893f10aa220c17e8005218e061a008c00d1b7e04046f987630282360c33a831f04de05c40a58da70112364c15482a702fa37c46b8808b045221c44968859110a240417f80050022061c325824d0d1e0882044c14b1b4e00346df81011be61d8c0a08d83063e001c6f0826f02e20d1417d8887123e219c43982311ae20abc6f886df0d2a0222118c08b00ae4414114414b801a36fc0808df30ec605046c1831f000e3784137817105420a741518d711b2637c41a280570d2a0bec84181a4820305046c1814b020219c43358221a21237ba0a5c0071bc209bc0068dbf0282360c0b8864502fa364c1a2814b1be20a8c1578da71ae20ef402b81a510c624fc43790051ba9052e0068dbf000e37840a5817f876e37520a5c26f0282360c0b8817d1b2619140068dbf000e37841a286df1b4e0a846b88057034a218c49f88830c92052a0bec29d055243846d34101800e37840068dbf020205f419e8345067e364c6e282a903e2)) (q (ReplayFast.packedGroup 6 0x452e0b08b0e84ff1eec13f861ea2931e3c3c88a68a28f1e3c3c88c94a28b45144ff8165155145160b5815d1691450e09c88130fc211ac1ec503987b240e41ea4b4d8fc2450a556caad02ba2d328a1c3dd227e1fca8a0c57f0c7544fe1318452a27b0c5c7d0513b82ba2d12119c2330cc1253e020810891bf11744a7488d91be223289cc5850c7544de2058864a26b18540a35133897215f42844221894a041c11051318dca1be2897c735102144b63878bfaa2572014894c7170ead449e1d1879f08ad250e4a188f29057316448b882aa24b1c3c29d5123870e2b2a890c6a10379447e00b807ea23b109c23f511b8cf21fda88cc7510c79445e3ec840f0ffd445688487f6a227066410c511191222102887c737221b15ec2ad510b80c22f5a884c74f0f95441e2b9857517f944161848023003202a287fc3a121f70bc423f50f589921ef2878c7330aad0a661dd8298a1df1e3c3dd46cd834e084a362c6c50d9a1982876c7db0fe143ae340878aa1d31b543e750e7a1ce28b42f18c12a1cf177c2ec8a2ea1c322e442f50df8da21f2a86dc79106f61ef286bc0b5206143562cc90d3a04a149a868c61d205640942cc493392661492865c8e71291431e34384a6a1871c2425550c186f61eea85dc4b90aad42de40590b58fe62dfe3848b7ea163143c47450ad808a12a2855c7db07d5424602286870959254e2598952a043056c05ec0bd018600a2567c6b1159d2fee2bd902090b701d4358885a97f31e6c3e74bf78fb62fd63cd880a97e71a2c8514bf18aca254a5c2c061042528965128bf92122410c31a8bfb17e2280c31d80730bd615842c28bf717e618745c28bf497f328942f185e917f2410c5fd50a980ba029403f509b8c9a195c3c54363892618741b1859aa12b219c2ce5091944a05ac5fc508380824152840c10d06f204a283ec0450955401604680a897eb16142bf8bf317ea124c25990050b3141ee35d859ca07b15f481e5075822e364a839c1ad0f521ab2834c03f00fd417e02e807e8b7316e43dd505d8b9e1f3a82dc6030ff9415680480a88b7716ec82484dca0a71984826c5170e52155a823c6db0cca1ad437c9045921a241a26fc03b00fd0d1626f83450b31207e40f8854a08300e4054801d00fd40fe3ec878f102a1ffa2a9c6eb0aa6146a81ec4b90ab140ee48b903396ba1fc2818c4b30a85046601f84a882270464089502d8ac218ea813d02d0b31150643785408a43124c2cd8521204b232446e501f91222192400c54710de200223cc61d092611e42cd46078c0e253280bc111005140560a9813f088d40462e28d92a01f1a1c255400da0760032806c5f30c79402e3359000a00f04e40a35005868a136a477c01311dd37d63ec87fe9be719f42554df18e6637963ed880a96c72f5440549538a1e15024a2c0490955250625c8500927f00ec01f85aa927b018c2ea4113822600a249ac5210a8224ce46588c28b6f179c2db48db8f2e236a492c68f21e1248e1ba900c9243177c807491986662d8a3e8c57d0fa1060e33b818292231994850412384b6048a20dc173083523ee0e59044915f074c826463382e241a20cec173033906860b981a0833f05cc0cf422582ea0892113c175044d08a60ba82288933122424c449b8912126a24ec4890939167e2c5859e830305c40c0418782e2061a2a1c6210a8516762c5859c8b33162c2cc461f8c3e18ca3ffc6230ffd0536312814c9003188c40047fd8c461ff2402c6231009152631085488a8f18842a345418c4215022a2c6210a8906160b88184911f22bc447460791f6181a475c8fb11d523b649f88ec916724fc4594857927e215a486c93f1221232649188c89073248c41c48e7926a239a481c93512651d964a08764918b2504462488b9282222a474c94511d122ae455895291ff22ac49048f19156243245cc8ab117120de4788836906723c4419464b927a192a40fc93d103d23f649e89188ecb24943b2464b91fa192a477c9030c9523b647f864a8c0f23bc30348e991da181a2ddc8e90b75239e47385ba91d723ac2dd48e591ca16ea6dfc693034705cc0d14db3878e08ec32d823900460c2a425c769109519262f686489007188c4014d998f22402a494c7db125108862c682208c7318ac31c4673806a19ca076c17501d9364e316903e9b0718ac81244a78916129a256c48b095918ee313863a8b5f16342d745ab8b1a16aa28dc48f0a3512a624584a88957122c25545598c52156231ec6270c79131624684c48ab718a42ad45578c52155a2aec6290ab9157e314855e901718ac405480f8c56203a0a0c1411b0500360068dbe82b318b40ac41538c5a054a0aac62d02a92036315880c902318ac40848d1886a2342480c7db12011e86215850a8e771e8439d4d8984b241f26bbc03f00f9056e316815a98ff18b463f4d7189761752684c01f0211341e55784da98b317d436787c882af18b40ab4be9910e1eea5ebc03900f916a62c687890b512f563c4878107a52f0e3ed8088970b1ddc5eb4b7f8e0222025b1c32d066a3ada5b0c4eb0ba92d7e21a811706d922d686b88b4867f12cc81584db067e231226cc19b1e1d11e61a284d8846308c423c47bf8d621efa5aec7df0fba19825adc6150fe922fe49a88be96b3198415787990f912d5e38487010cc12d562b18c0696a71f6c221892896a3) (ReplayFast.packedGroup 6 0x17f43bb85dd15da0dcc34f88d711c222444478a0310ca44dc1cf85c307e2102421b848305d62b72057c5fd15da02ba095c10f169902be3bb85dd0b161e440a3863b0c6a04ac30a85610fe61fc437986810a6e1e2c3b08a6f13ea25944b38a850c4a043c204861d10ca224c44b8891118a1aec14088eb125e149c292869f029a436c24b84950a22144c07d80af0d2223ba537c63b0ac21ddc2ee858b0f2231d44fb8625021e1024432889711d612cc8a08a908bfb1774576900706e6051c31d86350c2a15843f987f10de614dc3b98aef0bfa29b463a8a6e8bfb17743c880fd021a05745898b15099617f46474aef95de05745254b07826a146c30b4a5388ba2bb4529863b1406170c5838b47161b1f6c40587430fe52c1e22e8aed14a627ec1d0900714be299c31a8b2d0c76158408685e9162e2be417a87910c4644dc44b88d305e2450489c8b3d166a051c259850f026a23ac2a1830501ba350a529ca5308ba401c583815d14e12c1e52f810f14ce1e441b982f5025a10241a58897050205340ae80b522822a6a533c45d15da0e9c89d83a70742117452f8a6715da4562533caed14cd2c1609a814694cf401c50181470c7618d42eb8615026a15843f987f1060a1bcc34085370ee6129c5338a8d18ea2a5a533c0fd14ce32a46428ca494cf03f417a8e5922ea124c0ae8b3094bf0e841d38a5f14ce1174576815d1619297e1d0845d15da297c8a74aed8266051a52fc3a114be2bb40ae8a4894bf1ddc2ee845d0742051c31d86350c2a15843f986f30a6e297c07e815d160a2c1c642c61d0926434c34f4a5f94be298463ac61d09264352635c055103d2d36204886494a705745294b098b8a280a556c7dd0f15298e122825304a23cda49dc24b049a3dba474c0f1023520a600a8d088d8b1b1420c840f16011b165708411184d1176178845c8d3b2aac0ae8b4a8b63005c01181088a4343b43ed84370fe61d9c875445d88ba120a286d18314e112c68a88b4688bb2d341d383a106e611ec854842f085a117429084b1099b178436244b1990e1dcc1f885b10962143434e84cd230632b2266c0f911d244f48b644cb8b16132c46b88e10d76220c4148931025213343de48e99962058458d469d8a1a03e42d8869d11d2057408680f915f62194449918b0d762cbc34f8aad0b062cda474cc6b19ea2d0c8ad82f50fb204b4449888b11360e7c19d83c5182605e410e871104d91a7608681610d3a45945a3881523091a7630c915d0b3a205446b901f15fd143607c85b10d3a143408789fb140244f44fe469d94e629c489e8a748a1b03e42868a5515462194449888b0d760e7c34f8a2f014e2a52286d15f102a296455388650c3241ec44944b181f216c434e88e9096229945248a630a1a29a2474caed16162c242868b0e8d3b314463b8c7518f214363bb913c8963042c1f880f902c204b44d98c8d192a31543ec87770082042400f80f1096232141f5870f0d3a1d7c8b9858300fd12c62c586250c3a1a7c46b80d307de220c474814d100a12c4286850f01561c5c2af8c888b631e448a491470f1e452a290d0a908f60e9c643918f0a421fca22ed0a9085a10bc23d83a1074e0dcc2d8893b228a280c2eb845d190f1fdc290c04121e9117689d863b0ac244e42c383f101f21dcc8c6918f0fe61bcc87a803b008e08540cc845d1916321c287852088bb46048bb834d08ba1a7a8c7c63b231a44e42c387ed0eae45cc020917b20820ae4136518d8d961d348c4c78b0fba1fca8c3c03b0212007c03f51738eae0afc8c44aad8da61d7c3878709155a141401d90f58212008c8b04aad8092428a49dd141228916c6556879722e5132e2c585b10b3e132c09488411052220c49d90f48997132c26a9186a317162c44988970d76052c2d8859f0252132c4755189842a011c8bd5187910624bc3de5185821a05844328b47108625245a7518382c22c5a8c0c10f021a27fa362c5dd0bd22a8a34fc61d0b391a763ef87dd0c12183488d86c516ba17dc34f869d0ba945fe30c859c873f0f8c1cf45e3954a178c6794a5195ea0574528517d949e0574579517ba2d21fcc3fb87dd22f31a243c5513ba2762a928bbca9722eb057459c5025918a1492647c61d0a4a40942ce45219906323c2908c86a2e72c340ae8a66a29f453c584516395b60584518511b8cf6446a89ec81522b942a6020847b07422d341d38109003e008c09a80f122c618443ee87df0fb60904227815322c242a20bac175048a060a774c24b04a23c8a234cee9227a11a47ca513d86360c7c7694ee99dd244f47f451618e1e45828b8c16b14ad250e4a1861ea1531fdc8b8878b0c9a1a2433d8687019e06f410a853b0aee42a28b4c68522d145c63fb878b0d1209b4054516382120e845a69162a2df29940ae8b0aa2db2c640ae8a7288bb1174470516b912244da8b4c26b032d459e57d815d14a94596529816115f1458e2c987f3026a45943bd802322c54596316862b089d458e3f991618e2202a28afd1490f7624bc1f7915d154e2d3c531515d8c3242528adcaa3191a454e08688648a4318742904b4d82720104084802301e6454c2108b4ca2b3295c0ae8afca2af17748aac7770c3a42528a9c041021203cc09c87e107b1166e249859aa2a30584553514f82ba298a5f4cbe90ffd45365318161161132463c787911921)))) (q (q (q (ReplayFast.packedGroup 6 0x407e0488240a02f00fc33e84f709553e867d0837706f228627d0ca5707062e0a7cfcf9f15520de46494f9f86f60e4c5324b3d8f1e2cf2723c7db1c8e1fca7cec2a30479391e3ed8e47101d3e267c48ebb1cf6073c6c24f899f12070c0ed8d949f13371c0e28efc92af26540b589569b1b1a0c34387f6990f321c0ec81cd03ca35e2643cc8703be071c6c64c87990e35f27c1cf831e6a3b2c1228f6c9f073e0c12382511d153e0e74e824b1e39396637680f69caf1ccc2c4875e9c8f1d142414df5838e073474c4d438fb61fca691c19b07953426781828b1c0918168b6816b0c0932b605783ae99530a641d74ca585461db2643c1d31ce90efe0ff818e825704b40958409077d296652c8f891f421ed47cf4a5994b23e743d98f8294b31edc3d88f8691cf1a140c843bf9126226c1df429997d20a641d38c8714ae239c4f683a114920bc424187910bc20dcc2168423086228d45258a59102a2d3c4a489030f761dcc42987f70e22287c11d821f05a23c8a648c7090f121fba646c2f10905322e3699132991303e40a34c8797d205ac14c4c858f1e37d2634c61b0c3d031606280bf0051319e2c48c638ebe153c3ab4c5b808e012c2d548e797d2059414c48518b061c3c3af484fa04a23d22ffc85110da213c31280b50966239c2ff854297d302bc5b1c5eb140521ce4b38c7f0266041c08a887302ad299e38387f287a3259c5338c7f0266055c083811507a12d360d486ac967b1eec44387fc95df17b4284429994aa2bbc14c4b2d882a1502595c041008a16aa577c15d15f6167e0208aec8a831c6c259850f0a82201214cc3a118aa0e9c63680af0532167a537cb5d0fe522763ed90ed09bf137c3f9483d9b3a048472244df8fb62dfc5b1429994aa04343c885e906e6057457d8a6f084610b409983f108f610c462d8c25028e31bc07c81050fb20a640718129108222441f7889d06990a666378a5502ba2bec53783f1021a1e444d782990052027c048808d17b6087c70480df016e035c78d8c691b3a15f426f42998fb204546c980ab018a31a438d88051292252c421887705320d2a2cfca550742315408683a718da1e442f489af015e0dcc2cf83f108f6057457d8431084610b40998c6f18b630940a387d901f204145778029022a364c05580c518d21c6c4028949129620f4436812901c601cc0728c631ed615142c1850f18cd2bbe04f809117b60b4410f8f188b3f29542cf8a6f935e259c534808d0052045463f4a6992ce05640ab8115206923be4408810896b12d44774a6798fe259c09985c5022a055c2d5808d008a00a252dc04322d1223604680ce8e73203439c880e8d231ad422ec8f110bd0b962118482815f02bc172869114aa1174576816513d91b163ec89428d23117417280af02d62bb42cfc15d15f5148689a87f0896304fc0ab44258b8a174428342e585ca05ac2cf42e5911a12c42cf84250d221ddc05784cd08ba0e9c1d083730a422bb424182e514de18145338a5b0d8a29a2302c16513e112c6446847b07e2167c21286910eee02bc266845d07420dcc0b584b12292296c53787bb14ce24bc53a80d311220fbc40187ff0e2e18143e98aed0fe6113c4f883e7021e05341a680ab03320b1a537c81515da05945004a67a2921ddc3dd892f11220fbc0958b4f15da280252dd14914d2296c40a87d917d112c61d0845d0b3e05ac21884b102ca27ba286c65b0f1512c60b289f105ea27c425887db028e1fcc09a8711060a27a41f18f94896327c44aa86310fb6051c3f9813516fe1c44182880b13d21d0c1f18f8c884b02bc348859f08ba0e9c1d08a6f099a12c42128431085e43b43ed87f30d021e2c3b3880b229a1434533816b13f5299e0b088e1148202e43998a9a8963299c57684b094cf324440a8373200e2bb40a386150fe21dcc3dd914d125e299c44889fb025629c2537c6910b3e11741d383a1200e2bb4290914d0962205453389fb14e2043c52f4a67902a05840868b1714bf2d3c46f913694a3010c8bd4967827604440aa4691874e117457680af228917f675482451e49167e057845d074e167c57691448b3f117457680af0b3e2a8c0ae8b428b3f1174803869112ce0e8405784cd14a211740a38615026a0c143f983e722de03f417a8e4706e61e4407e8777021a0bd469184cb1caa06fc1dc88650bfa224c44b88911c9a222c35d814b125e0cec34f859f2102436c335802f02ea294e870849894a302bc8b6496788ba2bb24b2cf25048a3d6a348c0af0eee223453983a114ca1e44266845d074e0dcc57689fd0256238444880b3016a24bc5218a9d0f7a0b943578691085e1482348c12d15561f6439b86910eae0f8c3888a2e91c31024087812b025a225c140814c911b1174803439f8b3a22341cf489d84fa2012447c50f0a89221638887f28edf045480b469185ea102444e812a8bfb07f423d8e3d1cca16ee18b8e568a4f280c2e185c50edd1496218880c8a271f7418345118c42221221bc621096616ea057c45d15da299c52985dd015e10dc0a3863b0c6a18542b087f30fe21bcc3b98c7522f910de57681470c7618543f9853714a102be1d083a708ba297c5338a530bfa1e4457683730eee0bd405780fd021a10dc2ee9007028e18ec31a8615026a1fcc18285371a46132c0ae8b2a886f297c1d3845d14ce294c057810d01fa) (ReplayFast.packedGroup 6 0x482445142358272107c3f082352371484e20f813910261f843f983d90e120c0c3c5521189761ab2907c3730f7548362078942970b2e1403f4e579cae1d5a8dcd1b90fe5482e1748482a16f1ccc3ed90b6a4130dcc45e51e98afa47a28eec13318fe055c04691dca40f06c435650c18f224302902c0610101409e2b78493204e187a901c9270b5d4806048825b015147fe3bb859ca31f10bc7234a4f871a0e645274c7987fa0fdc63c4b0fa31e2c3c58d51fd802a005c06551fb820a041c0144f1f887e142a4a7c94f028d383e74f893b1e3d380e7138e030496383a8fcc23f0c9e065a8fbc48d0b1e1752583c0230b262c1a8faca5b04352c3e1fb8b0ea3e71424281867d214547c602e91ef807202028f6c7db0e6a202a451c5dd114547ae0b1816f15f50f064a3889b078147a639b90baa3cf24bc1f79142a3cb200c437888e90cf179430e84930eee219a48dca030b86021a286c617091e146c48d864f0a1945562f480fd22a908d63f0902907b608d405451e3822e10f463f51e182c627a22cdc61d0b35477608a80f100512c3e1f983f9161d462e0b1816f13f945ce0ec917282570bd409543638bb60d8a23cc5db08f144f61ff918aa277077489d41118222054a196c32d227924ee122893a8bc713342f1492186f224828a1c8172285470e30c91c2a1a71a1c86951cd83e6442a8dac05f11d13e763768f9c877f00f41df47d18c561f420c1c171030545ae2f585aa8b5317b42d451438fb20fe4789c78f0ffd208e2c6882290cf219c2cc45538c2e02642a949358a1e24d273ec959134205844bb4c878bd6191a4c6cc87131a074c0ef8e7c911307fc0c9433982ca0ce44444ee18ea218ea444c01b004a051c30a88888673006c32e865f004e1964329810916c60ce26fcc6150fe5321e6fc8f13038a3b8247dcc87239a23ec73d81d71b293afe2c7848d0f8a1f042ea49af891641ec00d8027135e1fcc30a8109028d26be00d802522c126562b88c7486730ce4013801b032a44dc185848b20f600944ca871105de09b42438241075e109c2414995937627844d789950722006c0138025004226848da83e302f63a1c75b8ea9077a087c1d78ebf1d8944de00d80250fc222268b087f288434704241433985e2122c83d89e1135e163c013848d004225bc1c98487074226cc184810d23ba03e421089bb05ea0ce41f189a10e2234843fb87f30ee616943ed89e30f5644dc2ea88930236222c241833b085a05e42fed01f04d90ce64d789bb05ea3d6c2fe87110fee1fcc3b987db0672278c8b588888bfb006c01380250042065c4d091b50bf9108601287e123ae04e48a183dd1a42108411e51df8fc21fca8eecaed02ba261a8edc2f1090d47661778486a3af123c2c791d582721f8430b51d39ed2388413a8f30a3a315ec892c48b091e44928e7c7db0c562796247858f0266185a4e8c9d1103620644f249d1939e20544e850f1891e123487851cd990e36d474e81c51de9472e2f785aa9f230f647c2d1c107b93afe21389a69d633ac47c28ebf062e3eb27c2c311061e3b3a758ceb11f0a0c8c7c851c98842120a8e3c9c70926272a8e2c253049a3d8479487c781221f1a8e1c5d90c3d25062be8940a1a7169c2564d3d8d361ba43304d3b812e1bb48694d2d82ba28ba692cd3b1a5a34f41288d249a5b091c6964d3b9a8e34a41258d3aa383024489fd13f08420f9a8d9c0151a9b00740544d33a36634cc12882571a9934ce69482551a6543360228683219946fe66291bd8ae232ea8ddc7310e56198206ac6290c5a005400b80d4987330dc61d88151871358e1478d62a3730f6c8dbc091227d33fe15f8218915f05cc4574cfb99f633fa22ec45d0d6546d611f865d005134b61228d2ca36735646a382531a5946c60af8ad8a35f46b44f4816d15b146b60af8167145d46961ab91978d4206da6a8d0f3033934c633f8207007a064a695c1fb234934068cb8d011a55343647e89049a0334040ef8d5099f733ec68681d71a6133ee0ec8cfa9a9713f40404cff9a5233fc0ef8d4aa3571a840dd51a99646124c58e5183a3062ca28d3c41118e5469635080610375468e36e822499f7079467d5057a0ae03b28d0c6a7036d467e03381b4a33b10646514c35816a30d28cdc6db0df1466629f90189a7334b46a381c11a71465e8cb81e703b634c28cbcd0d03ba33ea8cac6a12319464e03081b49a831a840dc4d218c122212558cab116e205845024abd816e02cc55e4d179a42345c14b8d409a430a341458d20a32343cc472518f880a0ffc1fc8b00a31b06e40108660a317105c2058b10a30b014c8b251838812328a8c0c6a7037145ee1a1819e8347014c0d1517789ae1ad28bac6df044945ce335868f0d2206028b6c68f0d69239602b829522c91d963b288e4a2d32d9c5ba84111561459634a81a0a2bf2ea45d385651749457604680cca2b706848acc6b522a323c4435514f80ba03328a6d14b158205ac4f3514b82ca057450b51498d4e419289ec32506523b4289dc1d903be36ba041c5f5010544ce04b82b3047943d6017900080db01b4033855884bb1b9c12e852ca1b741b437c50d589e2249a869c2bb047918fe31f86450df1394e8698e53065e3a9a869c319062e38e2854c32906263a5283dc5ef0f0a191a81ac72f097e155a63ac5db18e9409633c86810f91)) (q (ReplayFast.packedGroup 6 0x47fe3bb90c0a3d318648ff45998c321662887c2db05ba0f2a886c6d30a01145628a910c86d718a41b550eb8a2a47a2063c515221d030606080c6992306c41654bfb9166241a5eac5150aee42ea385c57b0a2a40d431484b9209a2f5438584a117f52f5633087eb10b110ae3d3842b1021230640991d724761fcc5ea87090cae16443b488c1206d2f563f990eb0fe11cee25f85d487a71f6c6488bd50e760f4a935c68321450e6e1cd8a0d072229321cdc39307362de2934c8c1013608f2869c02f0ce20612613c04921a50ff61fe8c26a4cf23fc43545ab8b56403c3364b518f1e2d42023c047031d0e5e1c683970732281a63cc40518f149960e59184a4c736348515261808e216a48fc7db123d497e03381baa4bb1a0c3408646908f04a44238826a4b7103461d525982f63ada20ec06908392b3e2f28ace84530a3c1144c278802309a28dd0090a35495e03380caa46f124c91b89538ac6254a2dcc8ff10bd09fe2f0827e8b6716cc2dc525587020e341cc8a48a34f105c8d35237a46e4952922c50f248949562ee861d0b3131163998735188944be46b88dd07de232489787fea4a71ea46b8525184be42ba926c24320a9129e34184a6a46b1d043f740b98172493491a4a3f816628fa926c163249928fe05a8a3ea49f143c05a9244a49b05749268a7b16c629f4927861d0ace143c24990d7119a2314291524f8c6a29da926c15d0a3a18d42bf8a77044615c453e8493215a3fda925c1a704294926378851aa48f159c81552458ace150a86bc5710a1e435a629c393070e314a91ccb5d2471490e04f8112a4831e9c405523f848a3b4a460c8c107ad48f63c883810f7542d63ed90b523d9137e3f084df102548ee3ed8884a46b052491a80b902ba29fa91cc7f30fe21e04383523790da237291ac15f231548ce7d7832f1d81394e7298eb71f020c7472f523182fe06ea917c0750ae21ac41b15227870a315284ac5dd2129483e00a80a89bd702346f5512f8c06148a7cfc265077d37ae02e80ca97e710bc897460786e20da43d1830a8173489c30380b8950f02bc9074a1380962fca505c0f9200d181e303851d0c760bbc3a887f30c2a051c02085b10151181e3d6815d1406121c24185c30bae17c41b980af245e0fc428e90ad0c76450458686068c4b1d0c4054607810a18945058a131bd629b45448607150d37ae3588075246237ac2498a7094273e7c54780751bd5282e3128a151416284c50d86078b16187409687d90a1e181c78952318f1e1f642088b50a45f401c9098caca45b109c656522b808e0652909c7e10272107c909894e85f70bec34f5229808e4212913cb630173052405c52258166290a911cd25201148863ef823ea43f06d40db806b02fd24fe278893f0955487604e8240a437094477352198bda191a90bc5c30b8a0dba6f9c4ef1be5484e07983d8a41f0bac2435203884e09028aac05d00f93e7e5538493151d0646344826503210f0e3d68f9f0786295287fc687008a428a4a3c7a71021250e2df861687870e1c62a42218e3602dc44740b982ca02e2069c56518d102e61e1822102ba02e440987e10fe604e43c8833d01f21eb452a8f9f22ae2a8c08290fd1f2102e608780f914e61024096894312de22748768e47216e10bc2668aa30ee62a74521869f0172235c069814c92872aac52f8a54878705941e1433b91160cea1e1c22102ba29941e187a115550f0e1e18a73083e1eb452a88130fc2484c87f87890fe616340838a17032a1c44517817b1a6e45521e1ca550fb21044789894d050225244818947113604b43c783c3145e0bbc38887f70ee6120c2138a43016605342d9920f090d216e34481948b5f16bc2088419185d16be658840d18990886110885b128627f480385aea2ab40248b045af870e261c3c885af113a2d0c8aa8afa8b5f2c645a58b4f1292240c2d7494390b6088480389429143228490152159e7a3c8c1288e92a37313042af4943821e1e4419e87ad02ba25bc5398a5508123e7c4328a5f11222aac497889d11462a8a2d7c5af1b31216e110885b12862c2a63ac26d0fbe407a4a1c9fd1286401c58c494395f60e4c2f4851d0f422d2c3c787d922aa2d0c4a183f11e26252448187bb0ee622848dc4943a1fe2b04038894313df0bbc241494395f62b641f182d902f637747ba88bd877e3b4a42dc22102ba299442d900714e5216e52a87a1155604b43ec84111e26251c44d83c3145e1c4489a87f287870f8c7e283c3084e087c52145af8ee61482289c6f318e9031e06380288443147430d85e104420cf43c8816502d627b41bd85af13ea15bc11a861f13f623dc48187bb0ee6144a2d7c5e10b5e24e432188bc8b5f1eec451877310b5144e2d789270fe2204c2898468917b15cc634485b914227ea3dfc2ef0eb50886110816502d627bc2f0861b13ea15bc30f88f7117e240c47983ef0f4228043c7885b13e21f6488b894313d60fc445e90ff06e61efc4f3485b883e204c87f877310b6279a8dcc7f70b5e409e384907c970b2e1410d42358bc2186c3bb9026844305940b589ef23720884450877313da1e84500878f0bc2186c28e82350ae627c430f87d911ee250c48183f10f7643fc1c889e6a37327b43d08a010c361eb44fd921313e215cc8dc5209843e3cf28dcc7d90f1e178430f894311ee0fc4207890313d6) (ReplayFast.packedGroup 6 0x259a49dc067056606d228dc61d2129026604c80ce87fb0ff428d8b0107ea2b8228dc3f307f62b8a1fec3f707f9131628d861680c713a403184c4927330b45728409185121063c788a28f672f3489c87b3178a28723d9d043179d0c6e18d8a6312763c6218dce991d9a092474342eb85d630bc20f87b318960c1e7c8900685d70bac615842912722ba2175c3b50f66312c18d847b067a210422787850efe309418382f505d62dc41bb8f8107c62f345768a431052028c038807d1b710bae3d98c4b0636309417a83b5067a1dfc183847b05d62f341f18f8106f2290a49cc15d14851ece3d98c4d1083269c95d47b38f1e290c2f492cf06361dcc17882ef16e201c40ae8ae9084610a46178c2b021a1ecc086842308f60fc457680f9114a048c094884111220d341a581c71d6e0eec74247b38f1e17a43de8939029604a4190c0f915d904f609e8152863f0c7c3db87b31fb90c7e7f487b51fbd0c6e23d8c2506364b5c190831f12332f1c48c9232863f0c7c969432194b61fda18dc31f1896309423d831b14860e4c3fb8267179a423491492d114b23ebc1908e5e8637309423d8ec125aa0c6c1938ea786623a9a18fcc2508f61f2c9658bcd05d62dc418f902925b2290a96dc31b1d814b661c7807125b20c6c6e692951d814b667c38db906624a547535029a052290c0ae8ae9084610a4183431f984a11ec18f92cb179a099c3fb52d5984a11ec18a92d8a59711ec3e58c2504864b44846831fa5aa4b6496592d7062b0c7c18a832b1d510c7e75b831f1f014b2e23d92cb1cbd4b6623d8c2525aa39b476092d7a0524b3296ac32d12323eba968c3e3102630ba814c2ef179a40a49688c2f07c63092968c769102540a63b492d120524b4e62592cf984a0e441788b70a053312c23d83f1059a40a47d787b1259e3ea2968c47b0ed24452967c74f0fed4b360799003083e0c2a965ca4306f230ac214815d15d14b2612e87f6868b15c42498344a58f1ca485d403b807608248aa52c584fa1c828eec04123b9484e9099006a587107c2404f9182721f848ef88130efe400c7c852c183ea3502905c42d24154afe213920aa57b4a6c4a743c185ea0f045a752bb8fb61fcc95ccb7f0e8a3792814cfb11eea11ec7e24639827e10e481445538266189c31c85bd0b8617142a98d92a56f07ec04052b58b221752959c11718fd4ac63f081390ef6477a957cfe51da6093479e52ad81e20422955c6790f95439616f887d104a239220dd0e5083531c615986a120c912b633e84ac96c3147c2688498801f17141ae800e8c67095c31942278dba089a035c4ff16c1003e00781bb00d61752637cc7118c2206c6375191a322061280ad0150899399e00e801700f900d601a8033006e399a01ace3b006a3b1a954c35f1a554a9e27f8084977f19d419a803303092eee3358184977321ac43a8225834200241124bb78c2a056a5d5c5f10c792b0e5618bb7254e45045dd4ac395864aa45d54ac3943205a45d092a7177605745618527177e21845c68797021a188c2f3807309664aac4418841255a2ee44908b82a55b4a9c5b18bbaa5574a9c5dd858b16c62ee2954d2a70c6a2eea953c16b14314a9602e888c96ef09345bb45538fb6154c40551e182d247828f5d1eb15e2059462e518b94aa05bc5264eb582d2289272ed18b13e6059453f4e43a54a397472183191d69397619783171cb94a967698e6f063a3e52951cddd09aa3f3a950c4bb0a0d4a7e012801b01514a76343907ca537007c01180cea53342fc0ca867f0a0d4a5e10d821300c206f2788c19b1e214a5601e90cea527025c11c49978532476a0a6c12d021e10240a644df932e137a8bdc13310e72bb44b38872a2ef199434991769f2719a445784991166218a730c67710ae22cc73081849da307248bd4ac7958e2f32760cec11d663e4c1918f869d833b0476883111f5d3b0618783171d813e1609c8f8493cb18b44f2480391960fbc4015291826640140a9429b83360a6a363c79d0f32198415786c68ab71ccc5fb44c18aae156c26080caa51f015c13d81a0a51b3a5c75d81cd1ced4a2e0998156a2ff114492a8c5684771bbc11d505b85c646ec3ab4ca999520eb2439c873129d200e2a385450b6a416a0bec17d0f4e0904377880a8a93200c43785489cc303f424d4e3989aa1262130c26121092f2e1828307003e195c0de4bc9874e476a5e3ce5f1cc20cc471c4bc58bd22f1c50186350bd62f148a08bcb092601cc5e4861d067d08f6378823c958f05945634e478862391a81cc1390142029c81c4cad87d2247a63cccad07592c3e63c8b0e8b3717648bf45998bb2166209dc5db0b35044609d8110a43b1bc490e44cb8bce132a2ffc56b0bfd15062b18540965b1e5c59643458bb60d1219fc563067d4a263cd8bf2a50f1c5c40252858f0a192282ec5c120b944761d1911c801b00346e25283804e006c08452818d861f3a93fc8a524521fd28f4c07317551f363cd87cd0f921b441d448c18706236a363c6c70f95137e09c87db0c56475c26f88c0992317848f44c5398a629341bd8a5c886710cc6488236a4fb3ed426a8fb6a4f31b2493c527b80864942639c40d18e549e635f86609347163c4d15277897e2d7293ac56d196d49ce7f18f3b04923dca938c6530cbe1e2a937c70f0b0614ea936c5910f1536666cc90c11499))) (q (q (ReplayFast.packedGroup 6 0x410c03b42818502289420b8569103228ca2b4ca2f082f3ad4140c417050212c60b5844382ca27a220bc28100ee0e8c09583cb241605ac50e89591442287c20b819b14460bd48bd8aed08f612bc1698eef233e06d408a8d92869741ec3c28d8d20750a0603b83a317c6306c1408ad90696102c20b8bec8697306c1408ad900ee0e8c5f18a2f021a1e5c5ed812b07960dcc415841717da0bd41a588970296110c0388128882f1f84211813f07b60f6442484b109060f4642592c8878b10b41e8428180ee0e8c140830717d90a0603b83a317c6105c517810d0f2e2f6c22887ad06e61f6417a812d0696224c44b884311360a044a483c5029a2014076887511562072292c1b723421e946f2450b82b2055c2e986150a4910de0db919f036a196400a8a6887d30ba48e4435b8afa42ea087ca21021e27a20b0c161145d01de03b812b075d0d3e5688ad50d6210da1a2c1332522087602081468217124c0428de680ef0d3c43087a1043a0fa4285821d02560f2c03b8a1f144e28bc3588b63145a44e43bb8a29125a18741a24077869e218403b815d159101de10e834f10c21e8403b80fd02ba2b5c5b1835a80ef0d3c43087a1043a15a410e850b069e21843d0812b07960dcc31d810b0ac21ddc0ae85e915ba2b443c786b100ee16dc3de410b8c7615845b185e902560f2c1b98bff15ae1ac403b810b108e450460645699a5a0d6a285c21d069e1e84430863506b634b41f4c161102a0cda1adcadd102a2b621a7c12b0765087609583b3043a28c217cc2f902510cde0ae8adc843b05744308ada825704ac10e83a1074a289419b850b069e205c9598adc869f4acc56d4337825608741d083a5144a0cdc285815f14650cde512881725d5087619b9043043a04ac3ed880d0f4e240419bc34f075908761a78a2502560dcc97483a5043a05b451292e9043a06fc4cf899d18362f8c5ed882b0c461e5c1ff810d08860d6c5f683df20260bd43ec8893112e227c445814b0c0204bc0988923066e42044758675005e31ac87a435b944a46b456c813f0fc20fb440983d90efe44121a7c12b191905865188815146504ae0958161069e0a641d080af17d20d6c1f48c19098305ac51843e987d2204c3f087810fe61f841f691051f090fa623d826f07e2113c1f48a2f17c62fb48a38c1b0bd2043417a8865112e210c0a5894915da2ad407c84af181e4204072807301c63d742be8c0087d320541e9c16b14650d6e2188e7d11390d3e0b083ad07d228940b0812b069e0d6c26088171d6a287c4ac8a330c6a37c46f28a2714561c5c1e98a2d0eee48dc89c8a28898328945ee8a3116c6305407e84c1183a18d460185690c75130622084c08ad315fc2c28c1118121c6c7a243e9944a058497487db07d202248d892ec87d30eb40b0c3a7074a0584821821d92b228945178819146632b43ed8bf70f360fa451487170e661f3462c861b145617bc5138569145a12cc24989350de61fba0b0c3a7074a04ac13781610ff2111c22687e1027e204c8ef91b70efe0f74801900682c30e9c1d2904302c2289410e855b123d0876512821d02da303a10ecb5517ee1c5c10e4b55944a247e0b68c1a843b28945aa891f04392d560b689a107d108763cd8a250f9a316410e4569979e15a45aa4bcf980215945fe421d843a05b4600421d8bde05b44158c071e8a304a0b0ca25208605b45ed412b8256410c09583a7144a058410e8ac79d6a28ba221ca2f0bce439c600907b0f0a128c4298442905703e407e85ad1825110e51789a10bae179c8738c010f0a20aa10eca251032087421dc16d1465087639a8bf682c31ecc0b68a1c825704ac3d98bcf0c5e206c40a8a2517a2391c563412ba5ce458c0b08a2525d2206c21f844308762f6c4d08be315b22fb4173873523da0f7c4708b7f025602ac3ab821d03f20b1a0b0c42d085e0584978ca2f25df057456c4161902a28cc0b08adca2c730649778a25085a458a977cc1925d2110c0b38adaa363206c8d88a2ea5d34ba460e881b18354ba640b881918314b9e5f48a2525ce205c97492ed95b64bae0af8a30a5d310f41d652e788a20eb421e843f1466057c56e44c182be2b6a04ac14f012a130406852e58a6a37ca33ec67d20f9460634981d100ae0a1c6d3412585524602016c125005a01e2971c5d506be48c2426c69310994b8634786b5120a06cc14488ae909b1ad48a8884ca1f3011487c9054a5bf23f4390515983a6456296ecbd50151456634984d50cde456445752d980be01f28adc1c70d26015c8ad52d789e201fa730c907121639844198078a5ab1a4c6d34889807a2222969c03f21854b46263807e953305a454c52cf854e495a965c5f50f3e0e9487450e1a1c2060a95dc03900fd3d167a2813aa46705a452a52298ede175284ac4b30ad6151a5fac60d17e9200638d8800a05302348b045498e3612cc28785489fbb206440b8c6c9f5f20e40754f9180ba2f5a7a2c8d71196254a36ac6d508312b16099842310e52ad6207871b0fb2201220cc5f50a11103620c840d081e2b1220ccab508322e5276bcb7102d6281271cc6691c71089634a86df0512089272fcf351e120a1c7124da7834245443594c299e8a13546d34bcd89aa3b5a5e3c71123bd2f1624f853a96033f9c79e82891e1d2b861c6878f102e1ddc84a429b85a60a6a52cc0bd056e) (ReplayFast.packedGroup 6 0x16de37391328af302d46234547989a0fd465845418e461914392452790a6191c24586608a1b23fc43a44cb84b222221c0c20310b504a60949141026604a41c08b0902a50fee6d8839f81ba35b21c0c42d253604a45b1894e82970234907888c8253108c21681290a1a30ba094c381084610a4216843107e22bb41cf8c4d05d6121c6158a43021a312c1c385e90fb21e5c02080f9184a12bc1d782f508ce225c421814b129204a440280e301ae01cc38b8e11187e023436991610ead0e7e5768423085210b41f8839f0fb212bc265816b148a28d42f088151e260bd44a48f9512060f8c86083fb1439132e0b58a36873f10b421884ca87030e041cf8423085a14360b58a38873f2f242118429085a05ac51b8a05146a2bb41a5837701f216c4520804122c218642ec87f70fe61dcc93087df073e090450e82ef04d9132e0b58a4686970d2c20bc48b20f50fee38888ac870310b41c08a4287a31b443ab4381884610b46178429185630942188c4d0f2e0bac4d383f108ce225c0a58487074e2dc4038892118920d2e2f7834a869f3dd40e68f0e866f36040e58e7882ef02ac6c941618422448410d4157827e1f84424842302ae12041ec83db07a20b920a6c40b023f1e5c2868b4e821f043c08f814d144a280c2e283450c7615e450185c516c62bb46c98c7f085a20a4446414da08618bc0a687b307f605a451891390a8e154c519414da08605341bf83811461053648d814d02c244e45b1817702d228c20bbc07702d228a45168867143d05363cb87911839047e19b811f144a05a4510411f821e0cdc821852717ce188c5f2878f17a62f945b18be102c2288431a80770eee03f41c98c790996398c08f88292576373a087c33723c2289450185d70b7a18ec82181610c4e0d3c51889e91442043c3c881770af24ac45158a23016a05321a7c63b0ac2280c2eb8b6302c2131c03b807302ba1f3456d8ad715961e442c5810d228244e41a790ad15a60f2c2498be91f690cde2a083370fb602243d08416866f16dc5128861066e28ca2dbc169146515062a087af0b6e05743d7d1e302c227a42f38a030bd62b5c8a0913915aa2b4c3d2c073067f187419f460783863d8a2a4c6170a5641522a0c5410a92410c51845498a92289443089e90b6f44e40bb45498c5e1ecc20185478f1e01dc31a8a27228244e45158a29016e15222a0c1690a8218bc3d98a2520862d8c909854702ba2b6a2a3cb6302ba1e3c03b8ac915ae2b341c98841110e445a2a0c16910c22892286c8df08cf043417a846682c318d451381611d69136e87990f482c318d40b041778c5e01dc5149043017228c20b0ca272086300c4cc807702ba2b442938861158a30145ef8beb021a297c5ec407782c201dc3f786350b0a289c50185c5068a0574303407780ee058431d81771406171489c9141068a057456a417782c215fc51540778b6e1e940b0862f00ee136c0bb882b1466205c3c78a250fde121c24082e90ea20fc43d987f30fa6150226dd02d02c105de0ae8073096616dc2f28547119e21b445f894b1256137426d83cb0f5e21940b08b630b6e1e9403b81770926305c40b91db144905de0b091391406171463f83f11b2604cc2de8b630a7a16dc3d687a50c4e05dc60588050fa620bc286486582c22d8c56b849322722b4a2a3c4b30b6e1e940b0862f00ee151c56e8817144a121c89c82e915a61ecc38d89528a8f058450185c51b2602ac2a185470a1e05de2db87a502c218bc03b91391816205c38d8a2502ee1eca423c7b121a120ae0b08a290b0a1fba2dbc5b7146205a42db81610c6a300c0b0862f00ee211c51281770f6616dc89c8c090f4a30742b8882b0b8a21245f787d910c245045f28b2d1821211e2db816115b6211c5b18c14908f05845018a310c6a450431d85d72272300c6088561181201cc25990d70926341a2ffc441128d05362ff814c9057280c0b0480d98b615523f7c63b02c11f3656d912313d11e960b08a030b862c3431d46078c6a2b422dbd04302c112162e7879920a510ee150929286db1e7435e87ce864336bc6c781c11afd05de174842d090905860b08ac702c228942db8819087505860b080770902121c1b685b705e20ba488a83cb212e1e140bb8c1b145e2f6c3d98c13021a0e0c038832111b505de1e5833d02d6287450f819b06ee05944f4842302ee288c72982f5105206d477b4321a22224820b0c077090e0db42db816102d60bc41e5810d05d2306c5ed8c190f6617a4696807111822b6444b814b064242021b6c36d0f4a18060b58a2086db1e94300863700ee10a408b92c312ce12140ac860700ce0a9c1b682f103710db632b87a906160db23d2c60117c6218456c460182ca34b22dbc601144a391c25885b68c6f05ac4f4460182de16de51792f11c8e3ad22b4c0311c71046e0108027023647da217cefd03b23bc220bd1e114490d667798e13050e3c6219fc493067d0a0631591a117ea487a095c5930b1a183c4a74077850201dc5fb87db02561f0c91a412b80ee0a0482187db02560e8c04491af144904ae095807705020d641e5890117ee105c21783a9212e23ec31b87db0f3618ac6f88727215643b4583856900be046a1accbf7120211ec3a287db07520d643f7856997ee1cb4393862b0f061dfc75f8660885f0d5c8d04417887e10bc1d442818502)) (q (ReplayFast.packedGroup 6 0x3a46dc3fd127122b60188f928c0f00dc303450b8862142a44fc66f16c121be3388b76893b19dc24e439984920e62319c32f0c65145e28b92c690cb083c953484f83f24692420c2b921650e0601e8380905f0994846482b84d6239a04ec09d249108f604e823c8fff43c401347e7a3a2009a3dfc2d505a228923d7d23d1b311e3612b91c4873717748ff4397872e0e6a358c405234d127601b849c8cbf21bc84a465d88c64372303c67714a6060a092c061024917ce2238129089d002600480031aa24002283c045219a14e457790c2885f0b048a444178ce240021ccc2750116468a19cc90f1226421c83591a30006061a17bcebb03a639da170c2e105ee238c0f181e11b290bde1708d8f1de2079477e42e185c20bdc0e581cd1b8d0bde1708daf03a63d8a170c1c903a2073c6da41bb85c206ec94681c903a23a72170c2e1085e07540ee8ef485c339dc73a81e31cf506ee0e081c70c0d059e33890f482c30aec17b410b8fb6203a043c5cf0831009e013808702160ce4415411f978e2682043c0870fc217cc013815f02ce25ba085c417010d034e2e18de4810f021c0698027021626d2069c339004f034c4f287db010e058408f89bb1612034c043811f02c226ec013895d037626d41cc89bf102e27943e98c7f07e23c4c4a48903091617a43c787bb0ee6321c4dc8841135106ee0698087023e058417089ba82c31ebc069411f8376034e0138507010e25ec08f89870ada05844c385e1102a477c1f686f31302143c30d884f01a5141e043841712f5042e0af895c804f197428380871376042c3c68595004d1976821810a8ca70e8c961458f83c607746be416182c2262a283c1bb010e059489b897a83771ebc04381ba861b17d428341bb82d625720b0c7e70c5606ea085c087137a105c08540278272009c4a7410b92e205ac4f04087810e0ce408589af02c226220bbc78f0bc21f6440a920c8217021c19c801b0b1e042c31590ab0fb648ec82a410b82c2021c4d7830d12aa042c0b589868217255424586590ca605dc5b19139090e25fc4c2898117d201cc4ba86d70d62042a186c98b12aa021c1da811f00361974012865900420bbc17882e900fa08fc4bb897512f21cfc038821f0e3636b20b0c0870cba19648e7920b0e7e058418645f19e663c6c1288e88861b449400d802522c21efc94f4161a39e196432e808724161cfc1da802504822bb4245801b091e194c432928b025245840b0926f253e0bbc243826d0eae08149154161810e006c01291610fee482c432928b0042196443081bd239e197439f83b515da20bc013865f061a26bc08f858900fe029c45281610eae0bc423d85f112ae263438d85e482c3006c010807f0cb219741da80250482194c36b875302c21ffc14c4865804a0084067482f810e0b860108a030b8a0b823ffc01b0ca6065c3ff89a102d625623ffc3e3063517c64d9886513c517960b58972810f021c2f288df105e05de245801b091a00842f8889f0b0e236a043c5e5115a23ac0bb808702d2058c4aa4087804a008450185c30b8a021c3ff4177a27226bc08f8169096618bc4b5897112e615ac2878817228602e44a5895510da280c2a185c502ed23ae2f2816912d1237e0b785e4915b17940b788ac91833cf47ba82491fc922b62f2882f82d225ba2f2c9af023e122c00d86590ca600844e785e5132222b441788c1138a020436b856b0d6201d46f68de711be27348e789d091bf16145b191c6918322b48e788c091b701f428148c1905e26bc4e88635139920be43385e5132226bc4e7848b0cb2194c31a8a03138a1b5c41785eb0d62471c7fd48ad915a25f2455d16b114a321a2f2c9af139e047c433889f138a17942b588ab014e1c4450189c70fee17ac3b989cb238e4342456c15d12c522ae00d8025105e02a2433c8671399227e245848d0be2161c8864545816e151244dc11702b1225e2208089022e2eda445c5f5074e43a2443c2c1019d219e0b5896290cb047c32e80250cb20084094842d016e1c6c39f80cf037a386470e83411c0d212676088491d4e0c52424cec1064e0c52415c16513991ffe0678d928f9b01c46ee478d891641ec4ef47258916123c29d411f823e21944ee45f38c4e06ee09c89a2823f25b40dd89c910921f344b681bb13921ebc4db83f90be626c408f89ac8be7219c2f9892f0f9a25b40dd89c90916045c39289db07321e3c2f487bb0ee6321c4eb884113591c963cf882a8be7219c3e681bb13920fbc44389830f5e26dc3ec83f922862d3c3ff89db13621e342f987248f5f1f843d7488792da06ec0af89c890cf25b40dd886713911f364b681bb13921f34433c16d13b11f360dd89c910ca277440b87cc90cb25b40dd89c9239e21260af8982905f161489247cda086276a3d7c62d027e268a0ddc1bb0fc227943e644178c4e475a170cc7f1b2610b444641bb935a26dc0dd89d705c220bc4d842e1882e276c19c89831c8e27743d7881516c627620ddc0270cbe0c2c4db841713b6006c32c8653004216543bb9271105e26c41bd82f51f0e02bc4c981bb032a3be4759819b038205ec4d28f5f05c2266a417c8610f9920ae31385f323ed1fbe1039294882f105c013801b02120ce457689828f9b0ce44c147af8816047c4b647258c5a045c8fb47238c1a18242ea46238db619c437b906d21e9) (q (ReplayFast.packedGroup 6 0x2fdc393872d0ab6009c1574c0d80663982605c1d325c112163ce8484972b09ec87243c188160f022a3cb950a8d3026335915a980b0a3c8cc40958c260252601c68f208d173e3d485cf0f46414a600c53f052a2462455c83f11552df638d8b7c97ff2064659473b8c521ea439d43958a1e0e525fed2b90ea21ffa39cc48d091e2d5222ac4550e712fd610f8c1897df3eb4794828f1c35214e5ae888487170e2c62a43958ac640c21bec39506f916b615a873e809341ec24585ad0f0a214c02483d097d71d2c7eb4b8ba03e1f922acc559004d0e561bf839517152f9e35e875c97cb32c4626821f18352f86388888505da31d25efc4931f9d188631090b097bb11cc7d14bd987fe0fe463b4bd385ba0b545b84bd19fa23b240e38f06979f0b348944bb78d9e2ece2fa8940972b100c1fc8c2e962b2c4c2498b149663124c59844798966158c23c445b9f8a116c7d84b8985da2e2235bce130d6e3c625c7d0b904d92e3652a837514c90df6532837d142d2e2638686cb0ebd2e1e5e3810e8ad715ac6654b8399e6205c67a4b7d816e42525bdc4bb0e7d2dde05790fa96cf18443f848518da60bc44284ab58af644b46c689ce8cbf2ad438d80b70cbd2d9600b8240967b2d741f54b35967a2cd440a8cd496c30c9419990ee96ab157c0134b3d90322cd223ec0af08f92cd666b881b19ed2a4e5498b3502d633a259aca93167a057459a4b3d967a2a4c5aa8861140617143d68c7923b20d125aac16919852cf68218cea810f160c0434b2d838e363a222c09d079d026603485c70c2e111404c4b0da1c21272583c043219d2bbe6ee8ed303be3f7a56ec2af0fed2b5e08b815295872b5c4244a479586291c5694a0998de3f7462e881518bd0de61bc838b06ea28221bccb8906f2283256bc39707160e2450c4ad595aa206c40c8c4e95ab313440b8c4a94af0e5c62b4849872e295c4248c5e95a72e845cf88151745291e40d8817177929066518c9f102a32824ecc9d903820714565480994d23dcc1228f3a8f5738d41998ea28adf2e045bd856f16f917c62f887ab049629023d5ca471d911d9e40487670f550126384870f20f620c40248c5921852b460218acda10a15543fb4acb9b62092c6ce496595660c744b24ab39ca209147244a69849609441978e4494c717042e186ac94bf3ce41418e0a94a7276c5ab4a478be2091c74d4a419e6609147b54a39a42a28e491f8f7494733ba41238ea4946f12342478557004d0c6e18d8a371472091c12a8e8c94733a7c1278e80946f0c6c53182571c1d28ce3608a6e940b02444f2c3e724421fca4efc6570d7a1e2a3b6c9c70ed9154630e855093bb271c80e469b8eb61a6c3af49db8fba1e043f849d993b23bb41228ef293b309441258eea938f1cdc01391ba8b5f271c2d78ae9081e2d2a4ebc6c116b9273e308903516b9272e13d8eec939300f484249c78b5e2c6205ec0bd14d126fe48f8a02901b20fc40649bd807a07b40c7480d901a191a4dcc9b91842102c60f49b9881e105462849b78ae62eca4dac9b5136e393c18e8f58936f0ca41888e4c936b3a5c8548e3493631af415749af807a063a069c0d3140526b6559815d140d26ae5b1810893531784860432b9f463b144d4832b06523f0c85e8e6493533e8c76283111f1510362069168934f26945b28b6708162dd24d2c9a5081e101c5c749a5970e10545ca48078c22201c2af41e1934a076c0f08e9c934b3d8c0eb8eba934702dc400408788ae1b3c04348db82ca2b8a2fdc78f0bc209fc2fd8b3c8dfb22d437e44139cba104c0b5815d1649104e0b48e5c87fb0ff446d89a3080e104c58849a398e62c0a4cfc117087a40822e4c5c90dd620c24cec2bb00ba153c4cdc097019d0e1e1c38a0d20a228621c3c99b17120e1c5d0499b86fe41445c6499999c602d459949938ff6117c64049918cd6077c800498d996a337440c8cde91df17bc2ea45e382ba28d20a8c06502a113362f184cd0bb2177c55447e584da0c6c03b44558fc61f9422a88ee93171a4c20d4989864e418c18a49859f8a3e541de8f3c92f725ec6c84371835a0dc24c1c0570d2609ec6d3497b92f63c22410c8211e1d260674383111e4925fe143828f1e1925f66d881d31ed925ee0ef8e7892f30bd47c04977856e4a4a0cfc27d033d04662788118839309f40e4497592ea07640eb8d0a92eb33e40f28d2e92ab07344aa427984f23b424b9c58d0b8e16f493584a7007e1422333c68f0cce078c3da86b2830f19d40c3496d86ae0af48cf496b8d4e0afc0de496983da001a0e4c1c90682067e34a819e92c709dc8ba463f916e2454485863f0d6925765fd86b492b7081486749558d264a3a4a9c03f24d524d633581c71269250e30781469273131c04249358d261ad2496c27d24c922b626a88ac924716f488c4921807201840fd8d4a8c8b191437b491f8b7a250a48cc69511ca499c39046918d22400244cca99199121261ca8b828aa3176c44c44458c52171c2a88616865b1114920844a864f2464193832d1c760cac736431590920c547604849a5b62122193c919065a0c8c1938e409237060c20b8fca879f0f3c837412583e6049247dc7a3135523ae267860680c712ec27280630a75238e4719141004d239e26a8dee91c7269c0b5895a910f02342a78067110d237e332868f1222411435a400f8ba6) (ReplayFast.packedGroup 6 0xb762bf80cc85a70234715428181220f5a139cf0f0db624620cdcbe9090d04b65278c64817f131c2c44089817e022208acb8d06fe0e2a02dc69900b60682064c9551e1d02fe6ae8d610fc2401c5e39082816b331466984931975022605a81330112280c31d86350b8a17ac2bf814718fe364c020905f1bba4af415580e31ee9022605a80bf23c602fc1378089016a04547ba819b07e63f1413980c905860adc15e8fe71e7a04b478742739c5604540dec0dd1ee9066e90589f4825b1b7c34a82dd05b603a40718bb91fae37744788589098e13c427e8fcf1fbe19a48b64127848602a208ac2e305ce0ba408a837d1489048e0388280822b2e7c53f80711bba399c44a40bf811202d405f8f75025a03a40718fd71bba017401c834f111902fe05a8089033604542a3812302d22a545398aab0fb2049c05f840705da10ec2854127815613641398a9c817f29cc05f85170afa09047eb8f3d01ca087c6ee81bd145d0456091811510c2336c6628c9f081e1f6453f82d3024e32ec1e0807305da2cea169c0ab199a1364139cc250b6a2002093cc9f017e145c2be82411fae3cf407281271bba06f61768f90833702d4044812da0ea0452091c11510c21f3208ac12d02463dd4241812910423cf408a882d02c21d5c7f383c905a5045671581151b25048e09682ef05e2048c949919f1e7a3c3c5f281bd0336348c5f141bd985e0bac615840b1f89048e6ae8d611c56364c94585c50252487c78782871115022605a812310c23c7c22088970bfe02247e2873302c21f8c79e8727037a09cc7eb874b0e863dd44608bd305aa1ecc0c5826c84e709cc1fa8431994e159c65542739886159c62241bd986e331466682730ace2fac7ba4123816a2d4c05a8431024606f47ba82d50f99201e0718ddc822b0454141827b1fce25ac78744d981ca4a946ee41bd8862048c0de87cd02d229cc26c82ed2526142e9048a2e89b329948cf84d9142d101e0428a17102237720dec4311c56364c94587cd0ba2174c0de8733100e202a0dec169016e2a72091cc3702463dd441080e301ba3cf46ee8e2b21ee058402e86551fce06f4169c27d1e1d048e61b8c9f18fa101c7e281230a160bb494982d28a1731f461b919f09b22e7a091ce2b016e035c6668ddd0e66048c8e68b00886304cc2858431028e120c020808d05de02a252ad2a31fbd29161d48fb087e72f6465883f3192927d664f8c7d14fe336c0a68c5c825b111c7e28547025a30ec61b488b82463cf23e6cc3702d2290a096ccb1192a101c62640b5816a04b234eca7700ea2832227c9f70ae227d2215c42b016630d2215cb21016e2b921e0c0850fd63772169c1271e7904b6209863516c6410c8568fcf025a2cc4628412d96c642b47e7816302d227ea093cc37043e289205ac0b505a610ac174812720864474302869d025a05741e0442b824e410c2d78fc5089e449c5e4888a824f410c58c8b4b024e0ba488e8b0b189627f2093d0430b5e3f1422783a3224e121c09389fc85a702d41698a03228217ac2158a4505d2121c9168482885718d450185eb215a3f3c2eb863b22822c5c52a8b150fb210ac1748f75090e120c1b98be907e202145a88ddd2546079455c442b9f9e27ec0688e2b01ba3dd417881270ea602147e28fdf2546103c57342d3816a0b4c1748f7501d203740718fd71c56377402e808d007203341a7c57d20bd0b4e60385af1f8a113c5a48ae91f8a0b4c56083a123b50b4e1698f7508f63ec41c88afa816b10ac821842b016a1f32140c073175102d6944879b179218148a580b522de10247e2888b08ae1b3c2fa847b1fbe0a041a7488ba29602146ee815d102301d454547cd88562ce44fe8b370f364a243e686d1074e222c1788bf91cae2cbc2f784a717be2d0a3e6cac1168a1f32215c42b1022450450185c317e629160688e2b02ba27e45224811a28218d45018b63215a170c31d8fcf17e627ec0688e2b01ba3dd43a58811024f0bc423d80851f62049c6ee442ba31e10ac91d8bf50ef202e45c98f3c8857463c91d8ad91a8502d62158f1f0e66034405a8e2a967310ac78f873315d22cfc0688b38968b2b045858ae92326136259cc0b71c552cc60ae8c60962f2ce45988b44962b2c5458b4c6194f202e45404b4781fa177c34f4b3ba0823772522ca3d0172291252acb3b168e124c59943c194ca0f0452a4c4b829a2bea410c27104ea09dc4104c0798c202e48a24bf58ef22fd479e4b939726301a5faccaf17ea312a56ccae916322b64015920898c3057454a49fb93ee27ec24989f498bf057453c4c5ba43a4362628d1a9163d312612190230fea488418d4b8580722e12623cecd06223e3a2bcc0b30af11fae0398071172d08ce3f582329877103c20a8c7686071e8c1818b5e984b1c6c2b380b723c9308605580ea88e3111c61d8c611902328c203847086e31ea41b841ab83560852410cfe7104238aa05ac0b3016a311260fc1a124ce1c7a5c9cc43043e329a0cdc21f18ee066c5c94c1d8f6a3db260cc40307f22b8a289c7730a2508ce11983da943701cc03a8a1a8673093419c40638972018a60bc69525890f063ec83c08ecf1a8c3b34ac388a22b0a4efc64d13bd3056332919a801f172c0074c1183a645da4c8c02f1321227e018889e981f011497245178afa145a393c72d0e4e1ccc01386608ab7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be436d8fe6801f0224007806b04d200c401c80a9011a08dc7eb80df1c5508de3a8806b94b600c40358fd71eea00e411b80a9011a09ce0708e2a846f00c404f818483c70764138866b0d2624d448289070366215c0d080012001061601c916082eb05d442a81b3210e08940768f0f1c5607ec8f8406b9da63dd401c862f030a42bc03541858c5e098c035cf3d00d61d347ef866b03b2061426384f122da3f3c483885702e9061613b874d1fbe07642c492d30a7a3f3c80c85b902e900c652d8ed303c63f7c3358aef030a3f5c6ee803104d235746b0929f046e141402286830a0e415425d8b5c846f135c81387451f9e3f9c34786b5120e22cc2b9856883c71d3c01841858ea200c652d80311eea00b46ee40319bba3dd476981d7005e1d347ef866b0062131c0f18991030a090c51c90af253e02448db908b0032010409c8e6f1c860ca45df8fb11fd243f4340876906a20d5411b89c72421078e33581d710be23c48b6806b8e863f9a018ced30cd637747ba81d70e863f9c8138fcf254645b448289070366215c0c180d9048628e471585b7125a3c3a007c089001e00c47cf8fe51da601ac0f182731fbe071c78781250ea909ce76981e31fae06fc01c92011e7a093433886dd202e3f3c01b851f04e6131c37e849884e7405c7e7851f0072480479e86dd23e21d2471586f920ae3f9a0f1c7531fbe071c8e68f0e80f30d7c2ea406b9fca00e49008f3d049a19c40358fd709363f7c03c84c70eaa04947878935120e243480d40799fbe3f5c7f2803924023cf436e910705da1d548f88125069e38aa035c03924023cf412686710dba1d4c7ef806b098e13c47e7874b03063f9c42f88f122d901ae3a98fdf0072480479e874b1fce1a3c03591f1010238ac030841b1e1d01ae01c92011e7a07cc1768f0f0152106c1694031801e3f94044862f1eea00c4035807901d23f5a03cc1bf007235746b092511e7a01e47ef81cd03c63c3c7d8806101934b6404084e909f64b8a03cc6dd09fa138c2c491f100c21d1c29e8e2b1e1e3f9c1cc850d182d01ae317806b0072494479e875f1fae3dd47f29017040e3f3c28f875b087615b45b68737175d01ae7ba803924a2230403584c709fa01e406e8e2a80d700e49288f3d1eea3f942c4853d06fe38ac03583991fbe1d5c438872f0e6e20944b480c880d7081c69884e30e8e097c0308fe7160209ca018cf75001e35746b08ed3006206fc0ea81d903823ec47ef8f0f00c234ac954835d00d647ba271c0391a9500c67f28f751da6094c00780890062131c2718fd709ce3f3c80b875e89cf147c30344e3898e094c33884f109fa3f3c7ef818310be1b9447886450d6900c67f28f751da6094c0188fd70ebe126e33890171f9e060c28f81bd8dfe217a018c62f0b123f9401c8f751da614f40188c67037a38aa018c253202e1d1c7e78fe703061b6c42a88fd182e3c3c03092b6801f003c24d803089b306fc0c7449b9bba3f944178fdf04ca010c90080a91e7a023471590991e1e0a1c8ac837d907e3f3a1a7c98b1e1d00c600780431bba02247ba8031037e07948678fde806300c40cac24300a223020b3c24320c101468ef8a04806318bc018875f1eea377402884c7069e01e67f28fdf0cca3dd4021808d0152097c79e86dd00aa3c3c443875680ab09c434986b511e22ee2028cf7506fa3772018cf751bba3f940168f750c5e377402884f909ce131c6078fcf0062010c3a38fe700aa3c3c0f7929880ab014c4968869106605ac03c40518cfe010c2c487470a7a3f9c36d804f1e1e07bc0ca404f925a499c60b400f9bba3f940448ed30ce2003c7ba81d704a6059c42f88f1009e131c06c8e2b00a23f7c8b689351fce3c3c443875e80a300b412981d700a1013e6ee8089001e18bc02780551eea0df62c48c63069f036471540559da63dd40eb8fe504a6013c028c7470c463f9a027cf75005b039c7eb400f9da637747f28d5d1ac2003c121824d1e7a024401681c500a900b67f28ed3001e093479e809104863e747f386711bba00b426380511fae480402080451cde3f3c3a98fdf084a45b44838c0d10ae013c02990d31c563c3c72192cf054236cc63f4051849a3cf4121856100a2036c71540559e1e0a741eb405181223e7429682a10de242ec0a5402d9fca02447ce8fe70db619c401781710c5e356c6af802d1fae48042c48041008a1d4c29e8e6f1f9e3f7c244837d09aa1a3c4828907181a192c47e88571166014402a871d21a62efc24d87930faa0c742ec8764805b02447ce8561005a3f3c33e8754805b0d3c7f285610a3e227c5d288b90eaa20d4900802d008239ba007ced30ce237740078fd709c6059c26c885f008a1b94900901b1e79138e3a98aee89b33f3c7eb86711bba060c42f88f106f900b60fa820b1e1e3ec4029802c86fb1d4c3a58fdf1fce13548b6400f9da637746ae8d610ac213647e7804506fa06fc57781c503b619f427984e31e1e3ec48f986a1001e208c1af921f24620b8c6a6437d808a19c46ee816710be1b942b9920106fa1be226cced30ce23774268851f113e181c45b8aef122a466c3a48fe6887709d41388e2b1e1e07b4217440783fe42fa1f9c243107d099e342826711110f0612190848717133c24c437f807a0174631820701010df636e8f3c869f135c2688fdf0cfa3f3a1a1c3431b7d) (ReplayFast.packedGroup 6 0x1c007851d1bba00b402c8f3d008620bc7ef8665028613640234143905e3f7c838853503d23f5c78780f789ae302a02ccddd1fca1b6c003800f0a3a362478780f71fbe19940e980471aba358402c40f7a11a001a016cddd0016090c7f38fe50db6001c007851d1aba35847698671049a3cf40168f0f038a03dc7ef804700b314d402c8fd7180238aa07bcfe50016093479e8243000e03dc71580db0ea63f5a07bc0071ac2357402cc2a1050100b67f2800b1da6093479e8091048600b2023cddd069e3f3a016c007053a35746b083d680173f9c7f28007001e14740168fdf182a243c489908720f2002c02c8ddd03fe00f407b81ff09960964344868b1fd23f3c33980471cdd03de79e80ed22aa38aa02cc00b1fce003c28e8c15122641e4484890f0366001c6ae8d610ad23f3c07b8f0f03a6304445788e51fae09bc58082931c5614a412c80591f8903de00381e904ca41c2005cfe7001e147460a891320d6243c84381b3000e3b4c4c88ddd00163cf40768e2b01123c3c0e3822481130a9c0f9805d111a2f548f8400b801e147460a891320d63b4c4c88ddd1212243c0d9800b1e1e071c49a88e50306131c7158fcf00ba41a2005ced31322377400381f3053a002c035c25b01ed00b6016882f000d00b67f28fe7000e003c0168ddd041a3b4c33886db0a3a01ac79e80891c56416407640898ce247c426384f71f9e466c01b88b5093101ae76986710db614746ae8d6104b602441eb826f05420a747158f0f0d2a1d4c7eb919b0a7e4b7c487402d9da619c47f38007001e00b479e806b1e1e2c0402981c50d2a136c0d0406b8a3a165c71580ed10ea1b94437402d8ce2001c6ae8d6104b600b478781c521ea0f2c42a820b03663ec48c288e506a609bc7158fc5047a01661e79292805b0244003825b001e07d414e83cb0472465c0ed8fb106ae0d4481c4007801e14747ba802d000e01647eb806b028600f434280891fbe06541218193037e07b478781a50a723f3a0d2c6930cd2133c35a8905120e06cc4598955093238ac0008d3b06bd065602c8fd701123f7c0a1806b000e00b40078f750a3a14e44158fcf037e07b41018669099e3c3c0ca86931e7a1ad421d8175920a241c0d988b30342000424c414380d601647eb8007001e3b4c0448fdf0286090c51c81a51a7614e48db8f0f1c563f3c13784cf1811050e7698f7501123f7c0ec80591fae001c007851d03790226003874100d701647eb8007005a003c51b806b048627247f38f750a3a35746b08ed3147214e47e780370cee02247ef81d9099e0b4c24c40898a620f9c1e791b7007200c4165805d02861f843bd40318cf246dc0308d2b006205d2035c0591fae3dd47f38007005a003c044806b1fbe08dc79e86df0a7220ac7e781bf03da133c33480551e1d08de0448007005a00f4130408980b23f5c0038f75001e147476980891fbe07640dec53911d63f3a044ced300b23f5c7ba808904e505d601c83e7028610ca044cf751fce001c016800f0a3a06f478781c10a7202247e78f3d0c0e131c0ba408984c646dc1e582b7041e02220dec059146e001c016800f1aba35840fd8d2b007202348f8811309d613fc2ea87030f4649e202cc355000d00c60fd8c70800f06f43af81bd000e00b40078fe51fbe19947ba803d0a3a35746b085351f9e01640188243118202440d28d3b1cb21bb47878e2b047e07344aa89830272218c2a488b30fd208dc1c08203008e3fa43398e6e846f3ec418f81738d12271a018c6651eea14740b98f0f039a1a4c0188f3d04be065410183ca832b097c72c82b9011105ce01e806103da160c04040599f9e3f947ef8f751ab6357c7f3807d1e1e065413e81cd02e61a3c36d84890cca300c60a84d30992243c48986e5036623f4325890910fe067c0d0871f0f2a1f5435982df07fe01648658f1280fb00f403081ed00f906f6003806b8fde00b202dc05d010100c636e827122622ee2003c00700621d7a003cfe51eea00c47eb800f1da6094c338851d000e3c3c0e0805b1fce0384715806b1e7a1b7413886f9121e244c843906b2346000c20b406b80d634ea02dc1c104a619c48cd827d121e244c0d9906b22ca000420b40079fca3dd476982530ce200b4007851d0d4207ec003805b085e0ad47158f3d0dba41641cc405b8eb600c67f28f751da6094c338802d001e147429a8fcf006e00c47ef81d9037a105a018ced3006e3f947ba82530ce21abc4908f0f0382105c3038b0d10aa217c2ed81b30dca466c7f3805b00623cf202dc56100de356c6af8091133a38ac13d8057251e016c0ce869709ba22ec4418349068e3f144208f94805b08dc52d802c86bf06841388f3c86ab14dc00742379fca00b46ee8f75046e090c460835f1fae0d5472c81a504de3c3c8308fdf115e454460843559fce20fc1aa435f9bba003c28e85351f9e0d547f38e59034a09bc78788ad20c23f7a1aacfcf0cde3774007851d20c23f7c0f2834fa54615a4169cbfb22d908de11b806b0ebe418401642379fca00b46ee8f75001e147429a8fcf0cde01ac8308fdf03ca4a8c31f856881133dd422d847f144900c636e866f21b500b66ee800f00623dd429b802c80633dd46ee802d001e14747ba8fe51da619c41298ddd005e075c20b885f0dca217445b85351f9e15a40188fde80d7029c00740318e8e)) (q (ReplayFast.packedGroup 6 0x2da2269c2db00ed012e2fa84d3009617d4950803d09a50db62fa92a104060db226cc62d2451134e42d891689971dbc6c944c9a516104a13ac25f1cb1056e3b7815a8417082c3f2427184ea382c1388e04893738947058e271c0a1b74332805488ef33fc23f445b8586120a13ac275139510fe6b682751b41082e15c848281c3082c6ea80e11ad910ee10986a7252d10ce1af8b99173a2e5c5d092371735105e37686a70b590ffe5c2821a87931d1c31d438784862b32027c25f1409002e027800b0eae0df63688b06809f013c0058757160e09f61028486809f1d5c3ad800b009e15ec13e80a7211109f6013867f0d822cf2027c00b0eae013c003827d040a0c0a13ec7570cfe1d6c7b78f710db63d8413e8587124e3da4337837d0dae021434686a11b623bcc0e78387067a068c431890d2112090c37b437d8eb609f42bf802706fa1d5a13ec7570cfe1d6c7b78f710db60f243f99089181e1f743ef824304be3da413e85891e3219bc36b853d20361a34350890f1de623f4144872087931d5c33f86c11a860efe537839f93a2278c4e6881713c10e7634a8c1e809f002c1c5804e87331e7c1d4438b814e2b421bfc43f128d0df633f8a3286f7177c3d2435f88c62f72027c04f0ead0cde31a808485970abc41887cf0b821ab2027c04f0fde002a027c2cb0016001c027833706aa375c0e68d9086ab07940e58f08866f001c00582cb066e013a1a9c0650199013e021804f219e1d5a027c7570cfe013c39c8a32809f013c3ab434f96c629421a4c4d511bd0d1e2e087c8809f013c021895a809f1d5c0468487009d09f62be802724f108968438224809f010c92880a90486013c1a390ce809f11cc6e08fad1f563bec79486db04fa1a545dc804f0dca1bdc37d866f0ace3e946f98fa6868f010c054867f0eb61b04368923b14de009c4e8857f13990cde02181bf219d0b2e00582cb06050c7e071839e8607010c42d87f685a736846ec83991ad90b2e0f787568507370406c8e1a8473297c13b82751c51047e6eb80d91c49002e3ad82cb023e002c0df82391de637d41418f6c8473047c1658d451a8e3a6400581bf047203247b681dd1ec10b2e08f8db1000e047c3f28e990016071477981df1eda06fc638827381ae384a08fc00b037e047c13982d31cf237d41658eca85a7047c00581bf221509ce00581bf03b207041398f0905971d6c141c4fd010909ce11c87568193018401c80c8847324843ad41a5807206fc8aa4193832636040f28eca832707640eb8dd6823f064c0d2811f1b0106960c9800b03ae0e7a0c9c00b02fa001c0df87e501220acc11c893b00ce06e408b8655048210d447c417d866e075c0e08d908017001c0d2875b0326002c6d88f711d3205f47098757181e24847b482d31de505f60c9800b1b62017401c8f6f1d3219c496b8f690306217c372817c8017002c3ad42678c221fca0fcc1f7090d06f63db8fac8017001c0d2800704ce002a007c27d22c9002e005800f01ba38a2007c1930016376c02e80070fca02440de8ecf0eae303c2718fcd041e060c7d6885708e621ec16f826f001e477c120400b800e064c3f2800b00ee42bc01c8d8104a63762005c0070326090c0058d8103f238043ab892109fa39e45ca84731d6e083c04241f98326002c6c080a304e61d5a005c243000e064c3f2800b0eae303c0fc82830596389c7e582d391ca43cc0c142cb981e19c4165818301ba3882141cf051c0a060c141885710f611dc16f41f9981e24846e98d6d03060a0c42b887b0cba0b7c6e884730562213c6e0400b83f2064c6ec805d0486001c3f287570016303c2718f0b1f96083c13e81831f56215c239839c83f3064c0fc875685971b6c08041f9981e028c0fc8dd304e713f482f41f98ce21b6c12181010305002e3ab824301221a84159823900ce31c41e481f9019e1b44365800a84cf029c03b41a584860692130c48d16a9096626384aa84730acc92b42378a3e3da2105c0e701b2388a0decfe104a63b3a0c9c0070fca014412180e30325069602887e48327064c74c4195a23629ba0c9cf6f0c463dc20c0c7c30fed05f67b790a11ee1047e06c8e00801705f42bf800b001f1bbc3f9400ba03e10d4181847f0cc2274408f40078016001c3a2800e81131754016c03925b100ae01587e124d1003e0058007001e3f940168fdf01123b4c1328181077e37720c0c0891da6099428e81811e1e1d2c7eb8c11120e22cc2b4837c830307a42178e2b01b62faa044c0591e7a1b7428e824d011237740928f0f038e0494787869300b23cf412686dd0cca106c71586f9121e244c0d9906b1212105c0c086b3000200cc6df8e6f06f600ec7d840898cca147486d899080b30a8c376806a805b002c3a480068017001c0078fe7001600b41338ddd00b23f7c0448f0f03a61a3c6ee851d0a723f3c9518669028725742b44089800e002c01681e9105500b6005800f1da601647ef802d1e1e14dc29c80891fae3f3c45b84cf121624d2044c66b0a3a14dc29c8fd71f9e00dc1c5402d9fce01647ef868f1da619ac0058007001e14740168f3d0a6e14e47eb8fcf006e133c24c88b1116e23f44858c050d6a38ac0448aee805b00b4005405980161d3c003402d800e0a748db400b800e3f940058243005a011c79e824d1179011e1218050805b002c1218fe71fca) (ReplayFast.packedGroup 6 0x109422d80850a19145e75b878d1f55143606b80df0009109617991b3253e0234155887301990566179929f0fe61f7c30887f70eaa143415381590f0a2b7487f86ab239a0c320acc07723be281417982a50a520a9c94f87f30c22350c523851723ba05648e685d1022e157c1d885890a7a109228bcd43148e01dc8ef8a0508b6145c296453da53e1f740228d8d01522d7401181b114120c247588e5306ee264a296ca090bf20e4492c45178fe6182430680c90a2d14a67978ec5049a3efa28bcd43148e47ac06b817b1b0114368d9929f0fe61f7c6a187f70a16291c3c1834f869e2b72285cbd706f913e60e881c71d6d13ce27981df1bb635b414b8dd089e73b3c70082971d890df61be897a89a70e8c893905d0abe1622255c1b5036e007484e411382263c2a24dcecb049a3cd2245cfd91d9a3024785437d86fa071c0e98d8088ef3f847ec8ecd1e6e3764785866b181511ce43081b5251609f4094446386be0df40e881d31b81117610e80a888b7389c21fce01049a382a219c66b03be11744c843c99b42376c1478d6c877f0a246c8437d9d96375c0e28f0885271634477428586fa0a4c78682851e710df67978fc105123c0a1b6d1f10afa4a921afcf091cf2077477d429385260a3477643538cd613540298c0d0d690c362af830d0b110d3e41886ad09760bae25f858885bf18c417542d39e0e364406d8e0484fb09f47868eed051e381213ec27d12fe0a24714427d9e720a547054275988215b4621420b9d8e093479841739e660934764411f8ae6159c67040cba3661844446808d0196155c2e88344822739e41268eec801722940a34009809e0024003800b07921d7c2c287f307923db431a87dd0fc21fdc7b781130d1205cc1a787ad0f0a047c1814113822609bc7b786650fca3a6415a82bb16c642b47798e131ed237d43498057181200dc0d084d510c636c442b90410486400208fc1bf0cca09d48478f190486406c48989090d721acc263869321223bcc7b481ed09aa36c2027c11f009e002c0ddc72b0415013e003800b0012047c13e8f6f1eda19940dd87ad00861fdc3c28acd0606090c05381bf009e284c4898f6912121ae435984d50d1a1a4c6d889691de50a0e02b92d484fb002c08f800706fa06ee3f281bb0dda082e3988737004e2b720e0cdf525a9066e0e28db0823f001c0cd800b0382047c181820a823f066c00480070016070413787310e6e1cd41df91df22360c0c08f81611eda1d7c74c82b51c2628147798c09014e02fa0e0c19b0016001c18181bba3be044a0cdc0090016001c0cd81bb0382082c13e8ef31ede3db4332875f04de0a0c78c82d30a6a3da48ac8db104063d843db847f23020b0c70942d38e6e06fc2c484c708b62134709428383761cdc013873105722ddc3fb878914dd09f60f681eb08ed08de06d8e1283831cdc01387310d9629ba0ddc737004e1cc46fc87f723be29bc34487e505720aec0488a050146056c209419b8012002c00381bb1a8635146a38df923be1bac089827d03361cfc34686a70381066e8ef81130fee1a2413e875f1eda351c6a28df90dd61cbc2be8c630af629bc0cd892711c60d647b481ed03d636c47b084d509a5076618e8e508377350c0048f6f000e002c3fb91df02261fcc34481bb073e29bc34686a70e5e07067798f6d0ebe477c08987f7037e0704053909283833dbc33287f30fba1fdc8ef81130d12162426386b5120e243402782430eda3c64426814b1c25013e8ef8f6f2036013c78c41bb8fba1d1c69e8f6b09161f9c4e8823713a9047e08f87f6833b216c5b28b8e83371fcc8ef8b5d004a090208fc7e5171e425a089c7e50dda2e2a004c00b000e1fdc00480a700a2424c3f2400980121fdc8ef87f30fba1e0c08983030f0a424c54387f70012477c3f987dd0f06044c93d83030da21d7c3c28a1302e61ba46a1811f0e5e0db48218588823f1b443af8add0e7e238c631857d04e2474c0f681eb023e0a0c21f84d508e62712089c7e501222772004c7f30fba477c3fb811302e61f940048a05057227ba077c0ef0382073476540ef9cf20764784400982261cdc013826f0fe61f743fb87731a86477c6fc87170fca28140b0809105720ad44e382430146056c331911b1b1a1e2400480ef0c6a02141d9817d086503be1d981bb06bd00263f987dd23be06fc1098215082618d403f83ad003e0134414833d061600d40cd887d05be118c7628f031f1639947dc8171200200240778489103d066e83588251236067473c41138fe61ba48ef8b8b06a60c0c0cd87f30dd2477c5c58043159a1fcc37491df17160d4c13e875f037e1144021927b0c1218346a18243013e294425580270b121cfc26385ed0d4e1a8c35284d90baa22a4089849b04e217cc16f847f10f2080c84380d905a512ae3af87f70fe61ba48ef8b8b0d121cbc631857d14de12ac01088e300fe09c421f91d3023e07ac26a828309a71edc4e943538fe61ba48ef8b8b069e1fdc3f986e923be2e2c344927b0fba350c2798a6f1a7a1a6c353872f0d461a942c484d306a60c0a27bcad518710d7e1af8ad289a7052c269827118710d4e0df84c71a8613cc02187f30c121834121809f14a217b441184d906a609c424d8ad5085513ce4e888e305aa2732274cf8d1d920c7473444e79fa23c1c7e3866925a9136e88787bf05b2))) (q (q (ReplayFast.packedGroup 6 0x184429d84a1178a1f743ef87f70e4a01643a48007014e01dc4e382f3155a056410486c708ad05662fa87ad037e05cc36a8159191601a4446436d8d4e06861f58d430fbe2ad439f400b801606821b4c04f00da0d263a5800907d61fdc6fc8611037b14ec613814680db002403685830eaa1afc364872514dd01b60038009014e01dc050851d009e0c4c3aa853500da06fc173834903d207c40f9832b00a20524105815109aa15a445b890b0d6a1ae434781bc869300241c5834886bf36841df8dda8693013c03682e7037e002418987550af60d249528209000e029c03b805106be116c02b811286bf001c053807707d60fb402887df0a2e0524089827d0f6e054496a4349809e01b417381bf00120c4c3aa8535000e029c03b80a10a3a0cac02881438292044c10581510d2613540a1428d86be0a347d481c31d9501b600480a7009e0bcc18987550af6009c05080a500da0a9415384130266056a036c009010a029c02782f304de0c4c3aa8535000e01dc02887f7032201b4105432b9a0a340c1eb80ba86270024052804f0ea6099c29d84ad0fee37e42d38146852f3b3c1268f38852313cc7ed8e25052e3ef2145c067111901b60a4811300da11dc26a8dd880db45640368d808417082c7e5428785e20bbc84b428380163f240d0c4d71ba500d68af800b899e13446eb4009800e0024005803482b3044c0a4815108b6049414141518cca19ac766414989363f62092c11308b60a1c06d8da0805b3f4476481df1ba9002e6fc87f7005a0994005402da3be00b41778077194a1d2c0b982e905e201dc16f845b23662f5c06d80bb9b023764036c24d1b4100b63f987dd0dd2350c8ef87f70e96016401682ed00ee4a7c03681250d4e07c45ae8add0a2e1e2450480bb011a02a400c80410616032e0448ea9062638ea05dc17308b6032c054801900820c2c05d40cb80460c2c2d880bb8112036c6c0408986220ca472a406d805a0bb417380590fe61ba46fc87490e96056403b811302e64a7c0df87f31a86477c3fb845b00ae01b427b87830f0a2b744e790ff0d1a09d420981a1029221a441b808901163cdc28f8f308113159c05d406d8226116c02b8e5f06920a1c14886930cd63cdc2948447067a36fc43588f10d6a304426390411b4100b63f986e90c22350c3a580cb05c601b4065809f01460b8c3f986090c1a350c8ef87f71bf21d243a5802d01121e1487f828b06fa14142a484c302a2051c85e832b0f8a1f0495685d486570da44d28fbb065615ba0a8c44702a2051c3cf90bd0baa1f141b7428ba3e22ecc9524089948e45541be402d81960b8c02c8d4323be37e43a4802d051602242a4836d134a226c206436d9c3e3c0c1438f2e811301643a4837d0112397c1a481c71a123bb2044c7f70f061fcc37486090c1a37e447185c915ba1a941b687c501110db622b80848517350c8ef8df9088e2b5c225402d948e13dc1be8e5f069200b40e38eed1c0a0a2c781815308950d267438e79050e3802146c4f906bd01b6353873f00da06e2065c7f30dd2350c3a482f3253e46cc154873115ba142c52340358012001c3fb803503220bc441787550fee09940c881e905ce0d2201ac7f30fba184430491df0fee0024003803505e20bbc1748077047646cc065875505be11cc14681b50372134c32686a90d56157c2c4836d09020d74411878a86db1824306847b06ca05fc27d834f8a5a4532146c2ef05d21fcc8ef823b05be1f7c6a18df905190b7e8d9808d0312167c054428d85de0a348d982e905e2116c23982df0a52142c20642df82260bbc8d982e905e211ec28b814700820b7c04084c709162ac40e8849a85bf118c55840cb85de01dc3f991df05d208ec8d9929f05e2350c6fc911b0ea635044e780cb051a11cc0b9827505be14a42b985ae82e705cc7e940358fe61f7c6a191df1bf20024003803505da0b9c03b823b253e040c3aa834903e2145c1a78add035a111c5e5852908be11c44dc87fb1d610d3e176807703e20b9c1a7815908b50d3e27b8517069e14a4223836114123ac41478980869f0a5c1458f3886934a7c3f991df04761f7c6a18df9051a13dc56e834f0f3a1ab425f814a851b09f40acc08d08b9040e88d89d6806b002400381030eaa056417182430fe61f743ef86110c1a350c8ef87f70f8e028c04f84250f5a1e0c3c290ff06da47348c686590d1a1e74355830d233e4b3c26c87c50a5a15241a4847523ba00d448d885f0dca15342198fdb1e6a0a347de454d9bb2376c4888dd688eb0d8423a43499d9a3b3c7658d8106923b1a23ac54d08ea10cc7ed86231fb111d66dd831108ea2de22a6cfa908663702296c52d1d9636040f38eb68a5b14b40ed81dd1bad0db63fb91df1a861fcc0ac82e30eaa1f7c3e380a3013e10943c2860d1bf20d3c1b6837d0a920a14223844b02a2051c3cf8957217a20a41b7888d0f8a153426c454996d22dd440c8b70869f1fdc3c18739069d109652384f7084a473450483b30a7a14b475b453d872e2b0c1c78a808a5b3ea40ef8dc08a1b3f6c79a828f1c4910961be836d04f9040e004800702b20b8c3f987dd0fbe350c8ef87f71bf2446c8ca8753146e0b8c3e3809f136213dc13e8285088e05440a390bd084a040c1b74425946e23ea0acd1df140a01dc3f987dd0fbe37e494f82f302b2446c3a99279139e) (ReplayFast.packedGroup 6 0xb4c6ea805309cd05663738159043b0b9c03541598dce0564108c2e900d505663888a4702a20df2070c00914b6038209fc13f002d038607080090e221c3c00b815181222252070c0e1002e0024373874d146e19e40be413f87ce0fa48db40e180121d3c0708421002d03860048017073e1d343a78151148e1b040818009073e2d5c3f88a090ed21c4438783e7236e42bc09c804107b2076415b80e081ab0564779815906aa364202bca5b001101360219028802f002452d80090e1e002400b87111bca4a7c5bf40178012013402b80d50e1e1c44108807723664a7c00b8d25025641543f6810304261d7410a80af25ae486403f40d5827e015c02680090e1e1c4438480d500ee46cc94f8017011a3494095905503361fb40818b5d09ee08543ce8c5900fd04fe004804d00ae0b1c046813f04231c3c3889161253e00e410a82110d82294c057413f80ae0b1c04680d580ae0134004870f0e22458494f8077008200e410a86c10da21d340818b570be21fc43b48a0903b225940738d80812b0d1c356405780ae04fc00487510e9e013417382ed011a28dc38787010e124584418814b01aa47f44e781330fe2026435682ae80af04fc046804d00121d4417382f100ae0a1404a821d22c104fe00487510e9e013417382ed05e209f402b8bf704fa28dc004870f051a0e9426485f3089a204c09f877f220a438a02bcbfd09ed013602680518e220022026c05700a201340048ed703361c3c16f404d809a015c02882c504de0ab2189c68125550ab6094914c80a3015c02682ad00a10b2e5fe8194855b0bbc1748039055a09f48f892a5011a4b72028c04d00ae00243a88051055b0ba476b405180a203941af428d8f961a0438082ca80af0134004870f0e021c4438480571a720544077929f236600e4817808122c21afc93c809316ba216202bc7110e1e1d3c3a882e9051a0ab45e8847b050a042c3188c4d01be1fec16f8e1e809b0134189805700121c3c38087110e124a7c19e8bf70a921efc18f433d948e22040c7405780120134077874d146e19e4189870100ae066c19e834996fe379219eca3702fa13da18fcef31e320a247b84313809a0b1c189808d00121c3c38087110e12458494f8077008a010401c90b5148e05f47c1831f221e3bcc74c8f711ed236c4728869506a50c7e5cf814702ca04cc55b417d8d7a26c481940ef81de3bcc6fa8f6c82a305440be8ef28627002402682c700af1c3c3888077011a22540a889d91cf10136004804d00ad020e1579032809b0134155826f00121d3c3a880830e1e24a452387ad018e03dc7e88f071d9219ac96a8f9100a6375207bc70f01ee2ec41a585710ace2ea45da84b9083217d44a9894081ef20644db40c7973e2e645d185731f761fec7ea408380121d3c7c8837c809b013400480578e220bca026c27d0e7200243a7875105c6015c68d8e051a32382c7148e011c46389434a866b038e031c18980f71ada00e418f87f9102e291c96a870f0e021c24026883120aa020c195c7ed0f910c7e5fe8bbc8627206440d856d0a82343435940c7863e2e7a02bc0090ea21d3c13e83130656015c7868fdb1d9e3f5460485750ae21c3c5d8405784fa031c7838ec91e663f4402b86df0cd64b5440b839c818f14fc19e8bb5018e23645d8857117510cf629f8819103615d42a0891d1212209435c88e51e110cae13e8b9f063e3c1c7648f331fa2015c33592d5102a3f5436f839c863f15cc2b68b990a2a2e6a189c0090e9e1d4406f8bd0855b3c347ed81c71d9d08e611c86b68327064c74c8db103be3db211bc0e1046e36c20f7c1ef09fa00f49024291881e336a13dc52d06ae0a42139c7a70a4909c63e287f68417082c1fd4237846e3daa0eccf5b03b23a62105c31f04e5072e33280570f6e0a5496a41bd81ca3f4a02fc05f1279068613d90a712a9066e1388358832b2dcc5b8881516e9063e6f28a4682b325f40e681cb1bad05460be819b1d31050e6648cc5102a331a092c5890ea9044e5fb82ad1201021e2fa841907562dea036d04f028d018e4148bd680b33ca47d5824d1d6d01467838f3305123f52027c06713350026028800900da160c392804f00b20ba40a1836d0ea90146004804f00b20bc405380a5031e00240538051009e0024052805905e20ba403685830286021c3aa85830e4a0fac308926f00c613d40d086a325b21c8a043c0070012029c03b811302860524349815100da160c3aa81730e4a131c027805905d20284282832b06fa14bc250849f0d6a24140d988af0346049419e80870fa21cb406887630ee1021e00480a7000e01dc027805900da0ba417883eb07da1fdc3ee89a70a5211ec043878a8287002403686bf0b061c940ca406d809e01641788009014a029c0c78009009e0164178806d05d2029c18981430ef212ac20f903906a212020a1c0a70142001c03b80a505e24814174832b02861d2c217817301b6116a0a1c14902a20ba4178851d0eaa15ec29a828b0416116c2b484d5116e24540ac81df028505665b580b7174d050e7668e870dba1bd2036c04f0692013c004805905d20bc400380a700ee028402887f7032201b43aa8535010a14741be8143065501b63fb83eb0c2237e43a981bc80b30024027806d0e961c9402c86a70552068202cc009014e0294566800906d2013c036874b07d6)) (q (ReplayFast.packedGroup 6 0x1dc00b821304f900d6005802d0022121c4b6848280230044005802d001200c60338189011a167c8b0402f85060382008c02d0012061400581a9034e00b415e82c1056600bc018803503d600b4046800902161c24388870122c20e7c03b804116ba1fc4504801103b225941ea8ea905b63a1c76283bd148100d6016800b05820af4017803103520acc0048035043619e43a6808d146e1154388916116ae040c03b80410fe2282402885f10ed2039c4da4035801201340164031801606a40168009011a458438487010036020a017c00b005a0af4241402d801600b48e6800b005a442c01780310012015c39c8349006a012427b405780121c24016800b03da1a9c3a1815916ba1c4438781510072087201ac02d03f2002a017c00b005a01845eb800b005a00c400481fb03da07dc01787390e021b1c0be402f80c207ec0fb87cb03da1b84353843b055e4b2c00d807e805b00c40058009018e1c3c388802f01ee1d3c3a282f30ea246dc41591b3037206d443086ab0aba141c282802d04f6015c55e80351c4500b63a787510a0a0b2c0168283034209d207bc02f00121c04388870f0e12031c018800b01ee20ac94f91b31a8206e40c986a7067903de01780090e221c3c0638031001646dc41591b31a8206e40da81930d4e1e8411c8194805f031c018800b001206fc8db820b03ea1d140f481f10ea22ff417884f7079214340cd8bef0cd600bc3db80f70d1a1aac0d686b30a0e241c282805710ae13545dd8cbd06ea320a07bc0090e1e1c4494f870916ae2d742c887f114121da418880891a9e03560208284818f00c400580090e1e1c441a58077018e46dc41591b3219a35040dc81b50d4e03bc06a82f308e60e8c1a740d5802e08e40c98b6b224e1522063c0090e021c4438787090062002c36880c7253e20c404186a7035a2fdc10581f10f9e171480a8c7f0825031e368834b05e202bc8fa4049a36e08e2018c00b00924734004804905ce20ac3a881c100160aa40188bfd0e1e031c5238143005a15c42b3857301aa23646788ccd102e33ba06acce519ce205c65d40c78012012438787010e12002c5fe82e710561d440e082a90e720a94018834b0106433435585050aba031c0168283023e2632063c50500121c3c063827d01ee03547ff41c185d2012602481c100150876388916100ee024c0478d250256185a03cc35d00f1012600581a90092002410581ed03ee1c243878711043a01dc11b847f073e2d5c5ae8591007205446928284846f1c4403b8709057e0ac439c8d2502562d7401c8284843b1cd439c834884230c4c41884568093002c02481c1a216082a00bc0511f06135400b40498062002c02481ed03ee07e40be85d31b26104a0bec45707fd0126004800b006206a40be875d0e721c243878701009207045ac85c10bea129c186417d801606a4004874302b20872018c00b00121a8433c82110e9e1d043a6873902fa1b5c11b882b006234ac27f84eb05920d941b3871116ae01dc2c88d250ba905f600487410e7205f2108c00b001207d40fd874d046d01460288db082fb19e4380817c83830abc5b341a1987e159461e419b9d9e38041478e8681df09cc6f240579f9a38841478f3080a336841228d80802f3b1c1088f688017002c00b87330e6a0144004888d011a00548b04051802e00243a0874500ae03bc0058735236e1ccc3a1819b00a22dc45b7856d1ed6388c7e88ec90be23c1c058866b0342206c0e040518012005c3a2800b00ae1d0410a803900a204ac38487430ffe1cb43158763050b1c3c82a425d8ace15cc66640f581ea0c12109c5f5254103867e880d59baa13547e3400b80121c4400480d51392035401c801700121d043a2807700161c24387916102a20234049808f1a4a04ac8ea819b0c2e1f744e38e6704260e842f9848281ab015c00580090e1e005c3a08745042a035403b87432366038416f91b7033617c45b8857316d9038600487450e6e482c043d15d0415002e004871101c200240c2801704ba002403b80e11a76296c3a2874101aa1d0c3708f830be20854523870f010e409c005827d972e2eb440c8ba884bb038412e826180120616046818484bb015c00480170e8a1d0406a8737004e1cc43708215148e1c2404140e18012296c00480170e8605640704211848a3cc20acc48d091e1562070c009002e1d043a280e1042a1b840ac91b70e2201dc384819b1a4a04ac27b883100721c44387904122c23164049808f0fda185a0acc009002e1d043a280e102b21c44387821082b3005c00487410e8a03840ac8214843b1c24370808282b30024387871100ee1d140958d250e621c245ae803920a9038600b80090e821d1407780e1236e1cdc01380090e121b8452387310105038600480170e821d140778709148e1b840cd85490e6e1cc40138082802f002400b80e106921c440858025091e098415b845280571b9c01540e18012296c07041438286226440b881919d90386004870f01c104fe00e911e81c30564070813f0012005c388821182a2085209fc009027e005c004871102a203840ac80ef002e291c1a5875d00121c4494f86e70e1220c41f390cd051a204c15787c50d5a4a8417541598012005c373821d0012005c37382110012005c070815906961eb412e87510e2246dc0a890cd04de0a7c1be80c701ee) (ReplayFast.packedGroup 6 0x450a065c91f0c79022604480ca84db09b418d810e8693093c757409f813e043a102c797040908ee00d917a81531f8411d402780123f12012c7b51ef9006e01391410036012c43381690691006e00d80250fce02a21a4c16f12dd0d1e2678de2860b095c75242ef88de002216bc2d715c630c42028c2c85af0b5c200919c85af2c6c2018b1085370fdc1fa8aea821f0b5c03bc077021e0f4c723835281bf1f6c2ad87f080ef043c0b5810f02ca27a414d8a2502661194510807712b2037c1a38ac514462d3c4a68643143e0f1450e810f05de28a430d85730c3e05dc2eb8a31101a1e14182846885df0a6c512813308ca288403b895901be0d1c5628a23169e25244818a1f021e0bbc51386490ee626a49428a3085df037c1a3829b144a04cc2328a2100ee25645628a23169e2bb40828107129621b41e28a1d16fa28ac06280a10995037e06f82d7944a0a6e0b7810e83f71e3c45340df869e037c4308637021d037e0878165053607ec47b890305ae037c03b82ef06922b6a14dc15701bd07ee087816b03f6037c03b810f238604e408785730ada25645138a290e1628aa06fc10f01be05ac51140df85ae1e5c08785d90c3201dc20586c50ada043c0b58a2b021e18642ec879700ee102c362857302d607ec5148a27021e18642ec879700ee102c36280df02d62d3c4a5887717aa1c5c8758a1d053621441e542d78c02043a0fdc10f02d607ec221810e83f70b5c228810f0bb218642ca8077026611941a88a210aea187c47988f707de240c5a78acf14460f2c0fd842308f90d460b5810e85af043c0b5835106a604cc2328451021e176430c8077144215d430f88f307de2d3c51182e507d2108c5e481fb143a10dc16b43538962043a1a8c4c1021d0d3e0b2810e86930e6c564410f821e2b1c517834910c24bba1a4cbdb17c628bc1a48bed00ee053460d8e4725dd0d265178eb513422b149774347868e043c609434782d628b219fc31b04da289219ed2af067a3b9c1278e92867b092c12b8f54867737ec0e28f14865b34dc6b381df1a250c1e1278dfc8113394c0448325061e38da025c04b23b10bd65ae8a6685df194c18342b182720f6a142c0a32485081620a8c248107020c6368377192507ae62d8240833b06742fe41c18bea0ac208dc79d0bea4a0204ccee31f6e076c6fd40838722489a025c04b013e028c08d812b01061c443fb408382662bb43c287c50f821e0c4a792830106132c26c929b24ee026208dc04b15da03e4051809f1c8e21845e3837305de1c4444289ef24161fdc3ef87dd07e21dcc12085fd171e05e4102818b22f20a645f4875f0eae16942b087170ece046c0e0896f137626cc4f0915305ea0cec44941c18bca07ac0b58970823718345ae86a509b1012e5e382ef0e22221469087f70fbe1f7405381c107460e9c82187c30f8a1f043c1875f0eae046c4e3828b055e17f402585888383221438887f7014e1f4c177923b178e0dcc19e80af07420a645f48789065a0cfc58c8b4b169227f44c38b0b0f1e07041428b5c867f1dcc0b5833e865b2f1c38888850fee1f7419e83a105322fa4057878902ca05745398aa912de29945ae832d0d82416a19fc9ff13ee28043c788150ae609fe30d827e867b1c443fb82ef075e2e3c44287df178e027c90189ee8673186c30c8a92865b23840ae9224863f36dc06e8d72860b12bc5828304863b00247ef42858d82119c3ab884305090c463c787bc861b3e6c1dd8f42861300247ca42eb8bbe167216bc4151e210b4e762831d1f150b2e1848314858346dc29d42bf892a1dd42cc4083885a020a158c79d1ae10ab65028a38851b15f4282428b8e5e1ca456e428592924a1a141ca81102a2a0a0d0c5bf034107de0df853c819307dc064427d807e4b5a0f1c24503c504b6228812c84f72f1c5f041f983f20faa13ac93f023109ce92a8c52820745fc081408986460222130c24309b508e6332916c846f19c419c404f8566013a10ec2a70515084e29c902683f70f2c1788a2483f31f9c55a40998b9a02620f5c8150bf507660048f7482171f6c196810a8383102c2088b0a837315b466041b18d4e1d72070c3f901c106a62ba8573196906862de83d70476412a0cdc1691519047e08f8a4c832b176c19f4193838e366a0c7cb6319ad015e5878056830b1e3c32f417d8152415404685cb1b25056639e8b4c827f101460c402191a625348a14015802a008495d4015a57604fc00a805d0995047e0ae8af08207314c62b40f794d62d3c52e40ef8ede31fa070c411081e2b92063cab702ba283205ecc5f163d015e02b91831901015e35880568107259c05e4057a27a2c0a028c16302d227b2026c61d15c101260b48a00806b404431e403182d2058c4f3402d82d2058c4ff401780e201d45464011a3d22862005ca1b1759001e003800980120044005802d054e00c2008c01104c200b2008c00b002200b402490650d52019c6a08035085e0024077882b236e064c0c7871106961d7403b90cd002e22342be827c8093002c0168011085e01241bf800910560af41598035009a291c0c987110e9a01dc2f88a0902f63a647678ec505ae1fec3188cda809b002c02481b100121c3c38887010e124a7c041404980120044415800b005a0af41598035085e019c92f91ab0c9a1964354819308aa063c1a58711219a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc16d87511ef104ee1e4813187161fca016c013005900862d883fa802704bc0098aed008244e45b18a03228217146c980ab091604c409d818502d244e45498a9b0aa62e1c1ca8aa7004229c20c2cb63027618d4097801302d22a2209dd139027604bc0098aed0082280c2e28d93091604c431a9139030a05a454241858266280c2e2815507e2175c57680f9030a205c1a7844d0fee1f4c3b982fb1e25061631a913902d2154c547413b826204cc50185c502aa0fc489c8aed0082364c24580ab0c7615848a0812f002603e40c2813b0926187446b88dd11960fbc46483950a46180c0cd881702d2063a0cdc1691e26063e18d8aa0830b44e40c2881706362a620c2c133140617140aa83f11b2602ac31d85610bae450489c8169152212cc2a9834f089a1fdc54c87d30ee620047898a3d1292478c48187af14c104c689c8635208604bc009914116c6280c2e28d93015604c457680f9033606140b48a96830b04ec46b88cb072a05a454f413182d22a92097d13900962c241a24013a08618d40098cbd2272331c8a08b631502333c1bd8cd48027004c097878f15da010431a81332272280c8a08b630b8a175c2738a7d1526332c65c8d9302aa01cc259850f0156122c1f88543069e113446788d510da1f4c45f883b1296137407588050d5e2f3a097d1390aa6063a009c6352272004c09791392282154c5418cd106f63322097c553197d004e2ee858b15da010407c86352272061465a89c31382187450191410c76171465b85611b26143c055848b069e2e1c22687f7192e1f4c3b9869f21a2323c46b8497092a232c3109245111e04bc09884b70e32004c48a86f6830b1e3c576804101f218d40999139140618ec8a085c50ac2364c0aa848b07e2061466084f7027648bc1b1834f089a235c5cd86af0fa60fbc176912a830b04cc50185c502aa0fc46c9863b0ac21654576804101f2410c89c8479069e2e1c64c818518660e941558a51067d11e63c785dd0c3a04ec2498479108e44ba27bccb700e629ea279cc2d016e326a275cacb1af9139e2b58cb889cb35b41278d6889b727e451f89ea83631a840d844d98fd61a7202cc05909b23a1412b8f2a89b3092c1278ebc89a7313c57580b91531132e92583ad04350da61b4884888d712fc1e0c6c120e5065e0cb83c108d508a636f808b0451132604680670051130e59a8cd286d307dc1b4422f845e0b12260c3a90f9507560ea8db489630db416b44ad83c212b40ef8e9684eb251427a8274895b07940f044ab8ae646f2250c2a1053e4a2a24fc16b1491126e2b6871b0a8901a6083858d07220fec03483fe847f1bb411f4405880a012a0a9c3bd02a50a4e1e9829288d719fc3ac424388d6438a06ac24301a9123e12189e4891b090c864428184860a02054c243015105f6121817c821f440c087401b8036043a0cec19d021d1006200810e8097012c087448b84864012156c2430559068612181a0890b090c8d9402b848600aa0a8c24302a10b7e12182de88ff090c45542338466043a1f4c3e9021d09ee13d810e88fb2e3c08744779712043a23ac243135d11ce1218a0488e3090c849446f848626f2234c2430ef1119612189768297090c0a54463848643e21a2c2430689117e5e3810e831b090c0c6445d8c72043a22dc24324410e8e1d1810e847b090c11e4455848649fa229c2430aa91136442810e8887090c857443b848647e221bc2431a6110ce690810e885f090c452442584864102211c2431b651086121906686fb0df4087426b84d6043a0cbc243032d097e12f810e84cb0994087426984d2043a131c263021d028e051810e84b7096c087422f845e043a116c22d021d0bce12182f287af1c1408742ed85da043a171c2e3021d08fe121823e8317062c08742ff8e1a043a17ac24307ad08ae115810e832b0bd4087411d8ac6124c30e858b032a40ac46188c70a220bfc08e813a883f37e42898844883300247d8441184861de478c440f8ace30942da89a2827b04f4014440d98920244136440584862b4200bc24b06623c82008c017002100960128405049e49cc60e8f60880b3c8478b87b51e39100e0259096844b06cc112428580123f9200dc01b0509100600d923885eb006c17a40c180360302062c01b01890a2e00d828a8423006c10843ff803613621fdc01b0995056e00d815a8467006c11943f78036173a1f4c01b10a50f6e00d89b087b3006c4e743d3803620c21e5c01b133d0f2600d8b56878b006c24243bf803622721dec01b0edd0e9600d8a588747006c82d43a180361b1a1cfc01b24f10e7600d90b48737006c85b4397803647721c8c01b23f50e3e00d8b7e8717006c5ae42af80360aba1c4c01b205d0dfe00d903686fb006c38341db80361982014c01b005100967bd80251ec9073e6bd8e73039e3a120e1c25703b637240e18d9683b7076c0e28efe86f30de476f824b1e9d0de612b824f1d15026604c837903ba077c6e74379931e3b0a1bbc2471af50dd63d58e9886df0de41bb8389071e297203bc04b067a01da1b6c0e124b62ca21b4c39715862e82077c01b01dd0d9e68b8d3f1ac634721b2c00706bf18141f1835da2ce05941acc16b13d90d562f791cb0b56139414943538036070415743518f361e7c223434f8e22043a18dd23b021d029e053810e8463205c1ef838d0462) (ReplayFast.packedGroup 6 0xb9431a841285cb021426c8dc285bf0ba4173836f0049001604284d900090ac60d491be83a73b8c73f81d31b150ab63e483990f95079e2ba927483a307440f38d7885330ed425742879fb222b47e5427581220a7c4078d8308b5091631a8010848738c4712824f1c19087e00a85370c7502260448e5283f71fbc1c087ce839f0214068842b09b235b20d0c70f0341070e02e802882e7479c0fd412987da204c09c900708be0e54121412187c60092084d1df07da005206acb351706130a049c943008616342c9810880a305cc0798017862a009200ac0150256005a00ac04b090a068400a847b0c5a189c304860b0c52001c1ca915d05621d14174802506ce0f8c46d8c2e802f012c00b8041004626ac0d08017009603543f0801508f6012c003839706bd005e02581cf002b009402881a1002e00541d3834b00c5005602580510342296c24191c11472048400483e31a4a04ac00b804102520b94214801518f2049c24580d50bda16a404987ed0c8e40f413a85f10c6210c2094c04b001247040958d2501aa1f841af4017804a014400b81218082012c01189aa802f012c02880410886296c0958d25024e024c8ea80510096008c0a2894f13b6296c0208443000e0484241812b024e349480486e309160d7c09483450b8a17443f6864724ba41f40ed86bf0a121d0c00b80e31d0237fc1478ea0802f094400b412189d60944143405180a2401c1f340518a42014401c8a5b009634940e140518a42296c025812b004604843f69007043e410c5b18050843f012c10f800680a3012c01586350c7601444df8a8d152e2a942b0841e843f009483b8a69041a0c6474a82471d0504860258a5b048a087c1068121050f0ddc6be4245850e09140908ab2848b2b2c1228da0850f38ec0908d80843f0944125883c841b38d41238e328343068440987f10fba08344c48024841b476c41541a1890e012c0d081cf95da401c3a8863b06c9068602580410342070e3f6812b249906863f6804b0b7e18b431385cd0c16051c22a80410efa1d3c8ed8751090a14040408d01229906360f3858e82e70c9c01241498a060834280412f9bee375c1278da8823b08ec30240b788b6185a04ece03087e095c04e40b382e602cc12782571d1102ce7a5824b1db502be6bd824f1b0d02761838e0281073d4c7f0824b1dc901de2bc8b41016e2baa028c6270c22184c06a81468057012c89c802b0902121c1748a030c761d4c3a880510106016403b87b701370de40a44083872a0f340d0405180560a1c243402b8c7600ac02887510fed0146015881320fe18ec01580510e9a1fda028cb63015e0cdc097802b0c6a44e402590a5108a0ab40a3839500823e0c24587b1013500ae5b180af0c6a44e402586270ee601440979141140618ec19b85bd0056020c37987510fda1d347c19009090a033404dc09b05b202740ef8aca813b37fc06b8d7c8137026c507815d1571026e04d89951422057455d409b942a057455f40839bf2020c0a3402b9406450489c802b013a109c241913f0fda026c48f40518096063423f80ae80570ba4025862708d2477c491802a804b01440258025132e4292012c051004a18d40e191390c4e04740258485082204bc82191410c7604ac1b1888d016632a421284870756111423441c380a2070c24140b3816602dc57b41c3804a014408e82f120860ebc2404023804600640934025804a0d720dad1b702af02a43f9402580a2012c905815708d2014408e81b5004a32a48ed4025836a0094028920b025618b408e804b075e2bb43878487008203541a2848505be1d443a787ed0b8a17445eb80210a0e191a0dac02500a2012c576870f0696020e02085b1024d0096012805102ae0474025826d05e2020c19e8009036a05ac62a8b810706016423d823a836b014413682f124160d8c08e804b140e292c10f8aed04760d2c23d882900c606d40e181ce81070144012826d05e2047402583af00b2020c24f816b1f420e14503408381062e02012c0510096482c1b182d108060bc414c8bc914b6059c238802522e231b208ec05110c20d7431a811d074a0d8c059805100960b4489c835916c64504501863b01a2484c0d08a51084a0eac6ff8e13049638221d5c05100960bc43a88e0322fa26b403a84e4874b4afc0284359a0860d7208ec35915f6410c1ac8afb15fa0e9408e8afe874b1e84028411d93da44e457a878f16c618d457c8af3023a450457b411f976e1b3c2be85f5075600fc1a581f924c5014602883a518ba004c08f41b1889e061435e873103620252227c77f0f0604ec4e38be6884f011c02543d18caa0f42208c2e92086121c241842719510fe60ef8d34830b1fc40c287f680a311441d2805124650f4632d813a86e30d3c3fb87f30f061dfc3ef83db0745062e1b886cd0316076a157c72f0e520aba167c2cf07c2087c2084051802601421d2c62f02d6462a1b1c5e315be2bb451a839702520d8a1cac1470082110a1b1c16918450d0e1a782ed07a10cfe2428bd6823b179c08e40958f3a02520fdc81703f50b7e16f804a85f7407c13642db83a20d0a118c3f9046107363b481da80ab073402a419b89261874923418f8e5e11aa0c2c7dd079100b60c28817208600b20c2cb6302c644e4009863502d2113c85689fb1f9e3fdc0c287e113e20f7c4f64185889a)) (q (ReplayFast.packedGroup 6 0x258a030ce271ede3cdc36f800f00021c5c0cc8695251e0b1c20d886b04c210dc47882031fb23eac33384711fc500ee000825f000200f40198f6f086e3f64347803b040607b47d58f0b00c2389c0408fe30cce24140d9827903923efc7c783c708c902061ac800080c300044aa886b11e2199c2298fe2807711d40004033800200cc1c0927a80673cdc01d8032809f0044132403b8002010c01b8dd9040207a4785828901ae389c0468265024e03b428e8286806f00040ff8336806700dc000400f8002003c6ec81bf00663dbc01bc38304c900ce0df81e5160e3f62007c1bf066d00067668037010200040078dd900ba06fc6ab8d5909c63f640e381dd00c23c2a007c1df03ae07140c14001806609b404080371aae356404b8001001e3c2c01d80a3099100ee027854b031200ec4b3400f8002025c01b80c91bb2003c6f540c980663dbc0408ecd125a43cc064400f8066000401b8f6f001e3efc13680811aae3564952854b0075003e1f880e31bb2070c4b38dea8003025c019826d1ede00dc766826f05660adc1158f0b1f7e11840718dd90386259c8538f6f08c2038c6ec86950096067c13c800f1f5600040798ab7041e3f64862900a81e705742048a6a812f00dc019826d1ede020404b82b701e6053e0718dd881e701740e181510072259c8ae857720bd025e1368d571ab20a0201dc097029e0f3c0f5403381e600cc6ec8081006e3b340b880c904b6215479b82251e1600ec10e4171850a44e42bf814a81e709bc0198dd9006e0a9c785918501020a8443588ff1e6e1b7c1558fbf1fca24943a98fd881db14d4022848a806700dc01980ec807715fc14240339d9a00dc01d8e6b006605c4183808101e6131c27e8fd90cd61a3c34840f3841247c2040c0371d9a3f4c0de8dd900ba03cc0d2822902e200ec10481f3060e39ac7ec80330cd61a3c805885f11e21ad426384cf010200fc7e542298e2e06f46ec80f30eb207ce43283791fc9060e7b78fd90b2e3c2a079c037037a3764076cfab004a3b3462383291cd603cc0e140e781ce3f4a064c99103063f646078fca806f00dc7b7806b81ba389a030c0c91f5500de1c28dd9006e01847e982ed050a161c0424061806e389c12d8f3701da21d447f828f0dbe0e146ec853f180a3f64002872100c21a547854037870a37640b88e27002200dc0df81f31fa63c2c60086d90dbe3cdc002806a82e30bc419b4037870a37647138ecd02e21d4c00883071fb206fc0f98fab0cd61a3c78588e510c6427c1c481510046121479b827d0dbe08a47e583b5091200dc47691910ec20c2c6234389837e389c78588e510c622cc7d58ecd0a3a14d47e58037093212748c884c70b2a0ca48c38e6a870b01bc71380d71bb10cde19b82848707004410f8284870344e414243798c7a00221bbc63b0509051638787ed085e04ac17b80912445032e0a280ca85cb0b94274436f9dba3f5c1258f4c80430104245802082eb1a4c0ba86b485ef010409341d183a20bda18bc4ad062d0bde7c482f7165a35fa17bc1df05ed070e01c808d0385018603092c086cf271c1e98b4d03b50d960168076848b027c1c882de843f410c10f87f716c60d948c4402b809600ac1228337015d0d961b2871300290d960258b631bf2253c89c802286c71d44111435d979a05021a3c3471bc23fac26a8fee868f0d1c6ef84d71fd90d1e2688346816f108405b4359807a114a1a2cd0f04aa340a19fc3f30a0906260338188866b0cd4728432782d605bc506425d84ba33120e8cf8903ba074218bcdc7227635fa148c547186e0a4464f4315803e478c4468110860f082400842f38572056a174c58d24d90a0e1418a7e85cf03141fd41978086065a117c43d045d0b961728e5b065e3ab2172c319062e38fa008c00505e5002e26c8011102e002a070c2d706da0fd407084d285c73cfc6d184d51e81030664f8165162100a606091b900510b7e0a38b2b07110a5e26c802d0017002c50d8071151d04a6021848a800b0b9c17190a50009020e0418129049e095c74740898112009213ac7e108b502ee14b8142800b0ba405d841323c6001205dc27505ce0b8c89c848517ae004c17486350c761d442bf915d05be027405784d9005a286c4cc40af817602bc12b824b1b550b7e31d87510fe60b8c89c861507290b2e2e185c1240d09d617182e905ce1cd478f86410762295c13a8ee100b1014602882cb00490a7e004829e854b14d40229200853f3f9418e8fcf1e1e45646ee42978ace15cc12e8cef102e33c2002c2e905ce0ea4002421180123b4a0c8c3ed03f2326a094c2970105044e8b08058800b0b8c17382df214a0014023805880af477c2474005800a44543bf8783138e0b9c17182df00ae009408982e90e9e1d4438083c920ba40341d0821108321ab41f2829d054a4404172400582521d4400282df05c618ec18384188253001416f82e305ce42941718059053e24a40c884a102522c3a183c3e5004906467d18fb304ae3ae2002c2df05c60b9c00280578e1e0fb40c887f6800b0b7c02b8013060e1c243a8874f16a618b417182e905ce0cfc09980050a0a25cc28390cd08c6170425d89db0fda149a002c00509b212ac0a18dce860f0b8c17387f723be06460c8847300b10b9600284ab05ca31ec664840b1931015e16f839d05d20b9c09480570892) (ReplayFast.packedGroup 6 0x446088813c830f0cc40c3427789aa01aa13ac4b900d509ce5d5806a84c318d4035425f876a0bea00ac015060d00ce00a803284bb005415840bd802a02f212bc0150521095600a832684a7005414140bb802a02ea005c0150015073e00a81ce8183005406040d5802a0352128c01509e5091e00a8a56847f005426c422b802a0da2114c0150995089600a836c843f005416b421d802a09ca081c015020503de00a80f683ef00540fb4143802a050a107c015085502d600a80b4841b00545204209802a291a103c01507f9080e00a8b9e8023005400841f9802a0ea20f9c01512c107be00a895e83db005458f41e7802a33120f2c01514f5077600a8c9a83af005459041c9802a33320e3c0151939071600a8a7c8387005466941bd802a29e20ddc015150106e600a8a7e8363005454141a9802a28320d2c0151931068600a8a6a833f005464f4199802a0eca0cbc0150895064600a8446831300546164183802a30da0bdc015147505d600a8b2682e700545924171802a2c8a0b6c0151621058600a8b2882bf00544f9415b802a0ec20acc01519b1054600a8cda829f0054651413b802a31f2070c015005e112c1a380e108b212c2089c0150759023e29c811d07e609b4089808f0a6a04e411f875a823b0fcc08980050c16183c08e412d94c61c52095c6c10715044e1f981130a7204ac136809104e904ae089860d0c12001408ec28100b5044e09585390a5e44e41b58617002a0fcc6998005004a18b4068811307ca10ac68f82571a29044e0048d60821719b404f80688213002452a40ef802a0a5a073c1610dda0bcc12040cb869e37e2063c0150fe61f840b584bf0e5e1fdc3b98df90cae193411d81470f16277c1a8844701f229f43ab86ad035a166c16684d91f5e2372035c0e7021629b407780c7021201ac065410b81de031c084802501be04b41ef801501be01ac5e183ad0831042600a8109018e039c0778b1306360e740858d4315ce1d14167410982c603ba063c11d01de2a3c0af8109029e031a073c0ef01ce047409d8a8f0226053e08e8013166504ee32084de823b03bc084802d018d044e0af80ee821305bc07740f3802a079c0fc81a881df005407780c702d629da077c01514ee004c0ae8b1c80d7350c3ed806b0aa5039e0b780c6819705b4063c015018e32ea064cbfd1a85031e0b48a8a812f12341364061839a0dfa02ec05d06e242941b89043000a00ac030805d06e2025c012904300120f941f182d9002a031a030c01506e20094821800907ca0f8c02e809700c205ec063d007172101860028371012e01840638681208600240128d291a4e38d419283191d2e3a543e187c50f821da442589c7209e17543ae85370e020f243f684bf0989031e1b88005008d0186821840d004a032406380608193009401b800904a2091c0648333018e3a42064c0370012094410680c790260f9a04bc371000a025c35e80c70309025e1b88005012e031e0a28047808e09b204bc05d030a1cc404b40a5802a031a050c0150559025e00a89170596130202ec05d012e1d0c00281b0812f06ec02e408b8266056a041c2b504d9017636880050eae017482e90df06261b44380877f06cd017600286d10eae020c02e87c50b822d340c240838f321e741e4405d800a1b443ab90250f921d74041904307d61c043bf813b06ce017425d858881070014368832b0ead020600a825d0ae606e203fc5dd02e500660d692170616007c00c807f042e099410c405983f646d40274055802a104a025c2f905d500ae01b804a802b00540848082802b1014045840500aa477c00a904317d200aa02ac1a1043e0152025c0590102012c76940818102486a02cc1d901023dfa02ad1df0029012e1298000802b012c23980970096101402d8015067a1fcc00487dd014208ec576847b259a016402a80248143012c202805b002a0cf41af8008812f020c202826d0117016c00a408388e6012a040c255060901f67e88f4904963b62035caed0a6e14c4065405b87d61f84035802500b642ac053870f067a44e4002800907ca0f8c0c88c9f194630b42b6871b01661d2c041406b8e1e09b2030c375101229a419a405d897e056202dc21f0e1e029c136833d00121fdc05280a107d618543f08147217a00941f18055022611ec08e4055861e0c8c1a48e82809f013c1698e64809f013c71e83191d55013e19785ba807b007c088888d02220aac4b3403b80260b7201bca3907ce204c0a29006801f021421282ec8003003c7b7806b06ee003c7b780011fc2153c01b8aed072e038c16192a51bb100de1bb80011fc2153c0078f6f011a453c0a7403383fa013a007c0011fc21d2c1bb4001801e00dc01980010e2e065a01bc0371bb2003c0de4033800209940078717006637643ac87ef000100ce00082651ede039c007c00f1bb200cc0718f6e801f00cc7b7806b0e2e0004007804b007a070c046812920be2f548a7929b085a03ba007c001007a018482f80330002016c1038fd900fa3c2c0308f6f00763cdc13b86df001e131c278805480b701f4785806100ba00cc7b7803b1e6e09dc36f8001007a003c02d84e3098e13c47ec80559f9619a40ba80550a3a04a203ec07d00010186019803b1e6e000401e8f6f001e389c04580611e1607b490281ef098e13c47ec8fcb0cd245b4482908708de))) (q (q (ReplayFast.packedGroup 6 0x2ac063404f8016009406f805d001210cc1a787f723be1e0c3bf81950696029c87f87f30c1a1af401184bf0d4a0492011c79d0146027c2fa81c12542006c1de80f5236a07ec0c88207009d00860058009069e1fdc3c1877f032a1af43ce87f30c1a0d2c05390ff23be10cc02e80df004a095c0108197004617d40e092a1003603d402c40238016037c02e8009069e477c01081970f5a0bbc40e8951121a0d2c0e18257014e079c04f87f70f060f44120877f032a1af487f877300d602d44ca8fed1e7e199480d402185de002c1a581c30012029c0f3834f0fee1e0c3bf81950d7a1fcc30683d10146027c3b9826708660ef41a9806b016a09742ed855121a223740e48839055e12fc1a187570abe08fc1668c208013002c1a582ef0012070c0b581c48013008c3f8800b0fe61bcc3b983eb05de009400481e7132a01ac08f8081039206e428780fd0bbe323a004c00900461fcc3f883eb00160d2c177806102ca401c01081ec80c31bcc3b98573132a01ac08f806102d60792030c5d90a1e282c647400980461fcc37987f10ee60fac012800907c6002c1a582ef00ba037c0cf81c70312053c0d286190ae62654035811f03ba143c499849a804700243f0800b00ba02a430a802507c60d2c1778147008203041c3805b0041002e00591df10261a04174845f07da02ec380868102721f848038395004613140a2806107ba17340088745078243f205dc00b23be204c34082e908be04e43f083ed0c52185c28c806985ee401a005c009001604840348d430e021f6c3f88681077e42ac00580c9073a0e6c1c78145004a0bbc84d81890102094431281cd05a20b940948e1480d3002c004806902420832034c00b00120f84147400b85de0c6c0058561069e099c034864d0c9e446c6c684770ebe1d5400280a70e7e097481e8f91051901a62b0834f0fe6029c1ec80ba80170bbc005834f0fee032c04f831b0fe61f7406a8195074601540a3823b03221ea43c585a500d10356065814701f2010406d831b041a0d3c3fb87f3014e050c3e9877304ce1e2401280d50c3a17742ce88d711ba22441f7883904a620a44a7816b01e2054402a81110f1e08ec05583f1100a119c38b813b0eae0c5416682ed06b6048c07540db82b205ac0dd400b869e1fdc3f987dd0fbe0c6c1cf867b032a04ac35082090606002c0428199045637143a98320819b0c5c0c681e103aa361205bc1b706ae0d8400b40af9852093c4738ff4813b37dc2688ff88137135c2678de9049e3692029c053044a087a025c5df0095021e08b819080a704fc14d821e808f49f46e740338d8604b2017c0470136021c417802f002207a40df8033013a014c2c38dc11f4a09dc7d4409b815e011c04d829d036902be0238087015e00bc04d8109008e021c0178091000a02dc14f86270b0e0bd409b806a815f011c00881f5037e088a04dc0b70136021c0238001015e093479e8009019a04f413940cd8012033406cc58700d503363a980e4813702dc04d80471b021d4c764833d01b600240528e008137021c76380b71b0200bc04d84d500d6161c10840b7810e011c3a8874f005d02760df81e903fa0272043c047023a0fcc043409d80a61062043c0450916110c04380af01ae0272043c047010e1d443a78506810f43341098047097a12e4270800506c622340048e2b1fae036c6ee4047808e021c10986350012296c01b4087810e09f2052c08d2272450400984850199021e02385370e9a021c052806b0b0e0362023c0b7008e35140718344816f021c6a34047808e000405b814b0416038c0b38047025209f407680a500d616040ec40b7808e09f493d852b016d052e6d882491b4104f679884d11e6504de6818d5309aa355205bd1d5012204dc05b4087827a44e48a08013090a021a09ec009100d036600481d91bba00ac06c81291c55042613787511a8604f408491410b0e004c077814b00d60a446b6410984de04f424287510e9600240848f0f1fce0cf40358295012215f40678e2a827b160c89c810900d502966d880a51ed9039679a84d51e6101de01782ed023a01dc02290c3201e1fda03bc02f05da047403b90cd21fe1fda03bc5ed0a12173438a802f094a128c2c682ed023a049c1c5900880a701dc029800901ca3772029c0770012088c1b980050ea21d2c18e8ddd1e1e00047f380530d26199409e82ed042e072c11c8c0b120a3cf40d981a305b60d047e284230611072e2638109023a249a09ec0010012377400882650c460842077d14106ca083a03bd1412272088c1b98005002618d4068806b027a249c10b81cf005a072c6a180ef00ee35b20e5d13906c6129a09ec00501a2088c0178a55027a1d443a5800104f2072c03984db0523389426a8e208397375c0e58d6c844700143a787530e920a440009141044636446ed8dd50db630046b6801301a1088e3a78d430ea6088c89c8005052e1b4c3fb806b218e01cc8a0801309b6034471184d11c410a5e31a80ee852300246ee80090ea603960728fd6851f0a3c5ff8cae851f205c40d8cb0850f00740468110850700c4009825484fb09f4141425584aa080c0b48a16850b375c06b8e24814b13547b4403180620292141cf6b01ca36c213ec0e901c6375209bc137008604e421d42799bb63f3426a8fda827b364478284d51e1100be282802f00d5) (ReplayFast.packedGroup 6 0x95203ec68700bf01140424051808a029c02f403b8a6a01145b1805e802f477c6fc81ea801b003418f4003801e00ec132800300663722001c0911b3e00ec00782ed000a370403e8dcd1afe0cc433a86dd2036021c4878913046e000c843906b044e2f041dc8dc3002e363c0e882890e92372a00bc01706c202dc32b805080fb00ec0078269001e00ec132807c803700f400d407d8122367c6bf807d1b8e3724332800f1b82406c8ef8913005a41ac1dd8633012636e2048c00f04b600ea03ec07d0121024e85e8d7480fb00ec3a9863a807737046d7803b0d5e01f46e280950126373c004846d006a350c88d81310ee61b0435e91412272004c04b81e502ba075a04bc4b3012e06a40de81bb02be24ac557924e812f179c0ae882702ea058482489370621025603e8dc50e9a00ea03ec0e91b5d00ee01d8daf01d2371201dc033012e00ec17080350d121d5c353807c8077025404882191b5e03746b5808d00ce00ea04ac0950121025e10d80cd05050256009803081270364048c0091b9d023e6e884d51f7102064c28081061a0ee41db8f2681130bf4016406b8c221fd201cc06b0059007601c92d1003a049a043c6710202061a040c3d5005b021c040816b0059021e043802d002605740b6408782d200b60d08087034200b40318a74810f05bc0404085814e096202ec05b04ea0172040c19f02d229ca03ec00f07d101ee007827a80ef003c0874015808a0052035c00f08b901a6007809e80c7003c18d4061898e17da02fc4c709510176280806a80b715f4035405989de01aa02bc4f100d50156270806a809f1b4c03540498d7e01aa023c6c900d5010e276806a807f17b4035403d801e029a01bc1d30676077c0c9402b801e113200fc5670441006e509834b001e09ac00f81130056284c49385ed0d16024c00784010036494a015c6090c161fd43be8146803f249c00f86d3217d007e0158a130d16007c0078401006e1fc43048a131142249c2f68093217e08640d686a9035e05fc08588e8806f249c3458a13001e10042f6802b003e1df485f8219035e0b7a015c00f04c9007e019803f003e428c34384a909ea04640159017006e16c4031863d00aa408c5ad800f05da1d64073826c806f00cc01f801f21461a1c5ad8146803f00ac01f80350efa403c3c285a1006e35dc0cc801f0112401c83b4037801e01ec12240358fee00ce007834e8057003c1358927005642fc03d877d142617b416f402b880e249c34590d51426024c80b800f0fea18241c5802b0d461d62015c5ed00be0912007c00f00561fcc3fb87df0fc211c404b402b8046296c007800900550046299926a801f003c0488011006614dc02b4033801e0044002811d047a0b02008c00f0122015c007809100d20f9a007c00f006e0044019804f0022003c01e803500862eac21240438e9e003c01b80430c6a084a021c02f00fa14140358c2904960d7201ac74f2086189c3178011012607fc0218129008e493401a806b124e1f6c3f0800501c100f60078037016600f402481ff008e01ac4938058809f00440078037009e00ce02d820103fe00cc0358a5b00920fcc02cc0af005d013e004804f09160024007803700220dbc717817903fe035c0a0404f801e00dc021836e801f1d4400740158a6a428a007c0050ea6477c6a187f7002a002431a913900260294077806b253a014c0cb800f1ade090c26a8e2c802b1fdc002801480933d247fe824f1fa100f641780b2806f00f401b806b00221584387811d000a14ec11e804900b500f601b806b0ae215d4011825d000a058c01e8b36809308040ff802f013604bc04e84d1049e3d1a01bc0370ac20044019805b0092013c02c80610a0216fc02e4061806e1584019805b0022012402785cd00bb001414040598da60042027c5bd0b8e0522024c08f006d00ce1f98032808f20bc19f4037800a00dc01ec1330c5a051c0208397024e05f414387db0fc2021a01bc63500a900ce00881ff04021412011c0130c7600cc011802d0092058c011c0230c6a280c2f5806b0026450401b803d02ba079201ed0d7119a23140ae819b038900de035815f02e20dec0eb40238c7600cc0099139004500ce6a1874301a5008e05e802d153100867cb8dbd09aa3e6200cc00902a2067c0dc814d0275003607180d71c2d002e00587850f061dfc01280df00ba003400c8433004200cc0c0875f0eae0a2c05391df0fe6065487f85890c1a008a019c02100320034005805d0efe1e0c05391df07a206540ce869b02360d0c145858880430064219800d0016017406f80250efe1e0c3c2800905da096c132805b21fe477c3f983d1032a18341ed8023010a008404c82828043006400682ed04e207e4005878500321e0c0068df90efe06543f9860d00361cec4a7803d00a90066006800b00ba002400ac47102ae0cf2006c00b0e020f6c3c183d30efe0f24387834f00ba00943c2800914b643fc8db803700221d143a8836f001a115c82e806b084a09748398575022a011a006c01103e2005403b803307ca0972005c0090fee0d3c52d8185006e1af40088745221207c404a40098016009406f805d05de0d2c004834f08661fdc13387830efe029c04f80a323be1fcc0ca83d121fe18343ce86bd0042008c079804f00aa0ffc138823b03220064042823f033a00342c4874b0abe)) (q (ReplayFast.packedGroup 6 0x2c01c8182801b4acc014800900460fc421e844102a21f64006400b804a008c00480630031000e011800b0012008c036800102b217a401a8773000a018c0a88025072643bc49783ef000600840028c850111000e011800902b2001401a877300c6054400085e9004a0e4c877892f11221e3c007806d02760064089810d0072000c0c1807300e21054101834d05da013c88940118012008c00a400d807a002401180050306079c0a8840f039100260b480018026005c004803d000a005c00085d7003606f42b98c6911e60fbc00e800d002240fc010c3f10475004601e8005002e00042eb801b037a15cc63488f3119600743c78033001e170c009800d007201540bd8773003e09fc0f283730206015c051805300860312004c16f0375000601e800f0026007400b800d02660014000801b037a06ec30d85730bc21e3c30f88f311ee232c48180090ee61e243c090ef0f720dcc11581030d5e00440bd801f02ee0794014818f00b1004608b82ed138e10f40d3822f0315002601e8017003606f430d8005002606ec2f085730c3e23cc1f78001003a0034016866d02ee01941cb843d02f5000600b816f007a004447b890311ea1aec47983ef1196008c00984cd0066003c012801d002e003400281bd03e607bc0e281bb0ae60afc3bb878f1146324410e82350b321ee40fb8b6101fe03ec08b84910002002446f81e50ffa200c5f880ad0fae1f5405884b4802300f40118013099a005c19c80050c3e15cc008401d8036018c0d8401b82de005e011800b002e008c55481b9001a478c5e1808914862aac16a82310049005e01e801700462aa454a81b9001a04cc00780631556006c0a38069047603e402081530076009c551804d0049006e01e802314ca018c5558aa90f220f0c54a800d000a00e40168a430ee6081454e803d00462a540068133000a051c03480f900820b9c28d81051545005e00681330b8a05540118017007e2a8c554801b004606e4006844100522aac03f8024803700f40118017007e2a8c5548a95001a04cc0028a6507861e440128c8922ad005e0068133028e008c03081b9001a04cc1cb85a5020e041401280170036007452182d500420f7c01640218046076200ecaa903720e341e5803714ca044c14c83df12f1006e01282ed003a00ba00bc023155206e4012838d142e24e40cc807500050056005806c801318a402e805b04ea011c024904d07ee0022009c023001500460b781bc801b008c02f816f02ca057a004d2b503b5001600482610026450431d8b63001e014400b80150ea61d4400282ed01a224e4142800d0022023a00ac00f014600248218b6304c200cc0158035002a29443ee87df226a097c3c588290cf64b44114801a802f002401591350fba00d400b8021001e028c8218b6304c229443c5882900f619ec9688228802f00840048261001e18ec0098939002e1d341358045019a00c2022c0092086066200bc00920862d8c00b802b006a446c55640178042003c00b801b8eae00241308939001e410c5b1803514a2066423e801b05c201aa00bc009013e280c2de8627006a005c23e4021801209845b1800f00a218ec00987530ea2096c00282ed127200d40158011001a005489a82e307760114010401d807a0072036c06d02e500be1f2802e80db00f400481e701720562035c2bb057208b4051808b0061019e0ae817280330ed400c402d902600b2032c3b501ed0166119802c80af2d7c0164055a04600b2029c8d1005901161da90bc80870c04016403b876a064201bc439005900a621a802c804f030c122400780520364003401b8552020a00ad1df005900468ef8d43032d00361f88d4300ee014a003c03704aa001c014805900ae010c00d8011001a044c17681ab0489003600d802900ae0164006805b05da037c1368215082e1d5a008c02900b2015c00d82ed0435001e00d8007001a0054343864f0022408c17d4011806e0bb412a400d8052016c02280110b1a001c00d80290086015c02a80590d0614cc3a88009008a004400680d10c5a0f5c131808d0266033c262806700ca107410a82930ed60df43d4815b048e3c047db8ec31e5a078c7b3400d80120032003c029000e016402b8027000a098c3ab402780120a8c15d800c800f006c0368005000e002401480570019001e00d80290086015c13690cd00b2001c01382bd042a091401b80c32299009e0468009058a019c1c880271eee39c47f88ff300d63b52003c007003600ec036c0050e8609b201dc03b07e20024002801b0052016413682c9058a027c866806707223c8c7498f571c963d44035c32f22e500ee1f8806a806f0024014805900ae006c01d803680d70ee4880802c807701ac00d80290086015c02a80590012001401d406b8052016402b801b00d6006c014804300ae015402c8cfb019a01e40df81f880d725d46a48d2703be33f201dc1bf0075017e4fe8163037100ee04c832d007635941fc8d10807701e490f402980a200a402f8687102500a6036803b014e02fc00d807d013e017c32782ff05f6011439b8081028e041403580288103184c09a802880db021c016803b00120214152805f01021944831806c810f00ec004875305da006c028805f0d0e24e480385a30142066404c8254810b00ec3a9800505da002400d805f0c9a1a1c05b8939006e) (q (ReplayFast.packedGroup 2 0x5641c985b30095001e0048023000200440ac8067007a00d43c3800f0146027c005862900060ef400691cb06aa001c1e24011801e028c04f800b0012008c3d6806d0266051c006c10505cd002e031803d0022009400480230392079c01a8773000200140a8801302b217a41c9878f0f7624bc465800d003e) (ReplayFast.packedGroup 1 0x205ac01e800300de002401181e7006a1dcc0008005004a001c0e1861d01fa2d1c35d89310026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31066 : (runProg 6 (evenMask 217) (s31066,get4 s31066 0) p31066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h76 h78 h81 h90 h94 h120 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3235,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,(R Z4936 u76 76),Z1028,Z1028⟩,⟨Z1580,Z5476,Z1580,Z1580⟩,⟨(R u45 Z2308 45),(R Z7073 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3553,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1157,(R Z5018 u76 76),Z1157,Z1157⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5671,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z7411,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3769,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1292,Z5247,Z1292,Z1292⟩,⟨Z1884,Z5992,Z1884,Z1884⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z7530 u128 128),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z905,Z4224,Z905,Z905⟩,⟨Z1420,(R Z5347 u90 90),Z1420,Z1420⟩,⟨Z2086,(R Z6784 u94 94),Z2086,Z2086⟩,⟨(R u126 Z2978 126),(R Z7688 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z4954 u76 76),Z1063,Z1063⟩,⟨Z1600,(R Z5510 u90 90),Z1600,Z1600⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7138 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3591,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1177,(R Z5041 u76 76),Z1177,Z1177⟩,⟨Z1769,Z5714,Z1769,Z1769⟩,⟨(R u113 Z2605 113),Z7431,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3825,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1317,Z5270,Z1317,Z1317⟩,⟨Z1964,Z6160,Z1964,Z1964⟩,⟨(R Z2810 u56 56),Z7576,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z959,Z4352,Z959,Z959⟩,⟨Z1444,Z5379,Z1444,Z1444⟩,⟨Z2195,(R Z6809 u94 94),Z2195,Z2195⟩,⟨(R u107 Z3037 107),(R Z7732 u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3432,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1094 u81 81),(R Z4973 u76 76),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1617,Z5559,Z1617,Z1617⟩,⟨(R u49 Z2491 49),Z7200,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z342,Z3656,Z342,Z342⟩,⟨Z1193,Z5203,Z1193,Z1193⟩,⟨(R u107 Z1828 107),Z5761,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2661 120),Z7451,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3875,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1362,Z5297,Z1362,Z1362⟩,⟨Z2017,Z6440,Z2017,Z2017⟩,⟨(R u120 Z2867 120),Z7607,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z990,Z4553,Z990,Z990⟩,⟨Z1489,(R Z5418 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2228 107),(R Z6839 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3082,(R Z7773 u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z4994 u76 76),Z1128,Z1128⟩,⟨(R u16 Z1633 16),(R Z5616 u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7255,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3715,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1229,Z5223,Z1229,Z1229⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4083 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1397,Z5326,Z1397,Z1397⟩,⟨Z2049,(R (R Z6600 u94 94) u128 128),Z2049,Z2049⟩,⟨Z2893,(R Z7643 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z1006,Z4700,Z1006,Z1006⟩,⟨Z1521,Z5448,Z1521,Z1521⟩,⟨(R u43 Z2248 43),Z6857,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7791 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3255,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,(R Z4940 u76 76),Z1032,Z1032⟩,⟨Z1584,Z5485,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z7095,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z194,Z3563,Z194,Z194⟩,⟨Z1161,(R Z5023 u76 76),Z1161,Z1161⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5688,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z7417,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3795,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5252,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7534 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z921,Z4244,Z921,Z921⟩,⟨Z1424,Z5353,Z1424,Z1424⟩,⟨(R Z2097 u72 72),Z6790,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u126 Z2989 126),(R Z7696 u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3326,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1068,(R Z4958 u76 76),Z1068,Z1068⟩,⟨Z1604,Z5522,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7142 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3608,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1181,(R Z5048 u76 76),Z1181,Z1181⟩,⟨Z1779,Z5729,Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z7435 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z589,Z3847,Z589,Z589⟩,⟨Z1321,Z5276,Z1321,Z1321⟩,⟨Z1970,Z6304,Z1970,Z1970⟩,⟨(R u120 Z2816 120),(R Z7588 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z969,(R Z4428 u90 90),Z969,Z969⟩,⟨(R (R Z1460 u76 76) u90 90),Z5385,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R Z2202 u110 110),Z6813,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3045 107),(R Z7736 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R (R Z4979 u76 76) u90 90),Z1099,Z1099⟩,⟨Z1621,Z5572,Z1621,Z1621⟩,⟨(R u49 Z2499 49),(R Z7218 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z346,Z3675,Z346,Z346⟩,⟨Z1198,(R Z5209 u90 90),Z1198,Z1198⟩,⟨Z1840,Z5767,Z1840,Z1840⟩,⟨(R u120 Z2666 120),(R Z7455 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z724,Z3883,Z724,Z724⟩,⟨Z1377,Z5304,Z1377,Z1377⟩,⟨Z2022,Z6474,Z2022,Z2022⟩,⟨(R u120 Z2873 120),Z7618,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z994,Z4564,Z994,Z994⟩,⟨Z1504,Z5424,Z1504,Z1504⟩,⟨(R u107 Z2233 107),Z6844,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u128 128),(R Z7777 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1137 70),(R Z5001 u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1638,(R Z5633 u90 90),Z1638,Z1638⟩,⟨(R u49 Z2525 49),(R Z7259 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3721,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u120 Z1236 120),Z5230,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1870,Z5823,Z1870,Z1870⟩,⟨(R u113 Z2718 113),(R Z7488 u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4088 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1407,Z5330,Z1407,Z1407⟩,⟨Z2054,Z6735,Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z7653 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1016,(R Z4922 u76 76),Z1016,Z1016⟩,⟨(R Z1541 u62 62),Z5454,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2252 43),Z6865,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3150 109),(R (R Z7796 u94 94) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3262 u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1036,(R Z4944 u76 76),Z1036,Z1036⟩,⟨Z1588,Z5491,Z1588,Z1588⟩,⟨(R u109 Z2325 109),Z7107,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3572,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1165,(R Z5029 u76 76),Z1165,Z1165⟩,⟨Z1731,Z5697,Z1731,Z1731⟩,⟨(R u49 Z2578 49),Z7421,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3811,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1309,Z5258,Z1309,Z1309⟩,⟨(R u45 Z1898 45),(R Z6026 u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7545 u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4276,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1428,Z5363,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7702 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z4963 u76 76),Z1076,Z1076⟩,⟨Z1608,Z5541,Z1608,Z1608⟩,⟨(R u16 Z2455 16),Z7163,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 Z307 8),Z3632,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1185,Z5194,Z1185,Z1185⟩,⟨Z1784,Z5746,Z1784,Z1784⟩,⟨Z2648,Z7441,Z2648,Z2648⟩⟩,⟨⟨(R u45 Z638 45),Z3859,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1325,Z5282,Z1325,Z1325⟩,⟨(R u70 Z1979 70),Z6332,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2820 120),(R Z7598 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z980,Z4488,Z980,Z980⟩,⟨(R Z1464 u76 76),Z5392,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2211 43),(R Z6820 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3063,(R (R Z7740 u94 94) u128 128),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1106,(R (R Z4983 u76 76) u90 90),Z1106,Z1106⟩,⟨Z1625,(R Z5587 u90 90),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7229 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3684,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1204 8),Z5213,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1850,Z5773,Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R Z7459 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z767,Z3888,Z767,Z767⟩,⟨Z1388,Z5315,Z1388,Z1388⟩,⟨Z2035,Z6552,Z2035,Z2035⟩,⟨(R u120 Z2882 120),(R Z7626 u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z998,Z4588,Z998,Z998⟩,⟨Z1509,Z5430,Z1509,Z1509⟩,⟨(R u107 Z2239 107),(R Z6848 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3104 u128 128),(R Z7782 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3521,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1149,(R Z5006 u76 76),Z1149,Z1149⟩,⟨(R u16 Z1642 16),(R Z5651 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2529 49),(R Z7271 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1245 120),(R Z5237 u90 90),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1876,Z5846,Z1876,Z1876⟩,⟨(R u113 Z2726 113),Z7502,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4112 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1411,Z5335,Z1411,Z1411⟩,⟨(R u8 Z2062 8),Z6742,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2942,(R Z7657 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z1020,(R Z4926 u76 76),Z1020,Z1020⟩,⟨Z1572,Z5464,Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z6871,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R Z7811 u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,(R Z4949 u76 76),Z1040,Z1040⟩,⟨Z1592,Z5500,Z1592,Z1592⟩,⟨(R u45 Z2330 45),Z7125,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R Z5035 u76 76),Z1172,Z1172⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z7425 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3818,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1313,Z5263,Z1313,Z1313⟩,⟨(R u109 Z1931 109),(R Z6134 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2801,(R Z7569 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z936,Z4336,Z936,Z936⟩,⟨Z1432,Z5374,Z1432,Z1432⟩,⟨Z2176,Z6803,Z2176,Z2176⟩,⟨(R u107 Z3028 107),Z7707,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3395,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1089 u81 81),(R Z4968 u76 76),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1612,Z5548,Z1612,Z1612⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),Z7192,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z320,Z3641,Z320,Z320⟩,⟨Z1189,Z5199,Z1189,Z1189⟩,⟨(R u107 Z1815 107),Z5755,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u56 56),Z7445,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3863,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1330,Z5289,Z1330,Z1330⟩,⟨(R u70 Z1988 70),(R Z6368 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2828,(R Z7602 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z985 u81 81),Z4532,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1468,Z5405,Z1468,Z1468⟩,⟨(R u43 Z2224 43),Z6829,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3073,(R Z7769 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,(R (R Z4990 u76 76) u90 90),Z1122,Z1122⟩,⟨Z1629,(R Z5598 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2513 113),Z7241,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3708,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),Z5217,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1858,Z5780,Z1858,Z1858⟩,⟨Z2681,Z7474,Z2681,Z2681⟩⟩,⟨⟨(R Z775 u80 80),(R Z4064 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,⟨Z2044,(R Z6588 u94 94),Z2044,Z2044⟩,⟨(R u120 Z2889 120),Z7633,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z1002,Z4656,Z1002,Z1002⟩,⟨(R Z1515 u94 94),(R Z5434 u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6852 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),(R Z7787 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z165,Z3545,Z165,Z165⟩,⟨Z1153,(R Z5013 u76 76),Z1153,Z1153⟩,⟨Z1647,Z5662,Z1647,Z1647⟩,⟨(R u113 Z2549 113),(R Z7402 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨Z1275,(R Z5241 u90 90),Z1275,Z1275⟩,⟨Z1880,Z5970,Z1880,Z1880⟩,⟨(R Z2757 u56 56),Z7520,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z883,Z4200,Z883,Z883⟩,⟨Z1416,(R Z5342 u90 90),Z1416,Z1416⟩,⟨Z2077,Z6779,Z2077,Z2077⟩,⟨(R Z2968 u62 62),(R Z7672 u128 128),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z1024,(R Z4930 u76 76),Z1024,Z1024⟩,⟨Z1576,Z5468,Z1576,Z1576⟩,⟨(R u45 Z2297 45),Z6875,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z7823,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R Z4937 u76 76),Z1029,Z1029⟩,⟨Z1581,Z5478,Z1581,Z1581⟩,⟨(R u45 Z2309 45),Z7078,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3555,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1158,(R Z5020 u76 76),Z1158,Z1158⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5677,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z7412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3773,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1293,Z5248,Z1293,Z1293⟩,⟨Z1885,(R Z5994 u94 94),Z1885,Z1885⟩,⟨(R u120 Z2763 120),(R Z7531 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z906,Z4228,Z906,Z906⟩,⟨Z1421,(R Z5349 u90 90),Z1421,Z1421⟩,⟨(R u120 Z2087 120),Z6787,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u126 Z2983 126),Z7692,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z4955 u76 76),Z1064,Z1064⟩,⟨Z1601,(R Z5511 u90 90),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7139 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3598,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1178,(R Z5042 u76 76),Z1178,Z1178⟩,⟨Z1771,Z5716,Z1771,Z1771⟩,⟨(R u113 Z2612 113),Z7432,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3830,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1318,Z5271,Z1318,Z1318⟩,⟨(R Z1965 u6 6),Z6191,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2811 u56 56),(R Z7577 u128 128),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z960,Z4384,Z960,Z960⟩,⟨Z1446,Z5381,Z1446,Z1446⟩,⟨Z2196,Z6810,Z2196,Z2196⟩,⟨(R u107 Z3041 107),(R Z7733 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3433,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1095,(R Z4974 u76 76),Z1095,Z1095⟩,⟨Z1618,Z5561,Z1618,Z1618⟩,⟨(R u49 Z2492 49),(R Z7201 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3671,Z343,Z343⟩,⟨Z1194,Z5205,Z1194,Z1194⟩,⟨(R u107 Z1830 107),Z5762,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,(R Z7452 u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u109 Z664 109),Z3880,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1365,Z5298,Z1365,Z1365⟩,⟨Z2018,Z6449,Z2018,Z2018⟩,⟨(R u120 Z2869 120),(R Z7611 u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z991,Z4555,Z991,Z991⟩,⟨Z1490,Z5421,Z1490,Z1490⟩,⟨(R u107 Z2229 107),Z6840,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3093,(R Z7774 u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1131 70),(R Z4996 u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1634,(R Z5620 u90 90),Z1634,Z1634⟩,⟨Z2522,(R Z7256 u128 128),Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3716,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u120 Z1231 120),Z5224,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R Z7482 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4084 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1400,(R Z5327 u90 90),Z1400,Z1400⟩,⟨Z2050,Z6620,Z2050,Z2050⟩,⟨(R u49 Z2902 49),Z7647,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1007,Z4708,Z1007,Z1007⟩,⟨Z1524,Z5449,Z1524,Z1524⟩,⟨(R u43 Z2249 43),Z6858,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R Z7792 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1033,(R Z4941 u76 76),Z1033,Z1033⟩,⟨Z1585,Z5487,Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R Z7098 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3564,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1162,(R Z5024 u76 76),Z1162,Z1162⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5690,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z7418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3799,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5253,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z1889,Z6010,Z1889,Z1889⟩,⟨(R u120 Z2772 120),(R Z7535 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z922,Z4252,Z922,Z922⟩,⟨Z1425,Z5358,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6792 u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2996 u90 90),(R Z7697 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z1070,(R Z4959 u76 76),Z1070,Z1070⟩,⟨Z1605,Z5527,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7144 u94 94) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1182,(R Z5050 u76 76),Z1182,Z1182⟩,⟨Z1780,Z5733,Z1780,Z1780⟩,⟨(R u113 Z2617 113),Z7436,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z618,Z3848,Z618,Z618⟩,⟨Z1322,Z5277,Z1322,Z1322⟩,⟨(R u70 Z1973 70),Z6312,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2817 120),Z7593,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z970,(R Z4432 u90 90),Z970,Z970⟩,⟨(R Z1461 u90 90),Z5387,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R Z2203 u110 110),Z6814,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3047,(R Z7737 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R Z4980 u76 76) u90 90),Z1100,Z1100⟩,⟨Z1622,Z5578,Z1622,Z1622⟩,⟨(R u49 Z2505 49),(R Z7226 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3680,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1199,Z5210,Z1199,Z1199⟩,⟨Z1841,Z5768,Z1841,Z1841⟩,⟨(R u120 Z2667 120),(R Z7456 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3884,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1383,Z5306,Z1383,Z1383⟩,⟨Z2026,Z6476,Z2026,Z2026⟩,⟨(R u120 Z2876 120),Z7619,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z995,Z4568,Z995,Z995⟩,⟨Z1505,Z5425,Z1505,Z1505⟩,⟨(R u107 Z2234 107),Z6845,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3100 u128 128),(R Z7778 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1140 70),(R Z5002 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1639 16),(R Z5638 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2526 49),(R Z7261 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3722,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1238,Z5234,Z1238,Z1238⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4092 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1408,Z5331,Z1408,Z1408⟩,⟨(R u8 Z2056 8),Z6738,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u113 Z2930 113),(R Z7654 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1017,(R Z4923 u76 76),Z1017,Z1017⟩,⟨(R (R Z1543 u14 14) u62 62),Z5455,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2269 107),(R Z6868 u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),Z7797,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R Z4945 u76 76),Z1037,Z1037⟩,⟨Z1589,Z5494,Z1589,Z1589⟩,⟨(R u109 Z2326 109),(R Z7109 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3574,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1166,(R Z5030 u76 76),Z1166,Z1166⟩,⟨Z1742,Z5699,Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R Z7422 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3813,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1310,Z5259,Z1310,Z1310⟩,⟨(R u45 Z1899 45),(R Z6028 u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2777 126),Z7558,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z932 u81 81),Z4288,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1429,Z5368,Z1429,Z1429⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6800,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7703 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z4965 u76 76),Z1077,Z1077⟩,⟨Z1609,Z5543,Z1609,Z1609⟩,⟨Z2456,Z7189,Z2456,Z2456⟩⟩,⟨⟨(R u8 Z308 8),Z3633,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1186,(R Z5195 u90 90),Z1186,Z1186⟩,⟨(R u43 Z1789 43),Z5751,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),Z7442,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3860,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1326,Z5284,Z1326,Z1326⟩,⟨Z1981,Z6336,Z1981,Z1981⟩,⟨(R u120 Z2821 120),(R Z7599 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z982,Z4496,Z982,Z982⟩,⟨(R (R Z1465 u76 76) u90 90),Z5396,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2214 43),Z6823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3065,Z7744,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z4985 u76 76) u90 90),Z1108,Z1108⟩,⟨Z1626,(R Z5588 u90 90),Z1626,Z1626⟩,⟨(R u113 Z2509 113),Z7238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3686,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u8 Z1207 8),Z5214,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1851,Z5774,Z1851,Z1851⟩,⟨(R u120 Z2673 120),(R (R Z7460 u94 94) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3892,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1389,Z5316,Z1389,Z1389⟩,⟨Z2038,(R Z6574 u94 94),Z2038,Z2038⟩,⟨(R u120 Z2885 120),Z7627,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z999,Z4612,Z999,Z999⟩,⟨Z1510,(R Z5431 u90 90),Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6849 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R Z7783 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3522,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1150,(R Z5007 u76 76),Z1150,Z1150⟩,⟨Z1643,Z5653,Z1643,Z1643⟩,⟨(R u49 Z2530 49),Z7398,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1248 u72 72),(R Z5238 u90 90),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1877,Z5854,Z1877,Z1877⟩,⟨Z2734,(R Z7503 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4120 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1413,Z5337,Z1413,Z1413⟩,⟨(R u8 Z2064 8),(R Z6747 u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2946,(R Z7658 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1021,(R Z4927 u76 76),Z1021,Z1021⟩,⟨Z1573,Z5465,Z1573,Z1573⟩,⟨(R u107 Z2274 107),Z6872,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R Z7816 u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,(R Z4951 u76 76),Z1041,Z1041⟩,⟨Z1593,Z5502,Z1593,Z1593⟩,⟨(R u45 Z2331 45),(R Z7128 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3581,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1173,(R Z5036 u76 76),Z1173,Z1173⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z7428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3820,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1314,Z5267,Z1314,Z1314⟩,⟨Z1939,(R Z6136 u94 94),Z1939,Z1939⟩,⟨Z2807,Z7572,Z2807,Z2807⟩⟩,⟨⟨Z941,Z4344,Z941,Z941⟩,⟨Z1433,Z5375,Z1433,Z1433⟩,⟨Z2177,(R Z6805 u128 128),Z2177,Z2177⟩,⟨(R u107 Z3031 107),(R Z7711 u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u81 81),(R Z4969 u76 76),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1613,Z5550,Z1613,Z1613⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z7193 u94 94),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z326,Z3652,Z326,Z326⟩,⟨Z1190,Z5200,Z1190,Z1190⟩,⟨(R u107 Z1818 107),Z5756,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u56 56),Z7448,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),Z3864,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1331,Z5291,Z1331,Z1331⟩,⟨(R Z1990 u110 110),Z6404,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2831,(R Z7603 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z986 u81 81),Z4536,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1471,Z5409,Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R Z6830 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3075,(R Z7770 u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u70 Z1124 70),(R Z4991 u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1630,(R Z5603 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2515 113),Z7242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3710,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),Z5219,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7475,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z776,(R Z4068 u76 76),Z776,Z776⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2046,(R (R Z6597 u94 94) u128 128),Z2046,Z2046⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7634 u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z1003,Z4664,Z1003,Z1003⟩,⟨(R Z1516 u94 94),(R Z5438 u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6853 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7788 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z177,Z3546,Z177,Z177⟩,⟨Z1154,(R Z5014 u76 76),Z1154,Z1154⟩,⟨Z1656,Z5664,Z1656,Z1656⟩,⟨(R u113 Z2550 113),Z7406,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z469,Z3763,Z469,Z469⟩,⟨Z1276,(R Z5242 u90 90),Z1276,Z1276⟩,⟨Z1881,Z5972,Z1881,Z1881⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7522 u94 94),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z894,Z4212,Z894,Z894⟩,⟨Z1417,(R Z5343 u90 90),Z1417,Z1417⟩,⟨(R u120 Z2078 120),Z6780,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2971 u62 62),Z7678,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z1025,(R Z4931 u76 76),Z1025,Z1025⟩,⟨Z1577,Z5470,Z1577,Z1577⟩,⟨(R u45 Z2300 45),(R Z6877 u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3220,(R Z7826 u128 128),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,(R Z4938 u76 76),Z1030,Z1030⟩,⟨Z1582,Z5480,Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z7086 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3557,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1159,(R Z5021 u76 76),Z1159,Z1159⟩,⟨(R (R Z1676 u80 80) u128 128),Z5682,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),Z7413,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3793,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5249,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1886,(R Z5996 u94 94),Z1886,Z1886⟩,⟨(R u120 Z2764 120),(R Z7532 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z907,Z4232,Z907,Z907⟩,⟨Z1422,(R Z5351 u90 90),Z1422,Z1422⟩,⟨(R u120 Z2089 120),Z6788,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u126 Z2984 126),Z7694,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R Z4956 u76 76),Z1065,Z1065⟩,⟨Z1602,(R Z5516 u90 90),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7140 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3599,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1179,(R Z5044 u76 76),Z1179,Z1179⟩,⟨Z1772,Z5722,Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7433 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z579,Z3835,Z579,Z579⟩,⟨Z1319,Z5272,Z1319,Z1319⟩,⟨(R Z1967 u6 6),Z6300,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2812 u56 56),(R Z7579 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z962,Z4396,Z962,Z962⟩,⟨Z1448,Z5382,Z1448,Z1448⟩,⟨Z2197,Z6811,Z2197,Z2197⟩,⟨(R u107 Z3042 107),(R Z7734 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1096,(R Z4976 u76 76),Z1096,Z1096⟩,⟨Z1619,Z5567,Z1619,Z1619⟩,⟨(R u49 Z2495 49),Z7215,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z344,Z3672,Z344,Z344⟩,⟨Z1196,Z5207,Z1196,Z1196⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨Z2664,(R Z7453 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3881,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1371,Z5300,Z1371,Z1371⟩,⟨Z2020,(R Z6458 u94 94),Z2020,Z2020⟩,⟨(R u120 Z2870 120),Z7612,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z992,Z4556,Z992,Z992⟩,⟨Z1492,Z5422,Z1492,Z1492⟩,⟨(R u107 Z2230 107),Z6842,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3094,(R (R Z7775 u94 94) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1133 70),(R Z4997 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1636,(R Z5622 u90 90),Z1636,Z1636⟩,⟨(R u49 Z2523 49),(R Z7257 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3718,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1232,Z5225,Z1232,Z1232⟩,⟨Z1867,Z5808,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z7483,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4085 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1403,Z5328,Z1403,Z1403⟩,⟨Z2051,(R Z6686 u128 128),Z2051,Z2051⟩,⟨Z2916,Z7648,Z2916,Z2916⟩⟩,⟨⟨Z1008,Z4728,Z1008,Z1008⟩,⟨Z1530,Z5451,Z1530,Z1530⟩,⟨(R u43 Z2250 43),Z6863,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),(R (R Z7793 u94 94) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3260 u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1034,(R Z4942 u76 76),Z1034,Z1034⟩,⟨Z1586,Z5488,Z1586,Z1586⟩,⟨(R u109 Z2323 109),Z7102,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3569,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1163,(R Z5026 u76 76),Z1163,Z1163⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5693,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z7419,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z3800,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1306 u81 81),Z5255,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨(R u120 Z2773 120),(R Z7536 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z925,Z4256,Z925,Z925⟩,⟨Z1426,Z5360,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7699 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1071,(R Z4960 u76 76),Z1071,Z1071⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7145,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u8 Z304 8),Z3614,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1183,(R Z5055 u76 76),Z1183,Z1183⟩,⟨Z1781,Z5738,Z1781,Z1781⟩,⟨Z2626,Z7438,Z2626,Z2626⟩⟩,⟨⟨(R u45 Z634 45),Z3854,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1323,Z5279,Z1323,Z1323⟩,⟨Z1975,(R Z6316 u94 94),Z1975,Z1975⟩,⟨(R u120 Z2818 120),(R Z7596 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z971,(R Z4444 u90 90),Z971,Z971⟩,⟨(R (R Z1462 u76 76) u90 90),Z5389,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R Z2204 u110 110),Z6815,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3052,(R Z7738 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨Z1102,(R (R Z4981 u76 76) u90 90),Z1102,Z1102⟩,⟨Z1623,Z5580,Z1623,Z1623⟩,⟨(R u113 Z2506 113),Z7227,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3682,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z1847,Z5769,Z1847,Z1847⟩,⟨Z2670,(R Z7457 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z750,Z3885,Z750,Z750⟩,⟨Z1385,Z5311,Z1385,Z1385⟩,⟨Z2029,Z6480,Z2029,Z2029⟩,⟨(R u120 Z2878 120),(R Z7622 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z996,Z4572,Z996,Z996⟩,⟨Z1506,Z5426,Z1506,Z1506⟩,⟨(R u107 Z2235 107),Z6846,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3101 u128 128),(R Z7779 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u94 94),(R Z5003 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1640,(R Z5644 u90 90),Z1640,Z1640⟩,⟨(R u49 Z2527 49),(R Z7263 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨(R u120 Z1240 120),(R Z5235 u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1874,Z5829,Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R Z7492 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4096 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1409,Z5332,Z1409,Z1409⟩,⟨(R u8 Z2058 8),(R Z6739 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2934 113),(R Z7655 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1018,(R (R Z4924 u76 76) u90 90),Z1018,Z1018⟩,⟨(R (R Z1544 u14 14) u62 62),Z5459,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u107 Z2270 107),Z6869,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3189 126),Z7798,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z4946 u76 76),Z1038,Z1038⟩,⟨Z1590,Z5496,Z1590,Z1590⟩,⟨(R u109 Z2327 109),Z7112,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3575,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨Z1748,Z5701,Z1748,Z1748⟩,⟨(R u49 Z2588 49),Z7423,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3816,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1311,Z5260,Z1311,Z1311⟩,⟨(R u109 Z1918 109),Z6112,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2778 126),(R Z7560 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z4296,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1430,Z5372,Z1430,Z1430⟩,⟨Z2155,Z6801,Z2155,Z2155⟩,⟨(R u43 Z3015 43),(R (R Z7704 u94 94) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z4966 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1610,Z5544,Z1610,Z1610⟩,⟨(R (R Z2482 u110 110) u128 128),Z7190,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),Z3635,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1187,Z5197,Z1187,Z1187⟩,⟨(R u43 Z1801 43),Z5753,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2651 u56 56),(R Z7443 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3861,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1327,Z5286,Z1327,Z1327⟩,⟨(R u70 Z1982 70),(R Z6346 u128 128),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2822 120),(R Z7600 u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z983 u81 81),Z4516,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1466,Z5398,Z1466,Z1466⟩,⟨(R u43 Z2222 43),Z6824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,(R Z7753 u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R (R Z4986 u76 76) u90 90),Z1110,Z1110⟩,⟨Z1627,(R Z5593 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z7239 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z352,Z3688,Z352,Z352⟩,⟨(R u8 Z1209 8),Z5215,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨Z2674,(R Z7467 u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z773 u80 80),(R Z4056 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1390,Z5317,Z1390,Z1390⟩,⟨Z2041,(R Z6582 u94 94),Z2041,Z2041⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7629 u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z1000,Z4632,Z1000,Z1000⟩,⟨(R Z1513 u94 94),(R Z5432 u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6850 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3117 45),(R Z7784 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3525,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1151,(R Z5011 u76 76),Z1151,Z1151⟩,⟨(R u16 Z1644 16),Z5657,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2531 49),Z7399,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z5239 u90 90),Z1255,Z1255⟩,⟨Z1878,Z5856,Z1878,Z1878⟩,⟨(R (R Z2755 u56 56) u62 62),Z7507,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4192,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1414,Z5339,Z1414,Z1414⟩,⟨(R u8 Z2067 8),Z6754,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2960,(R (R Z7659 u94 94) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z1022,(R Z4928 u76 76),Z1022,Z1022⟩,⟨Z1574,Z5466,Z1574,Z1574⟩,⟨(R u107 Z2276 107),(R Z6873 u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7819,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3290 u56 56) u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z4952 u76 76),Z1042,Z1042⟩,⟨Z1594,Z5507,Z1594,Z1594⟩,⟨(R u45 Z2334 45),Z7134,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3582,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1175,(R Z5037 u76 76),Z1175,Z1175⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7429,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z567,Z3821,Z567,Z567⟩,⟨Z1315,Z5268,Z1315,Z1315⟩,⟨Z1943,Z6140,Z1943,Z1943⟩,⟨(R Z2808 u56 56),Z7573,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z957,Z4349,Z957,Z957⟩,⟨Z1434,Z5376,Z1434,Z1434⟩,⟨Z2178,Z6806,Z2178,Z2178⟩,⟨(R u107 Z3033 107),Z7725,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),(R Z4971 u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1615,Z5552,Z1615,Z1615⟩,⟨(R (R Z2486 u80 80) u128 128),Z7194,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z340,Z3653,Z340,Z340⟩,⟨Z1191,Z5201,Z1191,Z1191⟩,⟨(R u107 Z1819 107),Z5758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2659 120),Z7449,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3866,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1360,Z5292,Z1360,Z1360⟩,⟨Z1996,(R Z6416 u94 94),Z1996,Z1996⟩,⟨Z2832,(R (R Z7604 u94 94) u128 128),Z2832,Z2832⟩⟩,⟨⟨(R Z988 u81 81),Z4544,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1477,Z5411,Z1477,Z1477⟩,⟨(R u107 Z2226 107),Z6831,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,(R Z7771 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R Z4992 u76 76),Z1125,Z1125⟩,⟨(R u16 Z1631 16),(R Z5612 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2516 113),(R Z7247 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3712,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1218 8),Z5221,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R Z7478 u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4080 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨Z2047,(R (R Z6598 u94 94) u128 128),Z2047,Z2047⟩,⟨(R (R u120 Z2891 120) u128 128),Z7637,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z1004,Z4672,Z1004,Z1004⟩,⟨(R Z1517 u94 94),(R Z5440 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z6855 u94 94) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7789 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3547,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1155,(R Z5015 u76 76),Z1155,Z1155⟩,⟨(R (R Z1672 u80 80) u94 94),Z5667,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),Z7408,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z475,Z3765,Z475,Z475⟩,⟨Z1278,(R Z5244 u90 90),Z1278,Z1278⟩,⟨Z1882,Z5982,Z1882,Z1882⟩,⟨(R Z2759 u62 62),Z7526,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z898,Z4216,Z898,Z898⟩,⟨Z1418,(R Z5344 u90 90),Z1418,Z1418⟩,⟨(R u120 Z2081 120),Z6781,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2972 u62 62),Z7683,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z1026,(R Z4932 u76 76),Z1026,Z1026⟩,⟨Z1578,Z5473,Z1578,Z1578⟩,⟨(R u45 Z2303 45),Z7069,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3232,Z7833,Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3252,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1031,(R (R Z4939 u76 76) u90 90),Z1031,Z1031⟩,⟨Z1583,Z5483,Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z7092,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3559,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1160,(R Z5022 u76 76),Z1160,Z1160⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5684,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3794,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5250,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1887,Z6006,Z1887,Z1887⟩,⟨(R u126 Z2769 126),(R Z7533 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z908,Z4236,Z908,Z908⟩,⟨Z1423,Z5352,Z1423,Z1423⟩,⟨(R u120 Z2092 120),Z6789,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2986,Z7695,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,(R Z4957 u76 76),Z1067,Z1067⟩,⟨Z1603,Z5521,Z1603,Z1603⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7141 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3601,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1180,(R Z5046 u76 76),Z1180,Z1180⟩,⟨Z1778,Z5727,Z1778,Z1778⟩,⟨(R u113 Z2614 113),Z7434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3843,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1320,Z5274,Z1320,Z1320⟩,⟨(R Z1969 u6 6),Z6302,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2815 120),(R Z7587 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z967,Z4404,Z967,Z967⟩,⟨Z1457,Z5383,Z1457,Z1457⟩,⟨Z2201,Z6812,Z2201,Z2201⟩,⟨(R u107 Z3044 107),(R Z7735 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1097,(R Z4978 u76 76),Z1097,Z1097⟩,⟨Z1620,Z5571,Z1620,Z1620⟩,⟨(R u49 Z2496 49),Z7216,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z345,Z3674,Z345,Z345⟩,⟨Z1197,Z5208,Z1197,Z1197⟩,⟨Z1837,Z5765,Z1837,Z1837⟩,⟨(R u120 Z2665 120),(R Z7454 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z3882,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1374,Z5302,Z1374,Z1374⟩,⟨Z2021,(R Z6460 u94 94),Z2021,Z2021⟩,⟨(R u120 Z2872 120),Z7613,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z993,Z4560,Z993,Z993⟩,⟨Z1503,Z5423,Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z6843,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3098,(R Z7776 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R Z4999 u76 76),Z1134,Z1134⟩,⟨(R u16 Z1637 16),(R Z5627 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2524 49),(R Z7258 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3719,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u120 Z1234 120),Z5226,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1869,Z5810,Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z7485 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4087 u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1404,Z5329,Z1404,Z1404⟩,⟨(R u8 Z2053 8),(R Z6688 u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2921 113),(R Z7651 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1009,(R Z4921 u76 76),Z1009,Z1009⟩,⟨(R Z1540 u14 14),Z5453,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u43 Z2251 43),Z6864,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3147 109),(R (R Z7795 u94 94) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1035,(R Z4943 u76 76),Z1035,Z1035⟩,⟨Z1587,Z5489,Z1587,Z1587⟩,⟨(R u109 Z2324 109),Z7103,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3570,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1164,(R Z5028 u76 76),Z1164,Z1164⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5695,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z7420,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3810,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1308,Z5257,Z1308,Z1308⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z7538 u94 94) u128 128),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z4263 u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1427,Z5362,Z1427,Z1427⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6796,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7701 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z4961 u76 76),Z1072,Z1072⟩,⟨Z1607,Z5537,Z1607,Z1607⟩,⟨Z2435,(R Z7162 u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z305 8),Z3620,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1184,Z5193,Z1184,Z1184⟩,⟨Z1782,Z5744,Z1782,Z1782⟩,⟨Z2628,Z7440,Z2628,Z2628⟩⟩,⟨⟨(R u45 Z637 45),Z3858,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1324,Z5280,Z1324,Z1324⟩,⟨(R u70 Z1976 70),Z6330,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2819 120),(R Z7597 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z972,(R Z4452 u90 90),Z972,Z972⟩,⟨(R (R Z1463 u76 76) u90 90),Z5390,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R Z2206 u110 110),Z6819,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3057,(R Z7739 u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,(R (R Z4982 u76 76) u90 90),Z1104,Z1104⟩,⟨Z1624,Z5585,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z7228,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3683,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1203,Z5212,Z1203,Z1203⟩,⟨Z1849,Z5771,Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R Z7458 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨Z1387,(R Z5314 u90 90),Z1387,Z1387⟩,⟨Z2032,(R Z6500 u94 94),Z2032,Z2032⟩,⟨(R u120 Z2879 120),Z7623,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z997,Z4580,Z997,Z997⟩,⟨Z1507,Z5428,Z1507,Z1507⟩,⟨(R u107 Z2238 107),(R Z6847 u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3103 u128 128),(R (R Z7781 u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z1148,(R Z5004 u76 76),Z1148,Z1148⟩,⟨(R u16 Z1641 16),(R Z5646 u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2528 49),(R (R Z7264 u94 94) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1242 120),(R Z5236 u90 90),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1875,Z5844,Z1875,Z1875⟩,⟨(R u113 Z2725 113),Z7501,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4104 u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1410,Z5333,Z1410,Z1410⟩,⟨Z2060,Z6740,Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z7656 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1019,(R Z4925 u76 76),Z1019,Z1019⟩,⟨(R (R Z1545 u14 14) u62 62),Z5461,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u107 Z2271 107),Z6870,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7803,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3271,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,(R Z4947 u76 76),Z1039,Z1039⟩,⟨Z1591,Z5498,Z1591,Z1591⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7117 u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R Z5033 u76 76),Z1168,Z1168⟩,⟨Z1749,Z5708,Z1749,Z1749⟩,⟨(R u49 Z2590 49),Z7424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3817,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1312,Z5262,Z1312,Z1312⟩,⟨(R u109 Z1930 109),Z6120,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,Z7568,Z2787,Z2787⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z4332,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1431,Z5373,Z1431,Z1431⟩,⟨Z2175,Z6802,Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7705,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R Z4967 u76 76),Z1083,Z1083⟩,⟨Z1611,Z5546,Z1611,Z1611⟩,⟨(R (R Z2483 u80 80) u110 110),Z7191,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u8 Z310 8),Z3639,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1188,Z5198,Z1188,Z1188⟩,⟨(R u43 Z1802 43),Z5754,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2652,(R Z7444 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3862,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1328,Z5287,Z1328,Z1328⟩,⟨(R u70 Z1985 70),(R Z6348 u128 128),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2823 120),(R Z7601 u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z984 u81 81),Z4528,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1467,Z5400,Z1467,Z1467⟩,⟨(R u43 Z2223 43),(R Z6828 u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3070,(R Z7762 u128 128),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R (R Z4988 u76 76) u90 90),Z1113,Z1113⟩,⟨(R u16 Z1628 16),(R Z5595 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2512 113),Z7240,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3707,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1212,Z5216,Z1212,Z1212⟩,⟨Z1856,Z5778,Z1856,Z1856⟩,⟨Z2678,Z7468,Z2678,Z2678⟩⟩,⟨⟨(R Z774 u80 80),(R Z4060 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1391,Z5318,Z1391,Z1391⟩,⟨Z2043,(R Z6586 u94 94),Z2043,Z2043⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7631 u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z1001,Z4652,Z1001,Z1001⟩,⟨(R Z1514 u94 94),(R Z5433 u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R Z6851 u94 94),Z2242,Z2242⟩,⟨(R u45 Z3119 45),(R (R Z7786 u94 94) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z161,Z3540,Z161,Z161⟩,⟨Z1152,(R Z5012 u76 76),Z1152,Z1152⟩,⟨(R u16 Z1645 16),Z5658,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2532 49),Z7401,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1261,(R Z5240 u90 90),Z1261,Z1261⟩,⟨Z1879,Z5861,Z1879,Z1879⟩,⟨(R (R Z2756 u56 56) u62 62),Z7512,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4196,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1415,(R Z5341 u90 90),Z1415,Z1415⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,⟨Z2962,(R Z7666 u128 128),Z2962,Z2962⟩⟩,⟨⟨Z1023,(R Z4929 u76 76),Z1023,Z1023⟩,⟨Z1575,Z5467,Z1575,Z1575⟩,⟨(R Z2294 u76 76),Z6874,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7822 u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z4953 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1599,(R Z5509 u90 90),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7137 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3585,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1176,(R Z5039 u76 76),Z1176,Z1176⟩,⟨Z1768,Z5712,Z1768,Z1768⟩,⟨(R u113 Z2604 113),Z7430,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3823,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1316,Z5269,Z1316,Z1316⟩,⟨Z1955,Z6156,Z1955,Z1955⟩,⟨(R Z2809 u56 56),Z7574,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z958,Z4351,Z958,Z958⟩,⟨Z1435,Z5377,Z1435,Z1435⟩,⟨Z2179,Z6808,Z2179,Z2179⟩,⟨(R u107 Z3035 107),(R Z7726 u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1093 u81 81),(R Z4972 u76 76),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1616,Z5554,Z1616,Z1616⟩,⟨(R u49 Z2490 49),Z7196,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3654,Z341,Z341⟩,⟨Z1192,Z5202,Z1192,Z1192⟩,⟨(R u107 Z1827 107),Z5760,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2660 120),Z7450,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u109 Z660 109),Z3868,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1361,Z5293,Z1361,Z1361⟩,⟨Z2006,Z6420,Z2006,Z2006⟩,⟨Z2839,Z7605,Z2839,Z2839⟩⟩,⟨⟨Z989,Z4552,Z989,Z989⟩,⟨Z1487,Z5416,Z1487,Z1487⟩,⟨(R u107 Z2227 107),Z6833,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3077,(R Z7772 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1127 70),(R Z4993 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1632,(R Z5614 u90 90),Z1632,Z1632⟩,⟨(R u113 Z2518 113),(R Z7248 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3713,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1223 u56 56),(R Z5222 u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1863,Z5795,Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z7479,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4081 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1395,Z5324,Z1395,Z1395⟩,⟨Z2048,(R (R Z6599 u94 94) u128 128),Z2048,Z2048⟩,⟨(R (R u120 Z2892 120) u128 128),Z7641,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z1005,Z4676,Z1005,Z1005⟩,⟨Z1520,Z5445,Z1520,Z1520⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7790 u94 94) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3551,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1156,(R Z5016 u76 76),Z1156,Z1156⟩,⟨(R (R Z1673 u94 94) u128 128),Z5669,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2552 113),(R Z7410 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z479,Z3767,Z479,Z479⟩,⟨Z1279,(R Z5246 u90 90),Z1279,Z1279⟩,⟨Z1883,Z5984,Z1883,Z1883⟩,⟨(R (R Z2760 u56 56) u62 62),Z7527,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z904,Z4220,Z904,Z904⟩,⟨Z1419,(R Z5345 u90 90),Z1419,Z1419⟩,⟨(R u120 Z2083 120),Z6783,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 Z2973 126),(R Z7684 u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z1027,(R Z4934 u76 76),Z1027,Z1027⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u45 Z2306 45),Z7070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3234,(R Z7836 u128 128),Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31066 ok31066)
