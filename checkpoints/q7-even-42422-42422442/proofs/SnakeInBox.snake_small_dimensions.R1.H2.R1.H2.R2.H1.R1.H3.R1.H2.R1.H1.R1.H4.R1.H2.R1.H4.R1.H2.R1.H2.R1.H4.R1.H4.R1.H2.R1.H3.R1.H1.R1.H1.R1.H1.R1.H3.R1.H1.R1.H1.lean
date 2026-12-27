import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 81367618945044) (lf 57349)) (node (lf 864779649745617040) (lf 8265006115321614434320) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 927833887450021928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 116008006582286) (lf 1925349) (lf 1925349))) (node (node (lf 40134926016521) (lf 3178821) (lf 114354578456624) (lf 40134926016521)) (node (lf 128104447402121) (lf 819738703387082776) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 94566321963052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899593) (lf 1062965521542905892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 16643981340) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 130856044576824) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087250813074) (lf 711647907975233552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959775259) (lf 6641602572536254922782) (lf 3959775259) (lf 3959775259)) (node (lf 680011) (lf 8855446074954330406990) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3375389) (lf 13154648132) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 756688302966538264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 7600959370658021179432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 950349691261059092) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3440975) (lf 1044949469739221048) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 9150485864056349065240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412365) (lf 12080070708) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960491) (lf 1071979318001647654) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 878296495001272336) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 1116992771199516700) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 918839882200645690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 1062972120760156228) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6715326495144419672198) (lf 86871082516496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557138461) (lf 810734798238023710) (lf 3557138461) (lf 3557138461)) (node (lf 2056395) (lf 950350789967396872) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 8707502790911056789516) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 1098968476816900132) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 711652307900809240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 8855446054063609479208) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1098994317488193556) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 86869740339228) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 16643981370) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792233005) (lf 116011630624816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 88520417976457) (lf 86865915363358) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642742935) (lf 1116998268757737500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 116556554731578) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1099005867393450088) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711117960) (lf 6715389541134645952528) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11732696719620923932726) (lf 7527136360068471586846) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101305037) (lf 1071972718918615048) (lf 15101305037) (lf 15101305037)) (node (lf 8389566557) (lf 93467883945996) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 1062940778772758566) (lf 9597689991)) (node (lf 57727649128487) (lf 774702707113295896) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 11543740460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 127558315409512) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 3195245) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737416572945) (lf 94561892663324) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 139653010145376) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080994217999302828) (lf 950373882530496562) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46731190509587) (lf 105564055535674) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023605) (lf 1117015860944044060) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 9150539929242110165056) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 720654014831771656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777367054) (lf 9150395787665754980368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953567392) (lf 113260972589096) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315920) (lf 950367282910494732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 87970460073998) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3522833) (lf 1098959680723943444) (lf 155655)) (node (lf 1008911880453030032) (lf 9371810759746200797200) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302198343) (lf 1116985074618155048) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 122605076414478) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 1062957271447273520) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 1008889885857628184) (lf 127554691580040) (lf 127554691580040)) (node (lf 100948774286038799349235726) (lf 7822338316140471222316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 116009617195046) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579221) (lf 98959939239964) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 9150512901047276126260) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 1826872) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 819734300642738192) (lf 1237015) (lf 1237015)) (node (lf 4362559533) (lf 7527046288075924013086) (lf 4362559533) (lf 4362559533)) (node (lf 1007643) (lf 1144046255204171888) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 1062924286098341896) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 747687701855387684) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 819738698689249304) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 7600977385056530694184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 122605479002132) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3391829) (lf 129755526299716) (lf 7379454317793297612932)) (node (lf 3288703019) (lf 1143997876692549656) (lf 3288703019) (lf 3288703019)) (node (lf 62127843434569) (lf 139650057355316) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726091) (lf 122606955462698) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 1335324) (lf 44533509398543) (lf 44533509398543)) (node (lf 134152566751396) (lf 109955995090972) (lf 134152566751396) (lf 134152566751396)) (node (lf 680007) (lf 105561438289978) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 1044951125986181200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330428896601853558792) (lf 711647914283483152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11658630516849915559964) (lf 819742001921966110) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1810525) (lf 122604673695752) (lf 1810525) (lf 1810525)) (node (lf 136905708339416) (lf 7674512144379207122956) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 1062939679261130788) (lf 10000375941)) (node (lf 819747502366670982) (lf 6641584554839210524696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15772262603) (lf 1080956277868068904) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 122606956314666) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 819747494782369820) (lf 7315234829) (lf 7315234829)) (node (lf 123709085573325) (lf 116561118134336) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873101) (lf 127557509644336) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 720655664502898824) (lf 1008913530189774888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974220161174) (lf 1080973869248479260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023623) (lf 1144050653250650170) (lf 2023623) (lf 2023623)) (node (lf 68727597867109) (lf 1071986468652433516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378251) (lf 9150359758868735950864) (lf 1946378251) (lf 1946378251)) (node (lf 140200686117023) (lf 864777998195752990) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 14161084424) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 1062926485121531916) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 1062942977795948586) (lf 10134610055)) (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724082829) (lf 7527091331768779194412) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 134154579869812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132547092496) (lf 1080958476085461020) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178546321) (lf 17046683772) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826572574799) (lf 1071979318806954034) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190509573) (lf 139646432919587) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953443865) (lf 131949717749788) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 1080969472007602240) (lf 14564368585) (lf 14564368585)) (node (lf 1117027414004498612) (lf 87970057420808) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 105014031999119) (lf 7527091316375616405520) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 139649252048936) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 1062965519932293132) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 9529917454) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 11007164452) (lf 1106053)) (node (lf 417827) (lf 918813497142902800) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 7527136365566029725736) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1044951121556996110) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3539273) (lf 15570108464) (lf 110511187370119)) (node (lf 10994736881380184383522) (lf 1143997876692008984) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 131405666967695) (lf 8265096202707324796972) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579048063144) (lf 1004410480183771174) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 711647915559436422) (lf 3359103) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852171315) (lf 98964368424988) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632900) (lf 9372062981116543303732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 1062965523287736382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 918813493921284112) (lf 3691241495) (lf 3691241495)) (node (lf 8389091381) (lf 774706005648179230) (lf 8389091381) (lf 8389091381)) (node (lf 2056413) (lf 116010422886450) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 114358336749576) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 765702099828031524) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 918817891967795224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 918826691282436136) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 950367283447365652) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3539285) (lf 134155988795496) (lf 1006739467)) (node (lf 59926403964965) (lf 86865311154204) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 12214829110) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 1071979318270083114) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 105564055535644) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638441930803) (lf 136347495383068) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038938879508502) (lf 1144024264971190330) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507124990160) (lf 1071979320820219984) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10330573028832560971784) (lf 7527028265980833103888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 927828389891883038) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 950363984107126792) (lf 6510321693) (lf 6510321693)) (node (lf 8389615675) (lf 10738565132) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 9003074047650059616292) (lf 13221666949)) (node (lf 1035927981061849222) (lf 756688308603781144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 100067101294636) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 122607493185586) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3162467) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 918826688060915740) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 13422788680) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823917) (lf 134154579509296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82814444134824463330082835) (lf 94566321848355) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 1008918473160097820) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 900825486912454720) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 15973638254) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378261) (lf 105562780467216) (lf 1946378261) (lf 1946378261)) (node (lf 139650796011678) (lf 1008893186271871006) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827023) (lf 950340894631034892) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 9395699724) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 114360618450986) (lf 13356032135)) (node (lf 57728185999397) (lf 136349643374616) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 9150404810258172526636) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 950350791846445092) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 475164) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 1144013269854797876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735787) (lf 122608297689144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371656237060) (lf 139646433460291) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94298575369917379513745432) (lf 139646433460252) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16711950553) (lf 8265069196502723313736) (lf 16711950553) (lf 16711950553)) (node (lf 1117027413064843444) (lf 8560027915313891016712) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 123705863954585) (lf 900799095143612432) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 9150395800859894513704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 14161117196) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1062937482922655764) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 97867272699952) (lf 1597573)) (node (lf 1466531) (lf 1116971880747565072) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 9150449844055423057960) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1098994317085540366) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3391821) (lf 15972810800) (lf 92919001325701)) (node (lf 129204227498123) (lf 7822284261949826400280) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297806) (lf 1080958476891324460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1925227) (lf 1044957720237375526) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 3473791) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557072917) (lf 918834384642424860) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406084) (lf 100063880101942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 14966833214) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282175639) (lf 79173158928400) (lf 12282175639) (lf 12282175639)) (node (lf 4362510365) (lf 105563719991326) (lf 4362510365) (lf 4362510365)) (node (lf 1826971) (lf 950340894362599432) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 720654015100207116) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 93469494558756) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1116976278524887064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 9150512894450206359592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1044957719029415956) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 26941055082509) (lf 954849988058529820) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 13825065018) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 116010422517808) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992845) (lf 774708756708950046) (lf 88520417992845) (lf 88520417992845)) (node (lf 93696104703966975552176150) (lf 918839882200645660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 1144026463994478650) (lf 2023641) (lf 2023641)) (node (lf 8255332403) (lf 1062977070374420584) (lf 8255332403) (lf 8255332403))) (node (node (lf 720660063086346376) (lf 9150341744470226436112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 1116979577060016158) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1044951121154342920) (lf 8389369933) (lf 8389369933)) (node (lf 17114816747) (lf 90169349013516) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 91263223595046) (lf 2617319431)) (node (lf 22542605918217) (lf 774702702684110872) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 122608701145156) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3342691) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 1116985074618007580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 131955623329876) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080994218402152620) (lf 116010422566962) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10403111059) (lf 548922) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 1008919572671741980) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 918839885421969472) (lf 5973385241) (lf 5973385241)) (node (lf 112434528969722038816768052) (lf 720652915320127496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302559) (lf 9664692240) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 94569274638376) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 1004393985764278284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13745036271621) (lf 3211583) (lf 129753781469226) (lf 13745036271621)) (node (lf 57727649128457) (lf 9150395792063801491480) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 927836086473277484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915945) (lf 950363985986175012) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 13825064988) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 8855301945472603127860) (lf 696403) (lf 696403)) (node (lf 140203773485263) (lf 122609505796152) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 684626312090026000) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341811) (lf 7527028273677414498334) (lf 4228341811) (lf 4228341811)) (node (lf 16711884953) (lf 8265069198701746569292) (lf 16711884953) (lf 16711884953)) (node (lf 8523800679) (lf 8560036922513145774088) (lf 8523800679) (lf 8523800679))) (node (node (lf 106113677861009) (lf 1143993478645497872) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 9371765736944066543656) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 122606285078542) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 90169885884436) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 1062930883168043028) (lf 90117)) (node (lf 1008894837821472912) (lf 8855301925681393827856) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 954855485616898088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 122605076348942) (lf 1990885) (lf 1990885))) (node (node (lf 40134926082057) (lf 3227973) (lf 127550328602672) (lf 40134926082057)) (node (lf 128104447385737) (lf 864774695634288664) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1144008871808286764) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 1098994318561935396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789794823) (lf 3473785) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 1015836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 9150485879449511854132) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 134154579509304) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7822230218758660702340) (lf 756683904920027152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8254873643) (lf 6715389548831227346974) (lf 8254873643) (lf 8254873643)) (node (lf 679963) (lf 1144027563506499662) (lf 679963) (lf 679963)) (node (lf 16712130743) (lf 1062924286098276360) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3391773) (lf 15839002732) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 774702701744455704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 8265042157312772997160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 950350790772703252) (lf 7315693605) (lf 7315693605))) (node (node (lf 6198790635083801870468) (lf 3457359) (lf 1062963868517138488) (lf 6198790635083801870468)) (node (lf 128654337392778) (lf 954846692208443416) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434573) (lf 113261777895476) (lf 62127843434573) (lf 62127843434573)) (node (lf 7181262891) (lf 1098994318696153126) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898509) (lf 89619862355984) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 100063880069148) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 927847081589604410) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 1098994320709419076) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 711647909854298128) (lf 1253401) (lf 1253401)) (node (lf 8389042221) (lf 9150395795362336374814) (lf 8389042221) (lf 8389042221)) (node (lf 1663131) (lf 1004393985495842824) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 720657313635139596) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 11006246948) (lf 10000343173)) (node (lf 100616656707719) (lf 7084261376612771282968) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181295691) (lf 9150593959243499175976) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 14161182740) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 1144001175226662940) (lf 3020201997) (lf 3020201997)) (node (lf 62127843385361) (lf 1015866) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630956) (lf 122608700391472) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697043081) (lf 107212987383838) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 105561438289948) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827015) (lf 123153624596538) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 15570985064) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 774698304637599760) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923899934) (lf 7600923336363444011038) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832804045) (lf 1071979315988381704) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 76969572433932) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 11140530214) (lf 10134560903)) (node (lf 31338833174537) (lf 100065759117336) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827885064449117683724) (lf 9371756731943835041836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642343) (lf 129756533358700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62126769446953) (lf 900814488306286620) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 16107143280) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 1044951123972915250) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 131948912001059) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 123153624596508) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 954868682440998976) (lf 5973286937) (lf 5973286937)) (node (lf 136905641074869) (lf 639585917098639368) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572064459407374) (lf 810727106085814288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581216) (lf 123156577386536) (lf 1581216) (lf 1581216)) (node (lf 123709890896033) (lf 950373879980359692) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293443) (lf 93468018163726) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3358995) (lf 9932570644) (lf 155659)) (node (lf 303139) (lf 9150485859658302554128) (lf 303139) (lf 303139)) (node (lf 4899528711) (lf 92367298707496) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 950367283044712462) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 13153894448) (lf 79791760605869319544422404)) (node (lf 127554691563656) (lf 1080947480969297944) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465358) (lf 918828890305691692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 950357389050527782) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864371) (lf 864790088797028380) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 927840487606960180) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 950367286265937982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 79168729743376) (lf 2080579607) (lf 2080579607)) (node (lf 4362559517) (lf 7600833264370896437278) (lf 4362559517) (lf 4362559517)) (node (lf 104576584825608356753915930) (lf 1144050653250683000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 1098953083654176776) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3408159) (lf 8560036937906308562980) (lf 1089541)) (node (lf 125906229469349) (lf 83566776254488) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 8265060171711282511912) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 950357387842568212) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399558) (lf 3424597) (lf 129756331606096) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 756691601501437980) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523123217) (lf 12214288438) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726059) (lf 1004410480452206634) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 548892) (lf 26939175837705) (lf 26939175837705)) (node (lf 134152566751380) (lf 113254932627484) (lf 134152566751380) (lf 134152566751380)) (node (lf 974919) (lf 1144019866924613690) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 1062965524495695952) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 92368640737296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658900736126495391788) (lf 864777994169171998) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6510321749) (lf 950357387037261832) (lf 6510321749) (lf 6510321749)) (node (lf 136905574121688) (lf 8707529812508821061644) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 1098968476816965668) (lf 11074117765)) (node (lf 1035927981128999074) (lf 756688304174596120) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13758980235) (lf 1116985074887098408) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 14161281072) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 92362869375004) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 131954281152576) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873069) (lf 129756532932656) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936828446616682632) (lf 94561892663331) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 1117002666804314140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 139646433460282) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 1099008065611399276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 774698309066784784) (lf 3959660571) (lf 3959660571)) (node (lf 105565935550622) (lf 9371810767442782191646) (lf 105565935550622) (lf 105565935550622)) (node (lf 1040479) (lf 14966390792) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 1098955282677366796) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 11408900138) (lf 11208351879)) (node (lf 26940786647049) (lf 112160387203096) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 7600878308063751618604) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500509225) (lf 134155385176180) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333661736) (lf 1116987273641295900) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353681) (lf 819754092120686644) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541573222) (lf 1098994319501459506) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801187861) (lf 139646432993338) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023593) (lf 1144046255204073500) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1116998269026631744) (lf 16711885013) (lf 16711885013)) (node (lf 1117027414004367540) (lf 6125057697579801018376) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8191075032088930599054) (lf 9150404794865009737744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 1071972719187050508) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 114358739402766) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 93469226172458) (lf 1138821)) (node (lf 1351843) (lf 9150539902853831098384) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 7822284270745919422504) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1044957718626762766) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3162443) (lf 1071986461069115440) (lf 110512261111943)) (node (lf 10994736873683535806474) (lf 7379562404179991855128) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 9150593961442522431532) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855486620552901755048) (lf 950373881725190182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639461) (lf 1144013269854748700) (lf 3825639461) (lf 3825639461)) (node (lf 102762089264516544363790356) (lf 1144013269855338548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 1071972722542493758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 1008885487810871312) (lf 10268893331) (lf 10268893331)) (node (lf 3959791645) (lf 9371720695450234617886) (lf 3959791645) (lf 3959791645)) (node (lf 1810587) (lf 950336496316022792) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 765702100364902436) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 927825091356753944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 9371864816135868874792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 1004410478975811604) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3359063) (lf 130857722298476) (lf 2885787659)) (node (lf 3020251149) (lf 900806791724777500) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395977) (lf 12885426234) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250155) (lf 1099000916034355242) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389073414974177288) (lf 123158389325852) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 8321974300) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 954875276826345530) (lf 1777875) (lf 1777875)) (node (lf 132507124957392) (lf 1098994321514725456) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84122774184073) (lf 7600815242275805528080) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211743) (lf 954849988058759198) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 950367282642059272) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 6272631652368769122316) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 129753378816036) (lf 13221798021)) (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 11543199788) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 14161281080) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3195235) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119165653132) (lf 954855485616750620) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858284177) (lf 116561923440716) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 134155384815664) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 94566322036780) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 1117004865827602460) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 9371846814931498893376) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 15973736558) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1946378253) (lf 116557896908816) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 1080950780309930014) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 116009215295500) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 8707745985290935238668) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 8707908131370195288106) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 10201563160) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 819749698503360556) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 116009482977316) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92484965266054652776169490) (lf 12885426204) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855446076609906966672) (lf 7379562419573154644020) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 116011630624824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190675) (lf 684626310076760080) (lf 99516071190675) (lf 99516071190675)) (node (lf 94300641436780481776877608) (lf 92369580261406) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101272217) (lf 1080973870054113352) (lf 15101272217) (lf 15101272217)) (node (lf 8523817079) (lf 8707601867903835865096) (lf 8523817079) (lf 8523817079))) (node (node (lf 106113677910161) (lf 918813493921529872) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 810740300225347624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 14966423564) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1071944682177413140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 1310768) (lf 1138823)) (node (lf 1351717) (lf 9372062961325334003728) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 864783495753891880) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 14161133582) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 3457357) (lf 16375513136) (lf 92919001391241)) (node (lf 94569476931722) (lf 8855301930079440338968) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092016033906830) (lf 9372026947921477763116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 1062965521677123622) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 927841584031383580) (lf 7852171301) (lf 7852171301)) (node (lf 8117540287063797563540) (lf 864791192335286326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 950373883738456132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 1143993478645252112) (lf 12282159251) (lf 12282159251)) (node (lf 8389140533) (lf 131951999451166) (lf 8389140533) (lf 8389140533)) (node (lf 1728715) (lf 1004384089891045384) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 6272532573176966791180) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 90163711967268) (lf 2483200005)) (node (lf 1368103) (lf 83571205439512) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 927833890537193512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1062965520469164052) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 59926672416805) (lf 1008893184392282140) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395921) (lf 14227767354) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930661) (lf 122607492284464) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697059469) (lf 878296495940796446) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 927847081589604380) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1080977167783411770) (lf 1777815) (lf 1777815)) (node (lf 111830139851395719213236274) (lf 1071984268823871592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972865490711134356) (lf 756683910557270032) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705567) (lf 86869740568606) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 1044957718224109576) (lf 6241755165) (lf 6241755165)) (node (lf 139654823035114) (lf 765688905688498188) (lf 139654823035114) (lf 139654823035114)))) (node (node (node (lf 1543626759) (lf 3260721) (lf 1044926379994775590) (lf 1543626759)) (node (lf 57727112241189) (lf 7822194189957278826520) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 123156845821996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 116012436684880) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983254668) (lf 92367298560028) (lf 129753983254668) (lf 129753983254668)) (node (lf 132505178579145) (lf 14228095060) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 122607492333618) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 1597498) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 113258019799068) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 8265069192104676802624) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 630578717843881992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953567392) (lf 100066832859176) (lf 12953567392) (lf 12953567392)) (node (lf 12986944728738600517712) (lf 116007872364556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 9003074034455920082956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209157) (lf 3244351) (lf 130853293113386) (lf 40133852209157)) (node (lf 57728185999369) (lf 810731504132325400) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 1008900880973905964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608430249) (lf 950367284521107492) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 14227767324) (lf 133602945179827) (lf 133602945179827)) (node (lf 942163) (lf 9150449850652492824628) (lf 942163) (lf 942163)) (node (lf 140203773452495) (lf 127557509644344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136283269) (lf 7084234350616960499728) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341803) (lf 7600815249972386922526) (lf 4228341803) (lf 4228341803)) (node (lf 761931) (lf 954875279510765644) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 8707610875103090622472) (lf 8523800631) (lf 8523800631))) (node (node (lf 123705863905425) (lf 7379562399781945344016) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 864783491727310888) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 950349690858405902) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 765693303735009300) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 9932505108) (lf 155653)) (node (lf 1008911880453079192) (lf 9150449830861283524624) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172895966150788) (lf 1008898681950650408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 950357387439915022) (lf 1876163) (lf 1876163))) (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 129749620293680) (lf 79790579942186610048679940)) (node (lf 92919873962120) (lf 900803493190123544) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028331806735) (lf 900814491796176940) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108474212521) (lf 14161313828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961376916589078724614) (lf 3506553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1482805) (lf 17046683676) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 900818889842688052) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 134155384815672) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954862087049461892) (lf 9663905808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 774706001218994206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007691) (lf 1144037459111149664) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 9127198728) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3440925) (lf 6272640672762163413028) (lf 1335443)) (node (lf 99517413531813) (lf 10200776728) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 9150485872852442087464) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 13959299128) (lf 7379382255801213173892)) (node (lf 1417261) (lf 1008889887736987672) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 131953475846196) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960235) (lf 14161330214) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 83566776311832) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 1144014369366392860) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 954868679756480570) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 1099000917779185732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 7379409277394614468624) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389042205) (lf 810734802667208734) (lf 8389042205) (lf 8389042205)) (node (lf 2056347) (lf 1004396184519131144) (lf 2056347) (lf 2056347)) (node (lf 136905708437720) (lf 6272559594774731063308) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 97867541135396) (lf 11074084997)) (node (lf 127005875314855) (lf 711652312329994264) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 1008898683830009896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 116009483894820) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 11274616860) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 17046683706) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 116012436029488) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114909770817677) (lf 86869740380190) (lf 114909770817677) (lf 114909770817677)) (node (lf 855784546461073558) (lf 1144019866924613660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023647) (lf 131949717749818) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 15571083368) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080612379) (lf 7379472327789397770256) (lf 2080612379) (lf 2080612379)) (node (lf 106115691372703) (lf 7822284265248361283614) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1098994316682887176) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 882782497342357516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 93462246850602) (lf 11208302727)) (node (lf 57728185999399) (lf 10201022488) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 819749694074175532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 129757338665068) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3309933) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 918828887084204060) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353737) (lf 139654083887216) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574827) (lf 1062965522482430002) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 131948912074810) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119913) (lf 1144037459110920220) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901657) (lf 8855446067257749012544) (lf 8120901657) (lf 8120901657)) (node (lf 134705544077493) (lf 81372987424776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014166282395) (lf 819734300911386640) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 131952670539816) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 1044951121422778380) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326211) (lf 936826793187737614) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3391763) (lf 8707800032884510294036) (lf 548883)) (node (lf 319523) (lf 900799098633388048) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 1144006672785031208) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 1004410478573158414) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3424585) (lf 13959299120) (lf 110510650499207)) (node (lf 1400875) (lf 1116976278525132824) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 9371864818334892130348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 116009617260582) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187621) (lf 918833285130780700) (lf 3557187621) (lf 3557187621)) (node (lf 51132995510293) (lf 9150666023434607001652) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 950373883335802942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910023) (lf 864770297587531792) (lf 1677910023) (lf 1677910023)) (node (lf 8389140539) (lf 8855211861385427648542) (lf 8389140539) (lf 8389140539)) (node (lf 1810643) (lf 116007604314120) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 9127264264) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3440927) (lf 8707610890496253411364) (lf 872488965)) (node (lf 99517413499013) (lf 864774695634042904) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 8855355982071061905448) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 116008409301012) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 129757942218856) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 10603446300) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 131953610063926) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846282987) (lf 1004417077522071594) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 1597468) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152566636692) (lf 123151745237020) (lf 134152566636692) (lf 134152566636692)) (node (lf 581655) (lf 1080973869248479290) (lf 581655) (lf 581655)) (node (lf 132507124990184) (lf 1062972121565462608) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573028832560988180) (lf 756683906128085008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11658900732827557789724) (lf 900806791725006878) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6510321741) (lf 116007603994632) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 81373255860236) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 11006312484) (lf 13221601413)) (node (lf 1035920284480454790) (lf 7084306412609045069848) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 9372062974519473537064) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 14966587440) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 864783491727163420) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858316945) (lf 136352327729216) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307900154029) (lf 129757338239024) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 1116987273641295907) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 109959484866588) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023575) (lf 8265042170506912530496) (lf 2023575) (lf 2023575)) (node (lf 68727597867061) (lf 1099008066416705644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959676955) (lf 100065222246416) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656606) (lf 900806795214782494) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 950337596096102412) (lf 778271) (lf 778271)) (node (lf 140204578889919) (lf 9395634188) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13355835527) (lf 3227961) (lf 1062942977796014122) (lf 13355835527)) (node (lf 57727649128485) (lf 113259898847256) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 8264961094718503436332) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 1728672) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835717) (lf 3342703) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914660876304) (lf 12080021532) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 864790088797077556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 14161428530) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 83417800140907063963435012) (lf 105564056027200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 136347764326428) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 9372062987713613070400) (lf 14564368537) (lf 14564368537)) (node (lf 9150688575524852891828) (lf 6272631650169745866760) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843104918) (lf 819734305340571664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7379508369780556333096) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 1071979316256817164) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227913) (lf 765699907515662356) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 93469226237994) (lf 1204357)) (node (lf 1368227) (lf 954842294161932304) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 8265006128515753967656) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1062972117136277518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3342667) (lf 1099008059235991600) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 7527136356769936703512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 1008900882853265452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052579047833768) (lf 1004417077253636134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927820697673220230) (lf 3408255) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825639445) (lf 100059450884124) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632852) (lf 864791188308705334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 1071979319612260414) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 1080943082922541072) (lf 10671562903) (lf 10671562903)) (node (lf 8389091373) (lf 100066161770526) (lf 8389091373) (lf 8389091373)) (node (lf 1827019) (lf 1004379691844468744) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 129751499767816) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8560054952304818077732) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 954846689523630104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 8265069178910537269288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 950373880517230612) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3424599) (lf 134156257230956) (lf 5033271307)) (node (lf 7315234859) (lf 918821190502694940) (lf 7315234859) (lf 7315234859)) (node (lf 62127843418185) (lf 13422362682) (lf 62127843418185) (lf 62127843418185)) (node (lf 15772246187) (lf 14161362986) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 10939760668) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424767508531) (lf 139646432919580) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827033) (lf 1117004865827602490) (lf 1827033) (lf 1827033)) (node (lf 132506990739664) (lf 14161674320) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 88520954929289) (lf 8264898028930557345808) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 1008893184392511518) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 950373879711924232) (lf 8389369941) (lf 8389369941)) (node (lf 8255266875) (lf 738667307924226060) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1105927) (lf 3178801) (lf 134151425392676) (lf 1105927)) (node (lf 26940786663461) (lf 94568200896536) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 105564659515436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 14966587448) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303844) (lf 1008898681950502940) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353743) (lf 136353267253326) (lf 132506252353743) (lf 132506252353743)) (node (lf 130307497500845) (lf 1728560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 112158508154908) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 8265060184905422045248) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 16376291444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 131951059927056) (lf 1946329101) (lf 1946329101)) (node (lf 4362592313) (lf 1116979577328959518) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 122606285062156) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 107761535320076) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1122313) (lf 3309885) (lf 127554758180906) (lf 1122313)) (node (lf 31339370061833) (lf 139648178307096) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629901) (lf 9371765739143089799212) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404841) (lf 950357388916310052) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401546) (lf 3391859) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319406406334308386) (lf 13422362652) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8855446076609906933904) (lf 7527136372163099492404) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203907735783) (lf 122608700391480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 6198790635077291409424) (lf 117110136283283) (lf 117110136283283)) (node (lf 94300641436780481776877592) (lf 756691602709479454) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16711885001) (lf 1117002667073142856) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 90169080578056) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954577) (lf 1080943082922786832) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 819747495050919976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 950340894765252622) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 738671706507608084) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 11946688562) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1143993478646038544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 9371810772940340330536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 14966439950) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3490125) (lf 11945836594) (lf 110511187435657)) (node (lf 128654404575394) (lf 9150449835259330035736) (lf 128654404575394) (lf 128654404575394)) (node (lf 1712209) (lf 1116987273910353964) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 954863182198259740) (lf 7852171285) (lf 7852171285)) (node (lf 9003002018649834406036) (lf 900819989354315830) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 1044951125180874820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282224791) (lf 6198817656675055681552) (lf 12282224791) (lf 12282224791)) (node (lf 8389140525) (lf 136350046027806) (lf 8389140525) (lf 8389140525)) (node (lf 2056403) (lf 116009215262728) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 639588116121894924) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 1044925280483147812) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 1143997876691763224) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443769480) (lf 9371873823335123632168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1062972117538930708) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 3288702989) (lf 1080950779503951900) (lf 3288702989) (lf 3288702989)) (node (lf 62127843418129) (lf 15033172026) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 14160429104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417992841) (lf 86865311195166) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015642841239) (lf 954868679756480540) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 113258019799098) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 1071984269629177960) (lf 16443662515) (lf 16443662515))) (node (node (lf 972861642219094152) (lf 9371702673355143708688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672799) (lf 1144001175226892318) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369885) (lf 1062965519663857672) (lf 8389369885) (lf 8389369885)) (node (lf 8389615733) (lf 765688906225369100) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 11140464678) (lf 2617368583)) (node (lf 31339370061863) (lf 8264916047727113371672) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458639373) (lf 131952938975276) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 122609506451536) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 1144006672784883740) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724066449) (lf 131956428636256) (lf 114912724066449) (lf 114912724066449)) (node (lf 1080994218401956012) (lf 950367285460631602) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 1144027563506122780) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967257) (lf 8855365002464456196160) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 630578718380752904) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 810727101656629264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581246) (lf 11274764328) (lf 1581246) (lf 1581246)) (node (lf 1585320401457348696) (lf 950357387305697292) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 129751768203276) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 134151828045866) (lf 22541666230281)) (node (lf 92919941079177) (lf 9371756720948718764056) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 1080958476085575724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 950373881590972452) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 17043571204103) (lf 3408249) (lf 17043571204103) (lf 17043571204103)) (node (lf 1089971177462849698) (lf 15033171996) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 679955) (lf 864790092823658548) (lf 679955) (lf 679955)) (node (lf 9372026984762366017742) (lf 129756532932664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 810731505810817156) (lf 9150269686876188377104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8254906427) (lf 8264898036627138740254) (lf 8254906427) (lf 8254906427)) (node (lf 1007709) (lf 1117004866096398412) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 91268592222216) (lf 16712130803) (lf 16712130803))) (node (node (lf 123708011454617) (lf 7527136352371890192400) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 900812289283145768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1004392886386851854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 93468420816916) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 97866467393556) (lf 90119)) (node (lf 1008911880453079184) (lf 864770301614358544) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 1080956277062320168) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 116008006647822) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 458800) (lf 79791760533807327459983364)) (node (lf 127554691580068) (lf 927825091356999704) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465414) (lf 9371846803936382615596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 14966620196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825639475) (lf 819754091852234780) (lf 3825639475) (lf 3825639475)) (node (lf 1744981) (lf 9150503893848021368884) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 1728568) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813060) (lf 810727101253779472) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362559541) (lf 7379472335485979164702) (lf 4362559541) (lf 4362559541)) (node (lf 614427) (lf 1117024657305698416) (lf 614427) (lf 614427)) (node (lf 16577880247) (lf 1044909887320424456) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3522845) (lf 747687701318516772) (lf 1597587)) (node (lf 125905692598437) (lf 810731499300290584) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 900812292772921384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 116008409235476) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454313395251101828) (lf 3375445) (lf 1062977062656868408) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 1116976278794076184) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 12080611380) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846266603) (lf 14966636582) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 286748) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517749035156) (lf 105557411708956) (lf 99517749035156) (lf 99517749035156)) (node (lf 729111) (lf 1116998268757737530) (lf 729111) (lf 729111)) (node (lf 132507192107217) (lf 14161576004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 7526983229984559317008) (lf 31337759285257) (lf 31337759285257)) (node (lf 8388976669) (lf 819741997492781086) (lf 8388976669) (lf 8388976669)) (node (lf 9224371956932425629850) (lf 116007603929096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 666609713886167052) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 1044925280483213348) (lf 13221568645)) (node (lf 127004935774343) (lf 92369177608216) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893214411) (lf 9371954888128416448552) (lf 13893214411) (lf 13893214411)) (node (lf 7449927751) (lf 116009618112550) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 810740295393411100) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858317001) (lf 113262583201856) (lf 114912858317001) (lf 114912858317001)) (node (lf 110016824868412175078228012) (lf 122609505796144) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114909770817673) (lf 86869740642334) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161190) (lf 1008916274136809500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826967) (lf 136347764326458) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 1071986467847127148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378259) (lf 8855211853688846254096) (lf 1946378259) (lf 1946378259)) (node (lf 140200686117047) (lf 8855301933377975222302) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 936825693676109836) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 1044928579018031146) (lf 13355786375)) (node (lf 57727112241161) (lf 105563317338136) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 7379517379178834346028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 130856850292846) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 3342701) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446929) (lf 954857684640038940) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 16644014200) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826572574823) (lf 1071972721737187378) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 10939760698) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 1117024657037197340) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272277) (lf 9150666030031676768320) (lf 15101272277) (lf 15101272277)) (node (lf 1117027414004498644) (lf 765699906710355976) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 105014166282391) (lf 7379517363785671557136) (lf 105014166282391) (lf 105014166282391)) (node (lf 614467) (lf 11275305000) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 1044957718492545036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 9529851918) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150503874056812068880) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 7379562412976084877352) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1004417075643023374) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3457353) (lf 1099005860212703280) (lf 92919001325703)) (node (lf 10994520700901422022666) (lf 83571205685272) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405666967755) (lf 927836089560449068) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579048063176) (lf 950367284655325222) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187605) (lf 1116991671687872540) (lf 3557187605) (lf 3557187605)) (node (lf 64327135043605) (lf 1116991671956865076) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1044951124778221630) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 900799095143366672) (lf 3691192343) (lf 3691192343)) (node (lf 3959857181) (lf 9150359766565317345310) (lf 3959857181) (lf 3959857181)) (node (lf 1810635) (lf 14160748592) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 91270471270436) (lf 1409359877)) (node (lf 125906229502117) (lf 900803493189877784) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 9150503887250951602216) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 950363984912433172) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3490133) (lf 130857453863016) (lf 1138699)) (node (lf 3020251173) (lf 819741997224149020) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 136351656640566) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 1044957720505810986) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 10939219996) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 131948912001052) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 109959484866618) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 1071972723750453328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560988168) (lf 7084306408210998558736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11658900736126092673052) (lf 918821190502924318) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8389402717) (lf 122604673761288) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 87970325856268) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 127554355527716) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 9150341748868272947224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1144006672785571880) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 116010423418930) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 900812289282998300) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 12885917760) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057823949) (lf 130856044576816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422740499) (lf 1116987273641484332) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813337) (lf 1144024264971190300) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 8855337980866691924032) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306045013) (lf 15839420524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 86871821664394) (lf 9664151568) (lf 86871821664394) (lf 86871821664394)) (node (lf 139650863194270) (lf 927828392979054622) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843423) (lf 1004380791624548364) (lf 1843423) (lf 1843423)) (node (lf 140204578824383) (lf 1062926485121597452) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 107763548586026) (lf 11208417415)) (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 8855256905078282829868) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 1826976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645356941328) (lf 12214255644) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8265082710607389065360) (lf 98964368474164) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503584177088541573198) (lf 116011227922488) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 83418980840616371454885892) (lf 139646433460259) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279021593) (lf 1144050653250650140) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 1144019866925105216) (lf 15101272265) (lf 15101272265)) (node (lf 1103514964915290292) (lf 738665108900970504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 106113677910169) (lf 864770297587777552) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412161093) (lf 8855247895680004816936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 1098994316951322636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 1044923084413141012) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 11409817642) (lf 1335429)) (node (lf 1400995) (lf 1080943083728535568) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 8855301938875533361192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1071979316391034894) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3375437) (lf 15838576688) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 7600923333064909127704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 9150666019036560490540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052578913616040) (lf 1044951123167608870) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927828394321764490) (lf 3441023) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852204085) (lf 900819985864507420) (lf 7852204085) (lf 7852204085)) (node (lf 134704470204565) (lf 900819985864540214) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 1098994320306765886) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893319) (lf 1116971880478375952) (lf 10268893319) (lf 10268893319)) (node (lf 8389091357) (lf 10603675678) (lf 8389091357) (lf 8389091357)) (node (lf 2056415) (lf 1004380791356112904) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 134149546344456) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8707628904894762926116) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1008889885857382424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 8855364989270316662824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 1044951121959649300) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3490135) (lf 134156391448686) (lf 2885804043)) (node (lf 3288703013) (lf 927828389891653660) (lf 3288703013) (lf 3288703013)) (node (lf 44535388905489) (lf 13690830906) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224444023324234301610) (lf 14966669354) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 139651063988252) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 900825483422728220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 112158508154938) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 1062977069569114216) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954912905) (lf 8855193839290336739344) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 1080950779504181278) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 1004417075240370184) (lf 6241820701) (lf 6241820701)) (node (lf 17114816755) (lf 8707601870102859120652) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 93469628776486) (lf 1006706695)) (node (lf 31338833174565) (lf 6715389545532692463640) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 113261241024556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 116011631378500) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303820) (lf 1080956277062172700) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573265) (lf 13825441870) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080994218402152652) (lf 1826864) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013707411) (lf 475171) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 1144026463994478620) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 8855355995265201438784) (lf 8120901717) (lf 8120901717)) (node (lf 112434676557187077582389300) (lf 5239505895649074839560) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10478164980977407000588) (lf 136349106503696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592305) (lf 1144001175227432990) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 950350790235832332) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 127552744914956) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13745036271623) (lf 3162431) (lf 9003074050948594499626) (lf 13745036271623)) (node (lf 57728186064937) (lf 7084360455804573614104) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132676) (lf 900814488306401324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 116009483042852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3228021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 13690830876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 7822284277342989189172) (lf 1728595) (lf 1728595)) (node (lf 140203907735759) (lf 116012436029496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (node (lf 94300641436780481642561560) (lf 7084306415907579953182) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564270233) (lf 1144024264971616328) (lf 14564270233) (lf 14564270233)) (node (lf 8523800691) (lf 747672308155727880) (lf 8523800691) (lf 8523800691))) (node (node (lf 123708011454623) (lf 79173159174160) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 7084369471799921393704) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 116009215311886) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9002749779680795328532) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1310776) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 711652306021744664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 116009215361044) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 3359055) (lf 134152364916786) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 864774699660869656) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 1144008871808827436) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960523) (lf 1071972720931880998) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 1008906378532012060) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1116992771468492854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 1062965523690389572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282159239) (lf 6346391609265000529936) (lf 12282159239) (lf 12282159239)) (node (lf 8389140509) (lf 10604216350) (lf 8389140509) (lf 8389140509)) (node (lf 1728667) (lf 950349690455752712) (lf 1728667) (lf 1728667)) (node (lf 136905641238745) (lf 7674485122781442850828) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 1062939679261065252) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 86871619387416) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443753096) (lf 9371900844932887904296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 1071972719723921428) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 7315267629) (lf 1116979577059786780) (lf 7315267629) (lf 7315267629)) (node (lf 62128917192777) (lf 16107044922) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930605) (lf 14965735472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 89620801339422) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 1080969471201902620) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 1144027563506122810) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 1099005866588143720) (lf 16577880243) (lf 16577880243))) (node (node (lf 972865490711134344) (lf 94567664025616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11732417495893935570974) (lf 7379562407478526738462) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101305045) (lf 1062972116733624328) (lf 15101305045) (lf 15101305045)) (node (lf 8389566573) (lf 8707628891700623392780) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 1044926379994841126) (lf 4764852231)) (node (lf 26940786663433) (lf 9150359763266782461976) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 136350985551916) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 127557510103144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 11543085084) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 15033401440) (lf 132506252353741) (lf 132506252353741)) (node (lf 1067481769849749676) (lf 1004410480989077554) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1597564) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 116556554731548) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 927847084676726848) (lf 6510288921) (lf 6510288921)) (node (lf 136905641205973) (lf 76974940848136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399822) (lf 7084360451406527102992) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953567392) (lf 105564391079976) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457348688) (lf 116007872430092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3252619) (lf 134149814779916) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 97860293378096) (lf 40133852274697)) (node (lf 128104447402149) (lf 819738698957897752) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 1116987273641410604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388457) (lf 1044951123033391140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43431850270727) (lf 3424633) (lf 43431850270727) (lf 43431850270727)) (node (lf 8929043885775664726162) (lf 16107044892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 9371810779537410097204) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 129757338239032) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954846693886673028) (lf 684626316519211024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840811) (lf 756691607138664478) (lf 3959840811) (lf 3959840811)) (node (lf 761883) (lf 1144026463994871884) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 8560054936911655288840) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454609) (lf 7600923328666862616592) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 918826688061063208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 950350790370050062) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 801722100888240148) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p24543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c86543478aca0d1a47ec4f902ca23f20bac17b02ea00a28ffc54b0a920d228fec0d703ad476e2e385af0f5e476a1a3c1ad22e21e5a1a2c3450a9a0d1a454c7af0ee613e42ab874b115144868e98794a197432c0ee484b9096448417451fb833247e62b681baa3b313e447ec74b0a2922be2e791d89153145445488af121a233447e8915121e1e543e3870b0f8547de87188fca3eb13e41f7851090cb244c43251f391fa1e5a8f8d19d11f522ce48988b30a6147be3c287890c2947b61788336a3d716248cc51e98b9e13942b785e6914723cc45151e782ca47963a59190a3c71af406b8464a3c301fc0d751df82ca06b20e0c5cd077a07028eec55d0b6217728edc7c9233e17728ecc4eb0bd914760bc851ca3af158433287988bb3156c25f85d8a3ab42f401451d38a56109a8e8c7830f49473e3d79198a39b170426f85e6a39714b40d541c18f5e070485f51c98ab613042ed51c78b62465a8b2c4ff22c947168cb818b119e0774419c87f1065470e2e084e10bd1470618d904490cf240443351bf8b62157c8cb81ad118e46f64808818a3771d548c8518d8f021df430a41c18382466247bc8f911ed16962e983c903da16943e94829a31a20a28dcc7b90f6e18528dbc4ff0b8614728dac4ff0a3946ce1fb8518a36313fc28c51af919a232a8d6c823102d02b686881ac815702ac00880aca31319f48c447ab8c9a18ac3d551ab8eba1d8430a51a98f5218b43b751a78de21bd430a51a58af206ea488c5cb1221463648988c2922317744618913105224448c651a38af2461a8c8c55909f246428d0c5750d0e1ea28cfc8c3233b244c488519b823e075a8ccc5cb0ef60ef43e451978abe1772485c90d12154656214888b9152243444548ab920222aa8c9c4f90aa6145487290c0a32314540d6918f9152243440b518d83ba14bc3e4518b8c9a1f428c4c77f0ba619c430a87b90de21f428c3c199037520c6466883090472434411518591962334482518383321e2c1a451819052244c41046e18b9e1b828bfc77f22fb1d8c8bdc56b0f49088601f8220a2f3170c1fb851a8cb7197432d854ea2ef1ac437f51758c221824032824ca2e7188c3625171920a233440e516f818603ba8b6c62b0d210a8635580c3059e0a828b5c2e9224220da07cc0c90b4d03d607a801301f145a62ba854ea2cf1aac14e50ff843243fa421c6a122cd210602e820b108209042f885f7043e45748b34841841621044218907121220d4425821f0be6459a2d0c5370a721682439c8eb10e543fe0ab832321fd459e05b8292a2cb16fc28e51638f0645862ba868d0f4d457e063829e87eb0f9422f83f4a2bb120441a48879182221a235c46b08ea169a8adc15722b301240be51578d3a1b1a8aac7bf0d85454e1f2850f07e5452605b9148a2a30864304860d04a20074181514f8432006c01082510c160c0a8a6c20b0c4e0c6c10f514b8162048406e514984160a9c14751478ad2153a8a2c62d0d251eae39286928d5f014435747a38f4614e43d551438d4a1b628a0c20f06f60f5c884513f87b20baa3edc7db001d44f60ea8adea27704841745139841a0ccc17a51379082241c42a82e8a26b18dc36c41e983d20442899c7110cd944c647c88e2880b0fa42398404a25f0f94312850f07e9217e483885e903f06bc3f4c7e9103d01b6036854ea25b0fa4202512b80e2153a894c64d0d25449e36182eb224b4484470512380d609323fac7f52243242442b48e78492092c00d860905451f9e3f388e6a23f241c42048458426014c31e82368fbf1f7c422511d90a623662fe87e711b1446e1f5806d0926195c20b51198d3a0a4288bc6d70d531a9c35485a6a22b21044838854a227067c1a65111842618ec39e8239002a0bfa887c843221b2424425510b8d560a7a431c14d05e51f863f08862a213075405982b307520a3c2408870a20f12043f9510587d2014c31e840090930fa4029863d08051206483884888f712042c7847a8ff323043fc51038fee440647c8882a1ff1cf418050fd8426014c31e8234a1f7238c41cc8f9107143e635a80cb054123563ef88d50bf943de358829e8dc316fc2b385e88dbb1b7430086e0a1eb083c02e8240a1e7244c41441198c5e1a3a08bc1170036046285ac73d06421db2509c9e114261d5450c50b1a16a42c2878c9e114f201fc68150b5a16a1c2c85b50ef8e7a18b43b34697818e1aac15145e58cb21a9438345a18b9e17943e885a109291a5634b85ff0d2943b62e785710bd543ae2e784c9088e125a853c6b10e013b0e7618ec10a9d1c5639f8219067e0c0a21fc43f0e361c64853443fa1061c548424439887e14dc21c46af87d2145c31c84048d5b1abc35685a6a1d315dc0de50e78aee06fa872c8c521c7243445450e183ae22ac4808824a1bf16c40eb85db21bb208c48688c4a1b7113c24d50d98ba6153c3e685a6a1ab15bc2e784cf21aa163c2f350d782f206f286ac40d0b9e133c24b50d38b9e13642e085e68e0b1ac415147038e0a182438150d19052244c40a50cf8af206fa866c5cd039a1ecc0ef90cb8f92070641888cd123506e60e0853b0371432634e86c2a18f18b434743b38b9a07141d950c587ca12fc25c83f0a18715941ad879687670ecc85f50c18b8e154c2d585dca17f06440ee50bd818203142d350bb8416088285cc04901e1) (q (ReplayFast.packedGroup 6 0x49ae87981da915b438c46285dc88c30fbc28984611137226c45652698a26438c46285da903b16cc1f7881d0a25499e3b992658f5e1f22931c6bd0e3d48162ba868d240a10ea930c2f902b9497e31c84008ee3111c24a476b8ee2180c3b551f38ab21d2c2da85152322438c29791f2a4bb1ecc1db90caa4b7161c24452598cb2094292bc521220a0cb28b3c5bb02ca477c1f791668fc71f8c45c52558c5e1002929c70b090d49462b2816511fa493e8c781aaa227090c889524da3fe10da924d2490f29491e35e871ca4872264921924707da1d04290524b80a618f411c52498a561082923c6650f35491687988c30bc1490e43f88990cca10842958798a47711042435229863e09fc1a552058a921e9a8eec3b123b547263d383ed0cc210828dfc0510801464e88c80dea2cf463c28951198fba1fda884c7830f4d437e02180470a3543360cf806780ce153a489c3f9236124362df85e692131d0435c87c2920f066c01449018b9248ea47fc579111d23e62e391be91eb083c88448f38b8e437a476c1cd240923ae0e6922891d316ac8c9471580421c52473c3bb219923862e391c8844318a411048dd8b8e477246bc21711cd234e10b916687eb18841fa48638422218a468c20f223123362b690d683bf17340ef423d841a08f22f0c5c70bc10bd610882f485ef084417b42f384220bca120c20d048108fe106823e8527083c149428f841e0a3a14ac20f05290a461078290852f083c14b43f187ca0fc21f9c3e507e5087e105821e8447082c11144898b92122228ac4f90a29144627c85108bbf171c2ef47c98b961f220f1c5cd03c5076e2e681da83c317340f047cb8b961f2a3e3c5cb0f8d12362e4848c890f1724243448b8b92122a10ec20b043922d646688b4901b233440647dd91f21f72408c8f910211fb647c87ec90db23e443648b7921222da41bc909106d230648488e0913723cc44d480791e6201a298c9010a61226648088fe8e77243439d4893921a224a3f2c90d0fc92256486889890fb244c44a415192260542437c91310dd202e43e880a917f21f447648bd90fa2372444c87d1111200646088008fdf23043f7481391d6204a2fec9070bf9111648384448fb7241c3ed48bb920e23a243bc90710ed1ff648387fc8e7723d439d45fd91a217f245cc8d70bf922de46985fc8b1722f42c548b5917e162a44ac8b90b15224e45d858a8a6322d4298480d916e14c2222c8930889202e44a844482a3202c0a847e5901a0542007c7e5001d1f763ee800ea4831dcc900c7b3039a48022ecc5c70bb148fe0c881dd8b9a07722edc5c70bb546ce2b485c32365430e3ba90c2a317174c8c551c38b9e470a915c579245522be0ff88aea25f00f48974843841e210a8afc21722bd448e10a91228d2f085c34b50b58c7642d2888c3212221436e2e890da8e0b085c3824239842608e211bc213046d0ff61f483fc88070fa4201415d8a0a0572119c213046508d610982348463084c118424f842a093a128c21504a10a6e10b829a8bdb173c2f645eb8b9e17aa2f4c5cf0bd1179e2e785e6849b0854126424b842a092a124c2150491148627f85208a3713fc28d451f89fe147a1ffc3e907fd10061f48400892f174424b45ef8b9e17ba20bc3eb082d0a8e10b82a2853b085c14e429f842e0a7a24cc5d1093112562e884948937174424d47d98ba61f623e8c5d30fa11f562e987d486030864180430384320c0a17fc21905fd0bf610c82fca19f066486741eb8baa07aa0f6c5d503d91f4e2e987d28faf174c3eb51c78ade471a150c217054143e610b90f8a1a715bc869523d8762223291dc1db0b0e122291cc55f2182207c46752378aea1a1c3d05235a3e21e5a910c0410145462e3c4918a884b19ac212442b8856153a904c357031e46428e6c50f1da1471e2e785c109b217a2898c5c706ae4822441d1311105465e0e281c0913b233444e49058b9e4732481c6310d25232e0cc81bc911f1dfc3d287a90eba462240ec88b084120662e391971196231c4668901120a206491045198b8e471a212c4ff010615941b789030a5e14ac0d7881b103a23cc466888f120a10943cd83ed0e82146247ec5650b7a23f2910c56506de020c33592208bbb171c2ee520583164812481c4ff0aca0dbc33592350f3214b4481890511e62334447881d084a06a41f6815f0a3548d62b2836f010619ac8b8c1af22e21e62919c4470b82132423b51fb82f247ea446c5cd0316077243fc9011119209e43f8826938b020c4e25221a44206ba430c8f910c148c68c28798a45f1ecc2e583b90ef61f22916c5b10f66072c1dd89119222149c29290caa4571e0c3d452298aba1ecc1dd8910a44f0d64912c7750f31144e27c8512a447173c2f585e709d60802910c52f0f31487e2048426a3fb16ec8fe521d8af21e9290dc7a90ca2153a90cc77f0f491f8e00788c10fc5485e2d881c5238b17348e250f7842e43da90ac62b0c29484e0c581aca42301f40d74c699382035c63450bf8b9a0ef485f520f89f2057c28a480990fe202244fc913113d442e02080ee8363085c88541a98362149c0d4520d89f2155c0b587510b6e14528d9c4ff236545e627f917891e323cc478520b8a7615343d25209831e46fa903c5d30efe1f4a8efc55923bd48163d887732401147627f851ca4071ecc900c3bb2197) (ReplayFast.packedGroup 6 0x15c41e18b9117061ebc35185c121a6179c5c384c917161ba4204880c8d47267c5c887090dba03d494e8b88878715c42ac81650b6e07140c586a30786075c410882521e646f445590bf035a06ac28a807d00fe1d0499e43c3838a1a8c0c580d7078607049748c8b105a434c8de9300878731a42e090d30bce319c24e84c900fe0f0c63546a3939607044e04663a656198c03bc0771939198e2b8855902ca16dc0fb85878b0e14543a092188b0f229c8798587072e2e4495c8c728b0f2e149858c64878710249514385809603ba1a7c0c700510ce64e0835b13910726631834f18e9071e1e283dc833b270c9898c77116e10a2069c62b0f45034698b9216801f324456f93250672316462a800f264e16dc27c8c550b8e430446188c5118e23248ce90e3113221fc8de88f1038e29844a88953193a2e440b281f3078a067428a851313961d143a784c5250e32040e588f301a6035c06883f11102221c240887703924cac3b987b30f8e21f434f86e711710726472832f0f8a1e2c1a482f103921eb43da87d911721b1c37186630e390726437887d07860e143518292838f296403cd0e3266901de1cb8c7e801f003c52e8c9518da324c0b29332801f430446391bd001e4cc4530400f94b2430446488f1118e46f446290e3112a230c2e385b709f2059447e85150a262e3c4a6894f18e21d1c3a981f3031e27240d584c500f201fc03b800f11e6035c09587bf0f7a0fc438f872310fa220434f86410bf9003e2c381c70392003c44491e307e10ce662c8a55264a324456f833918b6315499c81f318c2315428c88c5267216dc0b290e30a2a144c31283e50e82231c8de88c3233a0cbc1cb87471296270c986932b0f5e22dc43c81aa916f01f403f8bd922c631da19cd32519222b7c62d81650b6e315428c88c5118e438c8de85150e824cec45b8c731396063c89888f903562f6403f8339190922de2db81650a32231487185150e82231c8de839713864ca40c7913111f206ac5ec807f067231da43cc52f23b61f1c37386e5116e21e41df533d97b20ce4633533b83e64ce65c8839717094cde5308a59872e296299ac39711fa31fa89ac6ab22694cce1ad91f2a66331cc9558c9ca64b316456f8a5518aa4c9499693270b6e4cbc64f92fb19014cbe1cb8c52a65b0f1c1ee532b993e0e5c6415325a64a4ca6639839718c94c969929327992a31ee1cb8c7aa64b4c2c87988c30a314c8e1a791908edb1cf43b6521186de4842990c7411132430a98fc0c3053d4c768f588c2a637011c89653198c761d9a98bc3b107b94c562d585daa62731dc2608c7aa62343cc46188e0a61f20a486046838d061e8a8d4c78b261246a490c530d87920f72985d2b918a54c263c19219078e1ea43e987d70ec24c1e32691b8a50f131494353058fa61f5c90c87a90f721edc981c64d0c5a1852980c1ab00fe321297fd1b90fa14bf61db81cd118643cc91f52fb839a0eec3d98910a5f3012c11c52f78ee61e5a342c67b0d0a185297ac63325e71a9430a52f18f5e1dcc3e187950e161f1a3cdc36f0cce1e6a95ac101256a122a977c68d0f514ace080813290cb04040ed433980ea069c95992048477231c8de88c310ca063c0d681af02be01d4195828905e208ec19c52ed878e46e43e952a7839a4a9a845c26b210d32468458a5b0abe3242845c5590aa62972802d08b0a1e4012975c6fb0df21852452c7d10fa61b8c1d888a509194ba60e290bea5cf07140ee52e5882e153a92ec19124b9227644e891aa3ef47dc3ca48a5914a20cc0ef52bba576076a971c63907f94b8634584e50879437686e85dca5bf02fc07752dd881a1252924c89910fe492296dd1af0bbd4b66047819725814b5e220887ca5ab102491d52d38af24b4634487a8a59f1a243d148ad915a1452966c4030c6a11f2890c0810cd64482965c77f0f514b263bf87d08137026c0df52c78a6e152c0de52c58ef64992961c6830c294b062bc81bca57f18f489650ef864e43bc19652bd9146232295dc52d09114ae61db81cd247d4ade3308794a56b161c0ed52b387da144a958c6a50db54abe0328286a55b208c0eb528780fe4a1a955c18f06b6477a954c64d0e0146561f785b3232a144a953c3bb111920362e5818f0ef6203448d87c6a54b437c14552a3831604040d592a1a37a22820f6c54d03d9472e204810123962282927d24f0a29472e43f8426885310a4213850f23954a262b187410a420fb4214928908454a7e122878d0cbd49760e6925ca52b1ebc3b99294a53b1af406b8fdca537228c417520f8e82483a94cc7af0f8d4a5e1b381ad0a5e1e5a94ac6e90f8d4a4e2c287c6a52316243e451eba1e646748f590be921b159c48646f38c2a11343798494a51f1a6c30c866f0d8a236e46088daa51b228c245528b8f5e49de3b987c6a4c3010c05250f78c161d9a445c88b0a21066e0cd92609203031c87b48a1905a228448046bb8d761f0a8ccc3bd24ee4662944c52d0f2606ba943c55f0cca10a4213852d0a5606ac2878794a50b1dcc3e4522586b64892941c18f06b606ba940c77323b549fe02383fea4fb18cc36c527b817e03da93cc5710bdd241e0cf8906a4ef246c41881e0a4d749ac45352758ae2179a870c5bd02ca438447e5273831607140ed52718f5e1f0a937c5ab0e9643048728510a4db16c42ee81c51186))) (q (ReplayFast.packedGroup 6 0x3de264fcf8704b2417a64ec017004603ba5f7cb490cce2b3a5f6cad70cca2b3a139cbef0cca2fb2133c26704da098413c8f6a84cf099c139825b1eed326e64d8c9c84cf099c7b74c9da0860b0c7e64c9b856e0af47dc4c9999320aa415b9034993340f41579066992f0acc1578fb8992b0cb40ab83029927324c15982c3206d324e7df82af1f6d3246009802102fd323e008801d02fd323623884f2991706dc0514c878c6e08d209ac0d7026932161ac8c74990313242f34c7f8c7608ca63ec04b046123f68218fb90582414a3ccc8fd0f3131ee358829c98ef0264047c08f0051099e133902698eb157433392310bb931ce010818498e318dc1194c6f80920612636c55d0bb931ae2d685da98d3030c0784b8b809e014c28d47b58c021c02265c4cb17150ef60c887750aba0ef43da8c67a63a17722e6d08d028a3f321a3c569236645e43a0815f068d160641788a3105a173408084090a6216042444c63a55a20aa62fc5650359316e2b385bf0bd516162c28486913b11043748465113a1f1a1a3c775068d01462b385bf236246d4028817c98b300440784b938cb609425c8c56922f12e3e024804d0a352e368f787d6822b02fc08a4b8b8dee111c39984950cea19fc2a492fe971319bc45e883e970f40641bf901297074c3c91f4b81a186461428c410b882a042c24b4aa3813e10da530c639087529763bd91da94b31d5447448ad8b5622b252ac04101e1272e16a84b585b6030c1514461896a11049298460938717044e140ad82ca15640e280ac9393063c0c58aae8b4b1dd43b98b2483db07b42f585390a7616920f6c5930b220f240f683c90fa51d3e2e0874e938f15bc27385ee938b071444649c389c217b24e0c56500fe4a0a056c191015a48fa328c4090ca1254e41c87f692a3254415b82af05863eea4a8c9511f6a0acc818495185520af47d9415382a606824a7c04f0c7608e24a6c94d172a0eec655494d87720ef45cb494b80a244b2328c07f2545193e328864f0a9d226e2d98465113614523d6c2af056e41aa188c7ad062247023d6c7ad20a924ee1f7851292731d444f149218f5e48d43e448fda30a176a455c565113246f43cc852f035921e6009829e904b02dc147480d89aa17b23dac57f0afa432a3d6c30d213d0d1e0c783468e9f137c2f646a38ade17aa2e5c7510e9a2a8a2c3d0c323e248ba1e1d10d10ad0ce67cc8f6102563f820e4c55d11e506762d881c5057a075a03bc19921cd003e62c8a5518aa06740fb81ff15be003c03b874e80f31dcc0c581c5240501de62a807703920ce41e18b91171e01e43d78773122a4c5c3e443c398aa156443c8c5f0e96318219cc55902ca15c440d8783120a1d048d087a90cc21a245ec8339133e2e245c3807d096e465219cc55902ca16dc0c58817138a493a0e4c5cb0ab205942db84f9067215c40e487410a2a229c1e18b83133e063c3bd9209249e22cc5ec807500fe101c9708b86878705942db85590a2a229c879881725d2270219cc1650b6e0ce44558b8e867305942db818b0786205c19c919087870f0c3a588248787071463881c1193907262b8890501ea0f0c5c1899f1712035c3d186890d0e2f64055835700fa3d7203bc1c90b0e317c40d87410d462e4c49c893b00ed1a8e40b87ac8b0f4ce43da880c83931a8c62f8571039224843a08587172624e449d888e8b0f205c40641c982ca16dc0e48b91170623f45c041c982ca16dc0c585870392327a351c1650d4522ae5c888ab170524862ac85710f46241490c86890d0e32345c98c7517b2321c0c5835722cd1d3e0ff89c703ee2e3464c88170e8207143a78c970ae2206c90c8c6f0382326a48fc783234122de872920c830f0dbc03e81a88303061c00a8180904f12ec06b88f29043059447c419d95be003c62a8a55104e31844108c7b192222dc3c191a102ca16dc86080d1118a231c99c90e310fe46f40f983970a2a1d043d18661033922de45b8c5a91fb063c3aa9322916f05942db90c101a22314463933b21c621fc8de85150e821e8c33086890d0e2f6489889c118ce130403e8428904331ec41090c09157063c1ad91e49153194c12841c9839246ec6314879838a05942db8515114e43cc437d23d07b9209e64c839718f9208603c88c4801f003c62c466380260292267c1011fd1003e0078a5480ef1e2c1e387d30f6e15c48d4400f98aa2b7c007866303ee07fc26793390b9605942db81c5031601dc45487732406320203bc66303fe203440b874100ee206e2b891d0902f062c0e2855902ca16dc9278515114e22c487988272336076a267c4cf26711eb643789c8899f31540c581c50b9a15640b285b710f220343a78c9f0f160f1c3e987d70b221eb437184cf190a130c03f86650356205440b881b21e6208c47881db03ae048439044cf8b6e13e42b790d30bce322c26780d7191e075c220887d104121e603b886f831607142ac81650b6e15c43c187a50f521d04316924f0a2a229c45890f3104e22340ed932b03ae0ec408f87d30fae247c49093068cc7198c99b45878ab205942db8586901b272c1cb89c28cc705940fb81ff0cc61a8e35187b51019209663992ab21a24ba2406cb9126662e0a3dacc610e9f062c0e290e111fa494408f926a8d471e3c4e5833923e5198e0fb81ff0cc61a8c64e8b8f232e31c2351c55909f2) (q (ReplayFast.packedGroup 6 0x383c05781371c9102ee0b7841907e60fc427c85b308a2171423986a110860a4414980bd0176129c3898465112e0e0c43e44a78b8a150c29a82ed0a2e127425384348a2f119444b889f10fa1ecc37786eb0c8e1222253c5d10b9e12ec25284a70d163602239cda51d5e10cc756871305d60f64754416f8a2e1a84755402b800a0c1402684730c6a100420c85f30c2e00aa002c305043a001410f402b8c6a0134239840102de1a8420283050b9e175441a883b0902204c14980af000600ac529817901e2047417482ed07a61c4c1028e611ee210b46db45f3860a106430b816f0d4200c42f9915d043905be75785f502dd185e30e87110c822e2410f45f388320c14018821d107a20fc3f788bd0be6187438886410cdd17ce2f98eaf0beb10b4756871302620bb22f9c419009a0a4c05780070112047407845178ba217547558843052638340578007123a42fc748402b809a11cc20284010a0e00ac0b7cda508623aba015c291052602bc005816f01e204741c582e8800b189c30e86290bea17cc30b83050056000c00280310076145c149884d10c21abc7198f2506463b7c1bf82f68d5f11cc2008a530d5e3d047b88dc694a7366c2188e389297082c152885910aa20e42408221043a087c00180310076185c2f9861d0c4e188c4d582cf0526145e7558e251d6611cc28b894a935726ac79c4a5180ba24724dec5d30baa0f3a4dac137022d26ce0328028801b0bdc00688d8935736fc71e8f4d1e42145c7dc499d80ba09024a4c1171c392476324824091cf17442e987250e0520ce35083c2905f1b3430a480782723a1a3e5c05d0c8609022cbc5d10ba61ac476d4595818e1c1209cc139059637ca259c1c50b62075a253c5d10b9e30d42528c2a86ef17442e789b3136a375425686d3136d04e66f98be3044a173c1688eb706ee04e425984a71d760dfc60244b38baa173c5be85d1186a05044da81011c0602fc724413985a20ddc7668eb717c608942e885d5027212cc19084a71da605043df8b7f1376040461d44b38ba23aec1bf8e6b180226b40a280eb1d8e12845ff44a79b523b342a38535063e0c847148ed31d7e06f43df84a682730ddc5f185d10baa380c09c8116894f069c528437797c608942e883770b2a165c40387cb094e1dcc47389ad028a03ac09c8bff1c1e128460044a7844a0b443e588070966129c07589830b6220ba253c4a7136216b4417d2fb1359151608b8e0e896717442a289b3187205140758139185238547078719096620ba253c5430a6a05040a281391c2a383c38c84a70942307c6178c2d0d0e10f23e5c5d10ba630f44de814501d604e43e58c32900f17442ea8b7b133a0514075813916f21f2e2508e0e8b2f16541bb8be3044a17442a185d30b9e14d46238c35136a05040a280eb027230ac707849f0946308c620843d0d0e310c3b985d50b9e2df42e98c4711ce30122cac3771d6e0b4411282130ba2165c2ca85cf13563bd40e6880707761ecc0ef8833123a294c4a48c3511ce1dcc62187cb0dc61ba435b8c410a8a14d43d487a50ce246aa529c1cd0776077c87988c30ba2151447385250ee63a7461c85e1098a1304417cc3723423082403c1cd0ba2174c2e78c47187a12bc4038bf9105e230c879837b03bd20be2e985cf188e3bfc61f85e10aba157c6268a530ec63dda403c5d30b9e311c2e88c3d095e07342a38535076e4ae441790f3100e230c09980751dfe30fc782855f21ae294a782c5d30b9e311c2e8903518793bfe2a993149deb08945ee4e9d8a4a12bc2f049ab8baa08945b9437797c608941bb814113562f862e885d516e604045f04e6b8ba217545ba810118010dde75b80b705a22f8c15285d10ba639ac1e98377023a0f0c17486990bee1a7435088591e921f7c87a8e9d1db71964383437797c63adc73583d3016e0b44112822f054a0c142e785d5135604946d78dbf0d3a0a4c426848110da215417587090e1e1c5c6e18dbb0c9a080c34881a30f1e0dda735c5cf0baa081c1688225045e173c2ea814501d608142a38535037a0c9418f8179129639441ec8eff1db63c1477c8ef506fe1efc22b8d369ca32b3460d839717f5393645e88469c9301840894dd58ba2173c4da89b3094226c25f4c0b707870f0c1744be3844a0a946ea82cb05a239247328e4d1caa0f645f48e671c9a39541ec8be297d31a7438782eb10aa215c24088c105220dfc72883211cd6187c8aa4be38d3a0a942e985cf0baa4434175885509020a445f48b7317c648b4562510d8ba2174c87dc7090e05439601b821ca1c317442ea80c7217f01ac08d50bb8ae617aa0d9c5790f51054e0d98152a147188c85190fb0d89428e01b90ba87870f0c14950a180ba190c84fc2ed222a09022f8c5f10bee1b12840c0b30525419e0b1836311f1414e2b981fb238540d608084af248a077a80cc6a50dad3ee6218862f008e100a7bbc57902f246dc7bb851e9f6f12949594fb58c5618cc3d04f998ab617822edc5230a5a176c41481dc9f0f15843329248914712b437488a30f8e149429585db257a121a451c9191236228c8d784870a46176a25ac4b505393de639b91389eef1e0c0cc87a7037a3dc6023862f086210027b5d0a321021c5c8504f618d5618dc16686da81ef0b2c02580f69ebb0a8c1694c9f993e411c81582631ee1327e64f825704de) (ReplayFast.packedGroup 6 0x158c1f781650a262074453889f08c1225e25e9262910f16fc28d485b8cf24b0a421c5710efe4c12420c2df0d7e1c7a2c4c58918ad20ee28c919f245d162608089be8afb15f42c491c4880b013431a8404900f3064609874b18351abe14d829d00261aba3f7c6b70c291bbe02e909e8dd7019405146db8096321a357c6010469189e061829a8beb18c42f9c04b046917968ae90e48b8b194c1254597839a22322a2c6310506150e022823480770a0401d45358c121b6a28bc659049d13ce22087af114513be073802889db218417a41398272088a056c3570159129e329824e8077194c032824e800b00ec0024465831645c20cdc659049505ce0b9819a883b1ba457c43d79732331c08089d087ab1a6c36243cf87762ab21e6caad160a0dde97d8af085df0e5c65e411b806a075408d422180ca093209bc065049100ee01d8ea71dae3c24129827504ee372c032824d0ca63d1205ec065007f194c126403b9dae09747844005807602f401f83d3054a0014439885b05d23b5a002c03b017a0f4c15283050ba6173c2ea800515aa2aac1d483af02822b72002c03b017a0f4c15283050ba6173c2ea800507562dfc622922d189d001600283971de900fe2e885d5023a2f844a44005800a033c16d82d30d2e001401d8305007d022e09082ee807f0a9406782db007e0f4c76b82a52276216441c90e51d0d00fe1e98dfd1c06439441b885705d204bc01f8e0f1c2604dc0458e16826f17442e987270e0502f601d83d3000a033c1528305044a0b6c1698137017a3a1c872883710ae088470b8e030116384c174803f8ba2173c08e812b025e365c707872b007d022e1e9871105de047404542cf80ae0222110ce8721ca20dc42b83d322763b5a10fc1470e6502f687080c7017a0a12105c77b24b905be38882ea807726f401d8f1907ae0f5475f413791ce165c143403b800a00ec7378137023a0a941828ed71d0e45ac87241418b5e4bea09cc95301b904de2e785d5040d046e3fc80dc81770754562403b844a00ec5fd85cf182a174c60e85d516ee48b4566403b844a175477a838b1556173c2e98ad515ba4bec2d78ada8063016448e402b816e0a4a002c2a51dae00140158305100e00c410e883710ae00ec176910d1ea500ee2e885d5023a04944a4402b800a3b5c4038139060a00ac16a82d3054a00ec7588dc301760a9408d8e1710823a8402085d10ba6173c2ea81371e7a187410f8835106e120442b914906fe0dec7748f1506760f341e982eb0e121c6c6468f30826f019414080a708663cc40948376823717442ea89b4807717442ea88e700763abc6dd811b136a384a08dc8e70ba2174c42085e51d3100ee2e885d30c3a087c41b88570076369408d8d97108217946d1411b8ba2174c87d85d10baa0bb408e8116807717442ea803b028226d430e821f106e215c09b811b05d505062e885cf08e21c9c0a184f2826f187410f883710ae04dc176811b8e363ab470788411d2900ee2e885d30bc900ae0028807054a0c1401582cf1bda239c6f3861d043e20d488f803b0b2e376201dc5d10baa190c120805500ba373c063811a8057001476b880702720a9418282db007620dc42b802a817b17442ea8061023500ae152802b023a0bb48868dc301770504733402b854a17442e7802b05d61c248868dc31e921c5c38c8f3d1e6200fe21984f480570f5c2ea83d30ba60f641e78ef0800b0a944038ed71be60c144a58005059e00ac05e803f017500ee1058221043a087c8a6803b0c3a188c4d5413787b23be40948e08807f04740a1803f05d902ee1528ed7060a201c6f9894b000a0b3c01580bb017b36fc38782eb07b236ba05dc2a5100e3b5c6f983051296001416780bd01760baa05ec5d10b9e1c243878711007e13d42198f3881773b5c2e785d507a60f641038e5480570b3c182894b054a17442ea802b007e0bb408e81250262151201fc7130e1e3cb2015c305054a00c410e883f0fce20f43f7888701860b3c4a5802b083200fc05d811d02760bb4044870f00ae385205dc5d10b9e13cc38482ed024a022e2e885d5129100fe01882a50ba2175422880eb08de00fc17680890e1e015402b80ba807f00c42e885cf0baa049401f820704060f4c0d182eb01161c3c02a80bb8226385201fce651cb2188c1f8402b854a17442e785d50056114407584f50e120bac1e982071cca1a6c8b9402b8ba2173c277813709d9001618288071dae37cc4a58139054a0b540028835107a447c24088bb110e1fbc015816f0c5200fc05d80bd094e107428b847108c9145e2e885d51d5a1a8442182931c1e02bc003891d217e3a52253c5d10baa0fc42288465094e047409281311c1e02fc089805500d6247474a44a785da022438980071d5a11ce350829288cb17442e784ed08e604de384811d05d902f603a85d10a86173c29a8419086e10ec238872b09e604740a2813b0112015c6fc40bb854a05bc01f86290d72252c05e84190c2e02ea05ec2a5026e0fc42538713017a11c40758464894f0a9409b85d10b9e0bb408e847308ca12ac2608d810da635e2239c5d10b9e11c427744658ba2175423241378ba2173c2ea8451017a0bb408e84ef026e11967568db70d42210c1498e0f015e392209bc5d10b9e12ec25284b71ae102f62e885cf0baa1c2438984ed1d5a36dc35088430526)))) (q (q (ReplayFast.packedGroup 6 0x1ea27f2c04f04713e7e319876e984b3e7c0958fe4937326e403f8c24a0ef1d044744c81888e3202839c56b236d41b62d791cf098a4b6c48d41e1913e43cc08081e103be14b492d504b83160782621c4d3188503ce02580f2a06b4c641934f77898a17826a7cf7713f613146a74fcb8cca1c727bbc4c1097e280a61dc2191875113e0c5844e9ee30db453f4f6b902622122d5c5ab0a213be6282850306050fee1fd851a9d2b15743328ef9097e231c74a92429e9304047a44f5386de31d27a6c3c714c53d2695a852d09193d163a587949e83111c26392dc9e7b110408092ba9e6319945294f2d8b6243742594515a3ee1452792c541032e4752790c4130a9d22de45b90c09e33193c3484f158cce489a5f5c1650a29118e0ea84628a4346d4290856922091e263c487d286cb2fac526836514ed2fae1b3836f17d53c2680b82b520453c1602781849df312fc2f04ef5851248a414248bf917e211a524c51b24be46d21b0c36106d60db452447e38e8238720b4c1690fc53bc611682d29dd3097c0184edf94ca0e2c5124c1f8486307a76dd2eb0fb13b4e36982da80ef027403b424f80d6093a766c6350c6646c2763c391164d3afe024817e9d773a746674eb7872e32ca759ce9d15e53ac61db8eac9d5f182436c4ead8b5e471250ac0610051283650a8a0d07de2842755d2cd08f1385670a89d88dc313843704e9d9d3a3aa61c58ea0821313340844ea799ae04044ec4ea19d22330a74ecb031d230e7c74843f98eca0fe42904e99872e299230ec61d04453a560af88aa9cab15cc72a4a23944608945104e91871a2bc2743c4a315f12e3e5c780f08b43168437b84d50b1e164424a85490fa139be24f92d49cd715747304d9b8b6a366a2f4c5730bd1399e1fc89529ccb15fc2ee4e618b5e177272cce59070f2bb41cf83869cb30e6c1c34399958a0b844c24387994e0e1c1cc8b329cab13ac2f74e3d87de38f2724c809116138f62ab85b30a2138e677b8ebd0252381a079c2cb01e529862bb80a1044a4b1c4da832d21de2982719c0a121d138a60808a6c876b0ed49334e258cca1cea70ec56722c9385e76882bf1e9538561738ce291f730e4624480d86da15943b983b511f5168637b84d5101a16842f3410b89ae042a709c62b0d1d383e19686331369383604f843c9c13020c0d74e03809632326fec3192095094612884130cb2126a6fcc65b049d37ce327868e9bdb194c3474de7844206fa6ecc06102210ffe02992be808f0ffc1fe9105008e18bc1454dd587de020c7c7458b8a62162a6e7c04f046d23ee3cb88fb21e64674948888c88cb01f42324dcb88661a526e3c2250659325664a83289b87055c18042498492092c037865a9b7f425415b9050880310bc86f84008197032c15144678426085c169446388c615ec2334dbb861e42726dbc30f20fd36be14582850ca6431a6d4c22505b53696384866704e5368e21692549b37155c8ec4d978d561b5a6c2c6ab0545104620880930875122608084889b03018405149158f5e24526bcc6010c1a1d9a6b8c33b060530f61438c3d05150cde64f8336998f1e2c3eb4915922a499a64fc6030c1a1b5a622c41108791d363a68c4481e7030c0794c8d8c7608da645c18b2482361219bc6330ecd0bc61ad87751132219c86183370e820bc41954c87a0d60adc81c4c85905a46f45f14c81882a126a61bc773186d26fe2e8840d137d3136626828a98bf08b416d4c578d961852627c81d044a313695780a4985730ac8394c47878e0f7a622c55d0bba231c44c91bd252d310e20681089827242c87185b90aae1d2c2888c43182530fe61f91b49887114c3e14c418c66272a61fc56924ad30f603282509877084c1934c3985c60b9c4dd4c378316480233fc01100260442232c56508c919d633a867f237130d681f82af20d130ce619874d0e9633da619ccfd0ea2358a617cecb1e6e1c447a34c2d844a0a12615d06d0f2641da5f7c3eb0a02153a5f6cbef0cd62fb2074c0e501d200a229ad16d0c5614d2614cfcb0a1e3e9a611c5330a8206ea610c219042a0d2a60fc41100e530567048e070a9d304e27c85b31125222e44584208137066404d45a3865a0c9c39e83028a77135c2f485370a76125c2d181ea927716cc49d461784da185a602c2c72145300613090a097ff16c46334bf98eea321221fc43f1ed52f8e2b292108f3715943cd4be1832246625c4c2ab21012df60218c8a8fcb154c937473b8aca489227ec4fd0fc9054627e815089f713ec39d444587ce1112405c3e710152dee2e08c8082a7018c0a940f7818603da5bcc57124310fd601c83f496ef154c2d59268910f159c44341ed83ee07b24a7c325129d2aae2de91e694a7176425f88c911e21c8a3eac1fd18b51e263c487852372469c3ea49bf89fe451a4dec199014223324dac32d064e1cf43b34915922a242c3e1489d894622724d5c3b107b5254e2b385bf236117ae2b885c10bd5184e3bf81b28c0b0fa430986050ada146c8d881790ed1099e1338c9e8f930eec3e482bb8a5e077210dc21b058a324a158c2a720da0aec83242a7854e0ac4842494b8ba614041f588e78f16239a4a4c56b0a3524762bc850107d61e0c473c1990a9d22ee0ca91a4903b089414546a78af24862227c36d18bd0426084844f092d16ee80c86d70d4e1f42230c4090b76) (q (ReplayFast.packedGroup 6 0xe5c4ec477b8ef607dc1f1477b9bfa0f8c0f783c507921dec0f791f3144a47de1cb8a72a3e70f148f98aef072e32c28f9c55f07920ec48f98b0514ba2c0a8f9c3c9107645ae1cb8ce88ef70ec46558cc514ca1dec8b58cc2a3e305e48fc519f8f664a148cf8c6ca3cf0ec48b151e5872e337a8f1c3971981478646c8cc4a3970e3c6614ca98762297246cc38f19510836106864911b144ae134905ca1071dd41ac879883e707cc1f148a9850a22a4145448b895a1ba42454a5f86a60d5452f4f19a19a437c0514585881212a4374858524ed246612b9082913b0dbc7c644a58f061292227c15f089d225e00982388b0705e48ca44a58ae24b42187c4a5061d160694a84410dd2227444b891902424a32298c5810a62160c43246398ae247a42728687234216fc3d185490c71392608084ab0812062c9508f3c9acb170418c45ef89ae17ba445c56300fe472a31cc4351e3218e498d46b5a256359224fc55507de127c204888a826b059403f86b51c9204d28ecc1fd07c547563be921ca35b0d2c140c2810179417e0cc90ff0695379e0cc8de68ce31e0433887a8998f1e043be873525ea1cca5f7d1ad23bd06861e38cc70dea1f2200fc01f004e06845f75059a0be09b482c514f89ba11f23e9c77f229e4c1c3e951cf8ba6066c124859d259117be0fd85eea38b137c48651c38b224b22088c111022d47060d180868a47148c5ce5013856a404a8a9c03d22a5404e15f901282e344bc01e850f02e146ee05291b7803603ba80dc32f060519b6321805d0cd92d4e306876e941f283c06a80d916a5283e50780db132d405e7b58fb120360aac80b4f6b854a03d20b8cf6b02e146be2ba878325dd39be73786b4a3531e2c1a6448b89163bfa490c5570e961dcc49051a59d7a3ae41998e88a3371c3c38b8f3aa3331efc768451382ca144a0c6c057031a06aa7dbc74b115939be453889f1cdd1d362de81630e9920162db8bea861f035c18788051f6d46563b1907290f716dc0b281d6877f21ec1df41a9a512057c0d481ab0f2606923ffc7dd0ffe041a04cc099037946463b1851ca31318b43278692a30b06240dd4ead839a3ab28bec62f0f4145e62ff864d22c921be0e2886e9e3315d421e4e4d8c623c626e7c63b1b9d0d1610c8215068919b61208e4d0cd91b5e31586d6a2e7170c1fb8476a2e3047c0d54faf818203c20f1c503060106463ba8191076e158408081cd0b02078a7b4c9fd05ca355a76dcfaf023e3da2757d1b91db5239e88180e0832f174c4734067832e019a09cc2c70c4604e26b0c5ff1d5d284e6bc927c9273284c49c89d2986730cc6b58d610eaa33ea8b4c199032a0f2a792c1931e4924e63a5893888cb199c1b78464a2371e0c8be409b8ae607ec04d50bb8d261a443c191689bfb337c1778afc86370c6c18e8dfc927712c449d45d58af21dfc0ca85d503e242ec2c685910b26153c964911b03d545b6394915c912f1ba425887af112e23bc44f919d247614ac3e3516b8abe476a8b3c199069145963b787a6830b06140de51638aba4a028aed1890f6e4b22245c48b1185439e0cb809121cd06b60c7835b035945562a085330379454636786149493437c5244c6b81ce03b401447d9894231ac3ec88c285d70bac42c87df14a1453e3bf87d6a29b194c89147ef8a02140c2cd859d0fdd100e317840280571a740155149885a0ff28a3c48111a117be2b985eea2731a7414a512d8da611ea890c2cd0a893ece00d80130145324e64982c9056a3eca423c70f07a9001e42388530482001c149511583ea271a859c4e70ade179a7fcc1fb21753cf62b191e0863307f485d430f913e43cc0e28f3c821b135c086416d829a05b2186c30d1ff20c3c822430d86320c34803449b889a126a4eac9d505c20b9466549d593aa0b8c4e847118e221c5c8594d859b0a0b6a0aac155039d1e662ae87989feb07e41f14e5d8aba19942ec91850f29396e02282378c6208da6d2c50509fe0612680c7931ea909ce6d282730cd6340239ec73d05f9373e1928dce91fb3fd447e4427810212dc7c841a58ac614b40d284268a3b15b428e47e39cb639742d3448b913e467424544958e96203220ac15f0fc50f7e1e283de8223125424c84150221443600d824c8ed31dbc4a48768a1f700d40ea80dca1eb02c406f40a980ca09f40545047a076411c1309028a1c307545724ff5856e0b141618fc89acb196c9724d4d8d660a722efc5ad0976177a3ecc5c90b5a4b5a29dc4ff0a061dba246c78b0fb1122e246848b0a564a4a086c10d0a7607d42c78593092e152c0f544c3823a353c6a684c31ac90c6e804831b1fe913ae2759278a1bb1dfc96950d78d56457a863d2b9105239aa81ad0350655430e2d885dca17f31849978adea147057c0d392889e9306643c18c209277227c8798f48891316bc2ef41e1895e0784461848892271d7c2b589128a7707d429d45ab8aa616aa35ac5551275032e35a80caa1430cec8a79151054510a62b18428801b0844006509f8ac2448284ec1ff07c50d1e1ad83468b0312ac2c04cd58ac249223e4c78b25d9118625184608bc30c8439e876e8aff01f45fe457b839a467487987b30f91148e0808cd489130404257909d0bc215fc2bd852303be4a6c2444f9989823e6284ec4af0bbe078446150818da6136c23e440f8cee103c21a507f8f02) (ReplayFast.packedGroup 6 0x3409580591dfa117c8fc910701bd016675a82410012089400682ab09fe1504299805902be143c0d381bd14b5016675a863104fe089400682530556189401c83e50426140c280814f0c9a185434c8059221e3a6a02cc12b055602cc02c8b89078621343ef87ed047a0d4c042400d855618946de845f0d3a47e442987e70f7e1b1a004ceb50556090431283e50166084c27f85410a66454c004825304fe0894006814f02be143c0de8a5b034e3f246e08d9d0c9211cc007884d06a61f7c11f414f84fe094c75a82ab0166053c350847310a60dcc6cc8da1063e083439b8daa86e70aac059812b0a11053e112827f1d6a14fc2a08e3f1d3e48a418f8ee706fe48f2006cdad1e0200c474640098426454c75a82ab0482189401c83e501660c14318820f0a06140427f850506e600346d68e2d1e0204ac027831f0d4211cc11a8ed9109a0dfc39b88610fda235417b863f0012315c3498419238205fa006c2411d6a0aac109915306e602cc006814f02560ea418f8e3f0a130f6441943a98482084c8a98eb506e60aac006814f025602cc1ec86310426140c280853f0a8220cc773837f07861a6430a865306963a7c1998bf4829f3ad46cc831f1b560dfc5ee400d8426454c1558625007202cc18286310a06140427b827504ba36346e08d991b421a84239804f063e194c1ec884d10a6213c11a8dab18ae1a44430910111ee21cc1bf87370d261e3c3ab83a905ee00343ac84190f821ef40e9814f0c8e191428483f108aa162a1b9c7410a1e0dca2fcc00f1b390dce299854102be06f415580b3060a13fc19581d522822b4c51a83731b5a3c040958473220e43ea1b9c4ff04ea416c12e83571b420cec58e424184820a4e28784ff03aa2bea120c2132486454c2a282a5050618941f28eb50166083c149845904823b3c7138ec50d420c7c2198eb923260dfc39b863f223a0a52120c7411a663ad40598545054a11cc426886d0506011418285030a0a090418f8e2d1c6a0f64219872b1b96464c3c786531c4609741b942419d6a02cc05e8473109a1f7c42986a1041e3de42fc87371db23a2c77083d904ba10cc1e18241023a01540534f7991aa083431f8e930866464a699c21322a60a0c29f85331e5e1cac3d28dca8527084c92191530a8a0a9414180450c4a00e41f68eb50166033c182859b0b1a0a4c18f8d3308f210cc8c9865324921fdc3f98861090211cc7808ee71d3e0dfc7bc524981be047405580a7036e01847259245824237da149c039016638fc71386a10526213442891010ff20fc406f84191a6b047409080a700c237d2699c2132486454c2a282a50506189401c8eb501660c7c699837f1dce1a84149884d10a244043fc83f101be106408e80ab036e393a699c4ff1a661d0429f85330f4a34dc3a58d34a4871514920c0cf05ad48f61998c64a47711441ff523582ca2a3a918c79315d5484e774825f226d2fde12e833317ed360609e8d80830b13fc28285410a6606128fac4ff0a7a14cc21d843d08de0ffa8d4c4ff0a0a3c128c9c62b0e561a4a8a9c64d22a545f6287845f1911454e28185010c564bca89ac6a50e01426e27f85050086426a887c7bf18c1285602085010a0a02fc50a509b836e05fa834c4ff0a0a3afa82dce2f034e36c27e4cda1034e388a528ce27034e369a45fc5c308f91bb63248a51117e1bb27ddcfc905920ad47dd4fc99f920acc8345059854a253c10d5047a20a373c8d8503d88be3c6a815c36917e13fde22d8f1e8aab15548fa431b86360c5418983171fed234611e910f11a140662e0901880631a8401850298d4202cc018c031221e0a4a7e2c15702fd30a66148fc4a04f0ff4971917c9c7b1d2c71e4373a0360dca09cc037027140161549192915b154c45641ad8aca06b224fc5b3093d19462b186509da706648d445138ab2144a015c2ad0055307e1669134900b15644024a7d8c4a454a054c0450151244e0cf8a7c8db70b4436d45578b86244a178c18f05e114562ab8514962703ac76943658abe484a1b0c36106c929f60498c1e92331e0432981b2909729f40b28b1285231a84425829087f7170c1fd470da00a426a138c70d1959096e138825b208e0974132903c84e3246482c826904e2416a48cd029204e09dc815425b84aa096c48c4b538c022d4a90fc7fd0fe548461128692a3271a841bf82909f5b02c408191929cab07ec72a4beb844a43ba328c4ab0ca1257e2e085a692b746c4192851a925b143c7d648ad82ca22b2275c1ff09d516b62ac85b71056438c9088bea83bf07140ef44f38b5a13ca414c82909110fa6496895a82fb0ec497340278cd2487a00cc3e90032009c2b585c3236205f44a4c5c312910f860fc83e08ef71dec1ee48f986de23e2496c92d072e257a896c4e301d644b2302c5c30c090fae28083eb0ada065a8b9c4db0da645ca82fc887129e254a649c57525dd086e10d8c929bcf15e43c191a31bce417c8e8522784ea098c82e52258ae22412908c74116f105f63b1817c9f6f15740af8fb6a41b15747db4e5b8506396a904c1ef07c5480e2e085e69117062c4454c75828a03d262bc6d118ad00063fc880101be000408248f98b6231d429788f88bc318ec2f051f98d3a2e227a2c5550cca3d1266dc39719b53d6685c82d298b304847ac4115817e316408a51f395ea2bdc1f78afa9bfb))) (q (q (ReplayFast.packedGroup 6 0x2475a85ff008a08d446b82cd0ca6017402c85330242021479d870f03aa261457f872f028e13a48c380a8810b048412980091d6a17fc0228235059a194c02e80590e2e07544c28aff0e5e051c2748c230151017602e86531c6e09dc716405d860a002475a805d0522366413a8e2c80bb094c10b85030a0213fc01b8e21057209b41358e371b3245343298fb91bea38c405881210c52088c41e87f901be046c355921480b3390c0048eb5042e016402e8901019e0b6c042915303aa3a9406e82871589037612a814e810b19641a9832c80bb075402e808500b2002475a80cf047a0b6c06e423d842e454c19683530cb239c41368e96810b0af402c8037010a0c14703914b0fee20e48728e7680bb002475a8059006e0af410b86b100ba0af40678dfb22961fdc3ef823d1cfe090613087ca847b454c00682db1d02443c741405d8dc60c1412a821d106a20f441b911f0ffa1fe442b8e1b0162048402e899d2296037c176913b047a0414083864b07661104251929b090d022e00982a280b3002475a82170d62022c0428efb1c5a140c28082bd03aa2b7c112822f0c2a196402c8e8c810b0af4042408b8a06140432686310c29021604280091d6a1ac410b85030a02022c32c8615045e31ea045c08500123ad435882170a0614040458615045608bc318816f17b104e66fa83d9024244dc4ce408b8c9a05bc04280091d6a165463d82cd044a022c05d8df51c6e04e471d408b82de388c74b8dff1d360f6401a81d50e2e452c3fa808a82df097413b8e96810b002475a82170d620cb400680dd019e0b6c1a9865904b60a1c31f82a5006e0c142ca816f010a20d441e911f0ff2386c4ce914b03aa388a0b7c0bb1c4104e609087171801046e71d845f1c6103760048c7b1d6900362818501260500267218009019e0a34169837a8013033c783800902360864006828d0a06140427f832101ba089411782d70d4a454c30a865903aa04e479f8e9704ba2b4c2878f1d08da0ffa09cc5330a7e1e9c13b8d0115b1037608d8321055613fc29f853303aa2b9c7aa87a518c21d2c5754037806e00d471040099c86075415580cf0b1a0a3406e82d70b3611f4572811b060a13fc0b7813906420ffc11f8f291e66002478d423f88b23fda09cc035055602cc27f8139025e116422d90fb1d023c7c79b87f71f7220e46de826b043904e627f8f291e5639f409c845f02563c6c7dc8db482df0c148a082ab019e163414680dd05ae166c23e8ae5023605bc11f8efd08b63bda11fc6610236003437182ab04ee0cb45ec82870516019411f837308b63c3211fc33b24b105be3308ae509fe2b9c29e853f0a660c841ff87a7086a0a3c5758ae30f260fbc79140dd9e6a046c00681d5016600d409782ab01ba1fe442e87f7107208648a980cf060a14fc299816f047e187474283211e0e1ea49188f54847f08648a98f4282df08648a986a5051a140c28082d3045e185432c816f1df63a5c1ec825d05d105be38d82ed04c209dc746411b87523bb202cc2611589003612083a9055602cc18284f709fe00346c88ee71c5611cc01a81d502362144427838107061fe443980e108a20ffc76e8ed90656115422e845f07b21d0445a83af121e1f0a006c241055602cc27f8321001a38b47808f03006a075423988510ff20384228829307fe3bca006c00d04820f0c11280591c7e3a7c0ea825d15890166006824107b20c8415580b3051a13fc239885109021fe442a8059047e388c7518e97006a0754004816f01c108fe15580b308e621343ef85030a0a192412e823e8787390c1bdc2ab22790a3e781850f1de50906155828d019e0b4c120913d1c41090600683050752090415580b31dce3a2c73a847304aa1792120c2ab006e090441a8085043a09547464241855602cc2818505223e12042398f011d3e09a45c485f7047f406c11f400d875200341ec8e2d1db20f6478081d5006a0f6415580b3051a033c27f847310a21fe4070845104820c841ff8f0305263bca120c2d315bd00361d482ab0166003432982411c7e38dc239848110aa01647164241855602cc1829141051e11cc12084811dc6215402c8ed8851f140c282837a801b0ea4147800c86f73b9c6b88f12851f075415580b3051a033c1208ee708e621443fc90fb025636ac56f829105a509060ea8305228200d415580b3051a140c27f850506060cec7778f1308e62134428848110721fe442a808521f6038402c8e790256114478783211b620ffc78b82411e1500361d485030a0a38ac181800d06760dec717400d81660aac71f8473090221544268839075238ac146830509fe38b404280591c4238dc190827f1c8200340048fb91c61046e155828d019e0c140ea8ae105a6089456582ab01660a3c47a885105c2046a1d4c28d019e0dfc15580b3060a0a3c42887f91c86075447a90fb15c20b84169822515950dce10a8f131e2219641a9c5030a024bd2148c27d044105be91d8e8e829f098473f4085806e09a410e405984ee05ba006c3d90a8214cc0de800d11ea3662006c2ab025609d45258291034e38fa004c24107da033c3188eb50b3613fc2c682ab001211fc00680591b7a117c92082351912013c2878d9880b3033c75a82ab05ae033c2c683ed0b3611fc27f823517b2013c13a8e2d22fa3bf2006c0091d6a0aac12080390166) (ReplayFast.packedGroup 6 0x1a5e34b9065056e40ca34bc2af055240ea348c7310c9a1cd2012c017004a05fc61d464b838a062c5f7887a8c93192c32490008c9736dc324c315060e3ffa323c2b31f99191615482bd1f810ab67dd82a9057e0af47df42a7855a0a9c81d463f853a0a6c30088968563036458642ad85620ab2317c4c50f310ab681982ad20910086010801501dd18a60098c728c4718ec97c42a7854e4192201c04d0805187609881251849185e2ff90f682b300740ac92e48bf318c434845f7878e3b4a2f2c357195d06ee0dd81930b45162626288288a9f3fc47f9870b1fdd14266248665184d043e08790da8a0326dc4d886bd1375121e2e1856b236108f61cb8bdc83832dcc5ee81c1072e2b520e0cbdb0382431c1cb8ad883832f6c5ee839715962b540e681c1047a28841db81cd0d4e0e44563876317062b4a0e0c1c115b91176369912d01d6138c58982d71092032c45f445b85fa1cf439f921c8453004411488a887ab12e492343c3813e48120dccc7703710ece3c1921c85e3230c2ef41ada37a0bc40af81ac875f06047e2832887532b241b58b2087074b3c66387a88703254c8df8e1c83e307c445d437b8e160f521b9c62100720fc21b6c56b0a9d07a62a7806903d10aee2ba843685731d948da4293897e428c74a428f8636370c188426d8f6e1ee48d38b8c84d703ac23e411b9b9e046a0b1c16b02c62a620f5c24703d60e5c13542218ad60882135c26b19410886110875f0f4109ae0f583a5048d09460419238848f2bb4578839103d508fe0b38b3c847b07347584149829247420f5c1eb16050886317862d236108761db8d1e83d7472c65341e3995a13144f6407783f201da0a4c62d0f5104f685982008237211431d8768817718dc319831a810b14140f1405d8576499202cc317062a23a2023c23f207a3caa01bc0370e1e1c6479740379e8e1c4c795400f8a7e15041a44009860a017400780370176046c10e883f0fce0164067800905b6011c5ec4009860a017400780370176046c0048eb5043a20f43fc8e4303aa452c34b8e1a808f3d3c09e919b0c460c1427f8f431ea2185c34d8085083230147938451008d04f627f8f511e9e188c387869b010a1b14793845108b618bc8a48f348237003c74240dd885e49fa05dc00f05723a12007c2bd023608942cf80cf01ba01640048eb50b3613fc29e853f0a8202ec090865f253e091c86b827d04a208848aa83d9001e07ac9228149047a267a05dc0dd00b202ec8cd8c2e8177046c11280bb01ba017402c813d04d61cb4574413d81ba3d0a08dc0dd00ba01640048eb5057a2f64166813d1c6e3cdc0ea919b023504f602c805d01ba02ec0048eb5057a2f64166813d023609ae0ea8e3f1c7609ac3208619010a236c899426b89fe38fc71d8e310c820ffc424845108324a3a09ec717185d02ee15e80ba82371cb456b40bb80ba046c5ec822f0f1e037428184ff0ece02ec71b8e410f2638b208dc2bd044a318409e82bd044a08ac3c780dd0a0613fc3b3811b0f7e44f4720423d829216246fb42219c5a075415e8ade827b089406e805900123ad429e853f0a8214cc090865f253e09f40de8f0709fe0af43c7813d18aa003c1f1411b82363cda108ce3b1e96143c78f413d86da297c52b411b9e961e4c77e40dd84420a0c06780dd029e017409e811b047e075479384ff15a6117c1f78f2b08662b3a09ec545054a0a0c02280cf0b1a03742cd814f08fe017402c821103aa38fc71d8e311c3e1884042803911c6239488087f907e2106469a89b101be04f40588df48443033c2c680dd0b36053c23f805d057a08846cc8db31b7a075422f82108443033c06e814f04423c9c22f8f4e84430af4067858d01ba166c0a7847f00ba016410881d51c7e38ec1108e310c420212110c02d0256237c472911f0ff23ba406f8e23016209fc32991231be90846568822515c903760048eb50242194c89082cd0a7e150415e80dd064245547528dc91e0e390c776834b034e0ccc52b4139866632b206ec0091d6a0484329863f22420b34355805d042e140c28084ff057a2f6442d868522aa212406e8e231c5a457c09c40dd89fe07545738aeb14460a3c0d3836d0bf1017602c80091d6a14f429f805d0422097c06e822102420b3432f85451b91088610882551d09037615e821104be0954067859b09fe16341108e2101ba367c7408fb908fe39ec22f82db21c10886108826104ba033c2cd858d1c5a3bf477d81d5029e11fc1498ef28423017475240858e1e1a6c22f86c480bb01740428653042239fc13b8e76842309a41368efa810b01741298221010a367c13a8e76810b09a41358dac80bb002475a8085024201741298217019e166c2c681d50422443411e8dbd1b5a09dc6dc814f08fe36cc149c45f15ed08f62808505008a26ca111c7bf1e7d0846090825304ea09e411181d5057a00d406783211db23bec108814d229a053c703823d1de5088e1118f02847b02c402b914b07ca4462111c58d019e166c27f8efb029e11fc7798efd051e1efc22f8d7a829f166c27f858d07fe2124216847c8243085c28185010d5618dc30a40858ca6021413a82791df5021632980851b7209dc6d640858ca617fc12980091d6a011411a82cd010a3cdc13b8efc810b002475a80450a02141410b80650052031c32980851c2209dc703408584a6)) (q (ReplayFast.packedGroup 6 0x25f6505808312f926e64dc8a4e971b12e44fe4b8b859a43f25c4c63705a21b7a5b9d2d32342240a4ddc021039d03262e987cf0191198e31589ba8037006c3314b57992602924ddd1ef1375034e31980d2967b09fc318806f0b8901c6165862680df194c01f807100dd004600891b6853f0a9414f44918e52124258ec0c305960e124ddc6750fa103262d380c90e09124632684908f3f27443cecea913091c0e4dd8afe89eb04945f4442b808a3232033c79d0f3e10ac03340a7854a03ba030c0450be210cc27a80a700c2320232bd0f90e0645dc480865682c7058c53b4ad7982e3aa456b406f80de42ea586c6312251195e32b849685fb325417e42c181660b0254ec36106ba0d8c54e4aeb9a9a1f42574cea7173d0db627f836c95cf1ac4954439f8ace0e7a572cc9307d24632571c6b1214e310c1514adf95be2bfa3adc75b22f50e661cc8af28f9743743e54ae1a456080a54cca9916852b3e32686550f5108c62fa8231046a1d843d149d593aa2f9252cc60b22f10a76152829c9207296414546eb808a1baa473c9070695132656a8aac8227132429b8b7a80db070456d4069822601a403648bd8a7e16743e84089805a0222393cb39166e2cec377c49f106d028e1ff842d1219018e03180a280cf029c055857900cd01a6034811280ff01fc6ba466f834e05b2030c061159d17c6219866e85db1c6409486ef05da44942f8466f8e52240a321c7272561001e321866f117a001a160c03911ce0fc2071c0390582117c1b9910301c52b3e09f80a692071934141890287df263c1f789d29443260c510807f159d124624890a695bf2bcc1738984883b10745824add93e2020c4d6497b92f62a4c0408a4c95ab26140808af8900320045d949a587de2692569cb5707de2d3a564ca2506b62bba54ccb410e9620da53ccf69182128465e086bd1791036e06a80db14211eee35987ba94bf3494693874b1a51296e02091ba94b3010462645858b0a342a2e5c7550b962a9a4fdc6c11fb926be52c89af010627ea52cc07f00fa303a52bc15f02ca41cc41b4a35994a1ba46514a239d5233224dfcea9199d1bb626886ed137d26ee7548cca936f3aa466649b18b8614724cfc225050d222e009888a933b0e9c5394585895219942c2489f86aa3dc2445c44b1d551e1e1cb8b968b0b1ba439088ef113e46742c2461980fe0204525435d87a60d721bdc61906f505263c181488b6f0f1c8c1437388be0dca289c5b70a2515861f48614835315840d445478a8e3c92379c4ab11150ce619c8edb024a316220ac5bf0ace0b6c16a80c3171d061e2b28899237a4bdc20a81868ddb15243c386f2890b1214376496d872e32fa4b0d24b20bd252e3b28e6687f705ec1fd4931872e339a497c39717a91e362e8878d1e41243e553921717a923de3b181ea8487067c121834a91eb1dfc2b88fb5203123961738cd891b713fc78c48d789fe3b3488b440f89ba103a3d6c6a90db112de89691c70f5904d625b81348ee31dc419448bf8f021df462b48bb87d200a231cd2250c7103d623480f4916b319c65548a58f06459a140c78303320a02417c2251b8e0ebc6478095115120065d683ef175d1dc69078326899313243b847a58f4a45143d44105900204120bbc6d5105d02660bb8098912f16dc8ef918f0a25224616a823f05ad21e616a8e0305ad21ce2e98f49123a23fa392c72b0e4a470c93a44b5896a21b616a86c7217d1836305860c903f46e4964470182d62962351cd3d1a5e39bc69b460d8c1a1c02270c4e1240504f609e86a2804f009c041881f11210d263c3834890b71a241128c3c90af08946d48c6905a916063b984bd0d7a1ebc2dc85808b771dfc7da85ba907f3f7415a8fc08f1309b4398c6010da208bc4e547078f461df43b746918202102425588a488071a443988403088e1c1a201c73508ee100c23e426d84da1e2241ecd4d259120e60ff89c2878b0f140fb83da836706642bc90cf0f06468c0d987a521fe46b241bc7f515f5149e97e8f768a4b15ec4618f770a4e149490042818af21e9c0de828106991c1e2248706906b0e4c41a43df83de0f7a41ac39718c11f062bc8f4912961f02419d22b0d1215e43388de690531dcc7a9480584060f8a3faccdb19751f2e1e482028f8315e498481ea8d931b248a840ed81da317a3d6c84916251e860768ef08f33331c3d1475f88de0b6a1c1c68907050e7e3af839e8a13142462546b585b60b4c7668d968687189c47e434186820d0c35a475fa20a256a290cb8b2549009e2b18083004d0e7e5c59047191a14821c5c38b125e259c1cf896087171d7c49a838b12d91d7e1c6839712611d66443846f12190d7e1c3835e847f012c11b416382c608fc516435f99da33f41cb8b0a86bb0d7439f425b84aa096a1aec36106be0d74527473f86c229e48158cfa84f30c1c18a900684d309a48278f7504f2410a323cfa71eb6069c7e146458c8a191c835424f84fe194c12742558e7e09a401d8757210e0954831475784ae44aa39fd04d208609d412e8f75007640ba39ec269209a410c13a8f7484d31cf47c682691f091cf6137908a8e27321c3d682a920851b1e363871305520afc81b4713a07e0ad481846c7856e0b1461a469b8d363f0c15f8fce8d370b2415e90848b6721e411a417d8316201445383dd21e605f22aac5b30aa9) (ReplayFast.packedGroup 6 0x1ebc46488f1118e46f441188c3233a154c27c85b10b8e21f443d8039016a037c3fb87f32202111486283f10dca4a6438e852f083e06aa080c4830aa61d240e583972182230c46288c721e6208c87191bd02022f5c554896f12e2485c0c581650a2621ec93983790072063405881510ffd04063a48bee800320dc05c85530e92040486088c51192438c478816900021144250819d17762a3c6a28bcb1a96071441988b30a261ba447986a308be2ae438e419d8e92154c27c819d177a2a440e288ad0f7a1f620cec55309f21d2427987af176e07143ec41698e92430446290e30aa6171c6348a871a7e2ec469e8d3b02ca144c0e287af097223cc22a8892820320dc05c855309f21d240e5857b000243043ec88c30f661ec48798bd715520df444640b9939e1d241cb897f135228741dd9216800320dc05c8cb7106a0a941cb80011afd02e618288370e923aa44a290c111862314879882321c60674152810101722eec5478bcb24e6144c25983ab007221d43fc90f482031d2486088c521c6208c46190f31d522ef4548896912d6071490b927303160594289887b104200e408090f509fa1fcc198810390ee0f0205cc2a50e92430446290e31046230c879830501722a2c4b28963176e05944568513038a4ba4939818b09661d1c01c810121ea13f427687f681731ebc07582a52182232447888c7237a231448590e31046230c8ce85530b621ba4256848b11464a6407d80b907ce110c29787790eee1aec0818165115a144c41081ab0f7e01d438e814b0cc209ec20f84dd103a2ff2081c749124a290408188b90ff205a42598b770072037a35dc7530d75067641b87492182232447888c510462a745dd8d4518c22f2c6a586e9095a12cc0ce82c90e3d251e1d38c82928b1d240e590c111862314879882321c620d4152839700022f5c554896f12e2485c939818b02ca144c43d8379007205440804001a18223148718823118646740e587490b6248b43d98a4517a625144a388a3115a144c43d86e90916110c31287c700021de43bb88b898d3154c3a490c11186231446390f321c646f463482a50af62a1c5d881650a2649cc79680b1031a00e45e7c0df243e041a2bdd0c111861d241cb8bcf0af6360a634c8351a7a0e9c63c48cd940e02661d289de811f15b44668099011d319e3a092b7133d05a60b08168971b13145c644af895e35722bbc6950aee393230bc60b0c2e325262fcbbf13b1317602c900a98b34c5c8cf4a9f8726328246acea915060e5c54f47439d521d0c68a47498ef63aa462c8cb28e870e5c68d46e7a5164bc437386e50e921d0c46a445da25a0fdc22e4c598ef60e5c4df4c559d523ada55cc57515710d2675483a7072634a217dc2fb069131269968ce88da31b444e54c359fae3f443c98fde98270e9c73588c711322314485855d0b62171c3a5920d0f861e540e88c1306f530be45992ce977f0e5c4e74a9d874e314a4ddd1b9091a1ac435282d4901714642af877517021d0411d473b92f20e544bf423b918e22641ad873b0cc208ea3adc11d177d172e06089ba8b33094c54e4231809608c2200c5070b9505662cc815881bb100406e439f8b7e0e7a051c0a32209103e2ba840e8dd709f437545638efa1d6a080c1011f59009e2b180268377461c0dd41598a0a0562370c781243500060588000896f1b8425b466d84c219b21aacea906a9106e28c88c7237a21fc44c88c521c6230c2af85c7097e19948eb81a50835200e4058802984f08b4196804905a5308e0bb82da984331741c98cbe948f0b945234bf5874e2762459c7410ec622b441b441b89f2059428988b3083606aa419d22d17e90f860fc883307a20f82607cac102ca29125e5d235166515962b2836f1c1108a65618ea91795025604a8228980b092c12d4c019ade3aa45b84bf597fe34625f7d22d173d06560ca91f08d071d843414be9a006422428790948a4f156c2934be584924172214c083097e19a4214483d98f620f2128c35704a12f6e1f491b897b315ac8e484868cc71b2c331489389f216d444943f982f20fe24d8c7410e9626c256cc55d2186230c550d0f3154126c64d8883695434ae4658484197a62ea47128bcc87f3170c1fc42938526069c8e98e5c893f19a424f44619d52290c5e38aa11786118442041dfa302077a1d4cab316524ae458b435587520d441aa8ad897932db45ad8999169a14c451d49c7a3e64082337c90d106d07ee6c980091b4d026e7fc858d03f6271c72a85710b9e48ac1d9819901364622017c02f0cdd15562bd88a70aa927ee06c89fa978b47cc7c74bbf834601f451041638a0e3aa40b28162823336bc08c4581956e16045614bb38f0606641a54b6996da3aa46b548a196b63aa46af47919ad23aa45b446f397923aa456045c99a0a342c298c409095617242b2818b0202392437988a10f2214c22dcc5b50b7126ce61089b311cd1a8e69e8d410dd21a8a054c0a906952ae6330910895432f147548ab8953727bc754898a90832efc7548ab28c97192c374884086cf2a6c6b3836719f1293e5b78b3107762afa08cc95305160a1421686530231260e5c88af492773aa417182e7130523be1c68aca908324ec477464b8dd212c442045b98b72334a097c129025e3d5a096c12d1f3903561b780d50c95282e7548b0292fb25f403e80811541))))) (q (q (q (ReplayFast.packedGroup 6 0x107e20f8835128e352a20fc41f245a314c1d38cc2883f1d2441a8bbb074e2e121e1c11d10090d963a4816987a20f72000c83700021c048e5416189a205a2076d22d1aed00060008ca7072e3284000c001198600041b288370aa616c42ee88c321e601de95c922d189232c2000c83706ca0e5c00085530b62177446283a7038a438c0b0807718a6106c20f83e907621e2203bc3c3106e154c2d885dd118643cc8ce88c521c605841b281c500020e5c076832f00ee4cb466240ed8af203b4207c3e9111d03b698b805c800303b441b85530b6217741b283a7118e226446190f307861d24000840f072e154c2eb8cc1197e32ac90687751e2a057c7a281c114c232d2000c0ed06ca0f0c41b832f072e01dc6628837000206641cb8a9d078e0bec2db8443197e066454e85d3198248343a5815f0851110e6bc8767216a3102214ccc1065a371c5ee82e50cce3b442bb908e80ef07142a985b10bba231c44c88c5118633044ac895700ed017602e8cc481db0d941e180ed038a20dc1cb9317083f2e0c655441b916a3312207cc5325723142140c32d12120b52076c83700021f041cb8a9d000a24740cc87830af207142d885530bba231487181611216230c8ce90f30b8e33143d7805d11260ec445282fb069a03b40af90ff063e3cb44139109019e32dc3298c2281db229417c8005123a0664960828100ca1d0419085ab0f86114c35c8cb705b603b4277437d929a0df21e1c8370aa600041b290c1078629cc41b8553000243041e18e9887cf48b453243c3918e46f44628823118643cc0e28165031649cc8b8887a86fb4b145ca43658e9205460a88b96820743d408187f286632f4c2ec8bcc82d34684343879882c30864109877080ef1dcc8ce855309f216c42e3874b241a4a2c3f287af0f2a0584320861b10fa304c34f88df10be17f417984fa8003000441b807702d2273c7fa830b87ba0aee1d8921714c905a63a489a303d61d240b48bbd17764cb45d382bb17721d2c5c08ff514810aee3a48169177a4cb45d38943127e23fc5208165185e44c45ba41698e922eec2a9816917721d2c3b988ad148207e48ee83da82d31d245dd8553074a2e847fa83dd14820ec47308a5d02ca30bc8ed88c7174e2dd429791bd123e06ac0418bac80ef0aec0ce809500ee20da04ad22d22d500a61d28ca0800307ac0148169012a00a4000932d038a20dc86088c321e60c2c98b8b82861721bc53f4095906e00a43a48001134629040b28095177248345dd4095906e1d2452088ad0e822edc86088c7237a21fc46290e30aa616c490c8bbb0aea0e9c5d68b8508522dd41ee8225078e1dc419680951f8900a601481ea83a71d240e94029800200a441b90c1118643cc18592b9265a32b2185c749072e2f4a014c02905773fd46fe41b38e922e7a0cec74902a30e5c5cf4029805220dc86088c321e64ae400083dd0762485c7a640298052072c41b87490b620e5c6078a4517aa23e44568519106a2dfc3a088c5044a208c196832903ae055c0bf80cf002636146134029800220dc01487c102a243041cb88c321e64ae47fa89ec82a31d247fa8058805320dc0148077a182230c87992b907ba0ec41e39217072e2a02014c749005201661cb89a8805320dc3a48029115a14644598397106a231c90c887f237a15d41ee8bcd078e10a44178b7e800320dc000805900ee330445b8ca080ef01646628059197e000402c8151198206740d988370aa62ffc4e78077195506ce41b90c1118e22643b98cb51e8a330a0cec837000201640a88cc1060a067420c90c11186154c5ff88c7237a2314871882321e607142d88a6512ae25640b288ad031649cc414887b0a261d140d5818d0162022401c87eb10be1f6c17a84fc833b20dc02c800119821dcc532841b1969054602c815082d7028440e405980b205ac7fa922d13b505ae02c8ff50e92268204bc7491739016602c88372182230c879922d10de0e5c55440598e92025c05a4001906e00040ce82bb061605ac4fc8cf103f2016480f416b906e154c5ff81b303f227744f2816b20ee0eca0d9c1b3203e0164675430b8576067400088370e922e844d1816b03f206cc22d88e9203e0c2c80e42bb833a000441b81810576430446391bd14ca05941b2805919410aee3a48a411742059462e41d3871e2e920cec001033a48b48f0419d8e920e3c1cb8ba48003000408081699fea273a0a8c749172d040604b916a81730e5c50e40b5872e2f5a04bc749072e2fba014c749147d000641b80010202330c41b87490002040486088c7237a23148718823118643cc05c855309f216c42e38029177a2a440e2818b24e60594456851310f606ac07d87bd019e01d443e814b08aa133469c4029906e02e40008101153a0a9486088c7237a231487188c321e6120c2a984f90b62171c3d78a6502ca22cc2898029038a49cc796887d031a02c401c8455179d00a63a490c1118a438c0128a650a260fb40b288c7237a17442a98943016a11444008575081a310c1e184d30576025c21a8b7500ea023401486770d0244c40d58505174e062485d40b58e922edc86088c521c6299428983ed115a059415288c7237a21fc2418baf099a03ac23d86b90d9a02d40e98151175a12fc2148fa916ea0894169808b075d05467a0840f0dfd02d6456875321822314871851302ca) (q (ReplayFast.packedGroup 6 0x170c28e874102f20e5c28d83ed03460c1422885b11d520cbc4658075020e130484f842319aa14ac2ed879706e221a4435887711820f043d7928b06f61f0a083c095000205e45c88397196903b62eb87490002047405c91e281cf00040bc85c30ada146c1f68b910a3a1d042eb8749023a02e41cb8bb9175a237426088c719aa198433583a716ea2e1411286d301bf0b6c16a80e708de1c1439740958bae1d240008019023a02e404a80df1986175c3a4811d040603b456c80b481db48b46238ce881bf06cc04ac01901be0e5c2eb87490129037e2eb8749003204741018001016202e41cb8a411772037c5d68b9123660c941d38b850da645cc22489ca81bf146446391bd0e9227045d38c4707b6479c5de40b98b864644402402da23600b2058c107003200042e180b10ada160c28e81790a361d045c883ed017235146a380df1a5d02e62d887490032041c00080b10b06170c28e874102f22e442b6851b07da042461d811d017201dc07688dd1186231c87992b9195a078c7c38d1c81db361c6ba85271a3d02e62d88749021248b40768d891b1602e4470410997aa2f4c5e680b9066102d63a480b4820f006400080b10b060e5c6608cbf11ba231c000856d02f2170c28e8b910a360fb43a084c51f0e32d2081c5d318760f1c3c581970bee232c866865d1d5e105a06fc8dd017313143328cd5118d02c62eb87490786006204bc55d0835025608e820305760f6a016c00509fe15ac2ab876323661e8c2b1920b0c9e484464a4019812a330c00c8097012a00b44e7802903f2157486188c321e600042b68179230a26ac9734097812a00b43a48ff51345025600080190f1e00b42ae819d245a430c1cb88c321e64ae47fa8a1d124627b403b838f13c501de2fb856d09fe065c32e860507f21f22016c077198600b403b89cf0002117454e4077a3ee146446190f3072e01dc0ce402d8162330c0f580df0172006405888dd118e2264000802d012a27d44f283471c4a27c204ac18b11ba231c8de887f118a208c2ae878f0002170c3a485b10bae040c04a88190382202c6568097096606ac1d380cf00ea31946d48225103a1b546f682848207237446190f324e603ec0c588c7237a2314411855d00022e4426e815f096606ac0678075029502563a485b10bae345c6968bf910160702016c0b901be1d2405880950bae201490b83b10316006446e88c7237a1574000802d01a232d2016d217065e237446190f324e6062c46391bd10fe231441187c50aba11447548107096606ac1d3802d0205041e00085c30b62025c65f40df8162299205cc0190e9202c446e88c7113202540008bb71482268c5dd80b9174e0d1c7128bac81731d243a68ba1176e00041e380b90ad22e441fb91b309ba057c19188f923fe2a8c5ba40b98e921d345d08bb711ba231c8de887f0aba1e3c00085c30b622eb474a88190cca12fc0d2809716ea06ac03a83a7170a03ac6d48c2d103a1b54122868e816300642ae80b92186230c1cb838f1542329c05c91f7072e276490b83b1031600642ae90c3118e46f400080b101a315a45c883f7236613740af810881630064671855d2186230c87992730316231c8de887f118a208c00085c308a2141c2d88ea919a2206433284bf012e12cc0d5818d072602c403d80df0fee1fcc3fc91010ffa2174083913b08123cc41fa84208173025400c80010e920e5c52281d313522374463889901722ea41a3884081731d245e980010b860f1c05c856917220fdc8d984dd02be0c8c47c91ff15462dfa05cc8dd118e46f443f874917a6072c2ae878f000216c45e68e951032199425f81a516fe025c0e481ab019e0e4c03a8c61185a36a440e82451c25025e25f86651d2a157414940959d5216c43a48019012a2374461919d118a242c4638899012e03441f38a90812f15745de8bb71776250449e837d22c61b9c19783be812b025400c87490b620e5c62c8bd68033006404b80b9198104260d5832300ea493205cc019012e24c205ac21d121d025e0008083a2fe07aa00cc0830032101c0418019012d01663a4922d125d00663a4801900b20f8405c89f880b3006405a805901a22a4202cc39701a22aa200cc0010b861d2400c919107c2016421489f680b31d249168058803300042b58019021248b41b689f7151e259c271855f03160e0c4198c0b2236419c677436d838a16c43d7931712210426000874902122eec520855f06da446c1ee8ca9174d04260008749072e29140e9883b22362ea2041c0830212101e6c583971a9104260418097812e48b466040838212331400081090106170c8c888d88107042420f8001016a45ac6a589f9152203ac2af818b0a320e9493688c719e203ec8de87632366121c52b8d31035601d4041814b181a11b46d440b58e9202d45de4109821248b46618109080e102a214c3a513b9102e9168028880f04249168cbf000246540af8763236616c4084922d08a232d42ad85d9097e3cb446188c710fe101c5ec87830835101e8ce855b0f5e07142d885c70a5a14a42958409081649b443e87c70162041c34f88028213107c00085c30e9206744d18bbb021246441b6c3a5174104263a48bb7000229042af85191186231c8ce887f06fa0e945d0876323662eb425f856b0ec60fec0028943127e1e0c5ec840708120db45d88109120d) (ReplayFast.packedGroup 6 0x3e1484880ab1f663764022843321a63f9c078908d02463f320a4c14913b1017603e805d030f3e340558fb31bb213947f48129214905ce0b98caf06de421a0b9c357210d05264e689a1232e276a080ca730576298a058c15f0a29025676b8be480df02c46564067849a018e1f1806300ce02540fe81f700de0f741d882470202206c912863922361d04055883725c60524512807d178905264c0899b131626442aa898e820307dc0fe80b9144a2c14580817306de499c4908917030e20da05cc98b133606ac4cb406f87c602540fe85cf00ce018c1f48101017207843c185711036446c3d48149004a3b54843806f244e1d5c7c290431f6608b419088e683c307f44c28a25160201f40fb81fd06de07840f18f8c81730f8c04a80b900cd078e33f8d80817304040fe85cf1daa421c0f187830ae2206c3d4814900de489c3ab80b91f09078e1788a2483c301f40fb81fd06de3fa47c680ab21a6435456a81e2812b0f8c0338095038e080a04ac3e303de02545568afd160605862d7837681f70eec578409580c62c12033c06300ce0f8c0fb81fd15de26145828a2516060d5c4e487af155a47ac5f0881501f62b5479e90d515e9019e1f180670ef6080a045c93716e22c9459a92b9076e43cc0f088c316ba3e647358b4f02c20502033c3e303de018c033808b032e0f741d88985155a2bbc57e8b0507d247ac0f088c315f205847cc8af481172c144c28aad050a2c0a033cb01043a2ab2031d32d07c602540f681fd00c6065c2d083e907ba0ec403385710efe1ea4447872522ba095411b88910de2022a033cb01130a019c5578b15145207340e94067822e0d642648fe880c707f40f685d30202082c2b8877f16f21ea48e790871daa09549138f85008a018c033420b930a2bbc10587751601082e5808aff144a1194556409587c602549868202812b0f8c0f7809513322c8c5998ac116c64ae41db81cd03c243cc5c18b5b118620dc7cc85df0ada2d345aa840d17220fdc26381b7086d025604a819707ba0fa410588ff048d082e580824503972bf40dace6b118643cc084caef25722bc204ac3e303de174c04a86a70c261714080908704aa3b549138f85036a01140334095812a072c58f810916c1072e04a820b16422d9c55f81cb1661082e1058e6b118643cc17f8cad25722cba17fce6b119223c4463887f1132230c879855d0b5e0b94262866717f21c8c3908b150d7a1b8c1c881cd16322c1c4d88795213e14bc58b88651e822c6a04ac9891326265404a899685f70064670417396e205cc59942f186de0d8c58742bb94ea465c51f41c983922a3214ccaa5072e2a22149c01919bd0a1657e8aef20da2bfa0a0cb6116da2cc455f814116dd09ce2d792fb1609093600c810682130d6457e85af02122bfa122c3c91559089e8f18ce6843b2bf457783bd1609082e5608abb0b5e2af44c08aaf1576199c262908283c72af455a8ac10b0226020eec601044e1b420e9c18b17c643440ee41cb8b124ae20e4c397154d070600c82ee8367289c1c88a2a835725cc61b8980834b2aec58f820b16c9067659a8b31165a2c541de8ab0833308b400985670b7e0fec04741978046005c109821708ce03c436982d482e72b04953818b190904ce1dd83b9155d04263ba86670c5d041e8f28cbc8207125c24c841322ed040657f82e5130903b67cb8f8f0a1e3d92073d0d309be1b4c2e0840281bf291c53740d788da1d7a05cc42b208502d62d78b0281630b944e640958b5e2fe2047cb8f0d69020e7d788d680ef0bfc188407384e62fc468686691a0501761b785e480b301cc45d402988ee0a8423c4019805206cc0f5808300ba00a456c805d010601640148077003235f468f92b91fea43cc1788a188107020c02cc029011e017456c8058811f017402c8029265a16c44758ce880b301740148077016a01dc014805d265a01646c5408380ba16c404188eb0052000404a8ce8810701dc0148ce680bb330c014c3970e922e5c1cb8029072e017403b81c5198239ac46190f302120f7202ec397000202c404a91fb03f2071403b8019010632dc6608e6b118643cc8ce83a718a60fa4398805d0762066417d8e6b119e2024461919d02f215b44658075187613fc4e78cc50976035c187928b026632e437180fb0f1a1bb462b86151492113424d85910b26152435b8173069a0a640479174812b05e42b688cb033213fc2e983eb0f160f1c2fb90cd05f6196c1268291137a0cb43b281028107020c05880010ada47ec0fc8077198239ac4638899118a242c41188c3233a15740e285b1197e273c66284b90d7a47f404a92f081630e5c18540978c0218244dd4083803232da03bc0010106040403b8cc2812b1d0404a407780ee0d9204ac89502be147c1f6846280ef0404014911b000100660f58097198602c404b8001012a175c3a48019023a02e49168ce711ba230c87992b9196205e461d807719d102c604b8001012a05e42e1856d0a360fb45c8851d0e82175c3a48019023a02c405c8bd517762f3446e84c1118e0e4c66a8c610cc219ac3698b7f044a037a04bc095000205e461d85d70e92006408e80b1017218141fc85b101ce07141cb80ed11ba230c8798107012e09b4084c3b1247e32aa083c0190162025400080ed11ba231c43f8899118a242c461919d01ce07141d3855d0ada))) (q (q (ReplayFast.packedGroup 6 0x22ac3a5815f106e260c3cd87410cce30fc2c8848d0dc60f5457b40a5906e3edc8774097a572287a04aca29155e3ab458a408f81062bfc73581eb0b5e2bbc2ae8bf9144a025456240839fea0012033c4bf1f95018e33c828880bb01f444e40438cd235d200fc60f012d007665483dc8037063c1284005803607ac02e8005003a037c8ec83c51036446c3a0883714e605f45cf401d800a07ac00f810101be0f8c0fb83dd07a208948bf801d0b46323c099400583d6001400f80df010604041ee83c700c6010c27f85670b7e24340a091e909aa437c1a08c2c80870774112804301ce26d46bc806680c7007c04181eb07ba040406f8225014a018c02140838202037c00f81eb0106023c486814102f60372041c1eb01be023c08080df003e07ac11280050ace16fc06b808303320ae40844101a3b2037e00d80cb85262c0a02ec01b160500b630586790f02459200dc01f00ba00b400d85670b7e07ac11287d5121a02944828141082a1cac29040a5921a446c112856709fe173c0cc808321a6252c6268119014a37cc0cf9260814b13fc1968b911b5e3134052819f1be5006e016805d003e07ac112801b07c64cb41ee84a503fa010c6bc873101ce26d4033cc9105463d6200dc01f00ba00b40f583c5044a0f8c1ee81fd078e010c01283e900c615c406f91ab0eba006c1938c9102aa019c35581771eb1019e0fe801f044a173c6d482d520d242e43dd80cb12bd006e00f805d005a07ac11283e303fa0f7402180630eba00941e283c707d215c406f91ab235e173c12982a507a60cec17c8c2d0036073c6ec80671b520b5452a87050f76032c2e085a71e9e3d4470d8ed51d4a1c3c17540678d56019a031c01f07c607f41128d791396383c19b8c8f21a649846d74043865a0ca41d7833f067a0cec0218ef4805b017400f81eb044a0404031890d01ba05ec0a08083005a035a0a0c90d0b7e159c112890523d210543958c4e81af05ec00f83e303ee24342b384ff044a173c04190d31296035c0a0895281bb16fc2b382250b46221c15c801501ae368c06e881c828308946278df302a636ba084c4ff044a0c9c2d18b9102b637cc62740638ace07f40314101803e07ac112805d07c60f740fe81f70202042464783d102671dfc4548c9324c104261f181f703fa0f7411285a307a2007600a801d0efe2d5c454410180ba07ac047c01f044a185c1f181fd187a2fac64788a924c2010c34590d3003e089442b8c9f066e3252041c5bf0ace020c009808e81bf19e483f40b184f236ec805408b8e0e1ea2041c5bf0b9e105404186b480df024c622405d83820172033c2d302ee295202ec01f00de019c123822500ba1a2496783e30d06207414387630eba019441b808b24b2071c570408ba59e1d043448287032e1cb439986b90da61b2c24e8ae5011624cc62b88bf12322dcc00d8f5c811716d477f88c521c6242c2d5927115a5017657e805d00ce022c05881c7040605048f383da8163019c02e808b07be0584556408b966a09cc0e38ac280bb019c00f8247044a01740458b6516c22cb458f8a370b4a0ee4917818f06b6161c48b874110ce47b4194408b816201760339209033a069403392090b5e01740a0819d0266467a02ec067003e01bc1238197164a2dbc3ba80df0116065402e408b8116266a06fc99b03de022a058c247003e16bc5808c6d0aba2bbc04a8a248117022c561406780de007c2e9932d048e0f8c1ee8225032e4c3410187cb07d2019c08080b1168e2c7c55d8b2d16c206440848b591056132c37b90e316a222f471e883702f215b42d1801d002a064c5c988570cc6267a058c5af01621ec40a481b501be2aba0a4cabf16964c4408441018d1605aa06fc5af044a15747358775118a231c02e890b113205e41408dc7064e428463340b1956206d459840ad865a055c19440958eea231c990823a80cf2604033899680df01bc04a81c7130a2bf42d780ad16d62af497d8b2e815b2ab4582852515e10256996806f8ef62ab40378b05050a2612037caad00de007c3bf8c93130a042487988c315fa3e6424484c5169101be55681cb1601019e4c98989218e262a02ec8370b6a0172031c1790375017611288370c2e1d2c61e866101622faa00fc01f17ce017400f823c80bb2b1400fc3e300c6019c0fb801f00ba01bc04a881b0e8202b441b881702a102b62b88783103607f42e785bf2236158c46d811b0e7902561f1806703ee02545cf809500ba01bc03181c507ba0ec40e98ce6812b0f8c0318067012a07dc3c3409580c6017403781c507ba0ec40e991e280df0f8c03381fd14e60f8c03381fd1d32018a02ecc5f00c5007e1f1806700c607dc0fe805d0ae202b490c8741003e317c04a806f172a23dc0be883680df0b9403e8357030e052200fc571239e096c109877f0f52173c00f8977012a037c912863922da29ac055842714d101760fb816903ee07f40808c5f035605cc02e806e835701f41ab9087030e0b940a4c96d19c504061ee8977147e3d3408080df0b4229c408b8a6d06b2133a080d08706b20722056c57107ba0ec40808149244a18e433880ab049630141cf83ff106e02b403e8095030e09747be40ad815a27a46ea89e6815b063c1ab80ad112e26944d3414982920254172806f173633948cb8ce2812b173c8438ed50492025412d922704ca) (ReplayFast.packedGroup 6 0x12b44ff434380020d7a19fc8d514590cf65848ea919d90cee1d68ea907550cde30e8c25023e3f1a198c63104aa02d2193c63703950c8e1af8e591d8e2d0a152c34905490c4e3109156861f37c415e8ed4861718dc10181f2854b0a94593839516850a961ce8389166506e615281b8860f0a9498f42ff854a450a083c2a5020d0bee1528c7c84d709ac85f401d854a007217cd081217d065e0cb90be835706ac85f40e781ce42fa000c001217d0bc66d490be85df0a9441e42eb854a296a174c2a51ac10b6e152910a85b30a9432b42d7854a3272008c2a500210b561528aea85a70a942a142d1854a17ca166c2a50b9503d615280f485970a947f24231854a08c2163c2a50c850aee152896082ef05dc85f42b9854a1eb2155c4b7217d0a6e15285b28533224485f429390f242fa145c2a524f50a1e3d090be850b0a9482f4281854a188a13cc2a5070909ce152863e80430a94010426f854a189a0d8c2a5036109b61528c7484cb44b485f425b854a492a12cc2a518fd095e1528a1284ab0a9497c4251854a3532126cb13217d092e15288d281d303a485f4249854a1512123c2a50be909161528c7a847b0a94480423b854a4b7a11cc2a518e108de152894e846b0a9487e4233854a43e2117c2a5222108b636690be844f0b4485f4225845a42fa10fc2a50471087616590be84370b3485f4219844a42fa105c2a50465080e152823483f30a9414d41f38da642fa0f7c2a50db9078e15286de83c30b6c85f41dd845e42fa0e9c2d3217d072e15286d881cb039485f40eb81d642fa0e4c703038f2bfc0008c20838b194c2fc41c1838a071c15e82b30381071e32382a91f7a069c7d2408192f2292c0408a84838b3e041598f5e838341940d38ffa8377000485f81b10c8906e634a90d30a6906d64be89b8836706cc15e82bf1fa63f6c2878faa83672fa41648c2881df000407741ad8d6215820d5c3e918d506a61f489b2834b0fa440f417787d205da0d0c3e90d91067e1f481b8833b0fa4136419987d21f4a0cac3e90341064e1f4854683230fa433a40e987d203a20c7c3e9120d06361f48842830f0fa4342417d87d24baa0bdc3e911fd05e61f491aa8087010c6c3866b1ae5010e333804282eb3db48128263206505ce16281731f12095c7bd417384de0964830416b80021aba0b4c25317da2d9c3348b4a82c300041d390be82b7414415f904082a7000464d90be8037000400d90be82a32f047548ab482930d841ae8c188283353c2618a0082673b048e68e2682331c3408c82ab1fbe24b47ea4119a0fa3ff4287906e82133b541558df0820f0fa46b086d90c221a9440f40058002001485f4101800218fa077cf09217d03460688ea912510346068895c8047085c109846712a242fa00bc001217e184410b8213002e008c30389510d8e1b7c41c80ee81a3255410b8213043203441898307208903ee2ff87b481bf0fa410b834e81bb000446940d180021a5c85f40b5855a029616b90be8107020c83582b5212d025e2389202812b0b6410d90be811f0ed440689170e8246f42278e1c81070aa415f907880f723944e9406da02a3fb40d38f6680cf0b0c1599038803f148c4eb401d91fa45bc363401b86861b1a00cc39515e100168089023058e3ec2000c00100f6337c000807b05de02d4000c00503e6006458185af03d6001403383dd07623fd400d932d2236000441b80a52182230c87980d0803700642d7800507ba0ec47fa80950036029400e808e8037007c0f5800500ce0f8c7fa807b22fe1dfc41b91a12182230c87980970752006c036822510b61a2414586f5043d00762af801c80cf037c002801916662b040e68b6d00ce4cb45b88773077603747fa8a3a80cf037c00c8b6d15822ccc0f58b23076e020c0338a3a81bf006407d932d0106040408380df22c5041e9968019160903ee041801903d60f741d88095020e03ec51c41079cd6230c46390f3035a025a080ca39149e03ee55f8ead1661037e07d83cf156103760c5857d2195007e00281f3003d035e0e28c631389007e06b800507c607fc66f80d7000a0f8c0ff82ef003d035e00c801f803e02d600283e303fe2bf200fc0b51606001400f83dd078e0ec41f181f901ba45fc41b809501ae430206ec00507ba0f1c1d883e303f202540d9855f1cc2035e46190f3012e0346556859715e1025e04b8a2a816b02d41e640a59456287c97d8a3c803f0294113807b014a007c0028ff507ba0ec400c829901a2006414c82fb24ce0e5c48d8bb510622712068cd4319162f42052cb01000a4274052801f000a2d9455d8b631fea28dc4768b2c814b007c1ee83b1000a3fd45819163011f2cd451e8ead1585007e047807b020e007a047c07b0032007a03dd09d0009007e5808afd003e2c0a033c55d035a20b44638e65247d007e041808f078e0d140f58aff01ae0894512801f155a089400289cb01a21ae43c583c72226094c73588c911e2231c8de887f118a242c46190f3068a16bc2ae811d054a0f4c0c580a507d224ac4938af115ea1ec40e68597097e19940338a530f86076c37182e90e820de42468859065a16440af81750352063427e80af00f61f72068c8371f6e383a052c2251cd6231c8de855d000a027c40e80a501a21b5a06bc1eb144a2b1473588c911e2231c44c83c70b5e0dbc3cd88190cce)) (q (ReplayFast.packedGroup 6 0xc14188915b06350aae73182c51c890a9e18d8214854b3e4c15a8f7e851f0c7c6e141759cae387c2878e6880b3150429e850500b105ce1538173051e05d413182b520590a3e7b682b51ee50a0e1578e4484cb18dc027820282a700040a9909d1ed5036606d80d9133109462e784ff0b7e03e2033c0670001028e05183e2849b20fc16482b31855078e355863703c5028e3c780a303fe005c0008f6b047f092c32240a383fe005c0008f6b016a028c122872c814707f40ff801700023dac03c80a3050a20dc05a81c11af206cc64881f880cf019c64b8fc080cf019c00040f98466094407c81f884770e1c58542398222135408b42318e260954322422994f6278c5d285c91a1d08561a18a9f15d907ce3dc834683c30c1414741db823a13220e9c0430a1100be184802e839b08c4000406b842a01aa0d6c2170359009601280d083830a7400041bb853e0002096cc3b01a1001e130800680c30a0c03040278952009a05cc65514b102ae20e81c8811f19140e9407991fa078202ecea907a62da41b58ada8053181c109861103c61b1a00bc08f005248940558017140a28640b08996802f02ac047805d034600a400b922500f2263409680b880f300a40558bbf015606ec047805d00522664503812d135201e44fb41bb811e00a400b85c1244a07040dd8a1b115e35b20e0c029002e170450e88af180106ee047805d0052005c2e081bb00022d1450482ab04ca09340fa822903160e9467f8219183a0dbc55588370ace0fdc0e641bb811e005c2e081bb038107362128d52838300a400b83a7133506ee45783a71689023e7548b03073a00a43ce8017244a0aac0fa802908a2023a02ec1c100ba06ea0e0c0290b82000441c83190e7506ee0148a6720a61e7a093cea9024d06be75a819d85520ad476540e795320cfc403836f136d00a600b802909be2434073419587b2064419f836f136e2d020c8c3d91ca100a6014812d0549052605a827910d904b60fb874e805304742e084df0052111c869812d00022414486853721d619fc0a4412d823a04b20a4c23b1d5503565a68ea91aa100a601480d5023a045c2e084df19ae47a47f584ab19a1035608e8ae880530474912814900520e9c5804029823a05242e084df0bce15cc869811701aa00a47f5819109560e9c5174191874e28ca0a4c5c109be179c2b9874f0002080206ad0d3074e2ab457a853115f1005e00b8ea916063a4400b405d920a15cc76f40299c5228fa00bc9050ae6489400b8a71002e02ac91289d7002e48941a78017244a00a46b583a7168100a62e091e90b42489426f866f03da2c040b28190802f137c48685c123d2168400b88370052059402e80d5029207b40c8c3a719a2335c3288b9e8293005c1a480d5802e0004093405d802e02ac02e8001140e0e5c4f7405d802e02ac5fa4029920a15cc1a68017120a15cc4ce4017920a15cc512801715e600040f68ab1072a2b0200bc0ab120a15cc2a885c123d2168491284df031605243378bc90b6a1d2c56a801700520fb428888a7116243cc3f481db039a2b2c2b28b28805324142b985c123d202ac02e84df0002243401482d700423afc0c886cf032a03520c8c00108ee112c13c801a81ab1b6c2d14029921a170444581bb08f5005e26f866f031624142b992250b4202ac2e091e9179216d40ec8ad5000200a43a585510a66173c1ee801707620f1c825882b105a438c8de85111b360fb40af80d5038201d456481ae81ab0bac00882cd1152035413c844b08ed05260ec80ab025b24142b982010e9d0356367846b033a06443e787328157137c48685c123d202ac45782a481570994424824c80bb017406a812d162202ac1ce8b0a815703540968b11244a2c3c51385c109be20e48f4866f121a261c055874b0ed61d6c7cb412d89be19bc0f992250a0e06043b5831a81ab017491284df025a20e43a7890d03ee20dc1d083a7174a2fcc53d89e301aa343a096c1f3244a4714096405186360c440c0815700a1017626f922503e60004126805c825b1dac0c08ea9106e30cc096405d921a434c0c0876b029202ac18d8ea9130e289c587805d158d07ce26f8845047207cc23d823f0e6908e642282fb047211ea0a4c1490ed602ac6198f8b135e25ea1adc74b21e10ade15b8e73057e3a0215bc2b7058a3b2a111ce9b0f7e3a8a053c59d0b36088c1ad40298b82137c119802906be030c02680a686bf08cc2e084df08fa06c4482856f0ace222a097cf970f7e3e52096c14920120c6c0b18b0a824f3adc6674123824e3e440978122811f3aa40478af7130a414c512412382463d8a047cea9155a2c145818b01011e3aa45808b03160a2bec24a8aac824f049c096414982921cfa179c2f3057e0b147b742f39f060adc7b9400b8902217c17982f5001617ec14a42978d4202dc14b406b817e01ac45d412f825e18747c8435d9b2636542d3435b9e723cdc2d3412f8c3a04ba0d6c64d03590d663a4898c82930c142cc8148869f0004666434d8002299a1a3c5d30d5a4b2219bc1b70411048e09481231eb5049e0938336825b3094098812c868b2f6c2d340e1807244bc28788890ff61fd40704141868e0d140a04347868e280425e8cdc868f12ec25c8a02868b0d1c1a28f41171a355a1a2c345095e280a1a3ccdd1aaa3d041a2c3451ab612c45004345898a) (ReplayFast.packedGroup 6 0x3a3207ecefb06663a5a057c0010426285402285050a7a019437588bb034603f478e8efb1dc638441f2803d07b20dfc05789ee81fb000407e8edd1dca3b6430d869d0e2e0f6413b80bf159a0e5c89340fd800214f429f85410a660dfc54d80bf1de630541f2803d015d02fe1ec827717f502be0a680af0002083c412884d10c220443ee886302da03f407f832f1d522eac6918517021d00fe1548226801302c407b832100ae3ad40158009000613fc29f85411bba377c6e880b502120dfc1ec80db043234945938bfb02ca0bec13b8a8306963794048803e80af00ac058800901ee18ec001853d0a7e14cc0748ddf1ba2015c6f4812104364484169843504fa01ae163865e80af378401e80b10832140c29e8533057e188410c8057086a378c0d684571bd60fc4441884680af0afc00083d90866379438b827715ae2b3427484e51ba61d24103402b81620024001859f0b3a166c29e85410b1a14cc21d843721d200ac0748ddf1ba20d7413a83d9034e00cc6f482bf0002086452640338e563d82015c59d0b3e02c407b83211d6a150487480090b3616341548219005637746ef8dd106ba0dfc13a81a7149500ae0588eb50552089410c800101ee0c842a090e90a6614f421b843b0c76000c1098505044e05c4099802b017e01ac45d80550066041413a83d900ae29340d38e3a820b0aa40008e8d1db2097c1bf82111359015e13a83d9182e29e435e817480670aa46d58dbd1b5a36841bf825d06662342015c0b101ee14cc29e84370a8243a41908eb50552089c09982250432000c12982a9000203c410280af03b20a546e482a9000214f429f85410a6600ac0198c14805700ac0928057020a2142129ceb5055200046fb8d9d1c9e04941bf8a9a8267086400081451b3a00cc72940f781ee0a1c0748eb51da202c41548219000239042a081331b8a43a47818275034e0f64526421197f60b9c603413381ee3c8c14380e91d6a3b4415482271e961884720803d0832084c50a8e1900562134240910110aa0fc422b8f3308663cfc38b8f0304ee44fa07bc28701d2000c20c80f70266389c7608a7d007a22243f88211035e3dac36d811d0622094c04f813b1b4e0b3c7004211800213fc11383091d9503de14380e91d6a012c0588003042614f4299821105520004113821903ba3c7c30f87bf053603dc0ba90c911be12040158e0b142a0b8c21b41758e1230e40ba82e585ca306a171c5050a7a14cc50a806b087636cc747817105c50c4610985050a7a14cc21b843504920232108c625050e03a475a804b0162000c10982a90002089c10c81dd0536084428787bf0d3a03dc1888a151bea00ac42987e706261b0c22b87171c6a10cc71b43118a0a14f4299843b086e36640b88175024a37d40358e2305c7097c47d8c1a82eb140450382e3142d03de282853d0a66023421b814502e903a600180f6811b023407443098f7e2d7c7548d62850f02c414d8133050e00246f742fb8012377c13b825d1bca00ec6eb42878266002414342b18562117c3df8f2285631efc6f7429b89fe20da143cdd10a1e378209fc59f0b361414046813f019a22ea141c3870506390418a8f0285070c5c18e8e2c840b0814273820082e31ca433987ee816313fc2828f050a06141418080b10429000e00182b109b2136c26e84190b3614f42c6853302e211fc31b828708760b4c08480a11d6a1aac0e08282850f18dc0848eb502421aac33d829a82e3000c15884dd08e22c740d740e19e9e0afc76a40618a7e15041a58def1bc2377c6ed8ddd1bae37946e6862506661e4c33682df13d5000e03091a90b361634001847f09fe140c0308f9f02e2086c75a845109fe374c72b8e691c3e02cc070406182e2166c2c6800308fe086c00082b109b2136c26e828704320b0427f85050a8214cc0bf81bf00c23b5478382c39e8609dc0c8417180020ac426c84dd02e20cdc0278da504323b5478380331b9105c615884dd0002136410481a3040e166c2c6800308fe140c26d845109fe0b047cf81710e922b7a0b8ce271d823b446ed831d03aa05c2160ced5001237c2001c2b109b213742288419042614142a081ab0582024487390e90002081c10e8eb5044e13fc282853d0a7e15042998c6f064a0c7c10c829500063b0c6d980331de5000e3108002852b3b2c77e8dbd006709d40c840038d3a0b0c46f88e3090244041f8800300660a541bf8daa85871a7400083130d8a466449d83590e920b9456642c180020ac426c84dd0517082473642838412395c228821309fe1414022806102fe397c70f861b007a0fc4440848105060a2c1138b1d142a398c75a8e4b005637da145ce5708a2166c2c6847f1ba6086c75a81d505810a0e141828a8563166c29e858d0a6611dc23c8437086a092411342ab870e29da145cdd3057a392a141c283163a3ad41548e4a85070aac141828a85570aac58e90131cc50a2e1508eb484db0ac44c340dd946a212a06dc00104da037432240d981b2036c5aa4157986a0b0c82690550f26413a056c2a7015a055c188821484db00047b580cf05ae03dc02586db0516094c17d870917121a6435283e304da1ccc13f83090552173484c905d090a3f9a184d0571fc641c4242907a85f707bc00042d785421c4c00042af9ed60002039c2af1d7e4884196843900e50a9e19682a6855f)))) (q (q (ReplayFast.packedGroup 6 0x34a4605833b06a2002c438403b9ab23aa45aa40358832000c0588305000e0c9418f80090432003c01c86b90b3e163401a803b04ee09d412e80a70446194c14887bf1b8900ee01a800f0162002410c8001000e0c7c192800309fe14fc01d8c110d7a0ac460b821d246e3ad44038bfb06fe3baa01dc419000602c41828007064a0c7c0048219001e0f6401c40358832000c0588305000e0c9418f80090432003c01c80010076087475a803518363aa456d4035800209dc13a83d91ab200d476e8ee31b56115c2198ee080770f6435c8d59183609dc13a803b1bc23c746d98433008d00ee22b845f1bc637942198d928073000475e8ef31e063b643df80351d6a08746ef845f1ab230c475482e101c500d61bf833b228e21c2007c0b1001208640008007063e0c9427f853f0a8200d41a5800f1d6a086c7a58ecb1dfa0f6401c9237100e09dc13a8f37017a36f201cc009001e3ad410d8ecb0162001c77e83d9064a3d2c29f8541063e00d41a58219000213fc01c880704ee071479b40398012003c75a821b1d9602c40038efd07b20c7c01a853f0a820d2c10c8001064a14cc3d38677052236f413a8bde801f14fc2a080b1000e0c7c01a834b065e002410c8325009e0c14109828d1daa003c7818efd1db21cdc113837f007e0bd48a987e11e02213c802400f8162001c18f80350012086419283050006003c1d8853f065e0004027821309fe14cc1ec80391dd63b94113803b0f4e3b8c13b880680770a3429f85410696167c2cd850522a6194c77391230d4203340d4803a80730f6400084ff0a0a0dfc05f8d291a4a002c2dc886902fe068c1ba874b122a3cfc7a58d2b22a622f201ac0b10012077410c8001000e0c7c192821309fe00e475a8035044e3d2c7658efd1dca0f641bf80bf14be34a468a8f370cee0ccc3f7819b044500e6058800904320004003831f04363b2c77e8ee507b200e45fb8e9a807314f429985c5026e10ea01ac0b100120864003831f064a013c0018213051a00d401c85c5007f14f4299843b086a04fc0328b7d1ca500e610980030162001c192831f0012086401a800100721714161403b9b56381413a84f48073084c00180b1000e0c9418f8009043200d414680a5060a10647688ec11d72376c39b803906fe00fc8a9824f094e00ec7678e0100aa369c08f8297109a21843f682f501120d5c043403f8162001c18f8eb906fe0c9476880090432000427f853f0a661e9c1aa8a5e806b000401a803d007e015e0b78190807b14fc29987a709fe3af47818efb1db23a341bf82611806302c3a58c08806b0a34052800122a600ac21980351bbe3bcc7818ed91d1a3c0405983e50c4a1cdc350820d10a611ca01ac03f006a00f46eb403f9d7246941bf8743162900f61ec80351d163a3c749837f08b2348201ac3d904ba2f7a015c02b0063377c75e8e8d1b5a3c04059825f006100ae00080350056377201ac37f006a3aa41ec91a5162900d65fd8d15234a0ccc13a8da080573ae46d58e8b1dce04ac1ec921280130024003802b04ca00ce0178de9057e376a015c53f0a6602c4003832500561e9c29e8435087600240848eb5063e013c00185050456104404f827d01be0184017806b024100be15e82c91d9500ae00481091d6a000c29e8533049210dc01980e08013001c0278003042614f42998009035e03cc06183110276050c02c843b04fe091a004c007000614f42998009087610d484d814301e6405a004c00704ca02c418f80030a7e1504914868b04fe3d8475a82a91d72469401f40078162000c29e853f0a8214cc07b863b0642001c015843b21d2002401780e905a23ad40d78ebd1d7209fc34680db14a20dfc1a58a8d113e2a0a017c0090a6614f401584370876001c0018ddb02120b2475a80331d9500260588219000203dc2a0802b21d2001c1908305006a03a475a8ebd1c4e3ae46d38a5106fe2a0c5258ea906a2002401740358a8200ac8748007000600d410d8ebd1c4e3b047658ddb14a2117c0ea8a30806b02c407b8541005643a400383211d6a3af47138eb91bb629441bf81d5145500ae00380b101ee0c8418280351d7a389c7608eb9007a015c10c821b044e3ad46ed837f03aa00aa02bc0b101ee0c8400380351d7218ec001853d0a7e150429982d3049209f421a834b234a0b1c32f81211d6a00fe1bf8caa806b001c01a8ecb035e0b240748dda806b001c05880f706420c1400184190002086401f8eb501d23af47138ec11d723b2c6ed81d5006a117c1b98ad1167222141b4881302d900fe20c80b101ee001c10c8321060a084c27b820f007e285475e8e271b1e3b0475c8ecb1c02053401e83e506fe188405b9139109a218488087dd10c60bdc1f983f100be016c19a87390a1a142c229858b03a200aa01fc28d016900ae0008b2715960da41a8816d0013002c4074007816203dc19083050832084c282802b00ae3ad40048a15007e067410c808d000e10cc0588eb5033a00041908003015e0dfc76e8ee51c0a3b8476c845702520f644fe40af9d6a0674000800319660f647798ef71c723bf422b89f2800f00fc0ce8001000e38dc7168e2b06fe02fa003c213142a02bc07e8edd1dc63b94745861b0d3a1c5c00340fd800214f429f85410a660dfc07e8e11017e305207ec37f0002209442688610fbe218c07e80bf0482) (q (ReplayFast.packedGroup 6 0x51403c80b50c7607ac3ae87a90cc206b40d286790e4e009c55b81510dde2aca013c02714160da4477402783161a6c178802714160e340168b2e806329bc41b8a4d152a2a4c24f8a96804f2cdc59f8a2d159a009c59d402d95962ca40138b2a80571ac4352886c8053002496491290f562c3430084b48047174c0f384b50c9e18c40d2400f95ba18642bf400b842e084c0048571004621b404b85ba8013002c7548009042a0e3c1d283a1000234a2005c00f001624d44cc84eb168600ac72c400b801e15c401484eb0716103c72c800a8053262c1c6839500022632007c00f07a615c41c5840f1cb1003e007802903da002c01481ed071600ae2b8840e8053047400b857103d600a400080db24320bbc7b59059025a103a014c77f0ae200a496487d70b22488c43983ca8053005c012872924f208040bd82170052065a012c5712595003e08e8017199e000406d82ef1ed602d2004c00f001215c4012817b2596084c10b872510d90096012840e801f1dfc8d0400b842a0e947634009802e1dfc2df822111ee0e02003c07b1991000e001805309fe0ffc1098503001208d44228001000e11b45c5830b02ee3ad40058431001e373c18f802b007a015c76a402b89fe141432c817f0b1a06dc04e85e91e6a3b5478383d90281003e27f80030012001c20282c11089002e0048003000e2e2c75a84ff07fe084c11a850302ee11b42028845000214f42a08533087a454c32986770062002c87481fb032a3a246ed8ecf04c640a2005c53f0a820c7c1a5802a800f002400182350002014c27f83ff0b3e16742cd85050b1a002c23780eb001e3ee4016800702fe08243f18e1f1b3a392c7298131034e09d44ba4007805a000c27f800f1f72002411a800b07fe03ac00080070a8214cc8aa81bf1b9e081c14a91990e920e62016c00309fe434c1ff400f8006002411a800b09fe0ffc1098505035603ac237800108a247d450a80650122003c8698208801f167c2ce859b0b1a1f8c7238df71c96398c729825d05d9002e0018009000e13fc1ff863d0b3614fc2c68533229e053c23e842f09b2003c6e787a70076002a007c009000608d4000854121d200d2005c50309fe1d9c7aa40098012002c07040098016002401c800300a613fc1ff863d0426140c282853f04321dbc8b0800f051210b40c2817f050630cc7688f4b1e063ccc38c868b06cd003e2cd85050b1a10bc04981ab08f9002e00480390006014c27f83ff0c7a084c2cd85030a0a1634299840508da002c10c82f9045a05dc3b78187005a0a240508183050630cc7688f3f1e063ccc38d83668017011c0014009807213fc00183ff0426140c29e853f000200fc0048059183e0684122865e8013000c000800b007e003c2a08e33000e014c27f83ff0c7a084c28185050a6600cc23780c3117601bc04980090d1606b470b87bf1d9638ec6de8037034e29ba01dc7bf1e9d002e00080030072014c1098505007e002c14480931176030c187400b8006096c18f8237000e016470b87bf00163b2a01cc4ff00060ffc29e853304fe09f48fa843d08da00e40198000807313fc00183ff0a7a14cc13f827d087a11b4029803922aa36940708218807313fc00183ff0a7a14cc13f827d087a136401d8035841213fc00183ff0a7a14cc21e84db08da014c282817f1c96394c6ce8e5f1c3e398c0d3871714dd00be70a8cce800f13fc00183ff0c7a084c2cd85030a8216342998007005e3ee4216800900021dbc3b383250cee4b04901817704d60a2a004c00304b60164190803500123b2a017c00709fe000c31e85030a7e14cc3d48766800f017c02a8039005e163402d800109fe000c1ff82130b361414217847d142a06ac4898091000e1cd43c840078a7e14cc3d3843f032a0174003405f807214fc29987a7005e016c7838dc91e863d5413d8793062e312c10c8d0e80b7000c27f83ff046a00ec0d78b1d006500be001802f008f092c01f402f805e011c10c8084808f13fc0018405005e211418f82c08073015401784ff00060ffc10985030a0a14cc7dc828f0602232c01c840522a601640008219008e05dc02d8eb50ca619dc0ca803080b3000c11a803f0cf6048201cc003029e01c4001858d0a661414017850300aa0c0427f8fb9051e232c21683ff0b3614fc0d78001043209ac02c92370072016e75e8a5111aa28ea02cc003035e00042998505005e140c02a830109fe3ee414788cb07fe1634216859b04d6086402c86730c9a1e4401b8ebd1da2017407340598432000427f83ff0bf2005c14540559df200ba023c21d0436053a01fc4ff1d6a06bc2028108801f3af427f82bf001e101477e403b8a7a14cc26e8e0c807338544ea82e5140d00be01780011d7500be76a802f006b0afc005402f8006096c195823500a613fc1ff85050a7a14cc202846d02123ad4090867b087a02840bf400f857a377a005c003046a014c27f83ff0c7a084c28185050a7e14cc77e8ee5035e00bc6f4846f018622ec121806f0d1609fc0d68e9b006e04e2004c003046a1ae402984ff07fe18f410985030a0a14fc29981af005e376c23780c31d8a22ec121806f0d1609fc0d691a504e23b3a003ced10a7e14cc3d38ec90f2635aa001c419000602c41828007064a0c7c00480010432003c01c80351d823ae48cc803b08be376c10e8eb506fe) (ReplayFast.packedGroup 6 0x18dc12d81b2807f42c449c80ed007a10043aa875100fd00f61ad8228806f00dc01e8d0f13c227ec683403d986a03641d3826c806f00dc3a8824d22ee42c201cc03501460854000803787420e8c5b64035804e18ec31887a2804f00dc06980370c66036c73380d10bfe180c01a8d65004e060405d883703ee434c00181c70c02427400086ff022608a401c874b201e037485b4027806e036c3198d6500a203442ff8603006e00d406d85c10c6618ac2f68001004e17ac0ab803b9a1e05845874039845234444f08d090c962e8a01bc6010047000401188fd000100d60d080da803300041d3801880632524243876322b100b66df82c502b500ae15e82bf1fb900a68ac8758804f11c40f740258f0600d2011c3070d8d007e056807704290036355895080132c74041400788e2326a001c0010006001c29c87850f16002406d8097240611b4125800d00ce18cc2e0822f046e0a1481a8768801b002400080070a72036c00b824b0b82480c2368d65012e1e2c3c2853f03da174c4a98837001618dc15c811919220552004d09d000e14e42a4853f0a9a07b400080091ed60b342e0920308d243641ee4009800600040038785001a02d413782510011003600680070f161e14005400d800e00342e0909d0a7e00042e980f907ba1f3405a90bd029100360038001213a3dac3c2800307c607f41ee80b503f209cc12887150019002e64a81e1042900266bc8767053a18ec04a4007800e00240ff89c301b6002a00dc12f03a60a92005c601038203ba004c009000e18040e086030002000c1ee83e310da02d41e381fd0c7609e431e80210606254c00681ea8013000412580070c66036c73390d3002e359431586370c6a0004001808f193200440108471120601ca003d09d0012005c0008f6b03da168408b80030146007c00b80db0002283c0008fa1056a001c7cd40098002174c004909d07ba0f8c1e381fd0036002c12287cf016a06bc0a48f6b0b8242f2005c0030fa20b542c887b703d602d40a48f6b00420c0c005800d992240d2005c567121a11bc4ad400983960bfc3dc87d0800f000412282d48007009c5bc800b00121dfc2b885d3005200c4001858d0b2217042df92072592001c3ae876102fa00b42f083250f3e1ea45738b3d016a012c7b5811501e2086400681f11f66049c56f8b0315e63e141c68acb00fa28aa006c3cb176608040938adf03b63f82003c0030b224b2490385bf0b1a00c4014802716f200243bf85710ba602e40068037000e09647018293214e008c017802504762bcc1cd8998804b00ac4df40078ae21dfc0068037000616fc0188591259202e4903858d0052009c00485d3000e02d48538023004a3aa401788cc806f396c3d4402f8246178c19c402b9d520262012c0290645008e24980c703d1001e2b8877f0f52003413f868d000616fc2e08027001a012c078862916f217842c88b1d019e481c2d480290012001c2ea80230c920e1c11d82ab19e6277c67a813519ed008e0178c5515bd001e1d883cb176608040118adf000e3aa40b18a6701ae2e62011cb870c920cf2006c0310006164401692c8800700c4001802d0062000c436807901864b243dc82a2800715c43bf87a916f218ec00190ed0ae2179c0188029004e002c004877f0ba606641d8800d004619e434681a517b6009405a80cf009642f401584f108d2169c0e181e502b201a410088bb25b2057c01b8ea9070e0e6c06a88a10de61a444cc403787ae3f9c0178adf173216f40ef81d680572dec078402595ce123c0644023801a2de431d800b0ae2179c01880090efe046c12c82990c1606943d28ae709224352006cb79001618ec3ae8571004e00a401890ed0bce000c192800d0ac2066432680230ba600e4327400f801e0202006c1990c121ee40f981a503ca17c40d680b5009608040c981bc800700c45bc800b0012140c45e80250c5a00340d6853b005606bc10c8003161900d62b887a8806300c42b8800916f616ea018c0310ae200d4876877f1f6a00a4013800b0ba61ea40c6803717b6193c0f38039a2d2080201bc5710efe1ea400492c9231644d201ac0090b2223d496440318ae22de400588bd159e0d4a014c0090efe15c400080291f6a041a014c001001615c417781ed004e2de43bf85d3003602d40d781490c7607347b582cd018a1ea433c85c10689009e014909d004d00a647b8b78804f15c400484e10b762de43bf8027222a07d408690ed0b224b2430680fb0ede00b43d48ae70052020c10c402d805612d2013c571001213842dd8b7900161dfc01680270bde135c2f3858f0b22164c08592c90df61be40bc8181079612d42f08031016a012c14080e51176063c0ae4031896a2b8c03885950296125c2a580a8804f00b4013809b0795009e01683b10ae200242708b790e82002c2e980271d5200d42c8859d0f7207ac87685e7027a0f2c0bc814706821b840318189006200dc97385ad144500de2308150806b009c7548571001213842dd8b790e824b2430680fb0ede00d40a88a43178e2f0c41b8a1108c2110425181650ab2226c273900d019e0c9403c40359d5200b41d88a67138a16b46644027804e2892016c00b0319009e2b8800909c2009c2dd8af70e062c0c35e8e872155009e2b884e10efe139c81389c709ce15c400484e10b762de43a0800b0efe))) (q (q (ReplayFast.packedGroup 5 0x442005c0b50e6a002c00e8249005d00a60158fcc804f072400086bf074e02ac84982bd1fb10096156800080330064065401f84962542005c017003e1e7c000800501b600944c88997133218e400587630ec21b041fe83ef2151009600b801f0f3e00047b580db000a009431c800b0ec61d841fe83a7141a03647ea4025874e286200fc79d01462742008c1e3002e307a007c01f0002004415790d314420e4c007401f800235947b5401180023dac0008075002e004436d80970ae206e41344011a1a6005c0e3800100ea007c0088021004e00941d386bf0d2a05a4856401f8002005c0e382dd21a615c400f86950cce4242013d0d3002e0004013857100861a5485682c5056a413c58e9074804f00040108011002e071c16e90d300ea0094021869521210096901846f21a6005c00285cf039a00c475f832d0ec2009c3d4802504ce153429f8df8804f000434986090ca60c1c0b9401f855e359486981b4803b08cc063823d0471002e3d1801d0d12091c00f917b0ac61e0c005401f8d12007412382a70092009c01480ad054e007c8ea818280530ca4014921d0efa0bf2014c0ad1d7e0a9a013c2a7015a0ecc75f401d91fa02d433e86890406004c0fc400d9f660b6a003c007215e42b43879090800f1c4484b870b0e2e4262002d09d000e00342f5801d00023dac06d8004803b001c00685eb01b615c462d802700020404198808a801b0854006801d1aca054a00ec00d000e316c013818100a21db4186400d80020e840038c5b004e0344165821f041609540098015008a20dc080819f144a059c03682b31f45001e0068001000e0aec00b80290039003600080070576009c014800d000e000415d88fd0053001c0fe909d000200840148f6a800f009c0008007020208c2011c01701b602d2006c00d0395007606d88fc800f000464d82d7000e4274000801d10da004c5a9829e800f07f40c0883703ee42740008007003a01e40168041009a3dac17985c12466434c0119275063600f2011c001213a01e47b585c1003a0054009886d056e07dc2e780f500461acc0e785a6800f000406d800701b6434c2e080010e26036c00082a1111606c2013c001004e0aec01a83e303fa060201ac0030072071c01a80270c7618dc3188001057617fc84e803b106e3dac01b403b807e000c01c81c7006a009c31d86370c62000412d82bb0c0217fc84e923321a6359437e90b11272000416f8837008e00ec3a58d050b0a344a023c40102ce153a01fc0030072071c01a80270c7618dc318800104b60aec30085ff213a07dc0fe8837008e3dac91990d30dfa0bac01f40478002009c15d88370c76) (ReplayFast.packedGroup 3 0x734012400787c600040018235001600640fe80070db60b441238b1d04f23dac006863b018a170423b84d9001e006a003c0190002000c11a8285106e002c0038235016a099412b8118800f0f8c00c81fd0002000c11a8285002220dc0008235001206cc0278c9104061804003400980120002005c0190002005c0518a0f01b63dac01440098c7635e41018013000f06ec05a40038032000c00085cf000a08ac13c8f6b0182170400b8007012e14cc15c400780020024001c0030032001c11f80008007000c00c4007800202d411980330b9e03e41f185e303ee002c0e382d9000e092400e802f0206009c4ec401d818e)) (q (ReplayFast.packedGroup 2 0x1400180010d8e00041378007000b000c000801f0032036c001847108ea00040028d6524ea243470780211d7d001e00088fd0007001c001816a800f000c00381cd0012008c00c4009803200240038003000218dc101801500260ba419380db07c6173c0fb85710b82434c3d2853f039e1aa2004c0070006) (ReplayFast.packedGroup 1 0xa00041cb8e9d000500060008eb2800b00047508cb28007333c000c019213a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24543 : (runProg 6 (evenMask 217) (s24543,get4 s24543 0) p24543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R Z7228 u88 88) u92 92),(R u1 Z3 1)⟩,⟨(R Z824 u78 78),Z4863,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,(R Z5366 u93 93),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6122 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z160,Z3632,(R (R Z7646 u88 88) u92 92),Z160⟩,⟨Z1025,(R Z5000 u126 126),Z1025,Z1025⟩,⟨Z1995,(R (R Z5462 u93 93) u126 126),Z1995,Z1995⟩,⟨Z2668,Z6334,Z2668,Z2668⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨(R Z1305 u93 93),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5621,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R Z6558 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4751 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1474 30),Z5209,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2306 45),Z5843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R (R Z6817 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z906,(R Z4905 u78 78),Z906,Z906⟩,⟨Z1858,Z5383,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6174,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3683,(R Z7754 u92 92),Z187⟩,⟨(R Z1093 u93 93),Z5026,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2051,(R (R (R Z5510 u23 23) u87 87) u93 93),Z2051,Z2051⟩,⟨(R u49 Z2694 49),Z6392,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z3992,Z356,Z356⟩,⟨Z1342,(R Z5135 u78 78),Z1342,Z1342⟩,⟨Z2206,(R Z5709 u93 93),Z2206,Z2206⟩,⟨(R Z2865 u64 64),Z6640,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4770 u23 23) u87 87),Z559,Z559⟩,⟨(R u30 Z1536 30),(R Z5236 u93 93),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u128 128),Z6897,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7432 u88 88),(R u65 Z62 65)⟩,⟨(R Z959 u23 23),(R Z4926 u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z5408,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z6226,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z5071 u78 78) u126 126),Z1111,Z1111⟩,⟨Z2067,(R (R (R Z5539 u23 23) u87 87) u93 93),Z2067,Z2067⟩,⟨Z2754,(R Z6466 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z390,(R Z4211 u93 93),Z390,Z390⟩,⟨Z1403,(R Z5154 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2234 107),(R (R Z5741 u93 93) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,Z6684,Z2946,Z2946⟩⟩,⟨⟨(R Z617 u92 92),Z4801,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1594 u23 23),Z5269,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2357 109),Z6018,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u30 Z3177 30),(R (R Z6970 u64 64) u128 128),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R Z7527 u92 92),(R u65 Z115 65)⟩,⟨Z996,(R Z4964 u126 126),Z996,Z996⟩,⟨Z1964,(R (R (R Z5429 u23 23) u87 87) u126 126),Z1964,Z1964⟩,⟨Z2628,(R Z6276 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z272,Z3811,Z272,Z272⟩,⟨Z1218,(R (R Z5091 u78 78) u93 93),Z1218,Z1218⟩,⟨Z2090,(R (R Z5580 u23 23) u87 87),Z2090,Z2090⟩,⟨(R Z2786 u126 126),Z6510,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z466,(R Z4514 u93 93),Z466,Z466⟩,⟨Z1426,(R Z5184 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2250 43),Z5776,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2987,(R Z6732 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R Z749 u16 16),Z4835,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5333 u23 23) u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6074,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3324,(R (R Z7056 u16 16) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z7255 u92 92),(R u1 Z9 1)⟩,⟨(R Z829 u78 78),Z4867,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1789 43),(R Z5370 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z6132 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z3641,(R Z7669 u88 88),Z164⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5007 u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2018,Z5482,Z2018,Z2018⟩,⟨Z2672,(R Z6354 u88 88),Z2672,Z2672⟩⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,⟨Z1310,(R (R Z5116 u78 78) u93 93),Z1310,Z1310⟩,⟨Z2169,Z5635,Z2169,Z2169⟩,⟨Z2840,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z512,(R Z4756 u78 78),Z512,Z512⟩,⟨(R u30 Z1521 30),Z5214,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2311 45),(R Z5871 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),(R Z6844 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7401 u92 92),(R u65 Z34 65)⟩,⟨Z923,(R Z4909 u78 78),Z923,Z923⟩,⟨Z1863,Z5390,Z1863,Z1863⟩,⟨(R u49 Z2532 49),(R Z6188 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3708,(R (R Z7829 u64 64) u128 128),Z191⟩,⟨(R u30 Z1097 30),(R Z5056 u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2055,(R (R Z5520 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u113 Z2713 113),(R Z6412 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R (R (R Z4134 u23 23) u78 78) u87 87),Z363,Z363⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5139 u78 78) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z5715 u93 93) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,Z6654,Z2872,Z2872⟩⟩,⟨⟨(R Z586 u16 16),(R Z4782 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1540 30),(R Z5256 u126 126),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨Z2329,(R Z5984 u88 88),Z2329,Z2329⟩,⟨(R (R Z3103 u92 92) u128 128),Z6911,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R Z7449 u92 92),(R u65 Z66 65)⟩,⟨(R Z983 u87 87),Z4939,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5413 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z6244 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1115 30),(R Z5076 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2077,(R (R Z5545 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2763,(R Z6474 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z400 u88 88),Z4296,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1409 u92 92),(R Z5161 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2238 107),(R Z5751 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2957,Z6692,Z2957,Z2957⟩⟩,⟨⟨(R u45 Z627 45),Z4810,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1608,(R Z5275 u126 126),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R Z6978 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R Z7574 u88 88),(R u65 Z125 65)⟩,⟨Z1000,(R (R Z4970 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1973,Z5446,Z1973,Z1973⟩,⟨Z2647,(R Z6286 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z285,Z3818,Z285,Z285⟩,⟨(R Z1222 u23 23),(R Z5098 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2094,(R (R (R Z5586 u23 23) u87 87) u126 126),Z2094,Z2094⟩,⟨Z2795,Z6524,Z2795,Z2795⟩⟩,⟨⟨Z477,(R Z4549 u93 93),Z477,Z477⟩,⟨Z1430,(R (R Z5188 u78 78) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R Z5784 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2994 u126 126),(R (R Z6767 u16 16) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z767,Z4841,Z767,Z767⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5339 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z6086,Z2483,Z2483⟩,⟨Z3339,(R (R (R Z7136 u64 64) u92 92) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4881 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5374,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6150,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3660,(R (R (R Z7681 u64 64) u88 88) u128 128),Z176⟩,⟨(R Z1064 u23 23),(R Z5011 u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2032,Z5494,Z2032,Z2032⟩,⟨Z2676,Z6376,Z2676,Z2676⟩⟩,⟨⟨(R Z347 u87 87),Z3880,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1314 30),(R (R Z5125 u78 78) u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2176,Z5651,Z2176,Z2176⟩,⟨Z2847,Z6614,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),(R Z4760 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1526 30),(R Z5220 u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2316 109),Z5911,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,(R (R Z6873 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7411 u88 88),(R u1 Z38 1)⟩,⟨Z930,(R Z4913 u78 78),Z930,Z930⟩,⟨Z1879,(R Z5395 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2552 113),Z6206,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R (R Z7848 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1102,(R (R Z5062 u78 78) u93 93),Z1102,Z1102⟩,⟨Z2059,(R (R (R Z5530 u23 23) u87 87) u126 126),Z2059,Z2059⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R Z4150 u78 78),Z372,Z372⟩,⟨Z1361,(R (R Z5145 u78 78) u93 93),Z1361,Z1361⟩,⟨(R u43 Z2225 43),(R Z5724 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6664,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4791,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R Z5261 u93 93),Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z5998,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3115 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,Z7484,(R u65 Z70 65)⟩,⟨(R Z988 u87 87),(R Z4950 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,(R (R Z5419 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z6252 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z249,Z3765,Z249,Z249⟩,⟨Z1140,(R Z5080 u78 78),Z1140,Z1140⟩,⟨Z2081,(R (R (R Z5557 u23 23) u87 87) u126 126),Z2081,Z2081⟩,⟨Z2773,(R Z6486 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z429,(R Z4361 u126 126),Z429,Z429⟩,⟨Z1418,(R Z5167 u78 78),Z1418,Z1418⟩,⟨Z2242,(R Z5759 u126 126),Z2242,Z2242⟩,⟨Z2962,(R (R Z6706 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4816 u23 23) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5305 u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6034,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R (R Z7622 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z4976 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1985,Z5451,Z1985,Z1985⟩,⟨Z2659,Z6294,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u78 78),Z3829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1254,Z1254⟩,⟨Z2098,(R Z5607 u93 93),Z2098,Z2098⟩,⟨Z2815,(R Z6540 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z485,(R Z4731 u126 126),Z485,Z485⟩,⟨Z1434,(R (R Z5192 u78 78) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2274 107),Z5797,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2998 u126 126),Z6788,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z810,(R Z4850 u93 93),Z810,Z810⟩,⟨Z1754,Z5349,Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R Z7184 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R (R Z7332 u16 16) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4901 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5379,Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6162,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3672,(R (R (R Z7686 u64 64) u88 88) u128 128),Z181⟩,⟨Z1078,Z5015,Z1078,Z1078⟩,⟨Z2046,(R Z5504 u126 126),Z2046,Z2046⟩,⟨Z2681,Z6384,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),Z3884,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1324 30),(R Z5130 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2202,(R (R Z5661 u93 93) u126 126),Z2202,Z2202⟩,⟨Z2856,(R (R Z6628 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4766 u78 78) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1531 30),(R (R Z5225 u23 23) u87 87),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),(R Z6885 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z7422 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z934,(R Z4918 u78 78),Z934,Z934⟩,⟨Z1886,Z5400,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6216,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1107,(R Z5067 u78 78),Z1107,Z1107⟩,⟨Z2063,(R (R (R Z5535 u23 23) u87 87) u93 93),Z2063,Z2063⟩,⟨Z2734,(R Z6450 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z381,Z4194,Z381,Z381⟩,⟨Z1384,(R Z5149 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2229 107),(R Z5731 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2911 49),Z6676,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z612 u92 92),Z4796,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,(R Z5265 u93 93),Z1585,Z1585⟩,⟨(R u45 Z2337 45),Z6010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3145 109),(R (R Z6945 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R (R Z7502 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z992,(R Z4955 u93 93),Z992,Z992⟩,⟨Z1956,(R (R Z5425 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R Z6268 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3774,Z263,Z263⟩,⟨(R Z1146 u94 94),(R Z5085 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2086,(R (R Z5573 u23 23) u87 87),Z2086,Z2086⟩,⟨(R Z2782 u126 126),(R Z6494 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4379 u23 23) u87 87) u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1422,(R Z5173 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2246 43),(R Z5766 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2970,(R Z6715 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z724,(R (R (R Z4824 u23 23) u87 87) u126 126),Z724,Z724⟩,⟨(R u30 Z1636 30),(R (R Z5313 u23 23) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2456 u64 64),Z6048,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,Z7031,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z152,Z3608,(R (R Z7629 u64 64) u128 128),Z152⟩,⟨Z1008,Z4988,Z1008,Z1008⟩,⟨Z1991,(R Z5457 u93 93),Z1991,Z1991⟩,⟨Z2663,Z6318,Z2663,Z2663⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1283,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5613,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2827,(R Z6548 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z501,(R Z4740 u93 93),Z501,Z501⟩,⟨(R u30 Z1467 30),Z5200,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2278 107),Z5818,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3016 43),Z6801,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z820,(R Z4858 u93 93),Z820,Z820⟩,⟨Z1774,Z5362,Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z6108 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3378,(R (R Z7201 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R Z7234 u88 88),(R u1 Z4 1)⟩,⟨(R Z825 u78 78),Z4864,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1781,(R Z5367 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z6124 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z161,Z3635,(R (R Z7647 u88 88) u92 92),Z161⟩,⟨Z1031,(R Z5002 u93 93),Z1031,Z1031⟩,⟨Z1996,(R Z5463 u93 93),Z1996,Z1996⟩,⟨Z2669,Z6342,Z2669,Z2669⟩⟩,⟨⟨Z318,Z3862,Z318,Z318⟩,⟨(R Z1306 u93 93),(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5622,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z6562 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z509,(R Z4752 u78 78),Z509,Z509⟩,⟨(R u30 Z1475 30),Z5210,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2308 45),(R Z5852 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3035 107),(R Z6825 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z908,(R Z4906 u78 78),Z908,Z908⟩,⟨Z1859,Z5385,Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z188,Z3684,(R Z7755 u92 92),Z188⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5045 u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2052,(R (R Z5514 u23 23) u87 87),Z2052,Z2052⟩,⟨(R u49 Z2700 49),Z6394,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z357,(R Z4042 u126 126),Z357,Z357⟩,⟨Z1343,(R (R Z5136 u78 78) u126 126),Z1343,Z1343⟩,⟨(R u43 Z2212 43),(R Z5710 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),Z6646,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z565,(R Z4773 u93 93),Z565,Z565⟩,⟨(R u30 Z1537 30),Z5244,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2326 109),Z5976,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6901 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R (R (R Z7433 u64 64) u88 88) u128 128),(R u65 Z63 65)⟩,⟨Z970,Z4927,Z970,Z970⟩,⟨(R u45 Z1904 45),Z5409,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1112 30),(R Z5072 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2068,(R (R (R (R Z5540 u23 23) u87 87) u93 93) u126 126),Z2068,Z2068⟩,⟨Z2756,(R Z6468 u88 88),Z2756,Z2756⟩⟩,⟨⟨Z392,(R Z4212 u93 93),Z392,Z392⟩,⟨Z1404,(R (R Z5155 u78 78) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2235 107),(R (R Z5745 u93 93) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R (R Z6686 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z618,(R Z4802 u93 93),Z618,Z618⟩,⟨(R Z1597 u23 23),Z5270,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3179 u64 64),(R (R Z6972 u88 88) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z116 65)⟩,⟨Z997,(R (R Z4967 u23 23) u87 87),Z997,Z997⟩,⟨Z1966,Z5442,Z1966,Z1966⟩,⟨Z2633,(R Z6278 u16 16),Z2633,Z2633⟩⟩,⟨⟨Z273,Z3813,Z273,Z273⟩,⟨Z1219,(R Z5093 u78 78),Z1219,Z1219⟩,⟨Z2091,(R (R (R Z5582 u23 23) u87 87) u126 126),Z2091,Z2091⟩,⟨Z2787,Z6514,Z2787,Z2787⟩⟩,⟨⟨Z471,(R Z4537 u93 93),Z471,Z471⟩,⟨Z1427,(R (R Z5185 u78 78) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2251 43),(R Z5777 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2988,(R Z6736 u88 88),Z2988,Z2988⟩⟩,⟨⟨Z750,(R Z4836 u126 126),Z750,Z750⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R Z5335 u23 23) u87 87),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2476,Z6078,Z2476,Z2476⟩,⟨Z3325,(R (R Z7106 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3401,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4873,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R (R Z5371 u93 93) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),Z6142,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z165,Z3653,(R (R (R Z7672 u64 64) u88 88) u128 128),Z165⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5008 u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2020,(R Z5486 u126 126),Z2020,Z2020⟩,⟨Z2673,Z6358,Z2673,Z2673⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨Z1311,(R Z5117 u78 78),Z1311,Z1311⟩,⟨Z2170,(R Z5636 u126 126),Z2170,Z2170⟩,⟨Z2841,Z6602,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4757 u78 78) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1522 30),Z5215,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2312 45),(R Z5872 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3044 107),(R Z6846 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7406,Z35⟩,⟨Z924,(R (R Z4910 u78 78) u93 93),Z924,Z924⟩,⟨Z1873,Z5392,Z1873,Z1873⟩,⟨(R u113 Z2549 113),Z6190,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z192,Z3710,(R (R Z7839 u64 64) u128 128),Z192⟩,⟨Z1098,(R Z5057 u78 78),Z1098,Z1098⟩,⟨Z2056,(R (R (R Z5521 u23 23) u87 87) u93 93),Z2056,Z2056⟩,⟨(R u113 Z2714 113),Z6424,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R (R (R Z4135 u23 23) u78 78) u87 87),Z365,Z365⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5141 u78 78) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),(R Z5716 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4785 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1541 30),(R Z5258 u93 93),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2330 45),Z5986,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6913,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R Z7451 u92 92),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),(R Z4941 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5415 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2591 49),(R (R Z6246 u16 16) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R (R Z5077 u78 78) u93 93),Z1127,Z1127⟩,⟨Z2078,(R (R Z5547 u23 23) u87 87),Z2078,Z2078⟩,⟨Z2764,(R Z6478 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z402 u88 88),(R Z4325 u93 93),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(R Z5162 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z5752 u93 93) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,Z6694,Z2958,Z2958⟩⟩,⟨⟨(R u45 Z628 45),(R Z4811 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5276,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R Z6980 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z4971 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1979,Z5447,Z1979,Z1979⟩,⟨Z2648,(R Z6288 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨(R Z1223 u23 23),(R Z5099 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2095,(R Z5587 u93 93),Z2095,Z2095⟩,⟨(R Z2809 u23 23),Z6526,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z478,(R Z4551 u93 93),Z478,Z478⟩,⟨Z1431,(R Z5189 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z5786 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2995 u126 126),Z6779,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z772,Z4846,Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u128 128),Z6090,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3351,(R (R Z7162 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z7320 u16 16) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4891,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5376,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6152,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3661,(R Z7682 u88 88),Z177⟩,⟨(R Z1065 u23 23),Z5012,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2041,Z5500,Z2041,Z2041⟩,⟨Z2677,Z6378,Z2677,Z2677⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨(R u30 Z1318 30),(R Z5126 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2177,(R Z5652 u126 126),Z2177,Z2177⟩,⟨Z2850,Z6618,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),(R Z4763 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1527 30),Z5221,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2317 109),Z5954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,Z6874,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z7413 u92 92),(R u1 Z39 1)⟩,⟨Z931,(R Z4914 u78 78),Z931,Z931⟩,⟨Z1882,Z5396,Z1882,Z1882⟩,⟨(R u113 Z2553 113),Z6208,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R (R Z7850 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u30 Z1103 30),(R Z5064 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2060,(R (R (R Z5532 u23 23) u87 87) u93 93),Z2060,Z2060⟩,⟨(R u113 Z2725 113),Z6444,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4172 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1362,(R (R (R Z5146 u78 78) u93 93) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2226 107),(R Z5726 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6666,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z593,Z4792,Z593,Z593⟩,⟨Z1578,(R Z5262 u93 93),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z6002,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),Z6933,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R (R Z7485 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z989,Z4951,Z989,Z989⟩,⟨Z1949,(R (R (R Z5420 u23 23) u87 87) u93 93),Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z3767,Z258,Z258⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5082 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2082,(R (R Z5560 u23 23) u87 87),Z2082,Z2082⟩,⟨Z2776,(R Z6488 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R Z4363 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z5169 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z5760,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R (R Z6708 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4820 u23 23) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1625,(R Z5308 u126 126),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),Z7018,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7623,Z139⟩,⟨Z1005,(R (R (R Z4977 u23 23) u87 87) u126 126),Z1005,Z1005⟩,⟨Z1988,(R Z5452 u126 126),Z1988,Z1988⟩,⟨Z2660,(R Z6302 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1275,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1275,Z1275⟩,⟨Z2099,Z5608,Z2099,Z2099⟩,⟨Z2816,(R Z6542 u92 92),Z2816,Z2816⟩⟩,⟨⟨Z488,(R Z4733 u78 78),Z488,Z488⟩,⟨Z1435,(R (R Z5194 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u107 Z2275 107),(R Z5812 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3005 43),Z6789,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z811,(R Z4851 u93 93),Z811,Z811⟩,⟨Z1755,(R Z5350 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2491 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,(R Z7185 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u65 Z24 65)⟩,⟨Z883,Z4902,Z883,Z883⟩,⟨Z1841,(R Z5380 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2525 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z3675,(R (R (R Z7687 u64 64) u88 88) u128 128),Z184⟩,⟨(R (R Z1089 u87 87) u93 93),Z5017,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2048,Z5505,Z2048,Z2048⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3885,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1325 30),(R Z5131 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2203,(R Z5670 u126 126),Z2203,Z2203⟩,⟨Z2859,Z6630,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),(R Z4767 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1532 30),(R (R Z5231 u23 23) u87 87),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2322 109),Z5964,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),Z6888,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7424 u88 88) u92 92),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4919 u78 78) u126 126),Z936,Z936⟩,⟨Z1887,(R Z5401 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z6218,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1108,(R Z5068 u78 78),Z1108,Z1108⟩,⟨Z2064,(R (R (R Z5536 u23 23) u87 87) u93 93),Z2064,Z2064⟩,⟨Z2745,(R Z6452 u88 88),Z2745,Z2745⟩⟩,⟨⟨Z383,Z4196,Z383,Z383⟩,⟨Z1397,(R Z5150 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z5734 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2916,Z6678,Z2916,Z2916⟩⟩,⟨⟨(R Z614 u92 92),(R Z4797 u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1588,(R (R Z5266 u93 93) u126 126),Z1588,Z1588⟩,⟨(R u45 Z2338 45),Z6012,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6959 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3548,(R Z7507 u88 88),(R u1 Z99 1)⟩,⟨Z993,Z4960,Z993,Z993⟩,⟨Z1959,(R (R Z5426 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2616 113),(R Z6270 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5086 u78 78) u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2087,(R (R (R Z5575 u23 23) u87 87) u126 126),Z2087,Z2087⟩,⟨Z2783,(R Z6496 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4380 u23 23) u87 87) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1423,(R (R Z5176 u78 78) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z5769,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,(R Z6719 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4825 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5328 u23 23) u87 87),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R Z2457 u16 16),(R Z6054 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z156,Z3609,(R (R Z7631 u64 64) u128 128),Z156⟩,⟨Z1009,(R Z4989 u126 126),Z1009,Z1009⟩,⟨Z1992,(R Z5459 u93 93),Z1992,Z1992⟩,⟨Z2664,Z6322,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1284,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5614,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2830,(R Z6550 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z505,Z4741,Z505,Z505⟩,⟨(R u30 Z1468 30),Z5201,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2299 45),(R Z5826 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),Z6802,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z821,Z4859,Z821,Z821⟩,⟨Z1775,(R Z5363 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2499 49),Z6110,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3380,(R Z7215 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u1 Z5 1)⟩,⟨(R Z826 u78 78),Z4865,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1782,(R Z5368 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z162,Z3637,(R (R Z7648 u88 88) u92 92),Z162⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5003 u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2006,(R Z5479 u126 126),Z2006,Z2006⟩,⟨Z2670,(R (R Z6346 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z321 u23 23),Z3863,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1307,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5623 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R Z6564 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,(R Z5211 u93 93),Z1492,Z1492⟩,⟨(R u45 Z2309 45),(R Z5868 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7398,(R u65 Z31 65)⟩,⟨Z920,(R (R (R Z4907 u23 23) u78 78) u87 87),Z920,Z920⟩,⟨Z1861,Z5387,Z1861,Z1861⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3688,(R (R (R Z7758 u64 64) u92 92) u128 128),Z189⟩,⟨Z1095,(R Z5049 u126 126),Z1095,Z1095⟩,⟨Z2053,(R (R Z5517 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u113 Z2708 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R Z4077 u93 93),Z359,Z359⟩,⟨Z1353,(R Z5137 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z5711 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z6648,Z2867,Z2867⟩⟩,⟨⟨Z573,Z4775,Z573,Z573⟩,⟨(R u30 Z1538 30),(R Z5245 u126 126),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2327 109),Z5980,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6904,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R (R Z7443 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z971,(R Z4935 u126 126),Z971,Z971⟩,⟨Z1913,(R Z5410 u126 126),Z1913,Z1913⟩,⟨(R u49 Z2586 49),(R Z6234 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1113 30),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2069,(R (R (R Z5541 u23 23) u87 87) u93 93),Z2069,Z2069⟩,⟨Z2757,(R Z6470 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z394,(R Z4245 u126 126),Z394,Z394⟩,⟨(R Z1407 u92 92),(R Z5156 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2236 107),(R (R Z5748 u93 93) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R (R Z6688 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z622 45),Z4804,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1604,Z5271,Z1604,Z1604⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨Z3211,(R Z6975 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7568 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z998,(R (R (R Z4968 u23 23) u87 87) u93 93),Z998,Z998⟩,⟨Z1967,(R Z5443 u93 93),Z1967,Z1967⟩,⟨Z2645,(R Z6280 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z276,Z3816,Z276,Z276⟩,⟨Z1220,(R Z5094 u78 78),Z1220,Z1220⟩,⟨Z2092,(R (R Z5583 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2789,Z6518,Z2789,Z2789⟩⟩,⟨⟨Z472,(R Z4539 u93 93),Z472,Z472⟩,⟨Z1428,(R Z5186 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2252 43),Z5779,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2992,(R (R Z6763 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z753,(R Z4838 u93 93),Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5336 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,Z6082,Z2479,Z2479⟩,⟨Z3327,(R Z7112 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,Z7279,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4874 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5372 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6144,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z3654,(R (R (R Z7677 u64 64) u88 88) u128 128),Z174⟩,⟨Z1042,(R Z5009 u93 93),Z1042,Z1042⟩,⟨Z2021,Z5487,Z2021,Z2021⟩,⟨Z2674,(R Z6362 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨(R u30 Z1312 30),(R Z5119 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2173,Z5647,Z2173,Z2173⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z521 43),(R Z4758 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1523 30),Z5218,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2314 109),Z5875,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7407,(R u1 Z36 1)⟩,⟨Z926,(R Z4911 u78 78),Z926,Z926⟩,⟨Z1875,Z5393,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R Z6194 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z193,Z3712,(R (R Z7845 u64 64) u128 128),Z193⟩,⟨Z1099,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨Z2057,(R (R Z5528 u23 23) u87 87),Z2057,Z2057⟩,⟨(R u113 Z2718 113),Z6428,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,(R (R (R Z4136 u23 23) u78 78) u87 87),Z366,Z366⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5143 u78 78) u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R Z5721 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6660,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4788 u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1544 30),(R Z5259 u93 93),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 Z2331 45),(R Z5990 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z6916 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),Z4942,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1930 109),Z5416,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1128,(R Z5078 u78 78),Z1128,Z1128⟩,⟨Z2079,(R (R Z5548 u23 23) u87 87),Z2079,Z2079⟩,⟨Z2770,(R Z6480 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4357,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u92 92),(R (R Z5163 u78 78) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2240 107),Z5756,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2959,Z6696,Z2959,Z2959⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4814 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1621 u93 93),(R Z5283 u126 126),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6030,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3250,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3583,(R Z7593 u92 92),(R u65 Z127 65)⟩,⟨Z1002,(R (R Z4972 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1981,Z5449,Z1981,Z1981⟩,⟨Z2650,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z292,Z3825,Z292,Z292⟩,⟨(R Z1224 u23 23),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2096,(R Z5598 u93 93),Z2096,Z2096⟩,⟨(R Z2810 u23 23),(R (R Z6530 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z480,(R Z4582 u126 126),Z480,Z480⟩,⟨Z1432,(R (R Z5190 u78 78) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z5787,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2996,Z6780,Z2996,Z2996⟩⟩,⟨⟨Z773,(R Z4847 u126 126),Z773,Z773⟩,⟨Z1731,Z5343,Z1731,Z1731⟩,⟨(R Z2485 u128 128),Z6092,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3353,(R Z7175 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R (R Z7322 u16 16) u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4892 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5377,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z6156,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3670,(R Z7683 u88 88),Z179⟩,⟨Z1067,Z5013,Z1067,Z1067⟩,⟨Z2043,(R Z5501 u126 126),Z2043,Z2043⟩,⟨Z2679,Z6380,Z2679,Z2679⟩⟩,⟨⟨(R Z349 u87 87),Z3882,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1319 30),(R (R Z5127 u78 78) u93 93),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2178,(R Z5653 u93 93),Z2178,Z2178⟩,⟨Z2852,Z6620,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z545 107),(R Z4764 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1528 30),(R (R Z5223 u23 23) u87 87),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2319 109),Z5956,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),(R (R Z6880 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7418,(R u1 Z40 1)⟩,⟨Z932,(R Z4915 u78 78),Z932,Z932⟩,⟨Z1884,Z5398,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z6210,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R (R Z7851 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R u30 Z1104 30),(R Z5065 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2061,(R (R (R Z5533 u23 23) u87 87) u93 93),Z2061,Z2061⟩,⟨(R u113 Z2726 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4182 u78 78) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1364,(R (R Z5147 u78 78) u93 93),Z1364,Z1364⟩,⟨(R u107 Z2227 107),(R Z5729 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z596,Z4794,Z596,Z596⟩,⟨Z1582,(R Z5263 u93 93),Z1582,Z1582⟩,⟨(R u45 Z2335 45),Z6006,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3125 45),(R Z6934 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R (R Z7488 u64 64) u128 128),Z88⟩,⟨Z990,(R (R Z4952 u23 23) u87 87),Z990,Z990⟩,⟨Z1950,(R (R Z5421 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2612 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3769,Z261,Z261⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5083 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2083,(R (R Z5569 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2779,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4370 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1420,(R (R Z5170 u78 78) u126 126),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z5763,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,(R (R Z6710 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4822 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1626 30),(R Z5310 u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3603,(R (R Z7626 u64 64) u128 128),Z141⟩,⟨Z1006,(R (R Z4978 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1989,Z5453,Z1989,Z1989⟩,⟨Z2661,Z6306,Z2661,Z2661⟩⟩,⟨⟨(R Z297 u78 78),Z3835,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1276,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1276,Z1276⟩,⟨Z2100,Z5609,Z2100,Z2100⟩,⟨Z2818,(R Z6544 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z495,Z4735,Z495,Z495⟩,⟨Z1436,(R Z5197 u93 93),Z1436,Z1436⟩,⟨(R u107 Z2276 107),(R Z5814 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3009 43),(R (R Z6792 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z812,(R Z4855 u93 93),Z812,Z812⟩,⟨Z1756,(R Z5352 u93 93),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6102,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,(R Z7192 u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z904,(R Z4903 u126 126),Z904,Z904⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3677,(R (R (R Z7696 u64 64) u92 92) u128 128),Z185⟩,⟨(R (R Z1090 u87 87) u93 93),Z5018,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2049,(R Z5506 u126 126),Z2049,Z2049⟩,⟨(R u49 Z2688 49),Z6388,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R u30 Z1326 30),(R Z5132 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2204,(R Z5678 u126 126),Z2204,Z2204⟩,⟨(R Z2861 u64 64),Z6634,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4768,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1534 30),(R (R Z5232 u23 23) u87 87),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2323 109),(R Z5966 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z6889 u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7429 u88 88),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),(R Z4920 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1888,Z5402,Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z6220,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1109 30),(R Z5069 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2065,(R (R (R Z5537 u23 23) u87 87) u93 93),Z2065,Z2065⟩,⟨Z2748,(R (R Z6454 u88 88) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z384,(R Z4209 u93 93),Z384,Z384⟩,⟨Z1398,(R Z5151 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R (R Z5736 u93 93) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z615 u92 92),Z4798,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1591,(R Z5267 u93 93),Z1591,Z1591⟩,⟨(R u45 Z2339 45),Z6014,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u30 Z3165 30),(R Z6961 u92 92),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u1 Z100 1)⟩,⟨Z994,Z4961,Z994,Z994⟩,⟨Z1961,(R (R Z5427 u23 23) u87 87),Z1961,Z1961⟩,⟨(R u113 Z2617 113),(R Z6272 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨Z1214,(R Z5087 u78 78),Z1214,Z1214⟩,⟨Z2088,(R (R Z5577 u23 23) u87 87),Z2088,Z2088⟩,⟨(R Z2784 u126 126),Z6506,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4382 u23 23) u87 87),Z455,Z455⟩,⟨Z1424,(R Z5177 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2248 43),Z5770,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2976,(R Z6721 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),(R Z4827 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R Z5329 u23 23) u87 87) u93 93),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6058,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3321,(R (R Z7033 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3613,(R (R Z7632 u64 64) u128 128),Z158⟩,⟨Z1018,Z4990,Z1018,Z1018⟩,⟨Z1993,(R Z5460 u93 93),Z1993,Z1993⟩,⟨Z2665,Z6326,Z2665,Z2665⟩⟩,⟨⟨Z305,Z3859,Z305,Z305⟩,⟨(R Z1302 u93 93),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5615 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2834,(R Z6554 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R Z506 u78 78),Z4748,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1470 30),Z5203,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2300 45),(R Z5835 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),(R (R Z6805 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z822,Z4860,Z822,Z822⟩,⟨Z1778,(R Z5364 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z6112,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R (R Z7226 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R (R Z7247 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),(R Z4866 u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1784,(R Z5369 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z6130 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z3639,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z163⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5005 u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2017,Z5480,Z2017,Z2017⟩,⟨Z2671,(R (R Z6348 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z323 u23 23),Z3866,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1308 30),(R Z5115 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2155,Z5629,Z2155,Z2155⟩,⟨(R Z2839 u87 87),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4755 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1520 30),Z5213,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2310 45),(R Z5869 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3041 107),(R Z6843 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7399 u88 88),(R u65 Z32 65)⟩,⟨Z922,(R Z4908 u78 78),Z922,Z922⟩,⟨Z1862,(R Z5388 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z6186 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z190,Z3707,(R Z7759 u92 92),Z190⟩,⟨Z1096,(R Z5054 u126 126),Z1096,Z1096⟩,⟨Z2054,(R (R (R Z5519 u23 23) u87 87) u126 126),Z2054,Z2054⟩,⟨(R u113 Z2712 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,(R (R (R Z4133 u23 23) u78 78) u87 87),Z360,Z360⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5138 u78 78) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2214 43),(R Z5714 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2869,(R (R Z6650 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z579,Z4776,Z579,Z579⟩,⟨(R u30 Z1539 30),(R Z5247 u93 93),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2328 109),(R Z5982 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3102 u92 92),(R Z6905 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R Z7448 u92 92),(R u65 Z65 65)⟩,⟨Z972,(R (R Z4938 u23 23) u87 87),Z972,Z972⟩,⟨(R u109 Z1918 109),Z5411,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2587 49),(R Z6238 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5075 u78 78),Z1114,Z1114⟩,⟨Z2076,(R (R Z5544 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2759,(R Z6472 u88 88),Z2759,Z2759⟩⟩,⟨⟨Z397,(R Z4247 u126 126),Z397,Z397⟩,⟨(R Z1408 u92 92),(R Z5160 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2237 107),(R (R Z5750 u93 93) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,Z6690,Z2952,Z2952⟩⟩,⟨⟨(R u45 Z625 45),Z4809,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1605,Z5273,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6024,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),(R Z6976 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7573 u88 88),(R u65 Z118 65)⟩,⟨Z999,(R (R Z4969 u23 23) u87 87),Z999,Z999⟩,⟨Z1969,Z5445,Z1969,Z1969⟩,⟨Z2646,(R Z6284 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z283,Z3817,Z283,Z283⟩,⟨Z1221,(R Z5096 u78 78),Z1221,Z1221⟩,⟨Z2093,(R (R (R Z5584 u23 23) u87 87) u126 126),Z2093,Z2093⟩,⟨Z2792,Z6522,Z2792,Z2792⟩⟩,⟨⟨Z475,(R (R Z4546 u93 93) u126 126),Z475,Z475⟩,⟨Z1429,(R Z5187 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2269 107),Z5783,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2993 u126 126),(R Z6766 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z756,Z4840,Z756,Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5338 u23 23) u87 87) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2482 u128 128),Z6084,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3328,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7292 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4880,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5373,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3656,(R Z7680 u88 88),Z175⟩,⟨(R Z1063 u23 23),(R (R Z5010 u93 93) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2025,(R Z5492 u126 126),Z2025,Z2025⟩,⟨Z2675,Z6374,Z2675,Z2675⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨(R u30 Z1313 30),(R Z5124 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2175,(R Z5650 u126 126),Z2175,Z2175⟩,⟨Z2844,Z6610,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),(R Z4759 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1525 30),Z5219,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2315 109),(R Z5907 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R (R Z6868 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7410 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z927,(R Z4912 u78 78),Z927,Z927⟩,⟨Z1876,Z5394,Z1876,Z1876⟩,⟨(R u113 Z2551 113),Z6202,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3713,(R (R Z7847 u64 64) u128 128),Z194⟩,⟨(R u30 Z1100 30),(R Z5061 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2058,(R (R Z5529 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,(R (R Z4146 u78 78) u93 93),Z369,Z369⟩,⟨Z1360,(R (R Z5144 u78 78) u93 93),Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R (R Z5723 u93 93) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2889 u88 88),Z6662,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4789,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1545 30),(R Z5260 u93 93),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u45 Z2332 45),(R Z5992 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R (R Z6920 u16 16) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R (R Z7482 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z986,Z4949,Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z5417 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z6250 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1131,(R Z5079 u78 78),Z1131,Z1131⟩,⟨Z2080,(R (R (R Z5549 u23 23) u87 87) u126 126),Z2080,Z2080⟩,⟨Z2772,(R Z6482 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z420 1),Z4359,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1416,(R Z5164 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2241 107),Z5757,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2960,(R (R Z6698 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4815 u23 23) u87 87) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5296 u126 126),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6032,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3252,(R Z6997 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R (R Z7617 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1003,(R (R Z4975 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1982,Z5450,Z1982,Z1982⟩,⟨Z2651,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1227,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1227,Z1227⟩,⟨Z2097,(R (R Z5606 u93 93) u126 126),Z2097,Z2097⟩,⟨(R Z2811 u23 23),(R Z6538 u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z484,(R Z4729 u126 126),Z484,Z484⟩,⟨Z1433,(R Z5191 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R Z5788 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2997 u126 126),(R Z6781 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z809,(R Z4849 u93 93),Z809,Z809⟩,⟨Z1742,Z5348,Z1742,Z1742⟩,⟨(R Z2486 u128 128),Z6094,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3357,(R Z7183 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4899 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5378,Z1833,Z1833⟩,⟨Z2522,Z6160,Z2522,Z2522⟩⟩,⟨⟨Z180,Z3671,(R (R (R Z7684 u64 64) u88 88) u128 128),Z180⟩,⟨(R Z1068 u23 23),Z5014,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2044,Z5503,Z2044,Z2044⟩,⟨Z2680,Z6382,Z2680,Z2680⟩⟩,⟨⟨(R Z350 u87 87),Z3883,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1320 30),(R Z5129 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2201,(R Z5654 u93 93),Z2201,Z2201⟩,⟨Z2853,Z6622,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z547 107),(R Z4765 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1529 30),(R (R (R Z5224 u23 23) u87 87) u93 93),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7419,(R u1 Z41 1)⟩,⟨Z933,(R Z4916 u78 78),Z933,Z933⟩,⟨Z1885,Z5399,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6214,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R (R Z7852 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u30 Z1106 30),(R Z5066 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2062,(R (R (R Z5534 u23 23) u87 87) u93 93),Z2062,Z2062⟩,⟨Z2731,(R (R Z6448 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4188 u78 78),Z380,Z380⟩,⟨Z1383,(R Z5148 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R (R Z5730 u93 93) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z6674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z602,Z4795,Z602,Z602⟩,⟨Z1584,(R Z5264 u93 93),Z1584,Z1584⟩,⟨(R u45 Z2336 45),Z6008,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3143 109),Z6942,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R (R Z7500 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z991,Z4954,Z991,Z991⟩,⟨Z1955,(R (R Z5424 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2613 113),(R Z6266 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5084 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2084,(R (R (R Z5570 u23 23) u87 87) u126 126),Z2084,Z2084⟩,⟨(R Z2781 u126 126),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4377 u23 23) u87 87) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R Z5171 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z5764,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2968,Z6713,Z2968,Z2968⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4823 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1627 30),(R Z5312 u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2435,Z6046,Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3606,Z7628,Z146⟩,⟨Z1007,Z4981,Z1007,Z1007⟩,⟨Z1990,(R Z5455 u93 93),Z1990,Z1990⟩,⟨Z2662,(R Z6310 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u78 78),Z3845,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1279,Z1279⟩,⟨Z2102,Z5611,Z2102,Z2102⟩,⟨Z2821,(R Z6546 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z499,(R (R Z4737 u23 23) u87 87),Z499,Z499⟩,⟨Z1439,Z5198,Z1439,Z1439⟩,⟨(R u107 Z2277 107),(R Z5816 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3011 43),(R Z6794 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z813,(R (R Z4857 u93 93) u126 126),Z813,Z813⟩,⟨Z1768,Z5353,Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R Z6106 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z27 65)⟩,⟨Z905,(R Z4904 u78 78),Z905,Z905⟩,⟨Z1853,Z5382,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6170 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3680,(R (R Z7732 u64 64) u128 128),Z186⟩,⟨(R Z1091 u87 87),(R Z5019 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2050,(R Z5508 u126 126),Z2050,Z2050⟩,⟨(R u49 Z2693 49),Z6390,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨Z1341,(R Z5133 u78 78),Z1341,Z1341⟩,⟨Z2205,(R Z5705 u126 126),Z2205,Z2205⟩,⟨(R Z2864 u64 64),Z6638,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4769,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1535 30),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2324 109),Z5970,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3092,Z6895,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z7430 u88 88),(R u1 Z45 1)⟩,⟨(R Z958 u23 23),(R (R Z4923 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1889,Z5407,Z1889,Z1889⟩,⟨Z2575,Z6222,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1110 30),(R Z5070 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2066,(R (R (R Z5538 u23 23) u87 87) u93 93),Z2066,Z2066⟩,⟨Z2749,(R (R Z6456 u88 88) u92 92),Z2749,Z2749⟩⟩,⟨⟨Z386,(R Z4210 u93 93),Z386,Z386⟩,⟨Z1399,(R Z5153 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2233 107),(R Z5737 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),Z6682,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4799 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1593 u23 23),Z5268,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2356 109),Z6016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u30 Z3176 30),Z6967,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,(R Z7526 u92 92),(R u1 Z101 1)⟩,⟨Z995,Z4963,Z995,Z995⟩,⟨Z1962,(R (R Z5428 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2626,(R Z6274 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3810,Z270,Z270⟩,⟨Z1217,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1217,Z1217⟩,⟨Z2089,(R (R (R Z5579 u23 23) u87 87) u126 126),Z2089,Z2089⟩,⟨(R Z2785 u126 126),Z6508,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R (R (R Z4416 u23 23) u87 87) u126 126),Z459,Z459⟩,⟨Z1425,(R (R Z5181 u78 78) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2249 43),(R Z5772 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2986,(R (R Z6730 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z748 u16 16),Z4828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5330 u23 23) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6062 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3322,(R (R Z7036 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3620,(R (R Z7633 u88 88) u92 92),Z159⟩,⟨Z1019,(R Z4991 u93 93),Z1019,Z1019⟩,⟨Z1994,(R Z5461 u93 93),Z1994,Z1994⟩,⟨Z2667,Z6330,Z2667,Z2667⟩⟩,⟨⟨Z307,Z3860,Z307,Z307⟩,⟨Z1304,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5616,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2835 u87 87),(R Z6556 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4749 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1471 30),(R Z5206 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2301 45),(R Z5837 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),Z6813,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z823,Z4861,Z823,Z823⟩,⟨Z1779,(R Z5365 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z6114,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7227 u88 88),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24543 ok24543)
