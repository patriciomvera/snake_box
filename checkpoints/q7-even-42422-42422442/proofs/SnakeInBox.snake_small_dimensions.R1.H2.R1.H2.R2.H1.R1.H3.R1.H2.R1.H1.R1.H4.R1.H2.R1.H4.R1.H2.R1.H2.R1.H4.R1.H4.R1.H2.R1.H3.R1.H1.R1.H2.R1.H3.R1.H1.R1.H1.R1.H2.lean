import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s12822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129754184122416) (lf 57349) (lf 57349)) (lf 1423205656265465900) (lf 7852679219) (lf 109956800512024)) (node (node (lf 12282159239) (lf 882796790993616934) (lf 12282159239) (lf 12282159239)) (lf 61028331806735) (lf 3293453) (lf 12214255662)) (node (lf 128104447385737) (lf 778319) (lf 3244397) (lf 131954818023496)) (node (lf 97318390276241) (lf 136905372803241) (lf 1179672) (lf 93462515236876))) (node (node (node (lf 10134560903) (lf 15972810812) (lf 10134560903) (lf 10134560903)) (lf 1581121) (lf 2039929) (lf 11543085086)) (node (node (lf 1368227) (lf 8707718980185845383210) (lf 1368227) (lf 1368227)) (lf 15101206729) (lf 3162407) (lf 1135007169977466934)) (node (lf 26941055131661) (lf 1876131) (lf 3391869) (lf 127552476479496)) (node (lf 133053122240674) (lf 68727060930605) (lf 1080973871396290632) (lf 1062953972912341004))) (node (node (node (lf 110512261177481) (lf 134156257230956) (lf 110512261177481) (lf 110512261177481)) (lf 1613893) (lf 14020088513050675347548) (lf 475166)) (node (node (lf 1035927981128999074) (lf 140753058463804) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 729111) (lf 3391803) (lf 131953610063926)) (node (lf 59926403915789) (lf 6778560549) (lf 1597464) (lf 1153018270757289992)) (node (lf 9076653869361651826838) (lf 13503521126143666798638) (lf 1008898681950502936) (lf 104464611000356))) (node (node (node (lf 113809185431687) (lf 792723698397610020) (lf 113809185431687) (lf 113809185431687)) (lf 128106595147973) (lf 141303956119745) (lf 11274764328)) (node (lf 31338833158153) (lf 8120967257) (lf 3490133) (lf 16107044922)) (node (lf 25841409253391) (lf 15638257863) (lf 1008911880586788928) (lf 13153894412)) (node (lf 136901614297257) (lf 13577312604388730732592) (lf 100061195714584) (lf 97867943788586)))) (node (node (node (node (lf 1597575) (lf 114361155321906) (lf 1597575) (lf 1597575)) (lf 35738356244511) (lf 13724936101522781798484) (lf 113255335444504)) (node (node (lf 10330573028832560988168) (lf 792726996932493354) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114363102445710) (lf 3424537) (lf 136347495383086)) (node (lf 6789194545579406164104) (lf 12986944728738600517712) (lf 3457393) (lf 1080987063388209236)) (node (lf 132503030833297) (lf 9150666052579048063144) (lf 900812294115098664) (lf 140748897206284))) (node (node (node (lf 11208351879) (lf 129755123646526) (lf 11208351879) (lf 11208351879)) (lf 35738222010417) (lf 13872496543862660726840) (lf 138546786975774)) (node (node (lf 10773348923201055662114) (lf 1153049059365027882) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 15101206673) (lf 3309863) (lf 8265006136212335362102)) (node (lf 59926403964965) (lf 1990891) (lf 3383707) (lf 6493992579054663139336)) (node (lf 2007205) (lf 16175177963) (lf 1179732) (lf 140753058463756))) (node (node (node (lf 1006739467) (lf 17181868148) (lf 1006739467) (lf 1006739467)) (lf 5302198343) (lf 140754468897004) (lf 138546787287070)) (node (node (lf 26940786663461) (lf 1153051260133146692) (lf 26940786663461) (lf 26940786663461)) (lf 1777863) (lf 3440961) (lf 12885426234)) (node (lf 130303739125925) (lf 15638241445) (lf 107213658374184) (lf 1044909887320457224)) (node (lf 66524816023607) (lf 131957436268750) (lf 900814488306286616) (lf 17181212708))) (node (node (node (lf 97316511015049) (lf 8560118002699601379364) (lf 97316511015049) (lf 97316511015049)) (lf 8560262142083443769540) (lf 1157563659344150720) (lf 1008898681950863400)) (node (lf 57727649128457) (lf 8120901657) (lf 3318163) (lf 109964048269376)) (node (lf 61026049810447) (lf 15503777959) (lf 13423370312) (lf 15972810764)) (node (lf 1116998273120780456) (lf 141303419363537) (lf 12214255640) (lf 107763548586026)))) (node (node (node (node (lf 4630585349) (lf 114361557975096) (lf 4630585349) (lf 4630585349)) (lf 34638576148527) (lf 16712114405) (lf 138546787287064)) (node (node (lf 1288081174635470870) (lf 1153022671085568042) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 53331750412361) (lf 3408159) (lf 1008911876090232878)) (node (lf 32438747504683) (lf 140752589619408) (lf 3252619) (lf 138554572243056)) (node (lf 132504104607889) (lf 9150666052578913616040) (lf 138548129792046) (lf 140749836845068))) (node (node (node (lf 7305658333200028598407) (lf 127557308317776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 141300197744817) (lf 141303956185273) (lf 900819985864507422)) (node (node (lf 15369314469) (lf 1153025970560024632) (lf 15369314469) (lf 15369314469)) (lf 132505178546321) (lf 3309867) (lf 8265042165009354391606)) (node (lf 33538393350181) (lf 8929278100447367282850) (lf 107213927612460) (lf 6494001586253917896712)) (node (lf 93696104730989123407855638) (lf 139104396091565) (lf 1135039057157390448) (lf 17181032462))) (node (node (node (lf 1206988890263601156) (lf 1153012775078117412) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 13893165191) (lf 16980541676) (lf 92364614254632)) (node (lf 31339370061863) (lf 2023575) (lf 3178821) (lf 13422362682)) (node (lf 129754184655018) (lf 16443547845) (lf 138551552344110) (lf 78069352218636)) (node (lf 35737953443865) (lf 62129856946257) (lf 11543085080) (lf 11140562982))) (node (node (node (lf 114358941237384) (lf 140748494700580) (lf 114358941237384) (lf 114358941237384)) (lf 8560262142083443769480) (lf 3252619) (lf 8855337969871575646252)) (node (lf 128104447402149) (lf 136354476007624) (lf 3473761) (lf 8855446067257749012544)) (node (lf 35737416622121) (lf 66527500738633) (lf 1597524) (lf 90163980304396)) (node (lf 34638576115755) (lf 132507057856689) (lf 123151745237016) (lf 130853293113386)))) (node (node (node (node (lf 1006706695) (lf 13153894460) (lf 1006706695) (lf 1006706695)) (lf 12886466742) (lf 16712130791) (lf 16912449560)) (node (node (lf 319523) (lf 1062942977796046890) (lf 319523) (lf 319523)) (lf 15101206735) (lf 3522847) (lf 1135030259721961518)) (node (lf 15704875170) (lf 876647) (lf 3449251) (lf 96766150443016)) (node (lf 1080969475564863632) (lf 16040960235) (lf 123154966773818) (lf 127550328635404))) (node (node (node (lf 79791760605869319544422404) (lf 17181573200) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 140750441873584) (lf 9445854497302006923448) (lf 12214255646)) (node (node (lf 88859811120682653817520134) (lf 1044942872669356092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12544200349672429731908) (lf 3424567) (lf 8855446061760190873654)) (node (lf 59927477755949) (lf 7047258149) (lf 109964249595928) (lf 7010528434717234380808)) (node (lf 135802505322663) (lf 16980484269) (lf 100059182252056) (lf 91270471270436))) (node (node (node (lf 147337511018500) (lf 7674611236765148987428) (lf 147337511018500) (lf 147337511018500)) (lf 57729796874309) (lf 141304224686305) (lf 9150404808059149271080)) (node (lf 57727112241161) (lf 5973385289) (lf 3490127) (lf 138546787287098)) (node (lf 61026184060971) (lf 7047274535) (lf 13087719478) (lf 11811553292)) (node (lf 11511308769138242404392) (lf 62129722499121) (lf 123151745138712) (lf 129753513033766))) (node (node (node (lf 2080579607) (lf 6789194543922755797030) (lf 2080579607) (lf 2080579607)) (lf 1704132) (lf 3293449) (lf 123156845821996)) (node (lf 101716705222821) (lf 6510321749) (lf 3211625) (lf 113263120072776)) (node (lf 62126769446957) (lf 66527500509225) (lf 16107724912) (lf 140748494503948)) (node (lf 68723839311931) (lf 141303419314385) (lf 1008911876090232856) (lf 11811651632))))) (node (node (node (node (node (lf 90117) (lf 17181311024) (lf 90117) (lf 90117)) (lf 1564735) (lf 135256306770098) (lf 1008916274136809496)) (node (node (lf 1261038683667218440) (lf 140748628918310) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 100949364644900102929465358) (lf 3293455) (lf 105557411708974)) (node (lf 101716705222793) (lf 778271) (lf 3162479) (lf 136352864600136)) (node (lf 132503030833321) (lf 132506789159081) (lf 9664151582) (lf 855777391849848844))) (node (node (node (lf 11208302727) (lf 2097212) (lf 11208302727) (lf 11208302727)) (lf 35738356260921) (lf 66528306077753) (lf 3892690974)) (node (node (lf 1400995) (lf 1153025969620500522) (lf 1400995) (lf 1400995)) (lf 16174948553) (lf 3211559) (lf 12214288438)) (node (lf 59926672416811) (lf 1925351) (lf 3416479) (lf 129751499767816)) (node (lf 1466533) (lf 110016824881924623630630956) (lf 1117002668415320136) (lf 140750239547404))) (node (node (node (lf 92368641532038) (lf 17181802604) (lf 92368641532038) (lf 92368641532038)) (lf 11953940559313576148996) (lf 14020088513050675216444) (lf 1135012667535654942)) (node (node (lf 1035920284480454790) (lf 140753461166140) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 679959) (lf 3244349) (lf 136351656640566)) (node (lf 59927477723149) (lf 15906709733) (lf 100066497314846) (lf 8560117987306438590472)) (node (lf 1515577) (lf 1080995317913796814) (lf 1116985074618007576) (lf 114360215797796))) (node (node (node (lf 9664848006) (lf 8560081973902582349860) (lf 9664848006) (lf 9664848006)) (lf 128107668906181) (lf 141303419248833) (lf 8265006128515753967656)) (node (lf 57728185999397) (lf 6510288921) (lf 3539285) (lf 16643981370)) (node (lf 61026049810471) (lf 15638257831) (lf 1008913531800387648) (lf 13959299084)) (node (lf 12953526441) (lf 141303419363565) (lf 1008906378532012056) (lf 101166478721066)))) (node (node (node (node (lf 13020446854) (lf 17181327410) (lf 13020446854) (lf 13020446854)) (lf 35738356211759) (lf 16712114419) (lf 123151745450008)) (node (node (lf 10330573028832560988168) (lf 8707655929791062081578) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 130855844044942) (lf 3490073) (lf 138546787074094)) (node (lf 8560118009301034123428) (lf 1585320401457348696) (lf 3482023) (lf 1117015860944044116)) (node (lf 106114751733905) (lf 8855486620552901755048) (lf 11275468840) (lf 96761050169356))) (node (node (node (lf 13355835527) (lf 130854635290686) (lf 13355835527) (lf 13355835527)) (lf 1441187619047702584) (lf 13872496542763149099064) (lf 376862)) (node (node (lf 88255274378863047984037892) (lf 8560118009296671146032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16174948497) (lf 3162411) (lf 9150449851752004452406)) (node (lf 33538124898317) (lf 1925315) (lf 13087408152) (lf 6789140484234552836104)) (node (lf 134152768077988) (lf 16980484331) (lf 1135030261064368224) (lf 140753326931980))) (node (node (node (lf 2885787659) (lf 6494001601647080685604) (lf 2885787659) (lf 2885787659)) (lf 13893181639) (lf 140754468897004) (lf 16107044894)) (node (node (lf 31338833174565) (lf 1153051262549065832) (lf 31338833174565) (lf 31338833174565)) (lf 2023641) (lf 3506497) (lf 109956800512058)) (node (lf 130304007577765) (lf 16443613413) (lf 107213926809644) (lf 140746615652360)) (node (lf 31339772715033) (lf 131957436235982) (lf 94563637493784) (lf 93469628776486))) (node (node (node (lf 114910844559503) (lf 855774093315112996) (lf 114910844559503) (lf 114910844559503)) (lf 7969930299079227113608) (lf 1157563658807279808) (lf 11543101484)) (node (lf 57728185999369) (lf 15101272265) (lf 3375457) (lf 9298086860234290741312)) (node (lf 61027123585039) (lf 9076870068535266164902) (lf 13826023502) (lf 2097164)) (node (lf 34638710399027) (lf 141303419363505) (lf 105557411708952) (lf 114360618450986)))) (node (node (node (node (lf 2483134469) (lf 129754720993336) (lf 2483134469) (lf 2483134469)) (lf 34638576148511) (lf 1135043461982863588) (lf 688152)) (node (node (lf 1288081174635470862) (lf 855777391849996330) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 62127843434569) (lf 3440927) (lf 1135012667535654958)) (node (lf 90068884478223274941366282) (lf 15101264080) (lf 3375481) (lf 9126903816)) (node (lf 864788446778294416) (lf 7449976939) (lf 1179694) (lf 104457765879820))) (node (node (node (lf 1122313) (lf 129756331606096) (lf 1122313) (lf 1122313)) (lf 141300197695665) (lf 9445854497302812360888) (lf 100061195714590)) (node (node (lf 15369347237) (lf 1153051259327840312) (lf 15369347237) (lf 15369347237)) (lf 132506252353681) (lf 3178801) (lf 1008906378532257846)) (node (lf 26941055082509) (lf 7315726437) (lf 13087408174) (lf 6789149491433807593480)) (node (lf 93696104730989123407757334) (lf 16175177901) (lf 16107307120) (lf 747675607495917582))) (node (node (node (lf 1206988890263601156) (lf 6494019616045590200356) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 8486430125394151096454) (lf 141304224751857) (lf 1008898681950552104)) (node (lf 26940786663433) (lf 135254427353238) (lf 3195205) (lf 1135020364117164090)) (node (lf 129753983303844) (lf 15369543845) (lf 1597486) (lf 11006148620)) (node (lf 66524816023593) (lf 62129856913489) (lf 100059182383128) (lf 104464745218086))) (node (node (node (lf 936845489248256136) (lf 8707718976887310499876) (lf 936845489248256136) (lf 936845489248256136)) (lf 8560262142083443753096) (lf 3514795) (lf 9150485875051465343020)) (node (lf 97318121824393) (lf 761939) (lf 3490145) (lf 9298167925027583557696)) (node (lf 62125695688745) (lf 66528037642313) (lf 1080987068958376032) (lf 855774093314916364)) (node (lf 11585104751533025091634) (lf 141303419347153) (lf 138546787074072) (lf 134151828045866)))) (node (node (node (node (lf 2617319431) (lf 13959299132) (lf 2617319431) (lf 2617319431)) (lf 12886466742) (lf 16712130743) (lf 92362064068638)) (node (node (lf 352291) (lf 140748897353770) (lf 352291) (lf 352291)) (lf 14027448465) (lf 3178789) (lf 864791188308705334)) (node (lf 1417261) (lf 1892581) (lf 3506553) (lf 9127297032)) (node (lf 1080969475564830864) (lf 15906726059) (lf 138548129792058) (lf 129749620326412))) (node (node (node (lf 92918464454791) (lf 129757942218856) (lf 92918464454791) (lf 92918464454791)) (lf 565315) (lf 9445854496202495295672) (lf 105557411708958)) (node (node (lf 88859811120685952352403462) (lf 1071964470836232252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12544308438262711230546) (lf 3506487) (lf 9150593966940080570422)) (node (lf 59926672416781) (lf 7315693637) (lf 10939432984) (lf 1153014972222357512)) (node (lf 7010591510958326464662) (lf 9298240007368016167084) (lf 819747494782369816) (lf 93469494558756))) (node (node (node (lf 1171471) (lf 8707628904894762926116) (lf 1171471) (lf 1171471)) (lf 44535120437257) (lf 141304224686273) (lf 100066832859176)) (node (lf 31339370061861) (lf 8120901717) (lf 3375445) (lf 688186)) (node (lf 26941189316623) (lf 7449927719) (lf 123156241842234) (lf 12348489740)) (node (lf 12953526455) (lf 62129454063665) (lf 138546786975768) (lf 130853024677926))) (node (node (node (lf 3691192343) (lf 8560081975002093977638) (lf 3691192343) (lf 3691192343)) (lf 1933520) (lf 3326217) (lf 9150666019036560490540)) (node (lf 97318121808009) (lf 8389402717) (lf 3309929) (lf 1008916274136907848)) (node (lf 62126769446953) (lf 108807456308923179341512744) (lf 16644595832) (lf 91263491948556)) (node (lf 68723570860077) (lf 141303419314353) (lf 1116998268757737496) (lf 104465416306736))))) (node (node (node (node (node (lf 90119) (lf 11945869362) (lf 90119) (lf 90119)) (lf 35738356244535) (lf 2007157) (lf 1080973869248479256)) (node (node (lf 1261056275853262856) (lf 1153025969352065062) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 100949364644900102929432590) (lf 3375385) (lf 5637619758)) (node (lf 128105521225897) (lf 1843297) (lf 3211631) (lf 138551887888456)) (node (lf 106114751766673) (lf 136904835670185) (lf 138548129792030) (lf 936842186350477324))) (node (node (node (lf 13355786375) (lf 114361960628286) (lf 13355786375) (lf 13355786375)) (lf 35738356260913) (lf 13872496543863466164280) (lf 105557411610654)) (node (node (lf 1466531) (lf 1153029268155433002) (lf 1466531) (lf 1466531)) (lf 14027399313) (lf 3227943) (lf 7379562420672666271798)) (node (lf 33538124898341) (lf 1892547) (lf 3441021) (lf 17180983304)) (node (lf 2007219) (lf 13429788193594314407980) (lf 13422952520) (lf 140750642249740))) (node (node (node (lf 109960827576454) (lf 134156391448686) (lf 109960827576454) (lf 109960827576454)) (lf 15369576645) (lf 14020088513050138345532) (lf 12885426206)) (node (node (lf 8486322021408760414342) (lf 1153049060707205182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 974871) (lf 3350935) (lf 105558753935418)) (node (lf 97318390292645) (lf 16443580645) (lf 107214597963806) (lf 882780298319200264)) (node (lf 35737953558569) (lf 131957436268774) (lf 11274616856) (lf 127554355527716))) (node (node (node (lf 13825605775) (lf 8707655926492527198244) (lf 13825605775) (lf 13825605775)) (lf 119310502109321) (lf 1157563659344281824) (lf 9150449844055423057960)) (node (lf 57727112224777) (lf 8120901705) (lf 3424599) (lf 16912449594)) (node (lf 34637770743823) (lf 16040911015) (lf 13087801408) (lf 15570108428)) (node (lf 16711688377) (lf 132507192107185) (lf 1116992771199516696) (lf 11408998442)))) (node (node (node (node (lf 872488965) (lf 12348522552) (lf 872488965) (lf 872488965)) (lf 35738356211743) (lf 16980549875) (lf 131948912214040)) (node (node (lf 1261056277933662216) (lf 1153018273038991402) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 130855776862350) (lf 3522841) (lf 475182)) (node (lf 8560118005452542083208) (lf 1585320401457315920) (lf 3506545) (lf 16107044948)) (node (lf 132504104607913) (lf 9150634525732254580904) (lf 11543904300) (lf 1062946276330831884))) (node (node (node (lf 11208417415) (lf 17181425726) (lf 11208417415) (lf 11208417415)) (lf 1441187619047702576) (lf 141303956283625) (lf 100059450884126)) (node (node (lf 10773348923200854310916) (lf 1062946276330930224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 132506252353737) (lf 3195179) (lf 9298023804341949300790)) (node (lf 59927477723179) (lf 1925283) (lf 10939924510) (lf 8560027915313891016712)) (node (lf 31339772796967) (lf 15906726061) (lf 15033565280) (lf 140753863868428))) (node (node (node (lf 2885804043) (lf 6789149506826970382372) (lf 2885804043) (lf 2885804043)) (lf 15503794375) (lf 17181942004) (lf 9150359772062875484200)) (node (node (lf 22542605918217) (lf 1153055660864077932) (lf 22542605918217) (lf 22542605918217)) (lf 1777815) (lf 3522881) (lf 1008916274136809530)) (node (lf 96768634470564) (lf 15906676933) (lf 13087637548) (lf 1153025967338799112)) (node (lf 66524279136297) (lf 1974385) (lf 1008900880973791256) (lf 96768163708966))) (node (node (node (lf 114910844559497) (lf 936838887815741476) (lf 114910844559497) (lf 114910844559497)) (lf 8560226109437932765320) (lf 1157561459784024256) (lf 11543199788)) (node (lf 97318121824421) (lf 16711950553) (lf 3408225) (lf 1008911876090396736)) (node (lf 1450033) (lf 1908841) (lf 123156241842260) (lf 765702099425329164)) (node (lf 34638710399019) (lf 132507191877809) (lf 109955995090968) (lf 127554758180906)))) (node (node (node (node (lf 4630618117) (lf 17181376568) (lf 4630618117) (lf 4630618117)) (lf 34638576082975) (lf 8121147447) (lf 15033171992)) (node (node (lf 10551960982613777367054) (lf 936842186350624810) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 62128917192783) (lf 3473695) (lf 12885426222)) (node (lf 11544125602) (lf 17181712600) (lf 3408249) (lf 140746615259144)) (node (lf 1080969475564863656) (lf 7315742763) (lf 1135007171320184886) (lf 107756703416332))) (node (node (node (lf 40134926082057) (lf 130855843250256) (lf 40134926082057) (lf 40134926082057)) (lf 106115624272048) (lf 9445854497302812229816) (lf 1008906378532012062)) (node (node (lf 1026915284316102818) (lf 1062953972912341052) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 696403) (lf 3227955) (lf 1135007169977679926)) (node (lf 59926672416805) (lf 7852597349) (lf 1597584) (lf 8560036922513145774088)) (node (lf 105015777091751) (lf 16980484325) (lf 16644178040) (lf 1044913185855340558))) (node (node (node (lf 147337511018506) (lf 765702100633337892) (lf 147337511018506) (lf 147337511018506)) (lf 1646665) (lf 141304224751841) (lf 7084369471799921393704)) (node (lf 57727649128487) (lf 1777753) (lf 3342661) (lf 13825065018)) (node (lf 129754184655012) (lf 7449944167) (lf 1008906383028650038) (lf 11140382732)) (node (lf 66524816023577) (lf 62129722695761) (lf 109955994992664) (lf 114360350015526))) (node (node (node (lf 114361021636750) (lf 1153025969217847332) (lf 114361021636750) (lf 114361021636750)) (lf 15906513093) (lf 3547567) (lf 1008900880974118956)) (node (lf 128104984289447) (lf 761931) (lf 3514795) (lf 131954281152576)) (node (lf 62126769446959) (lf 66528037642281) (lf 1117015865977405536) (lf 936838887815544844)) (node (lf 11585104751533025091626) (lf 141303419347121) (lf 475160) (lf 17181261866)))) (node (node (node (node (lf 2617368583) (lf 15570108476) (lf 2617368583) (lf 2617368583)) (lf 1573055) (lf 16577880247) (lf 92362869375006)) (node (node (lf 417827) (lf 7231979454286396899370) (lf 417827) (lf 417827)) (lf 114912858284177) (lf 3227941) (lf 100061195747382)) (node (lf 26941055131685) (lf 1925349) (lf 3187075) (lf 104462731952136)) (node (lf 11289920813158002606098) (lf 16040943787) (lf 1179706) (lf 130849266171916))) (node (node (node (lf 110510650499207) (lf 134155988795496) (lf 110510650499207) (lf 110510650499207)) (lf 1614019) (lf 8389615675) (lf 5637619742)) (node (node (lf 100616656707719) (lf 140750642249788) (lf 100616656707719) (lf 100616656707719)) (lf 729159) (lf 3277113) (lf 9298167919530025418806)) (node (lf 33538124849165) (lf 7315693605) (lf 13086916632) (lf 6789194527430081380360)) (node (lf 9076653869361651925158) (lf 62129856700463) (lf 864783491727163416) (lf 96768029491236))) (node (node (node (lf 43433863667727) (lf 1153014974101405732) (lf 43433863667727) (lf 43433863667727)) (lf 57729259970569) (lf 141304224555201) (lf 92364614352936)) (node (lf 26940786647049) (lf 5973385241) (lf 3391829) (lf 15033172026)) (node (lf 61026184060943) (lf 16040927463) (lf 138549404860474) (lf 491532)) (node (lf 12416639145) (lf 13577312605488510795824) (lf 100059450884120) (lf 17181229094))) (node (node (node (lf 2080563219) (lf 1153018272770555942) (lf 2080563219) (lf 2080563219)) (lf 1933508) (lf 3178765) (lf 864791188308672558)) (node (lf 128104984289445) (lf 8389369941) (lf 3178861) (lf 13422461000)) (node (lf 11216124826914795126824) (lf 108807751456828358694338600) (lf 16913031292) (lf 140748628738060)) (node (lf 68723839311917) (lf 141303419117745) (lf 1135012667535654936) (lf 114361021104176))))) (node (node (node (node (node (lf 1335431) (lf 104465550524466) (lf 1335431) (lf 1335431)) (lf 35738356244527) (lf 68727597867093) (lf 13422362648)) (node (node (lf 1261056277933662230) (lf 1153051258119880742) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 130855844044998) (lf 3408153) (lf 123151745237038)) (node (lf 128104984289417) (lf 12986944728738600517712) (lf 3285391) (lf 1008919572671791182)) (node (lf 132504104607917) (lf 9150666052579048063176) (lf 1179678) (lf 1062942977795899404))) (node (node (node (lf 10134610055) (lf 127556100358206) (lf 10134610055) (lf 10134610055)) (lf 35738356228145) (lf 13872496543863466033208) (lf 136347495284766)) (node (node (lf 1351717) (lf 1153035865225297962) (lf 1351717) (lf 1351717)) (lf 16175079633) (lf 3260711) (lf 864791189650931766)) (node (lf 24741897609229) (lf 1892515) (lf 3506557) (lf 6125057697579801018376)) (node (lf 1515685) (lf 13429788193594314358828) (lf 1117005966950203470) (lf 140751447654412))) (node (node (node (lf 109962438246537) (lf 17181818990) (lf 109962438246537) (lf 109962438246537)) (lf 125357748953282) (lf 141304224719085) (lf 13422362654)) (node (node (lf 1384489) (lf 1153052359242137662) (lf 1384489) (lf 1384489)) (lf 103367511432038938879508502) (lf 3375425) (lf 1008911876090232890)) (node (lf 130304007577771) (lf 15638241477) (lf 1597470) (lf 936823494652952584)) (node (lf 35737953558553) (lf 1080995317913796814) (lf 819749693805658136) (lf 129753378816036))) (node (node (node (lf 13825597574) (lf 1153018272636338212) (lf 13825597574) (lf 13825597574)) (lf 128107132035209) (lf 1157563659344281792) (lf 105564391079976)) (node (lf 57728186064937) (lf 5973286937) (lf 3359067) (lf 8265042170506912530496)) (node (lf 61027123585067) (lf 16577781927) (lf 1008916280780783688) (lf 15838576652)) (node (lf 16711622825) (lf 141303419363561) (lf 1135007169977434136) (lf 104465013653546)))) (node (node (node (node (lf 2483101701) (lf 104465953177656) (lf 2483101701) (lf 2483101701)) (lf 35738356146207) (lf 16980582645) (lf 136347495596056)) (node (node (lf 1288081172555022350) (lf 828755793951522858) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1712209) (lf 3359007) (lf 105558753935406)) (node (lf 8560118009301034107016) (lf 141302345441489) (lf 3195253) (lf 131956428636256)) (node (lf 132503030800529) (lf 9150666052579047833768) (lf 136349106503726) (lf 140749299908620))) (node (node (node (lf 13356032135) (lf 114362363281476) (lf 13356032135) (lf 13356032135)) (lf 1441187619047669808) (lf 136905641238713) (lf 864791188308672542)) (node (node (lf 11611218085) (lf 140749300006960) (lf 11611218085) (lf 11611218085)) (lf 123709085524113) (lf 3244331) (lf 105565330604086)) (node (lf 59926403964941) (lf 1990851) (lf 107213659177000) (lf 1153011673687425032)) (node (lf 34638441930791) (lf 16980517101) (lf 1117024658647875696) (lf 114358739402766))) (node (node (node (lf 5033517067) (lf 8560036937906308562980) (lf 5033517067) (lf 5033517067)) (lf 13490512007) (lf 17181941996) (lf 94569274638376)) (node (lf 57727112241189) (lf 2023623) (lf 3547567) (lf 1117002666804314170)) (node (lf 1062946280693907620) (lf 15906676901) (lf 138549404860462) (lf 1153051256106614792)) (node (lf 66524279136281) (lf 62129856946281) (lf 1080958476085461016) (lf 101166210285606))) (node (node (node (lf 96766755192968) (lf 1062939679261163556) (lf 96766755192968) (lf 96766755192968)) (lf 8560262138234951729288) (lf 9482761497348356702400) (lf 105564659515436)) (node (lf 92919941079177) (lf 16711885001) (lf 3440993) (lf 1135012667535818816)) (node (lf 35737416622125) (lf 66527500755017) (lf 123158389325908) (lf 792723697592205324)) (node (lf 33539064487979) (lf 141303419347177) (lf 5637619736) (lf 129753781469226)))) (node (node (node (node (lf 4630814725) (lf 12751192124) (lf 4630814725) (lf 4630814725)) (lf 34638307647519) (lf 16712130803) (lf 16107044888)) (node (node (lf 303139) (lf 1044928579018129450) (lf 303139) (lf 303139)) (lf 62128917192777) (lf 3490079) (lf 123151745450030)) (node (lf 128654404575394) (lf 17181712592) (lf 3424633) (lf 93467615510536)) (node (lf 1080961228892078224) (lf 7449960491) (lf 12214992950) (lf 114354578489356))) (node (node (node (lf 9740205152082650513412) (lf 134154378182736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 140750441922744) (lf 9187586568371679461560) (lf 1135007169977434142)) (node (node (lf 88859811084653856798556166) (lf 936856480001851452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 102762974726248130400632900) (lf 3359031) (lf 12214501430)) (node (lf 33538393350157) (lf 7047258181) (lf 109962102112280) (lf 1153012773199069192)) (node (lf 105015642742935) (lf 15906676909) (lf 16912613500) (lf 1153025967741452302))) (node (node (node (lf 1206988890263601156) (lf 7010528450110397169700) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 57729796874311) (lf 141304224751809) (lf 8264961092519480180776)) (node (lf 57728185999399) (lf 6510288981) (lf 3457359) (lf 123151745450042)) (node (lf 26941189349391) (lf 7047274567) (lf 1008913531129298998) (lf 11408850956)) (node (lf 66524279021593) (lf 62129722695729) (lf 5637521432) (lf 127554489745446))) (node (node (node (lf 114361021636744) (lf 1153014974235623462) (lf 114361021636744) (lf 114361021636744)) (lf 15839396036) (lf 3227913) (lf 11543412780)) (node (lf 128105521160359) (lf 12765696389844770111562) (lf 3539297) (lf 138551351017536)) (node (lf 35737416605737) (lf 62129453998121) (lf 15033983072) (lf 1062939679260966924)) (node (lf 35738222026797) (lf 132507057660081) (lf 105558753935384) (lf 101166881374256)))) (node (node (node (node (lf 9597689991) (lf 15838576700) (lf 9597689991) (lf 9597689991)) (lf 1564854) (lf 16577781943) (lf 864783491727163422)) (node (node (lf 1351843) (lf 8560145027595900534826) (lf 1351843) (lf 1351843)) (lf 123709085573265) (lf 3309861) (lf 1008906378532044854)) (node (lf 33538393350187) (lf 1876163) (lf 3219847) (lf 114358336749576)) (node (lf 16308953267) (lf 1941613) (lf 12886081600) (lf 17180360716))) (node (node (node (lf 110512261111943) (lf 17181769832) (lf 110512261111943) (lf 110512261111943)) (lf 1630403) (lf 2072701) (lf 138546787074078)) (node (node (lf 127005875298439) (lf 1044949469739221052) (lf 127005875298439) (lf 127005875298439)) (lf 974937) (lf 3359035) (lf 123157516910646)) (node (lf 59927477723173) (lf 7852564517) (lf 136352529055768) (lf 8560081958509419560968)) (node (lf 9076626847213796245654) (lf 13503521126143666995246) (lf 900812289282998296) (lf 11006345252))) (node (node (node (lf 9961593105863866925062) (lf 6789194542823244169252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 57729796874249) (lf 141303956250849) (lf 1008898681950650408)) (node (lf 57727649128485) (lf 6510288969) (lf 3424597) (lf 1135039055815114810)) (node (lf 34637770743847) (lf 16577798375) (lf 1597498) (lf 12751192076)) (node (lf 16711622839) (lf 13577312605488242360368) (lf 864791188308672536) (lf 96768432144426))) (node (node (node (lf 3691241495) (lf 8560118003799113007142) (lf 3691241495) (lf 3691241495)) (lf 15839396036) (lf 3244301) (lf 1008906378532012078)) (node (lf 101716168319113) (lf 794719) (lf 3195245) (lf 123158724870216)) (node (lf 106114751766697) (lf 136905372803273) (lf 138548129792024) (lf 792726996127137804)) (node (lf 1423205656064114732) (lf 9445818464107210014928) (lf 12885426200) (lf 127555160834096))))))
set_option maxRecDepth 524288 in
private def p12822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x243c15d4963882a25624b0c1150d11257e472847e9113053422f81548d131a244b0895f111204f43bf4961823a04cc098878092bf0494093878a8d131a24430876f0256214a344c6890eda04dc42a4957824a04a445646898242047c3b846278d86255c34482130c4d255e10b82110c811276170849c92472384037805b01291c2e03c89231295127616d82e90c150d861b0835f05a50b6616c849d05c2183e17482e50c050b6616b82dd05b2180a24ec60f05c61c2a100c34512ad02a609280a9093a08020dec2f90379257603d808692b705fc0aa495985b6101c17e81bc92930a9c18b422b841a01fc17f822a923324644a449578686112a287c39b0a1d2536120827892930be418449479232234a498c2150125094e12982d2922f249c185491384960a1a224c8d50891242e030800a91f7091c1a6827a91bb108c40948db86f22522339c8310faa033c3e14529842623fa085c023021506f60de82ba8a3f253422044dd89ba0aea20ec4d70929100e20e819f080514760e789468a33092c144434b86960eea283c8e10a0d1436040800a87970f2c2864517877a0a12162c2dd080e0bf415d890b09b20b14489451185da0c4a283c05b011d140e19c88ce89ff0be4203830911b60aea26ec4dd0109070605e81c089e72384275811281e3068c07881be89d30e7c13d4025804a0b4a17fc2ff122d0c3617f84f286030b8c49840ab868202aa15bc09911f509ce0e988dc8487034c139419d81b219ca049c3030125044e17f830c813b02740ce40b7813202da05dc0990175026e04d8112847708ec12140a9812e02a215ac2b5056d023e181808e812b0c0c04a428586020a12141c301050511de288847689a7147c26944e78a3e13fa163c519058d135628c851685ef14a417b44bf8a5212fa262c4c509a9120e274848288f313a423c44bd8a0e12f2272c51d0a050bde27382f6858f1394163495586b202e604c80b8860f0bfc18348ff80fe0246181809086130bfc18448d18606234222cc459056523e604d88fe83c3078447c445f8146117a123c23d048d02d604f80b4818b0284062411581460452061c0a10185030605080c084a708fc12941198146046208bc0a3022d068605281a0929f0bac4a748ef814223ba476c14511d90c46175831092a7092c14e827092a30b8c469848d891a13da497c079125d13062608490929f0a84189494d8582149a185c2ff0615252e18180790121020e49a8082924b106c2078924929307344a3c41508510ae615a82b892770c0c49d448f860608bc26384c90a52146424785170122251616284288ce30dd41bc867091d7123c29485130851142e0e2817b045d13d604f81aa89330c0c24c44e180f2021a15dc2b505750b0627a84e0811b028c4754083811a0b0404145098a1614224a1c4cd045d250610480790456241c48841bd9256109a0ddc1bb05a206f249fc2b5080e0aea49ec1f9045524ee0488907045d24ae26c85148a47116c0c882388983148c26044b78a5212da489c515084d133e106892b091e07e448944cd899e133226bc50b09ad24e61d7891f855609ea159c2b3062d0c5622e8314860f0b7c14b8306922b0d8c1c544f3898e132c29484f5091e13cc48f80908933245403c84f70122133c24c493785520c4a25cc519097124d627784898a32122220bc419082e0cc248bc4c70a52245a499c2ed062924c617f830909d614a403c8215122d246648c848e925f0b8c17f8923012124b614d8278925701fc4884929901e08a43fd492789ea13ca492c1df0869248e46b8086924301e4488491f85820c2a208c40b08220cc248ec175045d246e21e81f90885246629484ea922f123c048490b85ba0ad4485446185da118248ac2e30615244e29484c704551486291852092230c0c104809088c3118418a490f89c213d4293844289bf146426f490d91b6234a485c2bb010e137626e8523090d2426176890888e711cc290449789ea125a484c4550629241e2478529098d02ae00b80aa86d30754174808a86cf0da41b382d2873b0e741e2448b89ea122a482c343071113e61a28388893b13e424e490385de0b4a480c39902a523fe1cb8169009a044a477c36301ea23ba47ec02705a523ee0268161022523e620d82ef070a10da056c097015923de12682708877093c00540578096015a219c433059610ea47ac3990775143e1a783ba89f3144426144b58a1e147c27c448d811611d623a848c895f12d428884ae91e700bc16948f186ba0e2a477c0290185128628e84a0894b0d74216838888e311c425244b38942147425941c181020702256c4a30a3e12b2476c0ed013e02d418e811691d70e6c08b48e9847a0d4c12344ab8a3a12aa240c4e90901239e04f835301692396288849c91c7026c00e8161016d2386294848e91bf074c0e481d50b7523760e681d70bbd19ce00d8359016d193632683770ce51cb6052800a88bf0e6c08c4391831201d2157c2eb055e0c4a1c7c39106360e3a139c0d501921cb2131c2ed08be0c52130c26304c20b4a136c273059209b246dc4ed09b3148c26e44738a4613b2086c09f014204321e5c47309b10c46150831087930f2c19183c891b30c0c174807903aa025404588d7891e14a424248d587560ed419848d1841a2342469c2ff05ae0be418548d180fe0242467c0970155) (ReplayFast.packedGroup 6 0x984132835112de06440c2818b09661c2434b86750cd204440fd8375112d182634f89630dad0f7648d86a912c61bb217ac2f508420bc416a861907ba182c46d85f087bb0b3416582d508420bc44bd81db07ba17d421e82a504f609e41cf823d04ca0d44005806192de01840c88185031612cc304860d0b96239c3c2497b8bd6236c2fb42f588420bc416a82cd059618644bc81db07ba246c36e843d054a09ec13c839f047a09841328351001625bc0388191030a062c01487090cd2239c17a497992361b1c37688db854a10f420384e905751a463638691123210f4260c111129613040fa46fb855601da307c60f0d66236c37d4485890a0bf430545cf84f609e41db8246894b12942e741098212002a4bbc07900fe179a47dc22910451b7e4a782a9096b23ec13c44098dbe05d4345437b881212d41bd4945843a20b249dc4d5128a2442284c50911a51866160861912761b92278c0791296124c24484f084ff0aac13f496785c20f7c4abc95709d5246e1ef850989de122427042db853609ea160c2c103aa142416286da8583184c2fa82fd080e246c29382c105b50d061a080ac92cb083c2e9495b85c20f7a25dc2fd05b506c620a807f036212ec24b88d0884f109c289895791c223424a0c3b304f50f7e17d830a87970f7c1e5828482b710540e4820d00fe06cc214822f02b60252115c1c9045516c602e8696816702cc0a7443b847e10ea2a1c5430b6124ee0ea80791222124c244897692531324117490f841e1a32338c94b042a1a3a213c4150392109a084c1dd015e060408444858c1619c4203890e860f01e44bb848511c2252a030c06104a20b4c18382f09233246410782090d0d246636382150d210e1e1908327070d235e18f8325070d0d861b08386851b0c9411f832b0519099e133838e85eb0dd417a408985d201e40444109807602f4084488f813e028c0a6446588ca08e2445c43d0be90b6e16d893e90e302bc4ad486d8c16075c334483d88c6061c11c47ff803e010a194c31d0652104a2e0c42108c9073632b85e3039a170232bc1cf03ae195a3e2c5cd03f617c239fc24f04e119c624e893f0c1517260fd8111111d164610a894a8b1312fc0fa410b85b202bc08580448a9b16744a582150b25152601e82708a8b24d44a3454382ea164229fc5ed0b7e07dc0c085c88a470dcc1ba85888a3f083410486a28a3b0bdc320450983f22502278c1d512ed12960bd81790c9d10ae0fb8940884b082449d4369841201e44a588d706d1090e432824311150f860ee80af02110f7605280a1037d0bde10482f6857f109415f842a86a30b6c43843458a8615140054307853a146217bc2050c71056e06a815a85b3078c28f42c3868a1292121c11d12ad0806174851c81570d441234097812e02aa0b5c307052e13c428483e081d72384181843d12220b0c17b40a99252088c11287f6810f080422b8919047a1cfc13c839f0772111c152854705b20cac08b8523087e15e418f8325070e0a3c0438235040602a429f84f3048502a63ff881d0eca04dc2a64087863e0c941c3828f044200240b6818b00da02d40618087107a1f1440e87ed0ce20cfc05440878a7e090c03c811309d613bc27888e1091214244a5808f010a021c1ee816b01d61522100c523047a0cac192886d0472113408b818b081e080413c82a5107e1dac41187f50256193248cc45d12cd13ce279894a915b06140aa489986560c7c39f83bb047a0aac13c489585ae259213bc23d055209da438c40705751cfe11e827c8e6b0a9413c428d878a0a322b9c0fb016914fe29f83730a71159e2bc83bd0aa5090e2b3857281d303a439f8243109e037439a42f585ea21a23c2c2950eeb1dd43c2486d830a08e2053c0a7061204fc450473f81d21cfc43180cd10f5024648c80908a3f02bc0bf810e85770bf428f82ba89ff0b8427f455187d60f222a7c54f0aa20cc20cec0ed069202d204cc0990339218617f822e90bb08242fa40c186c603020dac363036a030242cc349020202d23ebc2090b391a561ca809a86cb0d9434a477986c6030a394c49f0902014205fc0bf037d191600d872886cb085432240f381e6008c1b280c282cb0594026809a8e870d541bd473188e202da394c35b016d12ce1cd8147022d05f600988ce82b700741ac815b02fa12cc05b42df85be044a393c78b10c2050445647218232053217ac2f50196038439a42f58e86033443f40e985ea037c06a80e90e4d0bd617a80e5019e1cc233dc67b0e4222ba17ac2f50e511c86433813d0f1d19ee33d887102661e7a33dc131026e1de2338c7210fae03343e2464d8c9e19c4326867a8f2f1e5c42e8789027a226a3cbc797025604943bc479792f221c23bac77510da049c3cb4775825604943ba4785912a1e1409e88588f0304f43e4430991320c243c081290ee10c26097830891331e6c437812711312286450812b027a216a450c787024a1dda2bac57512f6228409587a092f704b40a187828aeb22d4449812f0f25159e2ba83730acd246616b891892f31e7c093889a840308041c448558eae04943a943098282215217ac0d910950a0e14182f5061125de174808692eb01bc4b9c03b001525c621e844292df0a9403b494785c60c2a47fc94711fd25b61dc844e92d700dc23c84fa92d30ec4227496785520c5a4b2c2fd080e)) (q (ReplayFast.packedGroup 6 0xf6c47588d0803b105403f84eb09de238425b84d50a5202540d9842903fe00741ac8731098506c61708427039208340d8840100fe0bfc1178967082a0c0c4ab830b11a6044c17988d10926135425c82c7085206cc12b833506ae03541bd42bb887a0bec1ef847308890ad617c82b4811f10f41d0808e84d30e0c1344291839e1a8a141c2cf006108964a682b884370edc0aa835304f9056e24a88e109ae13ac14140ab92560afa030c15b0dbe01841e68089084211b4411876b089a02ac0d487810cdd056e04482f10de902ae05582a5088103fe0ad881481570ee422880ab04f9022607f8089044905de0fb8179045902260ea885d0392070c0bb808904aa108430b8373128a11b410e8351104e060446b83870436002c0e082cb126d089607f817701120184210822508da0954154827b04f20ed41234225902a07741c8421b843217741ee85c703ee205a0aec30d045903fe0bb818f01fe070c111821d06a1056e47d880281ff0894030845901120b9428f80ff0e16185207fc225043605dc04480610a3e063c3fd880f105a0f341728817052205bc15d837101fe209416f83e909d613bc27b882b11c212dc26a84cd02ba056c17485e88577147c22c870b07950a460c787fb101e20b41e6843f05220dc41b780ff104a0fa41f9882b10520e4c1df813907450a4622c82e5087e0f2c413829108560aea174c079012a2364470825f09d60b7a112c177031e089207fc18f0ff60f34063843f04be1c7407f83af0f8220a409a83a70a0223940be875e844b07743fb848b044a203216dc91709950a461e6882d07f20f9c1f78825105620a414883a483a70ee416d417785d21714044806107820ba40e9837908b20b9442e82a90882123c0bb84a485d30c0404481d505ca0ba2180c1d500f2022403083c105ca00d41b4808b0912132422c83010dc10f061e081d303aa17121e0c08908ea12121d2c393074a13f427283c08917087440744858b8a0b941bc83cb8c2a184c2fa88d3079624ec277447588ea02221d1c3a309ce141223ac2e508ea0ba6174866088eb0b9401a836905770aec36e44438e4a1f2406687dc88830ee413d43918436147c416408981120abc30384f10412243a044c3910112110403082a50bb217c448c827b077202342e681f70222087444944418722246427842238446089c3fc43dd841a25921c8c08905ea108442e821d105a11b4158885d102e17d40fb83cb0126016c1c885d08797238427588d30c250d46054881686030c8c34642f583aa0b8417a82bb8a121b6a044c2bb0112180c0ea82e90d99022617882bb060202243024323841e2472044c5370a7217b4104860105f2234c18684eb11c2024c02d832303a602242ea8175045a14fc4ba4323845e05d42ea430183aa14240ea86cb05eb082449742f192720182174c2090e150aee17082e90c0502260e981d50b7d0186030808884930a4c124805d077a0f2a030c06105750b661a683ba80c3018430c82d900c20aa420382fd05d201e426e893f0066136c283807085b31b14154894f087a173c337868f03f6085426042bb8c321bda132c2130379080619183ba839b0cb41dd41918492145a047c1fb0889022630c85fe80c3022403086190842064404785f1087a121430587c506a20aec1cf88710399042601588fc811f02242fa843d0c2613fc1a8828f09d102260308079039e070c084808f0112195c35985550aae062c25d800b046a136c01d8203124502260eb842105760804132818b01120aac48f827900ee0d34020824684cb10f4436864f0ca612ec0fd8111042a162426d4201857622642ad865f0016062c01d86fb0111023e0eb81c305f6251c277848909da136427588e105d201e40de808f09760214101805b006608d4038818b051e19741808650837b0bec24c410983ae073c30c81bd0d8e1aa42b085630cc6042433781fb0d2106f617d894709da136427588e10c3212ec132406180c218642108191037a182c2f8843d090a25643e284150576178a0dec061093a0bec10081bd0c25080617d861900c2064421081db0576080420384ff09760a3c26f827b0a4a0e7c44584408577061429e80888403175c2f782f50b9506462f585f9087a0b842fb897b112a07ec33785cf051e13fa044c1db08c9018617480610c320bc40c883dd0c1210f404484070976256415d84d9082a0e7c28a891f04f60afc35c82a506e61ac2044c60900f21acc10982010a26146c470848b012a022402d803300e20a6c2d88706840315bc2b6800b0d6608041b682d90cd2183c152843b0a910b660f1803b05b214ea1eec2e907b90bc617486190842064417881db0b92101c25d84e309b211d428a8089057e00cc1b6844312a60a941388071049e019a221c4bb09be149420382fd08421b7421e82bb08860e7c0fd891f08ca06140c5864c8b9314ec0c284650a7b0ecc48f453b8d2e1b5c33a82f5822a1722178c2e90d8e1bb44bc843d080e1b9c25d82bb09b20e7c28a82bf123e0dcc37842658ce21b120c8c2e91235018630c82f50322108417882d5059a0b2c4bd80610c16258c2f1406188420bec03081bd880e06f427f84bb082a0a3c26f85dd0a4a10f4274844080c314f429d82a5001609ec13c803d00c1064617a842105e20b5416682cb0c320f7448d8609087a0a9413d8279073e) (q (ReplayFast.packedGroup 6 0x66608d819881a7034c42840c5841203120e2c221038905a6007816881ab0c6c13040bd83c60352040c081017a06fa086c42d02190a1e370868d077a1b5213bc41b03be10da135c3ad0e4105be107816f045909a60b8868084a705043ae40c3837e0b4c1b380c2848705d42c941918526064211fc29904f508ee0ba817b0c3508ae153894084070f5c41841b9864e0cb41e3419180ba0642059c331076e02ca0dbc1b70372094a041c2e3010506ce16482cb06d5047e08f88af03661e3a08fc11f113604dc3c44121811a113a08fc121023e1e7a094c12f0fdd047608e8203025205041a541298ede04a43bf4217835a201a108c75f0256205a0f5c18502fe162a0aec30d03d605740f687e08407047412140f785e603dc1018211042e18ea101c22b0c5d07160da88df03a207142f240158676005411d41b5836a16f446f85c2836b06d432a81cf0cc906d60e388df0cb106861a7814b0ae609d40a588e911ce03f4138416986720394467409b872e058c04d410b80960334093810a82bb07ac4024135897a129a099c33f015903a612e80e882470fac233411d823a04cc09d812110b504760918777023a1e1a091c123026a1db2031c31b063a0f12004c00900c5044e1e2839d1201042e1cb81630c8a12b404d404d82d2013207bc2f306ad03a6008828681cf052428740df81ee06d206dc28d008903560bf810a81a30b8c27040c585f607e40ae40a786f6031405387b8818b034c06883a2814f036c3e74093814e024c06a80d101ae218a053c0a701be036c071887a814f213442580e7109d024e06480cf074d023e423883907a2210a044c05d041e024a043c407057d01162af80a70af602240538087011e118c18f823f05660c9400480e90472078c0d3838d03b6031402240e988c60c5c159832b063e061c0c683f7022e02d404e8530808b002402280e90a5d023e2bb80870112023c22d837106560cbc08b83cb0342076c1ee8534811f151c04784eb12b615f2047c8e10a8216442a940878af2151c2b58269052a021c08984eb11c214a42ac408784d615ac13482950a8e044c27584ed11c214842a0808912961644101808706560cbc192831f03b608d42a78185011e152a043c1db010d09ae2b582690a8e14ac14a8277022509a62bb80a7065e0c7c135841304d215c4203857c84d7022422e80a70622235c41f857906e615a2134c56b06560c941e18567108908fe157823d047e00241758269055a09aa1efc20511fd02262b280a70a6a15ec044854684d7010c1354269847a08fc17582ad04d10c3640b830d100d029e053853484ef13ac47085910a65029e05382770a8215dc0f280870afa0f740c28235040606f42a343dd810e2262053c0a70ac90f6e11e87348797208c3fa81ef101509de05384610ac9029e2a080a703f210f42a38209124206f424885770a4215c417e8445073e09dc29a40a78a8e248447084eb014e15dc4698570814f24242be409d814e02721e0c41b08d90e461c8876486330c6404543b5887609c21d3c0cb11550e96206840284a723cc12943a38e7a1ccc064872a85ff004417f40df90fe037c43c43a1926a0c0a128c25100c902e600d835901b202e2097c39f025900e6262847b007104b6097875d0eae04b43b343958e2e04ac38d439387261eec09e87e4872704ac09387be87231fb4095881c870f210446e883a825f04bc3f7812b103d04be0a1812f0fc90e0e1c18387026e04843f243878eba047c3ab43838fbe1d6409587f886ff0dfc1c187ef023e207a1c1c13902461f921bfc7df100204b43fc437b8f9a1ef4066871886e3116c4b4430b870a0c2a1b7c45d062d0d6e207844c86331224494430b85de09c217fc33705fd00161ad839702c6001215bc4a10956238c18c82b68107020c185436989b212ea1afc3770b450d2e097885284030c6c100432986520d2a1abc6830c4a084c33e435187fa0662130c35f04c2091a19ac38b0712106c4814103820601a43ff42e5867a05040be42db85ca149a15ec463129108b616d822c818700bc061422385f60b8c16d82bc83e30bb422a892481530d440548223101905961ca816483d70c3440b81eb03e21f92186c1eb03de1f9a184c3f11209027618488a1028604b43b6405f88020272026c04d11f2017c24184b0800b02dc002809a857b071c15e4303838e2572174c077007a002a06ec0cd01ba21f2170c74b04ba22f2145c019006f003401b4287866e026411d84d3094504c609882e882270b840894251850e0a2c128806281ab217c43480d5109904c6181830d026204cc3cd430d86061e3409e8726860704fc0a081350f150ba618182e90ede050c39342e982720ba2181c8650eee04dc437425386ce094a180c22100c1082e105891c85ff097411d42bd840a24f2142c2090125056e24a815b09ae0af4142408f85f6023a179c51f0a390ad616b82b485870f9c16142f185ba137216cc2d904f10ba609d8770810b24d404240f183be03c204ac05d01290b9649383de85bf125c4a540f1883606ac219843506920b3417781bf01e22452167c37f04d90b1e171891a84af0b8c1ef4095841e02520eec1dd021d08ae10a869a83ff0c3411741c98772054a0d9c12b111906c603c81d5084900760d881c905c201fc10682ff045e08ac4b38415064605ec0bc801d0226) (ReplayFast.packedGroup 6 0xc204cc28501da03ec07e80c7008608c41198009044204d408d812f072202643aa87130ebe04a43b4801b01ae06bc13a84a70ec612f41e981d90492170204cc39502be03a40ae812b013220820aec01b0fce1fa406b8275095205743f54099803604ac0b18819013209d4254881b02bb11e412f803681d303a40ae415f8f9604ac3e840e985fe134425080e90036035c0b187e682bb1f6c3f8882b02be03a209ac0090086111c22b828501da03f41188233025e068c0dd815d026a059c108425982561d7a0b3c627052217d209ac7f30fce1fb42118626825f20343f1812b0eb504a60b387550e261d940748760817706a40048221025e204c2ba82590fb204a441d8387035e006c1ac815f03b204d405d412d825a0022142c043001208f40964043822a0022012c0250085085e0d7821680630b241668030847b0d3c05a422b85c60e8412b4127880a0bc202bc12700ad07d6052823c824708c409140d781ae0a4a0f9c01706810536344814c838b114c1ad4155869e0d241ff4131826205520dac1b5057a1b7c2cf41b58dbe08ac0da82630b6a07542c3842b0b3906d636f858081d70acc0e280eb0369072e1cd827a81d7072c2fd40c5811a052203ec81b0ec604f43e1405f85c613ca027c43d018a082417d82d711a60f7c15d82d309d6238425f80eb12220a140f981f5009e01f402f411b869e046a162c34f016a0b1208fc469023d0c7e04f800a856b243415a423f84ca08fa08dc11b11e906de08d81b6816714f4059431b8236258218bc8890165002600480b28403046c100422b845602ca090c11b0241074e0e980b28227044c05942d982360b62187c11b0ae50c1e08d83288607046c1a8408d82360232179c3e10165067608d819c85d3046c42c42db8236239a167c3ad0165052e0a580b2829305240594145828a02ca0a3c147016502be05780b2816b046c05a41938236064a0cac11b0329065e08d8196831306240594183830602ca162c3b3016505560aa80b285070edc059414d829a02ca135c11b0775045608d8114830306040594265877202ca129c70f04931b7c2d941c9839202ca11ec045086d04e63ac81390ecd08560d48214844b1d2c39d812b0e29086e38a87a50efa03a43d44215801211441a780b4800b12840024045808a105a109c0450891081e022890a83d701144b941e5808a10420edc0450e59075e02288d4839b0114198400b808a002a0dbc3210399069612a838a82cf1da43ab81670ebd021e0438252830b206c0a1876281eb03d4016417f825e20ca0b9c3b10165053e051809f111e1a24059411d829e04740594153808a028c0054045808a14d20a8c37f02a202ca04ec153013a02ca0abc68d0c82083c36440dd8412081a06dc2410571017e0ab8695095e017a05ec2a5044902ce2e880bd0cda1884335859111c202ca069c4890605030e15882ce817f11ac41140bd8cf21b7c2c640b389d6234c33b4087810e04fc09e8766810f1d4c0a187c6805f0e4c42a802e8013002429e80868157069404040878012021c0c2888f01560ee40ed4087801206140438235111e02f405580450016086c123827d075a105c1d6888f043e222422f82db0a1a068c05f80b2817b002436f8009030a021c23240ab87b60372022c23d125a0112032c593042a1672004c587008e00242d6845d12d9011e2c0854d11c213ac46985a8801316dc2c381e5010e20f42308581001205fc0f5894f096a0a642d48173080e12ec0eb80db015500260f28087047208d4069883d001211844a7888f0016143410d8247096a09f4187829908be0d8403281b7029a02f40d180470506030a0f2c5870b5a16dc17d8581128e13ac470854c83b705540c3c8e904f9034e2cb85b7030e11842c080d30b69061e2cb85ad0b0e16dc2c082650b39034e0e780d2807f00fc39f41738b5e163c2d185a705e605cc1244087810e0ee44b6823308a206a40aa4087810e061c1d981a702a9021e0f281db010d036e1ba8379129e1682043c0db010d037615282e8810f16d406d80dd010e16540e182c50b51021e36081e30386179c2f0808706d2145206ec0dd0b0a10540e189590b51037606e81c304260c1c0e185a912c615fa06ec415038616a44ac859a81b706140d3826b1159034e4b185a88193032406d80dd01a5032606d872f01921cda06dc74101ba219a068c54501a1002600480da861b0b8c03c848d128d02161718079010a251a043c5bb0bce0dd404340a5814a13d20d6c815101606b43ee42f38a460d7a170c7a90f22108c3d641cb83a2072a156c333055909ce02e8272812301e404842d385f60b4a16dc40b08050b4e16d897085a304bc42142738322107449841cb84e6072c35542cb8cca018430f42bf8646241c04a4207840e18aa159c27303690966097872280b3016412c425b8092003a12cc8bf0e8e097445b40c190d6224c0938792805f0e4c3ae402d81820d8c3bc802f0059045e08d811682fb0b4414140258042009205bc001016d05a600d803682830bbc474402d805a0cd2031c3c900c61464478405980b222e412f874480b3096412d874880ab05043c9400380aa000c02c40058956001202bc05712be05f202bc01300ad003e007872902d10ab61e78742854f0d3c0a58572852706bc4aa428d85c22302130c12f103d094e40f82530f7d)))) (q (q (ReplayFast.packedGroup 6 0x65a023c0470b0d065e09580a8832b16d40c585b70582161a0c9c15d1045064603c81d110c10636125805e827f0bac02f4009801204fa0c5c0090b3d03ae00480ea830700241b241578012055a0bfc009059503de00480f682f700240c941758012066a0b8c00908dd05be00486ea82c70024377415f8012199a0aec00908d5056e004846c8257002410e412980121a4a092c0090c75047e00486428223002437a40ef80121b2201cc03102520ea401c8117029900e609483a9069a09d409282db023e0e040a08039008a04441f181e511d2093447b80ef06d5047e0048129075e0ea401881b5022e047a094c03104f604c415188e880630024018827b05560c0c0944031824a09d41a683a907e20f941fa812b05b603b4187818f0062056a096c12d0ed5056e1da82468257045c3cb4125813e028c0a78125013e028c04e412587ea1e5a08dc2ef048d04461c081e703e9043e0f0805e811309b402f403983ce00e202ec05d052a0ef40ad808881b7253c02f40c39226017a026c04d0321022e057810e80bf017c380808b036a1bfa045c6070da2191c045892111c213ac46986fc817b071c497405f8da2191c2d2808b01b61bfc10480c30e0a181c16f805f09960a540bb80bc81b7030c382808b0c8e169418089090e05030e323808b0412169430381bd0dbe1bfa05ec1d30df102e60af81cc8117002437440838702079c057816280ff00240cc406180fe071c430404f8c22192449086d8806b002432d80b9006a070c31c85e900f2013c35680610d8205ec00486ad084a1a82030c009017218e42f4804f0d5a1ad403086bd11a613ac47089210d41013e01a86390bd2070c36f82c70d7d00d600486df0172013c356862f0d52177c35382fd05c6251c27684d9006a02f435240358012177c05c86ad05fa196c01a8084809f1b7c05c865b009e020c31b86350c6616e417e82e304ae00d4276863109b202f2041c0830116179c35e81d105f20342045c08305fa022c2f182d70ba6083c0b881110459022e17e803303a200d416e84e1090e122426c84c901a20ae406d86b10482030c36083230cfd020e35986b50bc20bec0e880d0809f1b7c05c865b0106013c35986b50bc20bec0e8830c809f196c05c86df0106013c4bb85e70d7a07444a8404f8cb602e436f808305fa022c2f182d7009e178c0fe816f0ba5013e088804f0bb904460fc85dc81171b7c32d81d100f20b74406808b03f2122427782570d3d020e31b86350b720bec0e8808280c3002413180610c7103a6004819481b7002435e86350d520b0435d40b980120444074865b023607a448485b90c6a18cc1a282e305f2234c04184ed006600d426c863101b60bbc127826f086202e208dc11b02230444074865b03a216e208dc009043203dc4074111801218bc074c00901d2242403040e98d7e1a8c074865a80c3018436140e98222002435782f701d1044600482690d5d03a600486af0d6e17a417c81d103fd03164b582ac817705fc1fe8150817310bc2264091801217f437980910c85010e10c800980861b7c0628009033d019608a8796807310cc21c841903c900260d380c502ea00e410a800900c9026616d823d04f900e601c8042801300243b581430256210c04c87f4807306cc23080b9031a002406280fd01f603b407c815d022a0c441688307044a208c01c81ab0256044417081250d9d02e6076818d01fa031404f831506de046c14c80b88073002401c819681330d3c073818d030501960628822808702ec04c834f035e010c004818b0169010e07485b7035e16040048043104603a40df81fb0b0601940de41bf8b3207ec2d540e9835e010c07441af835e06ce0f18174835f02ec04c823d0011067e004867b01760024046800900861e5a09cc1150ae904a608a82d0824b09740cf4121914e04ac3d340e980120484074411b82361034226411b83ae113a074c0d7042a010c09480e9043e0e9404f81a90346002c09c821281af00bc0e440b9879206ca05bc35911ca11c405b85028073002406380fd01da03e401c80d7001202e40a1876a817306a40924039801202341128789114a224443b819f05fe006c08d84d1007212840e780b8822304ac088821a83571e9409588a4833f22a409587a8809b107404a400191f212c4240804905020144000804c830702d40a24175818a08e20b3c2db010d058e0c1810e824b1d3c46488cb0f56221c092811a82bf077c0f2819f0355030604680c082770e6c13540c5808600241c18009008604dc062831a8273107c04041378272207c40081370ecd04e609d8143027104ee3fc813b0eb905764a788e882370cdc08d413f878206fa05fc13f0bb604fc2a186df0c521a6405f892f0412102205fc54304421b7c11480be827f05d4388411b84ba0d64097837c8183046c060413d913a1ce412e889e826b0c7408b40d79166050c3c8405581ae01540a1813f0ee5015602a886a825f097427d847902d104b609587f4824b233421188ca823704b442b813d02490416082811a825b0304095812581821e0c09287728253078c10a411b885e0c22074c235008608da04cc009022a00ba021c0090132010c01740d790e61e8409e88b4813302641fa80bb808604b204cc2330462010c142809901da03ec07e80c7017500e612e82ff002200e2018c00b04a2) (ReplayFast.packedGroup 6 0xc14027806f0082079c077808b002a02ac03b810f0c7e1b6420282b50482022405280a100e61b4c02e868a810f029c027405981fa021a00ec0ef00b2013c131801c80b317d402c80ee809f03bc2fa80bd0dba1b8c02786e50c8201e40da807303aa036436a82bf0d1902f62fa86e305ea1902027c0ef0dc60b04320403f869a02d2019c8d309d62384019822702da0c144a5804f007e1872053c263014e00d409583c9050e20aa053c2ed01d60c4a045c0cf0115008607680a70041029605280888157005400e80770d41013e092862d003b02ac36e8641041a007405e85f2803b190400e86dd038a013c2fa401d8dba007437140ab8dba08ac2fa407f819e00fe05781dd007e0bca02cc1c70c82083403f870b05aa0b9c02c831280ff01cc0278641038e1b5c16e84e109121324105868680f7033c057831680c303c4189827b04f204fc14180b4809f01cc02781c700c208344974061838e18f446984f7099a082c311404f809e01cc1028061038e24bc17181c700f608bc06984c880f705b4055823a809f088c05f8223040a071c11784c70996238449388d3009d018617181c700f600540bc806100fe18fc10281f7063200cc008407f80ee00cc03f4071831a0a22012c0710049006600c80248143028401240a5814a0092020c041004900f601e802481ef0aac01240f185520092076c29b004903ae14f802480d701ac012406d80da0092067c181004900ee01d802480d301a4012403980720092027c04f02c50306096882280c3083403040558182015205bc0cf016d037600a813a81b3005411f40c9817209ea062c015036d02ee00a82008173005413240b584aa091a059c255071d017e138805e81430a7402f40418082017a04cc24500bd00f601e805e8127093c02f408d85de017a040c01505b101fe12b82e300f6071c246407783fa0042039c1110c96094c30b86e11242238427588d30e1901be1c2805e80b30a8402f402180e6009200ac015026e01bc00ac115005e0454010801502f601fc07d81a9002201641fa83f70241016608a80210176112a023c1f700210086010828f04f60ebc03f4021851e008406b81cb022d010e1368046807f0d8c050814d02620e6c1a180b8807300e41fa827f007206241fa818f02cd00e60c4818f025600d409c83e507ee03040aa80b4806b00c40c18156806303740ab401580420a9402f8015013e01ac018818101f203f4076800b002204540be81a311d2020409580f704b204f2018c021054a02640a58186804702bc004402184f209ec01080af0046023400a812d0021008e0108015013e1b7c0118039001600c407e88e9007e050405981708063005403b4023815e008616d814b0011005604f81eb002a0a9c0044015813e07ac13d806d0011004600a808d0eba00441c94015810e00460188075002200541fb83f100b1005601880250126016400a8019854a017a00ac0310085004638d80c90062008403a881f00b2008c411804300221e5444088b900fe036400d800d00be0a7406285511175004602f807f00d60a740088015098a11ec00c87b50f6603640b44019802a131423d828b018e03a2008c0110ea21e643bd801901b203142a8879c804700c4010805900ea0fb41fe881f01921c6c01a8023117a23043cf8883118604bc156402180ea0084049c09300e9032603a88ed04c201d4076803101d206741fb8058812703f40744031804a01d40188093019203ac152827a81d723a4123813501ad032604980c911d2021a064c2af0325024e1a6824704ea00e4411809302ba02cc0a9831f01ad02ce1d580b3022e035a059c24f069a02d4185815a812700e403a86df00fd01d609b806f811a0e0a021c71b103a097440c403591821d2c06c8882804700c4146402187f6208a004c021029e002400fc01f00150026012810d001202cc01a817100de00840a7800b004601d41338093034604ac0dd8042806b02cc010814f0016008c03780c901fe06a40d180f1035a00d2064c009016604340ae40b3820e02ca021c04301ee03ac45840a980ea0092053c20700490086010806f834e049a010c12b0042053c064800a804300840a882c5029900a603b8024804302a40378153005200840d180a702bd05ce0a7800a8193008405480c8824f04c422f814c8193043403780290012068c0ae80c902bd0086012806f005206ec0ba8034801304340a7810701fe06a40d1800b089a11440b981a7004201bc01480270012010c07b8025024e00d2010c025021a03fc0d1814f0016008c0d4844d020e11440b981a70042002401a804302eb03dc093c80f042e1f4a07fc107062d01be03780248127024c07f817e821b1b7c0124107863608f405a813502a10166136805900bd0296158805e808f097402f4025804a011c2d640258316009418281b504a616042c387d700f2167449088e1098e02942cb81c702ee142c212858b02da02ae0578265026102962c0818b060a06d4129802503e216d412181b0804b00942cb818b0b02071c2db8587099e1672012c0470b5a16dc0ca85a905fa16040ef818b021a00cc012852d014a01e4093402585da106c01281df0156041c0cb40ab85da077c20d80aa821b0654499810d02e902ae13b80ab001504360ef810d083604ac0e0800a821b04340524175831606540da81df02ea)) (q (ReplayFast.packedGroup 5 0x20fc067806280031dac03487b100920a9c3e480650026051c02887f508fe11f400088e5108e04cc07988490fba058405b82b7107e032c1ae81051029000e41c802900661dd43f580430062005c001849b09560104408802d0ce603cc41a88f902061eba016c0411022010c063802d086202cc01f815a8083000c24d84ab002e010c018802900661dd43e187eb01c6032c41887d501e623bc41a88f90f5d000e01987c3000620bc014877503e5005e0218031018e00b401987c3000620bc00b80290eea1fac38f8041019a016c07087d50f5e20441b18431061213e441988370266126c255816501be2092021c0290fd6206c02181ed0039010e02187fd005a00a40198825009a20d406b81230a220572026c0330f86000c41780290eea025c24d84ab0fd6001447c87d50f5e23bc0348040808700cc014816d029900b601987c3000620bc01487750fd60f3401c80310ffa047404b849b09ca00b4418883907c620d40ac839706aa0efa016c033005200e408e83ef1071000e0198029009a0534021802900661dd4067802d096212040198002805b00cc3e18763002600a43f5804b009a0d1c3ba802d0faa014c04d847f106a23940998837058620e2026c029006605340198029106200e4039804d01ae036c0ae8838809b00cc3e1833906ee00a401987c30fd6015c3b1404387f620e2019c0291036068c019801c808320c438f8043105d00a6026802900fa01040a383168083013401487c30ec620cc09880410e3e013c3d7805b05ca127c240804d0052000e3b1807d0005016e06680e50faa23bc418404f80b60092020c04d005204c441987630f86004c03e80690f5e0124394804d00521f0c19e8763002601f40564029879a013c0a281490ffa00a4419800902020102027c015030a039c419404d80e6013401c87fc809b05b4051801f8052007c054404187b2080a01fc13f062500ce3f581ef101100c60638008803b0074063800902da013c2fa80a701de1b740e880330c7a234c27b8031128500ce2fa801d03a2031c004816d0322034410782f90d090076330801d002a01ea00ec661003a00ec01980cf02e500ce020802100da01d2010c27b007e09e200ec661010e1b7402085f501de007403b855d0c7e1b6403c88d309d6238401980b1016a013401086d3012a1a2a026c5f50c7e01e4020803900e609e434580ed009a1b4a019c0870dba03bc03b85f50c7e01e4020831b007201cc3458297009a1b4c076827b09661dd200ec04f01de19840f380870dba010400e85f5019e022c03f80af01060db434e862d026201cc17c839f01a20214019816a8083010406d86dc8083) (q (ReplayFast.packedGroup 4 0x8c003c001002e052c13e40038002001400b80f701e20064003806d019e09f41a1814701ea000c01a815d0256006a003c317000b000407b80f1002a0014003815d0cf5001e1748011002a0004078828f003a00d40fd81f70122058a002c005000203dc02c80e8800b000407b8019068602ec06e81a501fa00ba000c27b000a000405a8278800b0d3413c40018002026413c400184f6036c13c80b9000e001401c801f006a03140058001012606840958054800f001401c802101b609ec13c80c907320d340408001000e0094038803d0372002a003c00f019e00e4034800700160c9c08940018236000200fc01704f60d340648061003e003c18b80cf016a030c014802500ce001c046800182e20002003c02b004e001c02f810901aa01141c4402984f6117c064803d03b605741e5801c803f0b3c13d401b8f46231c3a6888510ea042c4514017802e0062009c12b006a004a00bc00f04ea027408c831d0169004e43a87a30f6e231412d874c801f02bc1a98009029602d400c827a801b027c062809c80030004002c14f003d000601c80010e4a09ec3b58025001a12cc3fa80c10096033c0a580510f9211fc23e800f08ee20fc1a188ef0fba110c002801b006e211c001c35d0349000601c80731046000c034876b0002023c42183d50286) (ReplayFast.packedGroup 2 0x1003203dc0768073000a000c08a800d000e01b4005803b0011001e00e8011008e07ec094811f04e605ba001c00300460c5a001c001000a000c07880f700d601b4003815d0025001600080150172005c13e40038002001400b8003017209f2001c0050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12822 : (runProg 6 (evenMask 217) (s12822,get4 s12822 0) p12822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h70 h78 h80 h87 h90 h94 h102 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s12822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7339 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1545 u14 14) u26 26),(R u49 Z2902 49),(R (R Z5023 u76 76) u106 106)⟩,⟨⟨(R u107 Z558 107),(R Z7532 u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2006,Z3378,(R (R (R Z5531 u63 63) u87 87) u127 127)⟩,⟨Z1031,(R u45 (R u43 Z2393 43) 45),Z3813,(R (R Z5813 u63 63) u127 127)⟩,⟨Z1239,Z2672,(R (R (R (R Z4750 u8 8) u63 63) u76 76) u127 127),(R (R Z6962 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1625,Z3052,(R (R (R Z5221 u63 63) u79 79) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z2086 102),Z3498,(R Z5661 u93 93)⟩,⟨Z1098,(R u113 Z2510 113),Z3874,(R (R Z6774 u16 16) u80 80)⟩,⟨(R (R Z1306 u73 73) u93 93),Z2749,(R Z4872 u8 8),(R Z7012 u70 70)⟩⟩,⟨⟨⟨Z186,(R (R Z7393 u16 16) u80 80),Z186,Z186⟩,Z1731,(R Z3179 u64 64),(R (R (R (R Z5267 u63 63) u79 79) u93 93) u127 127)⟩,⟨⟨(R Z984 u87 87),(R (R Z7790 u64 64) u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2214 43),Z3591,(R (R Z5704 u63 63) u127 127)⟩,⟨Z1114,(R u49 Z2532 49),(R (R (R Z4120 u63 63) u76 76) u127 127),(R Z6828 u64 64)⟩,⟨Z1411,(R Z2811 u63 63),(R Z4947 u76 76),(R (R Z7299 u16 16) u80 80)⟩⟩,⟨⟨⟨Z333,(R Z7425 u94 94),Z333,Z333⟩,Z1866,Z3309,(R (R (R Z5372 u63 63) u93 93) u127 127)⟩,⟨Z1003,(R u43 Z2248 43),Z3713,(R (R (R Z5749 u63 63) u93 93) u127 127)⟩,⟨Z1160,(R u113 Z2604 113),Z4570,(R (R (R Z6925 u16 16) u70 70) u80 80)⟩,⟨Z1448,(R Z2866 u64 64),(R (R Z4996 u76 76) u106 106),(R (R Z7321 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7347 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1575,(R Z2971 u26 26),(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R Z589 u10 10),(R Z7569 u94 94),(R Z589 u10 10),(R Z589 u10 10)⟩,(R (R Z2044 u101 101) u111 111),Z3434,(R (R Z5539 u87 87) u93 93)⟩,⟨Z1036,(R Z2457 u16 16),Z3829,(R Z5853 u106 106)⟩,⟨Z1243,Z2676,(R Z4790 u8 8),(R (R Z6970 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7373 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1636,(R Z3077 u64 64),(R (R Z5233 u79 79) u87 87)⟩,⟨⟨(R Z905 u26 26),(R Z7626 u64 64),(R Z905 u26 26),(R Z905 u26 26)⟩,(R u102 Z2090 102),Z3505,Z5667⟩,⟨Z1102,(R u113 Z2515 113),Z3881,Z6781⟩,⟨(R u90 (R u74 Z1353 74) 90),(R u102 Z2763 102),(R (R (R (R Z4893 u8 8) u63 63) u106 106) u127 127),(R (R Z7030 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u43 Z1789 43),(R (R Z3205 u110 110) u125 125),(R (R Z5301 u79 79) u106 106)⟩,⟨⟨Z990,(R Z7829 u64 64),Z990,Z990⟩,(R u107 Z2228 107),Z3616,(R (R (R Z5716 u63 63) u93 93) u127 127)⟩,⟨Z1128,(R u113 Z2552 113),(R Z4260 u87 87),(R Z6851 u94 94)⟩,⟨Z1420,(R (R Z2837 u87 87) u127 127),(R Z4957 u76 76),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z385,Z7448,Z385,Z385⟩,Z1884,(R Z3313 u127 127),(R Z5403 u106 106)⟩,⟨Z1008,(R u43 Z2252 43),Z3756,(R (R Z5760 u63 63) u127 127)⟩,⟨Z1164,(R u113 Z2617 113),(R (R Z4620 u63 63) u127 127),(R (R (R Z6929 u16 16) u70 70) u80 80)⟩,⟨(R Z1464 u76 76),Z2874,(R (R (R Z5001 u63 63) u76 76) u127 127),(R (R Z7325 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7356 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1583,(R u90 Z2987 90),(R (R Z5045 u76 76) u106 106)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z7596 u64 64),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z2054,Z3462,(R Z5546 u87 87)⟩,⟨Z1044,(R (R Z2482 u110 110) u111 111),Z3854,(R (R Z5871 u63 63) u127 127)⟩,⟨Z1247,Z2680,(R (R Z4824 u8 8) u87 87),(R (R Z7000 u64 64) u70 70)⟩⟩,⟨⟨⟨Z139,(R (R Z7383 u16 16) u80 80),Z139,Z139⟩,Z1660,Z3096,(R Z5249 u79 79)⟩,⟨⟨(R u90 Z924 90),(R Z7747 u64 64),(R u90 Z924 90),(R u90 Z924 90)⟩,Z2094,Z3524,Z5675⟩,⟨Z1106,(R u113 Z2521 113),(R Z3992 u8 8),Z6794⟩,⟨Z1383,Z2775,(R Z4899 u8 8),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z7410 u64 64),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,(R u107 Z1828 107),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R Z5334 u87 87) u106 106)⟩,⟨Z994,(R u107 Z2240 107),Z3632,(R (R (R Z5724 u63 63) u93 93) u127 127)⟩,⟨(R (R Z1145 u70 70) u94 94),(R u113 Z2556 113),(R Z4416 u87 87),(R (R Z6892 u70 70) u94 94)⟩,⟨Z1430,Z2843,(R (R (R Z4965 u63 63) u76 76) u127 127),(R (R (R Z7311 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z7460 u64 64) u94 94),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,Z1888,Z3322,Z5477⟩,⟨Z1019,(R (R Z2294 u76 76) u106 106),Z3761,Z5779⟩,⟨Z1206,Z2642,(R (R (R Z4692 u63 63) u106 106) u127 127),(R (R Z6937 u70 70) u94 94)⟩,⟨Z1477,Z2879,(R (R Z5007 u76 76) u93 93),(R (R Z7329 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1619 u79 79) u87 87) u93 93),(R u107 Z3033 107),(R (R (R Z5056 u63 63) u76 76) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7601 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u102 Z2077 102),Z3467,(R Z5579 u87 87)⟩,⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R u49 Z2495 49),Z3861,(R (R Z6767 u16 16) u80 80)⟩,⟨(R Z1251 u87 87),(R u113 Z2708 113),(R (R Z4854 u8 8) u93 93),(R (R Z7004 u70 70) u94 94)⟩⟩,⟨⟨⟨Z165,(R (R (R Z7387 u16 16) u64 64) u80 80),Z165,Z165⟩,(R (R Z1677 u80 80) u94 94),Z3103,(R (R (R Z5257 u63 63) u79 79) u127 127)⟩,⟨⟨Z960,(R Z7777 u94 94),Z960,Z960⟩,(R Z2177 u10 10),Z3575,Z5698⟩,⟨Z1110,(R u49 Z2526 49),(R Z4088 u76 76),Z6810⟩,⟨Z1404,(R u102 Z2780 102),(R (R Z4925 u76 76) u79 79),(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),Z7417,(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,Z1849,Z3304,Z5360⟩,⟨Z999,(R u43 Z2244 43),Z3686,(R (R Z5741 u93 93) u106 106)⟩,⟨Z1152,(R u49 Z2579 49),(R (R Z4512 u63 63) u127 127),(R (R (R Z6920 u16 16) u70 70) u80 80)⟩,⟨(R Z1435 u26 26),Z2856,(R (R Z4974 u76 76) u87 87),(R (R Z7316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u43 Z519 43),Z7502,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),Z3357,(R (R Z5502 u63 63) u127 127)⟩,⟨Z1026,(R u45 Z2330 45),Z3794,(R (R Z5801 u63 63) u127 127)⟩,⟨Z1216,Z2648,(R (R Z4720 u63 63) u127 127),(R (R Z6945 u64 64) u70 70)⟩,⟨Z1523,Z2883,(R Z5016 u76 76),(R (R (R Z7334 u16 16) u80 80) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1572,(R (R Z2942 u105 105) u125 125),(R Z5024 u76 76)⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z7538 u64 64) u94 94),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,Z2020,Z3388,(R (R Z5532 u87 87) u93 93)⟩,⟨Z1032,(R u45 (R u43 Z2395 43) 45),Z3818,(R (R Z5815 u63 63) u127 127)⟩,⟨Z1240,Z2673,(R (R (R Z4773 u8 8) u79 79) u93 93),(R Z6963 u70 70)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1626,Z3067,(R (R (R Z5224 u79 79) u87 87) u93 93)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7611 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u102 Z2087 102),Z3500,(R (R (R Z5662 u63 63) u93 93) u127 127)⟩,⟨Z1099,(R u113 Z2511 113),Z3875,(R (R Z6775 u16 16) u80 80)⟩,⟨(R u90 (R u74 Z1341 74) 90),Z2756,(R Z4873 u8 8),(R (R Z7015 u64 64) u70 70)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1754 u38 38),(R Z3181 u64 64),(R Z5275 u79 79)⟩,⟨⟨(R Z985 u87 87),(R (R Z7795 u64 64) u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2218 43),Z3601,(R (R Z5706 u63 63) u127 127)⟩,⟨Z1115,(R u113 Z2549 113),(R Z4206 u79 79),Z6843⟩,⟨Z1413,(R Z2834 u127 127),(R Z4949 u76 76),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),Z7429,(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,Z1877,Z3310,Z5377⟩,⟨Z1004,(R u43 Z2249 43),Z3715,(R (R (R Z5751 u63 63) u93 93) u127 127)⟩,⟨Z1161,(R u113 Z2605 113),Z4572,(R (R (R Z6926 u16 16) u70 70) u80 80)⟩,⟨(R u90 Z1450 90),Z2868,(R Z4997 u76 76),(R (R Z7322 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1577,(R u90 Z2976 90),(R (R Z5042 u76 76) u106 106)⟩,⟨⟨(R Z590 u16 16),Z7574,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z2046 u101 101) u111 111),Z3437,(R (R Z5540 u87 87) u93 93)⟩,⟨Z1037,(R (R Z2458 u16 16) u64 64),Z3830,(R Z5854 u106 106)⟩,⟨Z1244,Z2677,(R (R (R Z4798 u8 8) u63 63) u127 127),(R (R Z6973 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7374 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1648 u16 16) u64 64),(R Z3078 u64 64),(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127)⟩,⟨⟨Z906,Z7647,Z906,Z906⟩,(R u102 Z2091 102),Z3517,Z5669⟩,⟨Z1103,(R u113 Z2516 113),(R (R Z3976 u8 8) u76 76),Z6783⟩,⟨(R (R u90 Z1355 90) u94 94),(R u102 Z2768 102),(R Z4896 u8 8),(R (R Z7033 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7399,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u107 Z1815 107),(R (R Z3206 u94 94) u125 125),(R (R (R Z5309 u63 63) u79 79) u127 127)⟩,⟨⟨Z991,(R Z7845 u64 64),Z991,Z991⟩,(R u107 Z2229 107),Z3618,(R (R Z5719 u93 93) u106 106)⟩,⟨Z1134,(R u113 Z2553 113),(R Z4316 u87 87),(R (R Z6855 u64 64) u94 94)⟩,⟨Z1421,(R (R Z2838 u87 87) u127 127),(R (R Z4960 u76 76) u106 106),(R (R Z7307 u16 16) u80 80)⟩⟩,⟨⟨⟨Z389,(R Z7453 u94 94),Z389,Z389⟩,Z1885,(R Z3314 u127 127),(R (R (R Z5430 u63 63) u87 87) u127 127)⟩,⟨Z1009,(R u107 Z2273 107),Z3758,Z5772⟩,⟨Z1168,Z2626,(R (R Z4672 u63 63) u127 127),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80)⟩,⟨Z1467,Z2875,(R (R Z5002 u76 76) u93 93),(R (R Z7326 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7358 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1584,(R Z2993 u106 106),(R (R (R (R Z5046 u63 63) u76 76) u106 106) u127 127)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z7597 u94 94),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z2055,Z3463,(R Z5549 u87 87)⟩,⟨Z1065,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3858,(R (R (R Z6715 u16 16) u70 70) u80 80)⟩,⟨(R Z1248 u87 87),(R u49 Z2682 49),(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R (R Z7001 u70 70) u94 94)⟩⟩,⟨⟨⟨Z141,(R (R Z7384 u16 16) u80 80),Z141,Z141⟩,Z1669,Z3100,(R (R Z5252 u79 79) u106 106)⟩,⟨⟨(R u90 Z927 90),(R Z7765 u64 64),(R u90 Z927 90),(R u90 Z927 90)⟩,Z2095,Z3545,(R Z5693 u106 106)⟩,⟨Z1107,(R u49 Z2523 49),(R (R Z3996 u8 8) u87 87),Z6796⟩,⟨Z1385,(R u102 Z2776 102),(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z7086 u94 94)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z7411,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1833,Z3301,(R Z5335 u87 87)⟩,⟨Z995,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3633,(R Z5736 u93 93)⟩,⟨(R (R Z1146 u70 70) u94 94),(R u113 Z2558 113),(R (R (R Z4420 u63 63) u87 87) u127 127),(R (R (R Z6917 u16 16) u70 70) u80 80)⟩,⟨Z1431,Z2846,(R (R Z4967 u76 76) u87 87),(R (R Z7312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z402 u70 70),Z7464,(R Z402 u70 70),(R Z402 u70 70)⟩,Z1889,Z3337,Z5478⟩,⟨Z1021,(R u45 Z2298 45),Z3762,Z5781⟩,⟨Z1208,Z2645,Z4696,(R Z6938 u70 70)⟩,⟨(R Z1489 u13 13),Z2880,(R (R Z5010 u76 76) u93 93),(R (R Z7330 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1621 u79 79) u93 93) u127 127),(R u107 Z3035 107),(R (R Z5194 u79 79) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7604 u64 64) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u102 Z2079 102),Z3488,(R Z5653 u93 93)⟩,⟨Z1095,(R u113 Z2506 113),Z3863,(R (R (R Z6770 u16 16) u80 80) u94 94)⟩,⟨(R Z1252 u87 87),(R u113 Z2714 113),(R (R Z4857 u8 8) u93 93),(R (R Z7005 u70 70) u94 94)⟩⟩,⟨⟨⟨Z173,(R (R Z7388 u16 16) u80 80),Z173,Z173⟩,(R u49 (R u1 Z1688 1) 49),Z3104,(R (R Z5258 u79 79) u93 93)⟩,⟨⟨Z962,(R Z7779 u94 94),Z962,Z962⟩,(R Z2178 u10 10),Z3578,Z5699⟩,⟨Z1111,(R u49 Z2528 49),(R (R Z4098 u76 76) u106 106),(R Z6817 u64 64)⟩,⟨Z1407,Z2782,(R Z4940 u76 76),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨Z300,Z7419,Z300,Z300⟩,Z1850,Z3305,(R (R Z5362 u63 63) u127 127)⟩,⟨Z1000,(R u43 Z2245 43),Z3707,(R (R (R (R Z5742 u63 63) u93 93) u106 106) u127 127)⟩,⟨Z1154,(R u49 Z2588 49),(R Z4534 u93 93),(R (R (R Z6922 u16 16) u70 70) u80 80)⟩,⟨(R u90 Z1440 90),Z2859,(R (R Z4977 u76 76) u87 87),(R (R Z7317 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u43 Z522 43),Z7507,(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),Z3359,Z5503⟩,⟨Z1027,(R u45 Z2332 45),Z3799,(R Z5802 u106 106)⟩,⟨Z1219,Z2651,(R (R Z4728 u63 63) u127 127),(R (R Z6950 u70 70) u94 94)⟩,⟨Z1528,Z2884,(R Z5018 u76 76),(R (R Z7335 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1573,Z2946,(R Z5025 u76 76)⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z7545 u64 64),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,Z2021,Z3432,(R (R (R Z5536 u87 87) u93 93) u106 106)⟩,⟨Z1033,Z2435,Z3820,(R (R Z5816 u63 63) u127 127)⟩,⟨Z1241,Z2674,(R (R Z4782 u8 8) u79 79),(R Z6965 u70 70)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7371 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1627,(R Z3074 u64 64),(R (R Z5225 u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7617 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u102 Z2088 102),Z3501,Z5663⟩,⟨Z1100,(R u113 Z2513 113),Z3876,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨(R u90 (R u74 Z1343 74) 90),(R Z2758 u38 38),(R (R (R Z4875 u8 8) u63 63) u127 127),(R (R Z7021 u64 64) u70 70)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z7395 u16 16) u80 80),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u102 Z1769 102),(R Z3182 u64 64),(R (R (R Z5276 u63 63) u79 79) u127 127)⟩,⟨⟨Z986,(R Z7811 u64 64),Z986,Z986⟩,(R u43 Z2224 43),Z3613,(R (R Z5711 u93 93) u106 106)⟩,⟨Z1122,(R u113 Z2550 113),(R Z4208 u79 79),(R Z6849 u94 94)⟩,⟨Z1418,(R (R Z2835 u87 87) u127 127),(R (R (R Z4951 u63 63) u76 76) u127 127),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),Z7430,(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,Z1878,(R Z3311 u127 127),Z5379⟩,⟨Z1005,(R u43 Z2250 43),Z3719,(R (R (R Z5752 u63 63) u93 93) u127 127)⟩,⟨Z1162,(R u113 Z2614 113),(R (R Z4588 u63 63) u127 127),(R (R (R Z6927 u16 16) u70 70) u80 80)⟩,⟨(R u90 Z1452 90),Z2870,(R Z4999 u76 76),(R (R (R Z7323 u16 16) u80 80) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1578,(R u90 Z2979 90),(R (R Z5043 u76 76) u106 106)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z7577 u64 64),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R (R Z2048 u101 101) u111 111),Z3439,(R (R (R (R Z5541 u63 63) u87 87) u93 93) u127 127)⟩,⟨Z1039,(R (R Z2460 u16 16) u64 64),Z3831,(R (R (R Z5859 u63 63) u106 106) u127 127)⟩,⟨Z1245,Z2678,(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z6978 u70 70)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1649 u16 16) u64 64),Z3089,(R (R Z5247 u79 79) u93 93)⟩,⟨⟨(R Z908 u26 26),(R Z7656 u94 94),(R Z908 u26 26),(R Z908 u26 26)⟩,Z2092,Z3519,Z5670⟩,⟨Z1104,(R u113 Z2517 113),(R (R Z3982 u8 8) u79 79),Z6788⟩,⟨Z1362,(R u102 Z2770 102),(R (R (R Z4897 u8 8) u63 63) u127 127),(R (R Z7036 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7401,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u107 Z1818 107),(R (R (R Z3207 u94 94) u110 110) u125 125),Z5324⟩,⟨⟨Z992,(R Z7851 u64 64),Z992,Z992⟩,(R u107 Z2230 107),Z3619,(R Z5720 u93 93)⟩,⟨(R (R Z1142 u70 70) u94 94),(R u113 Z2554 113),(R (R Z4368 u63 63) u127 127),(R Z6862 u64 64)⟩,⟨Z1422,Z2840,(R Z4961 u76 76),(R (R Z7308 u16 16) u80 80)⟩⟩,⟨⟨⟨Z398,(R Z7455 u94 94),Z398,Z398⟩,Z1886,(R Z3315 u127 127),(R (R (R Z5463 u63 63) u93 93) u127 127)⟩,⟨Z1016,(R u107 Z2274 107),Z3759,(R Z5774 u106 106)⟩,⟨Z1201,Z2628,(R Z4674 u106 106),(R Z6933 u70 70)⟩,⟨Z1468,Z2876,(R (R Z5003 u76 76) u93 93),(R (R Z7327 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1586,(R u43 Z3009 43),(R (R (R Z5050 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z749 u16 16),(R Z7599 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2057,Z3464,(R (R (R Z5550 u63 63) u87 87) u127 127)⟩,⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z2484 u80 80) u110 110) u111 111),Z3859,(R (R Z6730 u64 64) u70 70)⟩,⟨(R Z1249 u87 87),(R u49 Z2688 49),(R Z4847 u8 8),(R (R Z7002 u70 70) u94 94)⟩⟩,⟨⟨⟨Z161,(R (R Z7385 u16 16) u80 80),Z161,Z161⟩,(R (R Z1672 u80 80) u94 94),Z3101,(R Z5253 u79 79)⟩,⟨⟨(R Z932 u66 66),(R Z7772 u94 94),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u45 (R u43 Z2103 43) 45),Z3557,(R Z5696 u106 106)⟩,⟨Z1108,(R u49 Z2524 49),(R (R (R Z4048 u8 8) u63 63) u127 127),Z6801⟩,⟨Z1391,(R u102 Z2777 102),(R (R (R Z4902 u8 8) u63 63) u127 127),(R Z7140 u94 94)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z7414 u94 94),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,Z1837,Z3302,Z5353⟩,⟨Z996,Z2242,Z3641,(R (R (R Z5737 u63 63) u93 93) u127 127)⟩,⟨(R (R Z1147 u70 70) u94 94),(R u49 Z2576 49),Z4494,(R (R (R Z6918 u16 16) u70 70) u80 80)⟩,⟨Z1432,Z2852,(R (R Z4970 u76 76) u87 87),(R (R Z7314 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R Z7467 u64 64),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R u102 Z1981 102),Z3339,(R Z5494 u106 106)⟩,⟨Z1022,(R u45 Z2299 45),Z3763,(R (R Z5785 u63 63) u127 127)⟩,⟨Z1210,Z2646,Z4700,(R Z6940 u70 70)⟩,⟨(R Z1490 u13 13),Z2881,(R (R (R (R Z5011 u63 63) u76 76) u93 93) u127 127),(R (R (R Z7331 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R u107 Z3041 107),(R (R Z5197 u79 79) u93 93)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7605,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2082,Z3491,(R (R Z5657 u93 93) u106 106)⟩,⟨Z1096,(R u113 Z2507 113),Z3866,(R (R Z6771 u16 16) u80 80)⟩,⟨(R Z1278 u26 26),(R u113 Z2720 113),(R (R (R (R Z4858 u8 8) u63 63) u93 93) u127 127),(R (R Z7006 u70 70) u94 94)⟩⟩,⟨⟨⟨Z174,(R (R Z7390 u16 16) u80 80),Z174,Z174⟩,(R u113 (R u65 Z1714 65) 113),(R u45 Z3115 45),(R (R (R Z5262 u79 79) u93 93) u106 106)⟩,⟨⟨Z970,(R (R Z7781 u64 64) u94 94),Z970,Z970⟩,(R u43 Z2212 43),Z3585,Z5700⟩,⟨Z1112,(R u49 Z2529 49),(R (R Z4100 u76 76) u106 106),Z6819⟩,⟨Z1408,Z2797,(R Z4942 u76 76),(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨⟨Z320,(R Z7422 u64 64),Z320,Z320⟩,Z1853,Z3306,(R (R Z5367 u93 93) u106 106)⟩,⟨Z1001,(R u43 Z2246 43),Z3708,(R (R (R Z5746 u63 63) u93 93) u127 127)⟩,⟨Z1158,(R u113 Z2602 113),(R Z4546 u93 93),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94)⟩,⟨(R u90 Z1441 90),(R Z2864 u64 64),(R (R Z4991 u76 76) u93 93),(R (R (R Z7319 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u43 Z525 43),(R Z7511 u64 64),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),Z3372,(R Z5522 u87 87)⟩,⟨Z1028,(R u45 Z2335 45),Z3810,(R (R (R Z5806 u63 63) u106 106) u127 127)⟩,⟨(R Z1224 u8 8),Z2652,(R (R Z4732 u63 63) u127 127),(R (R Z6958 u64 64) u70 70)⟩,⟨Z1534,Z2886,(R Z5019 u76 76),(R (R Z7337 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7345 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1574,Z2958,(R (R (R Z5028 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z7563 u64 64),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R (R Z2043 u101 101) u111 111),Z3433,(R (R Z5537 u87 87) u93 93)⟩,⟨Z1034,(R Z2456 u64 64),Z3823,(R Z5838 u106 106)⟩,⟨Z1242,Z2675,(R (R (R (R Z4783 u8 8) u63 63) u79 79) u127 127),(R Z6967 u70 70)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7372 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1630,(R Z3075 u64 64),(R (R Z5232 u79 79) u87 87)⟩,⟨⟨Z883,(R Z7622 u64 64),Z883,Z883⟩,(R u102 Z2089 102),Z3503,(R Z5666 u106 106)⟩,⟨Z1101,(R u113 Z2514 113),Z3878,Z6779⟩,⟨(R u90 (R u74 Z1347 74) 90),(R Z2760 u38 38),(R Z4886 u8 8),(R (R Z7026 u64 64) u70 70)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R (R Z1781 u66 66) u106 106),Z3195,(R (R (R Z5284 u63 63) u79 79) u127 127)⟩,⟨⟨Z989,(R Z7816 u64 64),Z989,Z989⟩,(R u43 Z2225 43),Z3614,(R Z5712 u93 93)⟩,⟨Z1125,(R u113 Z2551 113),(R (R (R Z4252 u63 63) u79 79) u127 127),(R Z6850 u94 94)⟩,⟨Z1419,(R Z2836 u87 87),(R Z4954 u76 76),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R Z7433 u64 64),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,Z1882,(R Z3312 u127 127),(R (R Z5381 u63 63) u127 127)⟩,⟨Z1007,(R u43 Z2251 43),Z3733,Z5756⟩,⟨Z1163,(R u113 Z2616 113),Z4604,(R (R (R Z6928 u16 16) u70 70) u80 80)⟩,⟨(R u90 Z1454 90),Z2871,(R Z5000 u76 76),(R (R Z7324 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7354 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1580,(R u90 Z2985 90),(R (R Z5044 u76 76) u106 106)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z7588 u94 94),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z2049,Z3460,(R (R Z5545 u87 87) u106 106)⟩,⟨Z1041,Z2478,Z3843,(R (R Z5865 u63 63) u127 127)⟩,⟨Z1246,Z2679,(R (R Z4823 u8 8) u87 87),(R (R Z6981 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7377 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1650 u16 16) u64 64),Z3093,(R Z5248 u79 79)⟩,⟨⟨(R u90 Z920 90),(R (R Z7659 u64 64) u94 94),(R u90 Z920 90),(R u90 Z920 90)⟩,Z2093,Z3521,(R (R Z5671 u63 63) u127 127)⟩,⟨Z1105,(R u113 Z2518 113),(R Z3988 u8 8),(R Z6792 u64 64)⟩,⟨Z1365,(R u102 Z2774 102),(R Z4898 u8 8),(R (R Z7062 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7406,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u107 Z1819 107),(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R Z5326 u63 63) u127 127)⟩,⟨Z993,(R u107 Z2238 107),Z3620,(R Z5722 u93 93)⟩,⟨(R Z1143 u94 94),(R u113 Z2555 113),(R Z4414 u87 87),(R Z6880 u64 64)⟩,⟨Z1423,Z2841,(R Z4962 u76 76),(R (R Z7310 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),(R Z7457 u94 94),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1887,Z3316,(R (R Z5472 u63 63) u127 127)⟩,⟨Z1018,(R u107 Z2276 107),Z3760,(R Z5777 u106 106)⟩,⟨Z1203,Z2636,(R Z4676 u106 106),(R Z6934 u70 70)⟩,⟨Z1471,Z2877,(R (R (R Z5006 u76 76) u93 93) u106 106),(R (R Z7328 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1589,(R u107 Z3028 107),(R (R (R Z5053 u63 63) u76 76) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7600 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2066,Z3465,(R (R Z5572 u87 87) u106 106)⟩,⟨(R (R Z1091 u69 69) u87 87),(R (R (R Z2485 u80 80) u110 110) u111 111),Z3860,(R (R Z6766 u16 16) u80 80)⟩,⟨(R Z1250 u87 87),(R u49 Z2694 49),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R Z7003 u70 70) u94 94)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7386 u16 16) u80 80),(R Z164 u8 8),(R Z164 u8 8)⟩,(R (R Z1674 u80 80) u94 94),Z3102,(R Z5256 u79 79)⟩,⟨⟨Z959,(R Z7776 u94 94),Z959,Z959⟩,Z2176,Z3572,(R (R (R Z5697 u63 63) u106 106) u127 127)⟩,⟨Z1109,(R u49 Z2525 49),(R Z4086 u76 76),(R Z6805 u64 64)⟩,⟨Z1403,(R u102 Z2779 102),(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z7151 u64 64)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z7415,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1843,Z3303,Z5358⟩,⟨Z998,(R u43 Z2243 43),Z3684,(R (R Z5738 u93 93) u106 106)⟩,⟨Z1151,(R u49 Z2578 49),Z4496,(R (R (R Z6919 u16 16) u70 70) u80 80)⟩,⟨Z1433,Z2853,(R (R (R Z4973 u76 76) u87 87) u106 106),(R (R Z7315 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),(R Z7500 u64 64),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R (R u102 (R Z1990 u101 101) 102) u110 110),Z3353,(R (R (R Z5498 u63 63) u106 106) u127 127)⟩,⟨Z1024,(R u45 (R Z2312 u13 13) 45),Z3764,(R (R Z5788 u63 63) u127 127)⟩,⟨Z1212,Z2647,(R (R Z4708 u63 63) u127 127),(R Z6942 u70 70)⟩,⟨Z1521,Z2882,(R (R Z5015 u76 76) u106 106),(R (R Z7333 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R u107 Z3045 107),(R Z5198 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7607,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2084,Z3495,(R Z5658 u93 93)⟩,⟨Z1097,(R u113 Z2509 113),Z3868,(R (R Z6773 u16 16) u80 80)⟩,⟨(R u90 Z1284 90),Z2734,(R (R (R Z4867 u8 8) u63 63) u127 127),(R (R (R Z7008 u64 64) u70 70) u94 94)⟩⟩,⟨⟨⟨Z177,(R (R (R Z7391 u16 16) u64 64) u80 80),Z177,Z177⟩,(R u113 (R u65 Z1720 65) 113),Z3158,(R (R Z5266 u79 79) u93 93)⟩,⟨⟨Z982,(R Z7782 u94 94),Z982,Z982⟩,(R u43 Z2213 43),Z3589,(R (R Z5701 u63 63) u127 127)⟩,⟨Z1113,(R u49 Z2531 49),(R Z4112 u76 76),Z6824⟩,⟨Z1410,(R Z2809 u63 63),(R Z4943 u76 76),(R (R (R Z7298 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z7424,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1856,Z3307,(R Z5368 u93 93)⟩,⟨Z1002,(R u43 Z2247 43),Z3710,(R Z5748 u93 93)⟩,⟨Z1159,(R u113 Z2603 113),(R (R (R Z4552 u63 63) u93 93) u127 127),(R (R (R Z6924 u16 16) u70 70) u80 80)⟩,⟨(R u90 Z1443 90),(R Z2865 u64 64),(R Z4992 u76 76),(R (R Z7320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u43 Z531 43),Z7526,(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R u102 (R Z1995 u70 70) 102) u110 110),Z3375,(R Z5527 u87 87)⟩,⟨Z1029,(R u45 (R u43 Z2383 43) 45),Z3811,(R (R Z5810 u63 63) u127 127)⟩,⟨Z1238,Z2671,(R (R Z4749 u8 8) u76 76),(R Z6959 u70 70)⟩,⟨(R (R Z1544 u14 14) u26 26),Z2887,(R (R (R Z5020 u63 63) u76 76) u127 127),(R (R Z7338 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12822 ok12822)
