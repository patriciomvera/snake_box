import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1044938474622779440) (lf 57349)) (node (lf 6509764625) (lf 11543904272) (lf 6509764625) (lf 6509764625)) (node (lf 69823216672799) (lf 109962437656616) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 950352991003951142) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209028) (lf 3309885) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 756688306724732952) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1144009971320225838) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1044957721042681906) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746027) (lf 1116985074618007580) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 16912449632) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727597867093) (lf 1153055659186454644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954846693886673028) (lf 107214464090164) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 1135001674701570078) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 122605076348942) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 9002749779680795328532) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597575) (lf 3375385) (lf 9445588753031174275132) (lf 1597575)) (node (lf 99517413499013) (lf 105562780729360) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 139649252048936) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1071972720931880998) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664843) (lf 7822230218754297856024) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 1144013269855109172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 129757338239032) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 878297595049787416) (lf 26939175854093) (lf 26939175854093)) (node (lf 167129056083984) (lf 918829986595848220) (lf 167129056083984) (lf 167129056083984)) (node (lf 114912791167120) (lf 950350789967396872) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905641205973) (lf 936823494652854280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 100066161770526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007699) (lf 950349691261059092) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672121417788) (lf 747687701318516772) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 9445804926912800079934) (lf 10000343173)) (node (lf 100616656707719) (lf 139647641436176) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 954875282731991116) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1044951123436044330) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 9150539907251877609496) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 954875284074168396) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1098994320172548156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 107214463729692) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 1572892) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 1044957718224109576) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 9002947931467330224136) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080612379) (lf 774702708455309328) (lf 2080612379) (lf 2080612379)) (node (lf 12685041835) (lf 1134993975838244894) (lf 12685041835) (lf 12685041835)) (node (lf 2056395) (lf 1062965520469164052) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634747998) (lf 8560136017098110894116) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 6198817661073102192664) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 864791195690647598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 122608700391472) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 3342703) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61027123601455) (lf 954849988058529820) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028197556239) (lf 17047224446) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 1044951125986181200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 16912449564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 122604942196748) (lf 1777863) (lf 1777863)) (node (lf 141303956283625) (lf 9002857861673805905932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014032031887) (lf 6641539514444890226704) (lf 105014032031887) (lf 105014032031887)) (node (lf 173726931255324) (lf 95668786282536) (lf 173726931255324) (lf 173726931255324)) (node (lf 1826911) (lf 950363985986175012) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 8781496947082539794470) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 1098976173398360114) (lf 90119)) (node (lf 417827) (lf 783705506442493968) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 9371864816135868874792) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 950357389050527782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3178821) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919873962120) (lf 819749700382408728) (lf 92919873962120) (lf 92919873962120)) (node (lf 128106595147913) (lf 9298276001523035996206) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 1098994319501459506) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 100067101294620) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 138555109113976) (lf 44535523123217) (lf 44535523123217)) (node (lf 112434676557187077582389300) (lf 7674485120582419595272) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087250813060) (lf 113262785462350) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638441930791) (lf 7600842271570151194654) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 950362884998135822) (lf 8120901705) (lf 8120901705)) (node (lf 2056427) (lf 801722101290909716) (lf 2056427) (lf 2056427)))) (node (node (node (lf 873778601320824964) (lf 3440927) (lf 8781532987974186729532) (lf 873778601320824964)) (node (lf 1026915284316102788) (lf 1144019868133081104) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200551768223) (lf 105564794617902) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047258149) (lf 1153037514224697382) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 819738701508034584) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 12886392886) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 134155384815672) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 918841536568459288) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 1135002771930857500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 116007603929096) (lf 1745107) (lf 1745107)) (node (lf 139104664330421) (lf 936823494652919816) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 113262784675918) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 900806793335734302) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 1004396185324437524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719037) (lf 6936741473815424745508) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427527) (lf 711652306021744664) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734143692805) (lf 14228488276) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 1071979318270083114) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3228009) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 1116976278525444120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 13825998926) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 950373883335802942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724123619464) (lf 13087014940) (lf 79724123619464) (lf 79724123619464)) (node (lf 29140480991253) (lf 954875276826345500) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1071979315988381704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 6124985642184786214924) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 83572547584016) (lf 1269907) (lf 1269907)) (node (lf 12819194011) (lf 139648580960286) (lf 12819194011) (lf 12819194011)) (node (lf 6510321749) (lf 1099000914557960212) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 6936741474914936373286) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7600770210677578252312) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 918839888777412654) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 129757338239024) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3228021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810471) (lf 1134993975837704220) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 112163608428616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983726) (lf 1062977069569114216) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 13087604776) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 6715371534432717832222) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 1044957718492545036) (lf 2023635) (lf 2023635)) (node (lf 9445854497302812360920) (lf 6936741461720796839950) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581552459918) (lf 711647912404434960) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 98967321215016) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 950373881590972452) (lf 778271) (lf 778271)) (node (lf 141304358969537) (lf 846770192460939306) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 936852081955274808) (lf 548883)) (node (lf 10773348921001831055364) (lf 864790094165737488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691372703) (lf 116559507521576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 1004406082137194534) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3293509) (lf 92918464454789) (lf 92918464454789)) (node (lf 127554691563656) (lf 11543969816) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 900825490670551092) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020815994978472) (lf 116011227922488) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071952929991475342) (lf 11543511068) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 14965956656) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 7674593206973476683784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 1597632) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 950367283044712462) (lf 16711885013) (lf 16711885013)) (node (lf 70926889558125) (lf 1098959680723943444) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8781587031169715273788) (lf 4630585349)) (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922748) (lf 819754099771097140) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 950357389318963242) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059301) (lf 12886147096) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 12214599734) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933196) (lf 950367286131720252) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 26939175837705) (lf 13087473688) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 918833285130780700) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 122604673761288) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 8707709954294892953608) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 84122774184073) (lf 136352529055840) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 112160789856286) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056413) (lf 116008409301012) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 801730897383931940) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583082487942) (lf 105563317043224) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111747322053) (lf 139649520484448) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 116010422517808) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189349415) (lf 138548666662936) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 1135023667215827028) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1071979319612260414) (lf 1957999) (lf 1957999))) (node (node (lf 114358941221000) (lf 139651063988252) (lf 114358941221000) (lf 114358941221000)) (node (lf 33538930286613) (lf 14227767324) (lf 33538930286613) (lf 33538930286613)) (node (lf 729159) (lf 1153044109281198088) (lf 729159) (lf 729159)) (node (lf 70926621122665) (lf 6936723446222775697420) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946329101) (lf 783705503086903312) (lf 1946329101) (lf 1946329101)) (node (lf 855787295240175770) (lf 954857690277511208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 950352990869733412) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 846767993437749286) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 9150296712871999160344) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1135012670891589678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 140752454680624) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585063) (lf 810740295393411100) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 113263388508236) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 1099005866588143720) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237060) (lf 136352529481848) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460773) (lf 92369580261406) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 950340894765252622) (lf 1826967) (lf 1826967)) (node (lf 1153058410315186392) (lf 7231970431693979353102) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2080612369) (lf 756683908678221840) (lf 2080612369) (lf 2080612369)) (node (lf 16980091053) (lf 900825489865244712) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 1062965521542905892) (lf 6510288977) (lf 6510288977)) (node (lf 141304291885248) (lf 7674692304856976687146) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1153024867290284088) (lf 1204357)) (node (lf 95119098552453) (lf 9150404794865009737744) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117023) (lf 1134999473396383784) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 1044951123167608870) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3490127) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736874783047434250) (lf 7822203197156533583896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443769540) (lf 1144019870549000244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 116012436029496) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 878297594512916496) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 167129056133160) (lf 139649520484380) (lf 167129056133160) (lf 167129056133160)) (node (lf 114912724066449) (lf 1004380791356112904) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 7674611221371986198536) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 9150395795362336374814) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 1062972117136277518) (lf 16711884953) (lf 16711884953)) (node (lf 68727329235005) (lf 9002857866071852417044) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 9445777904215524180028) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1134986279256850448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17181450428) (lf 12081004596) (lf 17181450428) (lf 17181450428)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884139) (lf 7822347312344609701912) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 954873085050912840) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1062965523153518652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473609) (lf 107212987154460) (lf 3288473609) (lf 3288473609)) (node (lf 16308920467) (lf 12214255644) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 950367282642059272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 7674728314962298044424) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757524684948) (lf 17047249022) (lf 118757524684948) (lf 118757524684948)) (node (lf 11511308765289750364200) (lf 9150539910550412492830) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1826971) (lf 950367283447365652) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 1098968476816965668) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 10200776728) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 6715425586424339398702) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 116011093688368) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3342701) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 94568603435036) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 138551351017568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485263) (lf 1062965523690389572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422773267) (lf 878301993499017246) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864341) (lf 136347495694364) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 1004393985764278284) (lf 974871) (lf 974871)) (node (lf 113643491687329514818043960) (lf 7231970430594467725324) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663780156267462668) (lf 9663905808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126003272882405530) (lf 864786797241417768) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 14832804045) (lf 116009483042852) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 7231970444888118886438) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 6420223625954293252120) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 9371873826633658515502) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757233557544) (lf 950363986925699122) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904807) (lf 927833887449874460) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 13825212494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 1099008065611399276) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 107214061436974) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 819749700785061918) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002143725928598) (lf 950350790370050062) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 9445579720543152078862) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509813777) (lf 819749699845537808) (lf 6509813777) (lf 6509813777)) (node (lf 139100905971885) (lf 12886278184) (lf 139100905971885) (lf 139100905971885)) (node (lf 876645) (lf 1098994318561935396) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 127550328602672) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1062952873400696880) (lf 90117)) (node (lf 303139) (lf 1116987275252531216) (lf 303139) (lf 303139)) (node (lf 69823216607263) (lf 7822338313941447966760) (lf 69823216607263) (lf 69823216607263)) (node (lf 843843) (lf 1004396186532397094) (lf 843843) (lf 843843))) (node (node (lf 84122371432583) (lf 3211583) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 136351119769646) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1062965522482430002) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384971407) (lf 1134999473395925020) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 17046683744) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867061) (lf 6936606350433440595976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087250813074) (lf 107215270101046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930803) (lf 1144008873956327454) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 950357387439915022) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 6936723450620822208532) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204363) (lf 3522841) (lf 7674728343549600366652) (lf 1204363)) (node (lf 125906229502117) (lf 12886081552) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9298275998224501112872) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1071979318001647654) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3539285) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 810731502253277208) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262142083443753096) (lf 900825490804768822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 130856044576824) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 878300893584719896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 954858784151683100) (lf 1466419) (lf 1466419)) (node (lf 114912656949392) (lf 1004393985495842824) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905641205941) (lf 1071931485487235080) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6715326495144419672198) (lf 1135017070347386952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 9371765731446508404766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 679963) (lf 950350790772703252) (lf 679963) (lf 679963)) (node (lf 141304224768237) (lf 747687701855387684) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9445804936808404729936) (lf 11074084997)) (node (lf 127005875314855) (lf 9298275985030361579536) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 13691617356) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1044957720505810986) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 9298113859841822457880) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 112163071721548) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1153037515701092412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059469) (lf 13087801372) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 136352327729180) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1062965519663857672) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 9445669789237164769288) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 864774701002719248) (lf 10671579283) (lf 10671579283)) (node (lf 12819259563) (lf 1144001175227203614) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 1062972117538930708) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 8781496945983028166692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 774706007527112728) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 819750796135940142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 116012436029488) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060943) (lf 86867861291036) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 1135043458425127032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 1062965524495695952) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1220629) (lf 1116999920575774750) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 17046683676) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 950362884863918092) (lf 2023641) (lf 2023641)) (node (lf 141303956283609) (lf 9445579719443640451084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014031999119) (lf 864777999537651728) (lf 105014031999119) (lf 105014031999119)) (node (lf 173731159187508) (lf 9371729708147047514152) (lf 173731159187508) (lf 173731159187508)) (node (lf 794719) (lf 1004407181514620964) (lf 794719) (lf 794719)) (node (lf 70926889590881) (lf 9002857875967457067046) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 9445579740334361378866) (lf 155655)) (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 927833888658145320) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 116009617260582) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3195205) (lf 110511187370119) (lf 110511187370119)) (node (lf 127554691580068) (lf 918828892184739864) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107132035269) (lf 9372062977818008420398) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425576) (lf 1153037515030003762) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198697611) (lf 3441023) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 109962706092060) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 139654620758136) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434528969722038816768052) (lf 7674512142180183867400) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 13087801440) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 783713203023888414) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1004406080526581774) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3490079) (lf 9445615774628938547260) (lf 1089541)) (node (lf 1026919682362613892) (lf 109960827043856) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9371810785588483047582) (lf 95669055127598) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 1153044111294464038) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 100065759117336) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1116998272918945846) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 140751649374264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473615) (lf 927848735823216664) (lf 3288473615) (lf 3288473615)) (node (lf 11289920812058490978322) (lf 1144009971319816220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728707) (lf 122604673695752) (lf 1728707) (lf 1728707)) (node (lf 9298276040563618513108) (lf 7231970428395444469768) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 116561319559252) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 109961766567966) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827037) (lf 116008409235476) (lf 1827037) (lf 1827037)) (node (lf 141304224653501) (lf 90163711967268) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 756688302966538264) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 1117009267364134996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1098994318964588586) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062952877763674252) (lf 1134990677303361560) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 1117005970171428942) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1044951124778221630) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936828446616682632) (lf 1597468) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 13690830876) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 1098994316682887176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 666609713886167052) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 711647907975233552) (lf 1269899) (lf 1269899)) (node (lf 16845889707) (lf 9298275992726942973982) (lf 16845889707) (lf 16845889707)) (node (lf 6510321741) (lf 1153037513016737812) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 91263223595046) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 7822131139562495524888) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 954868685796442158) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 130856044576816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401540) (lf 3277173) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61027123585067) (lf 1144001175226662940) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644899552838074382) (lf 113263120072776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1076488969238724782) (lf 1062977070374420584) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83417800140907063963435012) (lf 13087801516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 864783498035396638) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 1062972117002059788) (lf 1728663) (lf 1728663)) (node (lf 1153058410315284712) (lf 846754799298150414) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 999903581552427150) (lf 86871082516496) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16980123837) (lf 9150395800859894513704) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 1004417077119418404) (lf 1827023) (lf 1827023)) (node (lf 141304224751809) (lf 846770192461004842) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 1044938474622779448) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 810727104206766096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117047) (lf 9150539916047970631720) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 1004407181648838694) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 1116987275789402136) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 927847088434823220) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 122608297689144) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 878285499884830736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 1409052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858317001) (lf 14160748592) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641320661) (lf 765686706665242632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671562903) (lf 136352529645688) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 7822230222052832739358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1004417075643023374) (lf 14564368537) (lf 14564368537)) (node (lf 70926889558077) (lf 7231970434992514236436) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 9002947960054632546364) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 954842292282884112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922748) (lf 105565197271092) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 116009885696042) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 7822320290746845429784) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1144014369366736950) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 950373883201585212) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44531361882121) (lf 1116999920173121560) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 12080021532) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 950362884595482632) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 9445579717244617195528) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119307280490633) (lf 138551552344160) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119897) (lf 927828391100006430) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810587) (lf 122605479067668) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131196) (lf 9002812838871671652388) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999046) (lf 927825091356753944) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125907840344261) (lf 16644407416) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 122607492284464) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797112474236461060) (lf 3244397) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34637904994347) (lf 139648178307096) (lf 34637904994347) (lf 34637904994347)) (node (lf 8117504253868195217548) (lf 1144030866470584404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 1098994320306765886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 878294296917508126) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 1135023662652096540) (lf 64325524332597) (lf 64325524332597)) (node (lf 974937) (lf 1004380791624548364) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 846753699786522636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4093878293) (lf 105562780172304) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065187498) (lf 94569275064360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369941) (lf 1004396186398179364) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 855775192826708006) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666164743) (lf 3178809) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833158153) (lf 9297870665461944008728) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 116010422566962) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 3424633) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 819747494782369820) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 954875277631717452) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 1099005867393450088) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 138551552737404) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 9297915704756752678942) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 1004384090293698574) (lf 2023623) (lf 2023623)) (node (lf 1153058410180968664) (lf 7674692289463813898254) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6509813789) (lf 92368640737296) (lf 6509813789) (lf 6509813789)) (node (lf 106115557138605) (lf 918839888374759464) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 1062972118612672548) (lf 8657838161) (lf 8657838161)) (node (lf 3187075) (lf 8781496949281563050026) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1071961172301299768) (lf 1597573)) (node (lf 125905692598437) (lf 900825488254631952) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 1144006672785342504) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1044957720237375526) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3539279) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342130965958639626) (lf 95667712540696) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7969930299079227113608) (lf 9150503893848021368884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 127557509644344) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 107215269789712) (lf 1187857) (lf 1187857)) (node (lf 1369121227842846736) (lf 819750793317302300) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912791199944) (lf 950340894362599432) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104933028069) (lf 8781415865796572561416) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 9297969747952281223198) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 1071972719321268238) (lf 778333) (lf 778333)) (node (lf 68726792364093) (lf 9445579723841686962196) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 9445795918614033694780) (lf 4630683653)) (node (lf 100617059377319) (lf 1143993478645809168) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 100067101638710) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 950367284923760682) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125901) (lf 927825092565123096) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 13423345736) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1062972120223285308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957257) (lf 107213658325020) (lf 5435957257) (lf 5435957257)) (node (lf 1089971177462849682) (lf 1135007169977434140) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762974726248130400632852) (lf 950373879711924232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 8560226073697495678984) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 1144052856904466556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308765289616048152) (lf 9298113863140357341214) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1728715) (lf 950373880517230612) (lf 1728715) (lf 1728715)) (node (lf 9445872510601273245884) (lf 7010609514903689986084) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3260721) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 1116976278524887064) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 864790096179003438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 122608163455024) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 783713199668314140) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 139650862661728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 1062972120760156228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 107215269904414) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 138546787385372) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 950352989259120652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445145505848) (lf 7674692288364302270476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 1134986279256293392) (lf 1302559) (lf 1302559)) (node (lf 1126004372394033306) (lf 7379481348182792060968) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353237) (lf 122606552809508) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 7674692302657953431590) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605864921497911300) (lf 3195197) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 864783497632743448) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 11677728814) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 950367285460631602) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 954855485616750620) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 1135020364117311566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 1099008066416705644) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 13087653934) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 94568603975710) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 1004393985898496014) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 6567779561946705330196) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946361873) (lf 105564660170768) (lf 1946361873) (lf 1946361873)) (node (lf 1564735) (lf 1116998271979421736) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1099000915631702052) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 855787287454646320) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1071960072789655600) (lf 155653)) (node (lf 319523) (lf 6641611572038928285712) (lf 319523) (lf 319523)) (node (lf 1432213954964668462) (lf 112161460944936) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 942187) (lf 116009617195046) (lf 942187) (lf 942187))) (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 138550143057966) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 1071972721737187378) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 95669054717980) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 1144050653250650208) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528305913909) (lf 7674476113383164837896) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230218758660702340) (lf 107214598307894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 6715398556030482104350) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 116008006647822) (lf 8120967257) (lf 8120967257)) (node (lf 2089211) (lf 9002758786880050085908) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8560172059089269456956) (lf 1597579)) (node (lf 810742502202318980) (lf 1116998270368808976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200551833775) (lf 810743601981456430) (lf 140200551833775) (lf 140200551833775)) (node (lf 7852597349) (lf 1098994318696153126) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 98966247473176) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 927847088569040950) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 130856849883192) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 878301993096364056) (lf 1140973577) (lf 1140973577)) (node (lf 11289650596080848748562) (lf 95663954444316) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1728595) (lf 950352988990685192) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 7674647250169005228040) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 105563720253470) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007691) (lf 1004393986301149204) (lf 1007691) (lf 1007691)) (node (lf 139105067245805) (lf 6936723459416915230756) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774343) (lf 9372062961325334003728) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 1117004869317623884) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1062965521945559082) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 9371900836136794882072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 13691781196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1153044112770859068) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114908697059465) (lf 113262784528412) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 13422362652) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 1062972116733624328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 6936615359831718608908) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 7822104113566684741648) (lf 10671579275) (lf 10671579275)) (node (lf 12819259547) (lf 136350046027806) (lf 12819259547) (lf 12819259547)) (node (lf 2056347) (lf 1071972719723921428) (lf 2056347) (lf 2056347)) (node (lf 115457138711704186097745982) (lf 9002857874867945439268) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 6641539518842936737816) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 127558314950704) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770743847) (lf 10603446300) (lf 34637770743847) (lf 34637770743847)) (node (lf 100948774286038799349235726) (lf 1144050657679884408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 1071979320820219984) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996995733) (lf 774711505487986718) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 1004406080392364044) (lf 1777815) (lf 1777815)) (node (lf 136905641238745) (lf 6936714440123032567822) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999886538786652302) (lf 7600770206279531741200) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1423205656064065564) (lf 864790095776350248) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 778319) (lf 950367284521107492) (lf 778319) (lf 778319)) (node (lf 141304359002361) (lf 9445579733737291612198) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 855787287454646328) (lf 548871)) (node (lf 10773132748219717271556) (lf 9150368766067990708240) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114341567) (lf 113260972589096) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 122606687027238) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3227973) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044928033423917192) (lf 954857689203769368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 9372080992216517935150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 116011093688376) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198697607) (lf 3473791) (lf 113811198697607) (lf 113811198697607)) (node (lf 855780147877691534) (lf 112161729380380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 139654889193596) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676543674628493180980) (lf 6936714436824497684488) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 1572899) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 95668115193886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901657) (lf 950363984509779982) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 9445534687845413175316) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 872488965) (lf 3522847) (lf 8560226102284798001212) (lf 872488965)) (node (lf 1026919682631049348) (lf 112159850332176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 141300197744829) (lf 11678351406) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 116009885630506) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 15771984011) (lf 954868684320047128) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 1144019870683217974) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 140752454680632) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 954870333587488792) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282405043) (lf 105565196288028) (lf 12282405043) (lf 12282405043)) (node (lf 1990867) (lf 950357387037261832) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513076) (lf 7674692286165279014920) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825410057) (lf 14228676692) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 7822338308443889827870) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 122605479002132) (lf 1810643) (lf 1810643)) (node (lf 139104664527069) (lf 846766893926055972) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (node (lf 819750800968704134) (lf 94568200765464) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 97926681115941660810297348) (lf 1409120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1099000916034355242) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877763625100) (lf 1143997876692320280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 1135020368680943694) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1062965523287736382) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358941237388) (lf 136352529055772) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987412501) (lf 1135020364117164060) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 1099000913752653832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093878299) (lf 756683904920027152) (lf 4093878299) (lf 4093878299)) (node (lf 12013887643) (lf 783720904437121064) (lf 12013887643) (lf 12013887643)) (node (lf 8389402717) (lf 950350791846445092) (lf 8389402717) (lf 8389402717)) (node (lf 140204578824383) (lf 846767993437683750) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 711652310450946072) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 12886327342) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 130856849883184) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 94569274605596) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 13422559304) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696787118) (lf 1071984268823871592) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 83418980840614172431630340) (lf 13087637600) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 7600815249972386922526) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 1071979316256817164) (lf 1827015) (lf 1827015)) (node (lf 1153058410315284696) (lf 846754799298215950) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8191210140077751713934) (lf 6420223621556246741008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 1044951123033391140) (lf 2089183) (lf 2089183)) (node (lf 141304291885304) (lf 7010609518202224869418) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1062952873400696888) (lf 1106053)) (node (lf 10773348927598900822020) (lf 98965710602256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691307167) (lf 11275075624) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990887) (lf 950367284655325222) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111941) (lf 3359055) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342097980609806346) (lf 1135001674298916888) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 128107132035209) (lf 954868686199095348) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 116011630624824) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574581174410) (lf 107212047613968) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189333009) (lf 136350985551900) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858316945) (lf 1004379691844468744) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641320629) (lf 6936741458422261956616) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893319) (lf 138551552901244) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730988573316399126) (lf 810734800788160542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 1044957718626762766) (lf 16711885001) (lf 16711885001)) (node (lf 70926889492541) (lf 7674692292762348781588) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 9445669817824467091516) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 9664462864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922748) (lf 918833291573428276) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 122606955462698) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 7822338305145354944536) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 918844288031883336) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399468108) (lf 1044951124644003900) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 3288473613) (lf 1135014318682636312) (lf 3288473613) (lf 3288473613)) (node (lf 133602810945683) (lf 954863182198259740) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 1004406080123928584) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 7674701293364533772296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84122707067016) (lf 139651063988320) (lf 84122707067016) (lf 84122707067016)) (node (lf 66524279021593) (lf 113260301500446) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827019) (lf 950362885400789012) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 846766893926121508) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 954846689523630104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377215173) (lf 16912842876) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 14160429104) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3260781) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 9298275989428408090648) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1572960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 950373883738456132) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3422724115) (lf 878297595452440606) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1144030862041055260) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 1004384090159480844) (lf 974919) (lf 974919)) (node (lf 70926621024313) (lf 846753699786588172) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 4093878285) (lf 954842291477118992) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065187482) (lf 11544100904) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820701) (lf 122606552743972) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 1044926379994841126) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40133852274697) (lf 3227961) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 9371657641756916432920) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 927837187193028654) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 122607492333618) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 105564390883356) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 9298113888429124780108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 1153049062921994344) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 878300895061114926) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 9371702681051725103134) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 950349690858405902) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 8560136005003482988558) (lf 2056315) (lf 2056315))) (node (node (lf 2080579601) (lf 783720902826508304) (lf 2080579601) (lf 2080579601)) (node (lf 139101174472885) (lf 954868685393788968) (lf 139101174472885) (lf 139101174472885)) (node (lf 106390194929471084095537232) (lf 1071972720797663268) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 9445579735936314867754) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 7674701321951836094524) (lf 1138823)) (node (lf 99517145063557) (lf 927847086018904080) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 136350717116456) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1062965521677123622) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783047434250) (lf 864790094702608408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560226109437932765320) (lf 9150539922645040398388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 127558314950712) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 107212048171024) (lf 9346855575561) (lf 9346855575561)) (node (lf 167129056133136) (lf 105564793585692) (lf 167129056133136) (lf 167129056133136)) (node (lf 941365585509941392) (lf 950349690455752712) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028053) (lf 846751500763267080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671546503) (lf 954873085252239432) (lf 10671546503) (lf 10671546503)) (node (lf 855784546461073558) (lf 7600878300367170224158) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 1071979316391034894) (lf 761931) (lf 761931)) (node (lf 114852675792889672658419804) (lf 8781505944386189901844) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 9445804925813288452156) (lf 4630814725)) (node (lf 96218610196615) (lf 136349106503696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 12215222326) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1004410480452206634) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 113259898847256) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1117002671636545608) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1071972722408276028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44533509398537) (lf 11543273500) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 116561118134300) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1004417075240370184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130803) (lf 8707800026287440527368) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757524684936) (lf 684626310076760080) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819341491) (lf 10603986974) (lf 12819341491) (lf 12819341491)) (node (lf 2056403) (lf 1044951121959649300) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 7231970443788607258660) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 1134990677302804504) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 7527082325669036064814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 122608297689136) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3244399) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 819741997224149020) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 16644571256) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 1071972722945146948) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10403094675) (lf 927848736225869854) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 139646433230876) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 1004396184787566604) (lf 1777875) (lf 1777875)) (node (lf 136905775554793) (lf 8560136003903971360780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 4228112399) (lf 6198817656675055681552) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 7600842277067709333544) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 950362886474530852) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841401) (lf 8560136018197622521894) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79791760605869319544422404) (lf 3244349) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 7527028270378879615000) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 1116988373153349678) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 950373882530496562) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971431) (lf 92365419511836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 14227865684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1153051261139943532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 107215270084660) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 11544018974) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 950352989393338382) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 738671706507608084) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509797401) (lf 918828891647868944) (lf 6509797401) (lf 6509797401)) (node (lf 34638307647519) (lf 1135012670488936488) (lf 34638307647519) (lf 34638307647519)) (node (lf 827427) (lf 1153037514090479652) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 882808885621522480) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 1153024867290284080) (lf 286725)) (node (lf 352291) (lf 864786795630805008) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 9150503887250951602216) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 122606686961702) (lf 942147) (lf 942147))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 783720903363379224) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 139649654702126) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 1071979318806954034) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746023) (lf 98967589650460) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412361) (lf 1144052852273938528) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 6936615357632695353352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 109964250579016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508531) (lf 864786796570329118) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288921) (lf 122605076414478) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 846758097833033748) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3408159) (lf 8707746011679214305340) (lf 1597587)) (node (lf 1026919682631073957) (lf 1135012668878323728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551833759) (lf 819750801236213806) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 7822239225953552613400) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 954868686333313078) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 134154579509304) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 107215269855256) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920813158069854242) (lf 11677319196) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 696403) (lf 1004396184519131144) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 846751500763332616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 13691805772) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813353) (lf 12886196254) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007643) (lf 950352989795991572) (lf 1007643) (lf 1007643)) (node (lf 141304224719085) (lf 8560036937906308562980) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9372080975723843518480) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042054213) (lf 13825835086) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547813) (lf 1071972721200316458) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 10201333784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 954876383585796174) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 950367286265937982) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697043081) (lf 116561319460892) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299827) (lf 1135017065582231580) (lf 64325524299827) (lf 64325524299827)) (node (lf 8117540287063797563540) (lf 1071972718918615048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302683) (lf 684626314640162832) (lf 1302683) (lf 1302683)) (node (lf 16845889715) (lf 138549069316126) (lf 16845889715) (lf 16845889715)) (node (lf 9224371956932425629850) (lf 1098994317488193556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711701987074490430) (lf 9445579732637779984420) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 864778000074522648) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 900825490267897902) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 129756532932656) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401546) (lf 3195253) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 1116979577059786780) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 1144052856703139964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 1098994321514725456) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190542357) (lf 107213658783784) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460787) (lf 6420223629252828135454) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728711) (lf 1004410478438940684) (lf 1728711) (lf 1728711)) (node (lf 141303956185305) (lf 6936723447322287325198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 999903581552459926) (lf 7822131135164449013776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 7822230227550390878248) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 1004410480049553444) (lf 1040479) (lf 1040479)) (node (lf 141304359002305) (lf 9445804913718660546598) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 882808885621522488) (lf 548875)) (node (lf 10773348927599102173218) (lf 9297942718657935556624) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115691372719) (lf 9371873823335123632168) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990885) (lf 950362886608748582) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3260741) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554691580040) (lf 94568201322520) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668906181) (lf 100067638165556) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129196200) (lf 122608163455032) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 116559775957020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 116007604314120) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 6936723444023752441864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691241495) (lf 1572931) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 9297942726354516951070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 1004407180038225934) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 846758097833099284) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8707800054874742849596) (lf 2483101701)) (node (lf 1368103) (lf 927820694518611984) (lf 1368103) (lf 1368103)) (node (lf 12953567420) (lf 1116988376643207214) (lf 12953567420) (lf 12953567420)) (node (lf 7315693605) (lf 122606955397162) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981860438154) (lf 105563317600280) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634004080183119200394) (lf 927841585239539766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 950363987596787772) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1140957193) (lf 107212585041944) (lf 1140957193) (lf 1140957193)) (node (lf 133602945179827) (lf 900818886352863260) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728659) (lf 116007603994632) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618382004) (lf 8560136001704948105224) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 84628054252196339615170568) (lf 1597536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 918821191845249054) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 950357387842568212) (lf 1810635) (lf 1810635)) (node (lf 139104664527037) (lf 1044925280483147812) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531660455) (lf 783709901133414424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 97926681115943859833552900) (lf 138550008840288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1153037514493132842) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797112474236461066) (lf 3178861) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 14228652116) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 1071972722542493758) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114358941237384) (lf 138551552344092) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286629) (lf 116554675683356) (lf 33538930286629) (lf 33538930286629)) (node (lf 778329) (lf 1153037512211431432) (lf 778329) (lf 778329)) (node (lf 2039929) (lf 6936714439023520940044) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 94567663894544) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845791403) (lf 105564660367400) (lf 16845791403) (lf 16845791403)) (node (lf 6510321693) (lf 1004393987374891044) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 1044926379994775590) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 86871619387416) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 1116998272382074926) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 134155384815664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 783718697226534940) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1135017065582428232) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712428351662) (lf 1071984269629177960) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980840616371454885892) (lf 136350985551939) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 756691605259616286) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 1099000914021089292) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 7010609502809062080526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080612377) (lf 864783497095872528) (lf 2080612377) (lf 2080612377)) (node (lf 16980091061) (lf 7822239234749645635624) (lf 16980091061) (lf 16980091061)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 1157564759124410560) (lf 7231970447087142141994) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1098981670956531768) (lf 1138821)) (node (lf 99517413531813) (lf 864791193677381648) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117039) (lf 1116985074618466344) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892547) (lf 950373881725190182) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130966160039970) (lf 864786796167675928) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 128107668906121) (lf 12886376500) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 122608700391480) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842271574581174406) (lf 878288798419763216) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1369121227842846736) (lf 138550008840220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858284177) (lf 950337595827666952) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576213) (lf 7010528434717234380808) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 139651064529022) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 98966650126366) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 1062965520066510862) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 8707709960891962720276) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8707908141265799938108) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1116971880478933008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17181450430) (lf 98967590010932) (lf 17181450430) (lf 17181450430)) (node (lf 15906709733) (lf 950362886877184042) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 112160387203096) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 927851487286640712) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1044957721713770556) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 1144021517937393688) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 100062001020956) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 950363984107126792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 8781505937789120135176) (lf 8523817079) (lf 8523817079))) (node (node (lf 972861642219094152) (lf 16913031292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511025036863824265240) (lf 116558836432926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056415) (lf 950363984912433172) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 1044925280483213348) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 83569326391320) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 17047060606) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 14965735472) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3309933) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060971) (lf 756691601501437980) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132620) (lf 136352327729248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 1044951125180874820) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422740499) (lf 878300893987373086) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 786460) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 1004392886252634124) (lf 581655) (lf 581655)) (node (lf 113643749955258445950812216) (lf 1098955282677432332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 79171279880208) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065121946) (lf 1116987276863143976) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 950357388916310052) (lf 8389369885) (lf 8389369885)) (node (lf 9445881518900173848766) (lf 7010609516003201613862) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79790579942186610048679940) (lf 3277113) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 774711505085333528) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 113261375242286) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 950362887414054962) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723237347941498886) (lf 3506553) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 918826688060915740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 13690994764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 1071986467847127148) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 107215270035502) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 810742501530304542) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023575) (lf 1004392886386851854) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 8781496933888400261134) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509813785) (lf 810742500590780432) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 105564391342120) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 1071979317867429924) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 103358120001584) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8781505966376422457404) (lf 1204359)) (node (lf 125906229469349) (lf 954868683783176208) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 138549740404776) (lf 12819226783) (lf 12819226783)) (node (lf 1089999768121016514) (lf 1062972118746890278) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 12080382004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 129756532932664) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 107212584484888) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842846736) (lf 900815587817930780) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912791199888) (lf 1004392885984198664) (lf 114912791199888) (lf 114912791199888)) (node (lf 139104933028021) (lf 855758700152225800) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282224791) (lf 109964249792584) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 819742000042917918) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 1099000914155307022) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658288700) (lf 9002866873271107174420) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9445831947411052724284) (lf 9463472261)) (node (lf 127005338443943) (lf 138548129792016) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 1573036) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 950373881993625642) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 116558433779736) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 1135017070146060360) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1071979319478042684) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219409) (lf 107214061027356) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286643) (lf 12885688348) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771093) (lf 1044951121154342920) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114800375) (lf 8781587002582412951560) (lf 17114800375) (lf 17114800375))) (node (node (lf 118757524668552) (lf 5829855753602429288464) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819341483) (lf 1116979577060327454) (lf 12819341483) (lf 12819341483)) (node (lf 1728667) (lf 1044957719029415956) (lf 1728667) (lf 1728667)) (node (lf 70927023726655) (lf 7674692301558441803812) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 1143997876691763224) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 98967723868206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 116011630624816) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 105563719712796) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 16913006716) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 1098994320709419076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 107212987695134) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 16643981340) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 122604942131212) (lf 1827033) (lf 1827033)) (node (lf 141303956300009) (lf 8707709956493916209164) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86441664369572064459407374) (lf 774706006990241808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810909) (lf 783718700582027304) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553297895628) (lf 1004406082002976804) (lf 138553297895628) (lf 138553297895628)) (node (lf 70927023841377) (lf 8707709970787567370278) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 79791760605869320014209030) (lf 3277117) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 7822176175558769311768) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 1135002771931267118) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 1044951123972915250) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904783) (lf 11274616860) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 16643981408) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1099009165123027054) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 918841538447507508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319459988) (lf 1116987276192055326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 1004396184921784334) (lf 8120901717) (lf 8120901717)) (node (lf 2072827) (lf 6936714443421567451156) (lf 2072827) (lf 2072827))) (node (node (lf 6509797393) (lf 94567664451600) (lf 6509797393) (lf 6509797393)) (node (lf 69823216672815) (lf 7527172394363048755240) (lf 69823216672815) (lf 69823216672815)) (node (lf 876647) (lf 1153044111160246308) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 936852081955274800) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p30843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c796908f1e091ffe3678f19040e191c0d08f210ffe3cf434b882905960124854822b108e212c1ba836b0fe61fe47858f291e4a2154467886502aa0c74849832b0632046c1c083850bf609ec78886b11e7612c432f80e3003a094a414cf190ffe3cf434b86cf040e0dc415e90b11e0a3ce405784bb0c5a200641482988fff0b0478282bf1e5a1b3c78c820703421ffc1ba908f1e151b3e78c8f2120ce0b5436780671e111ffe1608f05057e3cb478c82070c8e06841158015009a3c2c84786cf9e323c84167906705ae09443328f3e83430684367474d900223622a0c8fb1075068619e820704123c6479285411e521d3410d82b11e5a0d441a98f0b1e821bdc15282a707860f3c1e681a08e9b3ca41048f25040e3c6419e8a311e16013411686471e820f041a98f2c8a83081c78c833d0a82190c15a82268a831ffc85685411e811b3e19e874d0d9e190c113822b057e013479690af1e151b3e19e874d21623ce421d8f3d0ffe3d0431586cf215a150478c9055045600ac024804d1e0a3c2c05784bb145a41fc14d50558e9a1ffc7a090ad0a823c643678f3d0c560cf48588f390c1e42f478282bd1e5a0d1c1af87971e4a3c2c82a9047119e42cc3f98847215142f605784bb10520a6a858c0510c9208aa856c7ff1e820cf4112804d215a3c2a367c7ff1e823cf419e8f210d261a5434b8f3f1e32150483982251e72005c02482af1e0a135418184bb0d9d150615885408fff3cf419e8647044e08ac015804900a201347828f391e161ffc34b90b0902b19643b0868a8fff3cf431684bb08761ac446988d70ff21ffc4468815089e05a406880af216342c478c474d9e42095c3a68f2521863ca485e90c51e32426c854483f8ff220fa863c8511187182440088c2a18b0cf41a183451e16427c7a050c38e9a3c9419e90c31e32419c1418f291e760cfc1a183451e5a3c2c7a0804d0c8e08b415e82bf1e0a3cf405786230d2e0a6c42387f3119e1ac425884bb0d4a3ce2861cf29217b0cf419f8343068a3cb47858f410562427e02690498c8e08b229fc53f0a8615e424e8069887e01a4279866308e11d3619e8f21213e3c2c026874d209208b430786430c8e411c79e8f41217a0b3c85982af078602f479a82df1e1142f612b831910aa1fcc423909d1e320f042a0c5411e59427634b82968e9b3ca43a68f19213e3c2c12b833d1e4242f482386f71e820d4c79682bd2139430636290bf8d3a1a7c2e350bd8e9a3c6485990a9108e1fcc42a825706323c8285dc44d1e7142e634d86e8a1673c64790906705a60e5c79a474da13e3c2c1588f2d04360f0c1e783cd054a0a9c85986f70e9942de18c90b5907623ec42a50b39e5a0cf40d0874d9e8215061a98f288343411c0af804d1a7634f40d084410b8e15040c341a18c3e00a4125861f00521d340d083a4a13f427c5188f18a1630ac479690af86a23ca2856c3591e5142ae42a831aa14f191c37b822d00320cea84fd09f214e3ca2854d0a1052e3c1434b82c11e79429e10d829304ae0cf41a883591e5a3d0415e82bf0dee3c1479e80af0d2e0a6c42387f310aa231446790a505063cec31186af0d621e2c25884bb0e5a3ce43a7908708e619da852c2571e42419c18c50a38f521d84396509f9e520d441ac8f2d213e3d02850c0af0529427e12b833d1e42191c1168049213b3c141de80af1e6a0b4c14a909b908e1fcc42a8318a13320f484bc8fd1091425600a801704a2184c157509382aa0c92433c7fb10cd424615786a71e7d423e0eb80af07c20a54846d07f10f1422e47d8872a11341fc4065087887a0144324845ea10b14c429a8f39210710f4028864908c142062c8854aa0fb3c1478581d720fa3ce283fc8fb108d41f679e84d509762c3283dc83d11fa218a251c20904d20e14251907980160ca226dc01d055d135626d85af09a941de4578814a0eb23b4446507380a21924114507180920382837c53515193cde1c28f289e47234c78fc8ed10653c6e3178039042928c6794835106863cb41e08f24945b203444480d102d2113a515c7f9118218224fecf091e7e02f435382ae90531ac442388fb119d1b3e7828f09029604844fe46cb8d961834367450d840e016c1738236822f156c41488f5114d045608a801d022d142637b836b0e6114162828509145a14045184505945633a42828cea8a1314342848cf09e2f016432882369e273c4c78b8f1f05d63c8a78bc2d705a63cda789cf131e360b8478b506d851e0a2431e8688a0d7157c2ae80bb017e171a834c6650d361bc2348c6911755419e7888f2105a23c62348cb710cde2f12347c6910c161a3a247c2fd1cc1121624784850af1398635386ea9cbf398472f8578a0cb0f64831c7890f0e187a830c1c50051417e235846d04a9128e3288238893b128c2b0849c8d4b10f42a1864508c51a8e35286a30b8d41762cb81baa0b7165c0de46799202227a33bc6790bee19da82cc5eb08d212a428984f6a0af1dfc14f83f107ad1bbe3c287d48ddb1dfc3dc43d38dde184c37641bf8b3206f20dac1bf0aca06d21e8c3d30b8a0f4282ac6970d5d414e0cc81c303d941461848254a09f18e4344504d8d6e1af430f504b8d721afc30f459b838e079a2a7c5270a9e166c29d40b99e1606a479440b5816a02e42e350498c1a0134116504782be0cea822c2030421) (ReplayFast.packedGroup 6 0x3c840d08f3f05ba317a400cf211e5205bc12b82cf10020bec17f8f111e6a0c6485a888c90033c841598f0502de085c0d08f090296048450a4007859e223402d8f35000e08da1e7c6430d8d0f360f1810e800f195c1808f3e800b34ec05b86a110063ce431882af009208b40b78257034234f400287f3107621840038f2506d20f3c1e6833107863c2c79a87b3111a3c44141823d10023cec01488c70ea611043fa85c711ce1344387878b0d9922361678205071208d4119865700b63cfc1818f08900305bc12b828305fa3cec79f87530c9e19c2003c2090dea200419340059a7602dc35088031e7218c421d8049045a0abc167800502de095c0d08d3d10e6222407484b109a2130c3b3844f1e1614c436383690efe3c942e3815d0792060479a81a507060eda002c16f04ae06840008005000e00ec785837506d23d047928f290c621bd4195886110c61fcc3fa88e5107a208c38487531e760a0c78883850465208e3c586c69007012426780e890030e0c1c28f3505f23c423ffc0b30f7704ac78447b38a6214d479c8793887a133c2314767887618c429a844e899b01341b7822c8983133426085c68d9f1fcc43083288d6b23ec430462b9006208a0b7c16f1e5117f65f488608a9b1ecc2d887ba82df05bc79687ff1e82068469d8d3d20aa3c1431586430a9a17e42fd85fd0c4a18c479d8f3920e642c415a8f190d9e02bc14c884710961fcc3fc880d10ca1b2c78583691e4a1ad43c983271e860e041c287671e211b2e78280af1e5a3c840eb803320f9153669d8f2103421ffc7a08801009a3c2c0288f390a6a236479d90551e0a05bc79681d7087600ac5e6878b0c56190c2a682611e22197c3468473089a22343fc887d07c1153602680510a9a0884578454d97a21b2c2ec854c91b30134028827b0ea62f9c11088d897cf2f9c8408bea900305bc796862b20aa3c140d08801056a3c6436782072152211c3f98879215b07541f047678cbe094c345806b00da1d9c3af8578a0fb04d40654bcd8c56190c82a8f0502de3cb43ff8f4103421ad45e6880104560ad41b48f190d9e3c2c10380af03ae00cc1f2887910fa21fc3f987f90ff6211c47488130532034430284b10e1a14c429a8f3918bb10f42314bcda0aa3c140b78f2d0ffe3d040d0802b00a2013479c8f0b0876075c29a83e510fa1fe444688e9089a1c3c239874f0ea61a3c79d46b58c56190c0b787ff1e4a1ad44008227009a0dea35ac2090c5605bc79681a1056a3c643678c5c8c574154782816f1e5a1ffc7a081a11e7a18ac3cb907d179a42b421e80510d6a42c2857c06d0af11ad635a84b108c6421c298858f215e0da479286f50e1a23a43fc887d07c542f63e586e8a15f14c47a087970c5634ec785854903ae00cc2ed83e5160621f43fc881d11d205c41da870e8d6b05bc79687ff1e823cf43cb90551e0a068435a908d91aa1fec84646b58ffe3d040b78f2d1e7a1e5c31586b4a15b05bc79687ff1e823cf43cb862b20aa3c1479c84bb215a1fec46a86b4a15b41547828f3d0ffe3d040b78f2d0f2e0684846c87f03aa0f92475c6590d15223e44788df11d541f682a816f1e5a41cc400804d20f941560b78f2d0ffe3d040d0804910020acc1608f190d9e3cf4103879718bb42a461ad08d07c52fa647d887897af12c40714bd5945a23425e6c1a11e4218f41118f3b04f62fa2400cf21045218f479d827b17a905be3ff8f411e4234ec400836f1e163ca40b78049057a08a4839863d1e723cec29a827b0ea623665e8908117ad05be4008f2906c63c941b78f0b0ffe3d040d08f05006623648398f39087618c429a8829089e12c40b784bb1e7a190c35083ef0d9905be78288d920e63ce43ff8f410c6220041b78f0b006610ec29a81a106c63c947948829089e055437a8f211e321b3c5e687f310362154472816d02de1c2c06483b5062d2f3640083631e4a082442390a09053055437a82091112223c3f987fb10c2207c475882906512366400836f1e160d8c79281550ffe3d0437a820903420ac415f8f190d9e3cf434b80af0532212c3fc8865065520a638583b102d920063ff8f41034242c479c86311052190c79e88d91e0a135425d8c3505623c64367880091b3012415e822490031a5c10380af09762002414c7ff1e8242c479c86310876089c11582b1057a0afc015804d1e321b3c7828f3d1e16081c0578697097614d414c844f108e23ec44447ff8c8e1ffc4148f2d06e20ac411348298ffe20a415a82b31e0a236462e829f179931760d08f2106ea0dac7858f291e4a075c019820902aa0f8443c887b10fa1fcc3fa87f910c2215c40e909306320eb40b54bcd9e0a3cf40d090b11e72135425d8c5c9663019c1284a31901e28b647e885691b30b3c3ff882905663c1432382b503422364115837506d63c2c7948f2503ae00cc104815507c221e443d887d0fe61fd43fc8861118e2074849832b02d60e041c285fb0c020eb41d88f110ce2093c32f8f3a91b33c1479e81a100a208840268f3909aa3c2c25d81d7166120a63ff86470342089c114837506d600ac0248f0b1e523c9478281d704120f844148879059e1fcc84a88611e220e148494829841205541f0887910fa1fcc3fc8861103a424c0b58383075a3cd45e68409179d1ffe32381a11e32081c36787ff044e08a41ba83710092)) (q (ReplayFast.packedGroup 6 0x1fea003c8830c02118c7928007002e00148338f1102de095c790828f0c7a08b41b4836306d63c2c7968f4113ea211c3f9885510f2233c47283170236281444185f70cae3cfc5098f0902423c1407584b10e1a3cf43cb86b28e1b068434d87b310461c32509c1a101663c144fec1d707c1220e2318f25002e001c0b7828f0c7a08b41b1800504ae27d442387f3101a0da478588831e2227f478c4a05802e001c0b7828f0c7a08b44fa88470fe620342318f2506c60da47858883000a3c4478c82570bfe27f62868f0901661b2a4fac0ab000a419c78c88c1840e0a52441c4631e4a001c0558017000a419c78c8207034220ec41e87f30fea20344728849053217e430286930d2e3cf4321822d06d20d8c1b58f0b1e82208c36587b30e19118e055800520ce3c641038463107a1fd4424829488c702ac3ff800520ce118a3ffc00520ce3c4478c820702de095c0d085ff0c020a64424884b0fea1fe4794883d10ca220a003c00520ce3c4478c820702de095c0d080071e4a0034424884b0fea1fe441e88650ffe18047948883870a41e411947ff800a419c0038f25001a21243fa883d08c73c4478c820702de095c79b82348217241c477400d800a3c6410390a8800f02ac00290671e223c64103816f04ae27d408580071e7a0b2c34b80b305323c24425883f0a19001e08589f502de085c10d8007015600940118017000a419c7888f19040e095c69d8d3d0ffe08d411b850d07020034784833b017e02ec3c383d70c321bcc37b85c7052a0c2c7a0884b1e7e1fe434c88c10c1218c479c84c108c6176c36247ff800a3c641038405907a1fd442490a88217001c055800520ce3c4478c820702de095c79085ff0c9a195c14c8f3f108e21243f987f51e52215444183170ffe3cf4160869b1e0a0484784810b06161b9c79a87bd071210123ffc16f04ae00148338f19040e02ac2ff8299108e1fcc42a8f2113ea0c5c35687ff059527d60b780ab000a419c78c820704ae3c8415e82bf1e0a3cf434b8299108e1fcc42a88e7826a0c5a003cf2902de001c10b80ab000a419c7888f19040e095c0d088e71e4a0e1462c89f51e5a0afc79e86970532212442587f50ff220f443282350466180483c49f587ba316c20383d091cf05bc0038217000a419c0d089f513fa316c796816f042e086c0558023002e00148338f111e32081c12b81a11a7634f40e58295108e21243f987f510f220f447382350a1a0e04784833b016602fc30c87871e0a0b2c2e3908f0d8a3c2c2ec818693fb05bc055800520ce3c4478c820704ae0afc79e8697053221243fa883d046a0e241de8f3493eb05bc0038217043600148338f110342193432b8f3f13ea3cb41f48c5a93f702e41db49f5800a06841ee89f518b527e620986e893eb009401181cb20c60f5c203897f881a0cec446c6190dd1001e0558025000a419c7888f19040e05bc0d08c25043e0a54423884b0fe61fe443c8865000e180432686571e7e3ca446c8f2506c60dac1998f2d1e82187c34d83e30ff71e5c79e40078156001478c820720ce0a5442487f5107a06846128f1102de095c11a850d1e1202cc4018f0b000e3cb41b187fa90070da43fdcf371e49001e78280051e32081c0d0908e800b1fec79080051e6a001c78882f91006007405b80bd1e0a052c784812113ea27ec1718f3f0cca101c12a4803800a3cd40038f1105f21fec79082af0d4e3cfc61f8c2d080e0b8c5788f08800f001479a8f29000e0e141e18f24800f001479a87fb1e42001c05b80bd1e0a052c784812105b627d44fd840f13f1001e10280051e6a3ca40b782571e42200c16782ff1e1242dc0034803800a3cd43fd8f21055e1a9c79f82dd1852101c61340058ff63ca40b782571e4225fc3f9883b000a3c4410282d90712223411a82330cae016c4fe4005800a200c05b80bd1429200e3fd816f1e4230f4401823b1425200e616823b187900160b782831e760fec401821f0ff63ca41c083831e4a0d8c1b58f2d1e821d4c5028af1142a001479e8797187e314c62a87eb08612bc617d8067055e184c12a4a159e0a1fec7908f09029604845004a0590060d8c79683691e163c8405580b7017a28147828f0910ae048401981d70fea203c0654a1385c242424bfc85512fe28160b782571e4202dc05e8f051e120b7c4fbc121062d25fe42a816f04ae3c844bf86a71e7e2786170831892ff21540b787fb04ae3c8415782cf0631239e3c581a107d60f8c79648d59e0a06847908f09029604844fb48038ff620060d08c388ff70a944008f2105623cb41598f0502de085c12b81a10ff63c240a58121140a0c8450882df10ae3cd43fa887b0816284c1f081f313c11fee40087fb1e22019c0d0816f042e3c8415882b504360864159897f11aa325c79f8c5f05c23cd4205880291ab019c33286a720a2235430f833711cd25fe7828f3d087a3ce426a84bb12fd239e30e8787005207241ea48d580ce1994828841b1007054408747fb90023c8479482b11e5a0ad479e816f042e0684117828f10061a9c47382d91e6a0f0c79289751e861e541f1887910fe1fcc3fd886111aa23642fd86050d5d25d632c90bc91cf3ca40b7821b042e2004117828f10061a9c32c81a112ea316c30f88e71e4a0e1462c84070e8e0e7a473c3c3066e3cd41c48c5891b308141c283269007) (ReplayFast.packedGroup 6 0x3c10b821b000e0a0c79d8f291e32081c12b81a1085a0afc1608f2d1e0a02bc14d884710961fcc3fc887310f221941dc83e3064e1d3c3a9878b0de61cb47a0442d82de001c3658241048600148598f191e420b5478482d31e6a003c10b821904360684203897d085a0af405987bb20c910b636580051e323c841698f35080e05bc00382831e763cf4311800f042e081c12b81a11e0a02bc14d8b2d108e1fcc42a88cf06420324358400f800e001478c81a11e42003c34b86991e7a3cfc3218665085a08b400a804911aa0c248288c2505a63cd42038c32885b003c2ff80051e323c8421682d30d963cd41c090b31e4a19d43ff442d800e001478c800f0d323cfc2ff8f29085a3cb41b18f250cea0e0c79a8307185910b60b782571e420c640028f19001e1a5c79e86430d26068442b87f510f6208c1f1400f800e003c2318f2c801f200400786010bee05bc00382831e763ca40028f19040e095c0d0836306de0dc47928f0b1e8205543a9842d0d960e0419488610fe6231447288030ced10b60b780071e520a0c79d83711e821d4c1b18f25001e193c79f86cf1e6a0c1c617870d085a30a2386c76b0ac61dca367c16f1e52001478c820704ae06841c182970772422c423400f800a3c64790870d1e5a1b3c79a82d310c60d8c0078f2490c705bc0038f291e421b3c79a80051e320b4c1418f3b040e095c0d08c25047630c41c18f25214e3d0414b8b070ea6211c3f9885510e60c5c0fd83ba8d9f1c3479683bd1e4a218c3658381100219d60028f19040e06841b783711e163d040aa86f50d9e19d2431c70d1e5a0ef479281a11872003e0b7800705063cec0028f19040e0dbc1b88f0b1e821bd431286750fe6211c45e8299001e182233ac16f000e3ca41418f3b0ea6189412b81a1118a239433a88038e1611cc842470d800e118e23188031e6a0e5c365870c901f23b446446cb800e001478c86cb1e41200e0028f191e420b4c386446388c63c841ee80051e321c3416987ff1e691c360b78f21000a3c6410382570e191ffe0b7821f043a001c0028f191e420b3c16b82d51e7e3c24332806704aa101c4b590650ff7072c3ddc1c90051118e790800707ba001478c81a11866118c1e8840708121b2c61244639e4205bc0028f19040e095c2318f3505a61c3684d829688c7001c0028f1903423c8423183970d970b5c16a8f3f1e121016332806720a10386103908e817301540144007800a419c7888f19040e05bc12b81a11e5202e40038f25070a08d441e87f51092218c46c8605052d001e05c8f29000a419c7888f19040e05bc12b80071e6a0e2411a883d0fea2124854816f04ae001478c82071e22419c05c8f29000e3cd41c48235107a1fd4424883b0fe621e4147863d034203841b18f2d052e42741f1869310463cf2070c16f04ae3ca478880071e6a0e240028f19040e419c05c8235107a1fd4424828f0c7a08b402490a11e09001e20280b9000e00148338f111e3205bc12b81a11e420ef47968463043a0da41b58f0b1e82038479e86970f2e1eec3f9885510f20c5c38683e488c7118c61940e19a7a05bc147863d01c2196434d84050d8e1ffc36485dd077a1b2c3fd87b48fff17043bd87cd0c3e1ba4373843f061613da3fdc28f0cb21f2c4ba87eb0dce0c2c82c906c8d9710140b7828f01c218f434d81a10cb230cc4b583330c3d038620280b902de001c00290671e223c6412b81a11e423cfc34c83bd0f761fcc4068855062e046c36580e118651b2e79f8f21000a419c0b7840504ae3c6478880b90d321eec3f98855062e046c40681a1077a001c23180e1843a0da478580e10d951eee103883b108e08dc004829888c710246124405817200148338f111e32081c0b78257080a3cfc34c8463046e002414c88470fe6215400290a502dd118e0b78257216e3c82202c16f017200148338f111e32081c12b84630702101411a4463800a419c78c820708c642a2301c8fd101d118e0b7828f0cb2085c05c8007000a419c7888f1904ae0684790884710921fcc3fa8855107a143478483170236180a05cc00520ce02e400688470fe621547948f1108c60e2479a83851e4a0e040b780b9042e195c79f864d000e0014833825703423c8418b811b0f76180e1858c5b12fe007c205810e88c705bc05c8f11000a419c78c820704ae118c00484050465118e0b780b9042e0864788864d0c0617fc2fb8f29000e00148338f19040e095c0d087ff05323c9442388490fe61fd44398889107a08cc000805508c60ee41db8f0b0e9e06940af818520da00a42988473087a42ea231c163000a419c78c820702de095c2ff8299108e1fcc4398f29034227ea05ccf110cae3cfc32686030bfe17dc0b7828f0c7a3ca400290671e32081c12b81a1017200ac0248051009a087478288d51e723c2c61280af06161ffc14c8f351e4a211c1c487f310e622241dc874f20da11cc22685310a6a14247a040b98bfe00148338f19040e0a5c794846302de0a3c31e822d1e2200148338f19040e095c0d0884710921fcc3fa8873107a0edc11980090ffe3c941b480b888c705bc147863d045a3c4432b8f3f0c0217fc2fb8f29000a419c1c288031e4a3c2c1b1836b1e5a118c7a047b38bba1ed2386c11b03ae03847824463800a3c6410381a1211e0a5c78288470fe621e447283e30e1a))) (q (q (ReplayFast.packedGroup 6 0x222a43dc8fd10f520c647e8830915f23f4468455b91ea156a456c8f511e51fde48087f6910b221447048ab910a2332449c885112520664578818901322bc404487791be21da40fc8df103d22a647d88da8c1322fc30445a9915616a2453c8ad0b511fde45485a88ab7229c2ad40138fee004a878c6510473081411c50a38c72428a877c19303cd1f1e2f387c691ef17b447b50c38b32430a3b3c03b0ecd0a6610382988a13191c284448f8cca123a377c5ed0ddd116e21e845a88c310f423046fd8a5a1bf20b0c52f02c1151e29485468a9714a42a544af888212ba22ec43d08b9117e21e845e89ef17ac27b4471887e11c227cc5eb09f113d62f584f489f717ac27d44fd8bd613f23ecc5ed0fb11f462f687d08fab17b43ea50ed832e06fa0f5c5ef03d507962f781e483cf17bc0f347d38bda1f4a3ebc5ed0fad3cf620d8f3ca11f1de48474a2d882628b2613c745184d414e2f79052a1d706440db41ed8bde07b2874c46b0af1439e23485170941439625484d6a1c7071401450e1820a071c20f81e98bde07a286fc03f013d23de3a488f6a1bb15dc0dc50db8bd611a42bc50d986b20d847da50d7837206f40ba9050838b17bc0e250d5891215e2450c7071141434e04c90d18326416a450c5270bae0f7c45050cf8c7a1a32450c79f02d2228282ac58d0e0241e482a8758a19b03e407f8028a0f316342eb9078a19715d42504c499522059c624477d8efa1dec30f48878c3e1c6c39e8768904b221c41249078eb623bc482c9070bce24143e1486591da2192864c743218b1c7c3b650c38e861dc285ec71f0e1921ce1d787390eb51ca62c987288a8b17bc21388728a73037401444558a4e14e2228c54508a211543644c3d8b2230f285dc7710cba15e2859c7e511331cfc3b647fd802622bc3fe47298e522262854c6370c3d152629485db0a9121fe2f6887e912b241c44a50a78cb21b9a852c77f07de2bb2850c3ff211530f62948c3ca13b149c2bf81690e0a175429d44518a521142848c5650aee1db2847c5ed0fca1cfc3e948c9884617b44644c3d8e3a30f2790c5ef1191166e2f7859a913314a42ed8f2090df064c2f781e5037a06e407c886d82e64142429c88710a51f262f3886f10da22ec47a88991216139c2d287c8a11708c41c95085a0aa1d5a83cc52702ce41e279ec5ef033e071c0f6439f8952171a1cec39d0aee0e7a516c74b1e7921264248a2d062d3cf62f687e71e79420629390798e0214ea43fc41d10fd419e04c905aa0ab19e44785051811e020c014497f8bde25fa7a1c77713f53d0601f80e490d71b6c79f410b821621aa452c907114a156a79fc7450e92187a2a4c5930a91238e486889791c6225a79ec7790fa53cee39485db0f693ce61fa84389e6f10341f584349e6b15fc2eb85270e021e7c0e9853a9e53064c62c4f258bde108c2cd4f2182fa152278cc32d06f53c4629685c69e17197c3464f09816a00a2782c7430ed934f631e822698b317bc62c4c5f8ade15dc62cc40b0b3530f62ed85489873042482c482d910e20b2619c8f510d930c63a0873d0c3d23a647688e8985b17b420c87d30b8a079a614c7830f02187a613c52d0f021bf2612c2ed20092fae2f6878508461f625f4c5290bb215225f3c5290a911146228854497a7145425484d297a314a42a248b9917622e2054c69b1075029e053801501512f3e32c8bcd8c6e1a325b2c6db0dc2187a583c7150e46187a576c32d07a929de2cc81b893eb17bc208819f03cd23962cc88e4838b071407c81e490e3221c438497593ea2bb244fc975113d281635082ae93eb2f4c50289f4942b22c4509c907120928165e98a0508162f3a502c5ef119229dc0fe8aec93f7179c39d84010f850aae155861e920719ec33548ff920223fa450c903114214ea4fac1f316c9228647a88a092ff106c0cf859a92fb23fc4bac901121125ae3c2873f0bda1fa420687d291ef19643e848e5832e06e238dc7110e36187a415c8bb1055235645c88bb11ed23260c9859a917b1cfc448c7250b221db2108c03d042119a633486670af1220e35386e890ff1e14439c74b0fa50036334800c90c7184c430c06104a1211e31b868a907718dc3644833945a20c2367c3890cae1b3a3fcc65f0ff1208e42b831890071d4c33848018cca1ba2075c63f0f69039e073801701d51ffe2ca857889b7199435384db04a91fe603382548feb20cc476887d21590a6634c82ed01620a623f9c05b05ce080c3f982370bee17fc10786cb0ed51fce101883b107a23ec47e882f1092083c2fc876a8f77237c43f47738cb21ba23b5c0b105ce0a62367c20304b60bc411a444f887612ec22746cba0fe20ba357c015021d1a9645788908ceb075406544d1898613442e3453f88da00a2226c43b0a6a11320d0c2d501620682231c1d7052910b60af81868773080c319835d041d0e6e34a86ae852b02b409080ca8343080c14a416f8b1e15e2007c04f0a86061a006c06d04a5001e02786a4800b3c840b7800504ae426c002800d001d001600286cb21663c940038f191e420b4c79a839b07320e0416a8f0905ae3cfc0b7800f042e086c1418f3b1e52081c12b81a11a7634f421686050d2e0c9c79e8861057e0b043f98f2d1e0a21cc43c83b907c60f843a787530f16075c7a08f0b0a7e1cd2216c0050d9642cc792838102de) (ReplayFast.packedGroup 6 0x1f443e98665060e0e6412a51bf8dee0cea678c03f028246fa674cceb19d2141c67851f3962e07f454a4ceb8a06142c67551f18d361b128edc05f0362476a8f7c5910bb61c745e850f58fba43d28f6c4910c76011423051eb8c6e18fc3b451e98b06141c2f1415d82ba02ec01451e78b0617342f14bbf80ce46e25acc90d121e225c45c84e30aa2178a573c593011e05ec0db4ac98dea236222fc0450c76124422f4a758d42190c15a86c881d30acc02480e894e32bac0fe8a7494df07f45374a5b94b62efc5648b5894b7296c57381fd14e147962ed85dd18b9478e2398688a3c311f467446af8d5e038a8b4c6a722d1477e2ee86bd0f6d47765848c3b03fa2a228edc0410149476600a801f0301475e12f82651f5947560108f3ea3a7010c8e8c6430451473e12980212095473617e824e844f191c11348d5a2da1a2a3adc8d50eb5296e0f981f714b540260f98b389f67008c0c34fb198562c140fe8a869f171f9c21b4f8997a2061a7bdcf891f163ecc1ac8f7a9f170d5c1aa8f8a9f1340247c483611f61472e3218226a393011c0c351c780363cfa7b0c04f00511d467b087511eb947162e585e2a387106486651c1809646fe05980e2a37b01340288546a377185c30d86ea928307f44a051b984aa1d2433287d8a36f0244146804902a146d65e88be7009e05fa8d9c5b10b660f5a8d8c66904a946be023804b0a8d43360cc90cca35b1df43db51ab8c6e0a32866d0cd20c306640f581e9033a4182820c6d32081040679f87d681f703ec0808028a35302440428028a31f01248c751a78166044a435cc290fab1f4c43587d4a34b19cc597c8ab107111d623a8b2ea3470fac20584349f3b071c0f449bd8aca15d424f410388de040c27b41e783f226f20ccc1c30332079a1c8c6f107fe1b4c7ce4347868e0e428abd15708953cde0e18f36a343066462c4ac983de2b228cfc62921414676339807b2337202446551998f0a317c3e94f1b864218bc78d8858a32f13bc28f5055894e139a50ac1fd146523e679f87d291e30a7c1e848ef83920cea452c10503d1208601f91128eb31ce482a454f8c321b2229ecf1f102111ee0ad81a288ef149c23b889d114619e4452862b11e206bc23d875888f3013c62e44778a4e153c29e8479035e208431588a511f211da23cc47909022294477875889271f1c50a85e2890f124c2438578a32b197432d8578a323464427b51938b9214ea8c8c30b09e945b631c916c831306242f1518f8c860b04116518d820e07928c5c5c92109462622284548eaf1d5c46ac8d50bc5461e39b87391965461605882d51181460e0958320a3030aec502517f881245f614f83d690e321c4488517b8e0a1c0c5615097a12e215a8bcc09d032e416a8bbd07f053924161f5916e831324144584183831200640c14b7987622de28bac65f04a945ce207843095e302f4578517189ee39828b7c407086145b631b854ca2d71ddc45043cf8d420f3a8b4c0b7055d459e22085c688ef11dc3ac51658cb230a28b1c6590c72187a852c1c721491a16024822c8cff19fc342861ea2c318fc8afc69b0c3d45663a586df22b1457618486eaa2b71a1c3b85159882630a43e95157912620e236cc6df0db2187a8aac64108bd11c62388578a2a71c1c0b483df1f3145460c78f430e76156c485514f8c2a1cb28a6c7850fb1452e23484f4a293071446d5147860639828a2c0990369450e39e86fca283012c22e513f8c8a118289ec46711f543de2e4857b0a16111487b513b82a2053c06b9139820600a289bc4610c82135a439c66f10e544d639f8770a267025c0da51318fca1de4897c73f0fa144b604b81bc866f0cdc37e512b8e7643ca894c6830c3d449e3248c5ca24b15dc0de48b7912e22da891c4690a3d448634d86c8a23f0184145511d884e079a842d0850a75446e025845ea233170426c511780e2127a88ac6870d06117a889c05d01414446211910f8f0a1f4a886c49f221715cc3b8432f8e8e0cbc37e51098b4a1f0205ac0b501c9441e34a86230ce61ac4882c8af118d440e35184f1095d440623484f6a1ff1df43da50fd88ce1392304c6710c12231a873c09b0b2a1a1c87350fb89d2238c3e250f98852423a87bc4550cf222cc2f150f58e6e43ce3bb85e8a1b3071c0f250d78c8a117a39ac4a909e91cbe39a860f0e5d4286822909390660c8279bc19902c13c6e78f90449e2f1de43ea490180a2192411648fd8ef21f4247dc4a709c523d6027845e91e712a427b48ed80262042470c4690931237e02080450a8d018e031857888b311645e848db8b26435a228c52908a120a61a2882891a31cec85048cd85a603821afc35f21b122fe3f38f36842318d4108439b8c460e6a3b5c2050ed5113e316844e9177082484947c384d63c5a2fac2031e3508ce102823286530824194432784120c9a195c20906550c961048324846f081411b4235840a08d214dc20705350a5e1038296853b081c14e444b8876112a29ec5270a79083e101820e842b080c10a44e58bca139229dc5270a7514de29385368bc7178c2fa45e98bce1f0a0efc5e903bd1f162f387c48f83179c3e044eb8bca13aa274c5e509d1138e2f284e289cf179427342138406084a106c2030419229e45d88a6802723b4009481d91da2072403c8ed100d21d647688748c1323f4304488b91fa)) (q (ReplayFast.packedGroup 6 0x35146e18efb1db60b0e2a191ec856f3c7c10740f19276355c07882c313da37dc5f182b6983737fc2f68c0f99c2337c3ef8cd497c719642f585ed0d361b9a5edc83f046d2cae0d6807693db27b41678dd51ba61a6484d829693db0fb46e985eb0bde3754163851d1bee1a6416b89ed022a35dc0589205025a37ac265851e93db0b5c34c85eb0bde046c06a9205062e002405888591aee20fc08c80671b9e22a632b82368a3b17ac2f683d2858724ec6f780f11ba6355c161851d11520fcc5958dd30bde17ac08a8d77016217b44f6828b1baa0b1c834812b05aa37dc34c920493db17bc2f581151aee375409582d513d92cae2b8855f01be419c0de81b91baa025c0a0814702fa35dc6f5914105aa379c23e8bda915322a41f68b72915316e42db85ed0bde10ac1f683d68a3b14741f689dd1ba617ac2f68dd5058e0a2c1488b2b20d2046c0a08df71aee1a6416b80b1240914766e985eb0bda17bc1f989dd05160a446ea82c720d201846fb869905ae0c6442a907f05320a746bb80ab02310b0e49d80f11aae22a46f9851d0586487a28ec93b1aae03c428e8dd2965717bc46e8b2b025604e46bb805d1a3d14766ea82cf1bde2fdc1458291047a1474595811b02820c5c6bb8855016241fc4604b2b8bde17ac46e812b1aee02cc08848dd9386278c0f789d28a3b00fc6ea85710abe025c04e81b902e605f428e80d9132200a228ec03f0bd633c428e845d1aee37ac6f3812b08fa286a454c6ad056f0adc1f68dde856f0f7416340f19276355c19e82b70576377c6f98dd501e222a415188dd057637bc6ea82a3059e0adc6f9831910b2203c3118ddf0b6e16ac59586710e9e2f8c6ff87b70f2a30263f08d0097c70c6442b887b0bda1fb45bac78b07c52cae2f585ed0c9a193c3738df691bb0b3c19e88dd1b9e0bf417c8df71bc61efc18c8dff10ae21ec1f185ed0f161e5c6fd87610fd9237616785eb0bda23746bb8b2b214e37da595c6571655237616780b70bd617bc1818df70cae0c6442c883f046e015402c81110282347a454cdd5016e17ac2f788a917ba37dc46e8dcf05ba195c5958d77022a046408d805523f52cae02d90b7046d23765ee8df71baa17bc90b8d7705c6487490b8d77050a2f746fb8dd505c6376c68f85710abe06f40d68a9a9153375415d8df31bde237490b8d770daa37dc34a82e30c9e2cac5ba811b0636215445486d709be37ac0a3829096eb37bc6fb864f1baa0b8c6f986951416188c2f5812d1bd60c6442c8857101e22bc33986b108e612c428e4b2b9baa37dc17192228dab17ac2f686d491bb17ac2b885ef0abe23746bb811502820a340de89dc91bb373c6f78dd503bb04ac8ff40f19276355c6ea82bb1be602dc2f585ed03ba2dd446e92171aee2cac6f780f11bee1b5635386650de103c62f585ed0bde1a54171864f172231e436a80f1115242aa595d2171aee37542f685ef17ba37dc1718b91190207cc59548dd9baa373c1458bdd1bee1a5416e88dc97bb17ac2f686a70cb21bc25bac5eb0bda17bc5ba8c1b181e2f8c07a8d77022a037c0a18c090a0637aa0eec93b1aae0aec0ee85ed0bde2f220eec2cf1baa37cc6ab80b703ba2f746fb48dd8bd617bc46e41dd86020c0c0ee4bdd8bd617bc34a8bdd1b9e237632b86d511ba22a441f8855046e0c6c02a805b023604446bb4bdd85f20bec0eecde303ba35da5b9c5b90b6e0cb41ec4a618bd617bc5b380f117b9259e02e81109277085c4ee8a61042e16dc2b885ef0b56157c4b383dd03720dd449d8d5d1ade0ad46b587b90f2e2c0c60c81f316e52a067178a798566357a4b3c5710abe259c0dc4a61842e15c42af8a7912ce27c60dc89dd93ba27c49128afc93bb17bc4ee8ad692cf0dbc6b2893b9276085c4b389dd13e307bc54049dd8bde2dbc0fe8a6092cf085c2b885ef0abe06f40b9896712a62dbc0ff8d7313b9259e0f981f112ce35cc4f8493b842e15c42f7855f15fa2b5c49d81f703f2292c4e681bd02e635ce06a9050950307cc5404a798526085c2dc85b70ae217bc2af83dd1ae6488416b83d917ee0da48bf81b916ce2bbc0f78a78a44f2bf456b922583ee292a911c5ef243b2d9c90e8bde9ae70a4c6b9922187ba085c2dc85b70ae2157c1ec8369037236b472b81d31b9306a45254d738526085c5fb8dc9023604ac91182c107ba085c2f585b90b6e17bc8bf83d9022a0da41b58d729b930a4c190885710f6488491182c107ba0cf42dc85b707b20f841f1836906d6074c6e487971b8535ce2db85ab07ba1ee46cc8d731b3e074c3cb8b02a447085c5fb83dd1ada354c2f585ed085e0c2c1e9522190aa41fc8c24bf78bde2bd65fb8b6b03e62bd290fc5b90b6e45fa90ec1f315dd486e3328b30a43300d410652178bd617bc05e806702310e3e1c78e9d1cae09c46ed4fc58b321dc22acc35106aa3f121c7c38f1cca09d46ea438f84da09ec6f7438d871e15641c652158b2a16640525213836211ea908c0bd05f60aba907c02f20894836036806709ed3c8e31792091e461ac2905c0af240d457634d866509de4572904c0352089481e34c82d7240b0c6c84b829ca3ff016c8ff520386060aba900c31b146203328ffc65123fb0b6c8fdc31b216a08da8fcc5f70bfe1ac2405c893101547de05782d10539229620a88a4a3eb1fac86244e588ce141c27243998aee) (ReplayFast.packedGroup 6 0x27b419e85eb0bda274453483d30ce92db609083208ceb02b46fb8e6d1d7e00d490c8121106e41dc33a4a698bd617b46108be10da630324e8cd771b02208e90c883110ae2da2067c9ed07da000c063833d042e0b34162882313a2033c90c883110ae29a46c08b69826a0c82534c0cf243220dc83b803514d22da414a82e316d7075475f4b69819e2aee90c88350f7642b472d4a69815a033c90c883110ae20dc83b803513ee396c0ea811f0195033e6ea8df71aee0b8c06749d192a602f42018288819f37544fb88570c0604846ef81d5019e2742079c11d00ae01da077c5eb0bde03cc0778b6c93db0fb490f89ec819f02b40908295019e00ac01680370962347c6f3809b22a928be3b0872a8fe71fcc517482397c632ca3f9c7f305c2208a3f9c7f31cb928be6ce8ed105be39b24f8c583197127b62b8855f17ee27b44f88b3f03ee07e4528912d13a527c62b8855f03e607c40f78a21225a2aba4f6c5710bde157c56f8ba503fa07fc533912d13c5279629e80ca92cf15c42af89f092b70944010861e92a70bec90b493b80b222a2411c2cf05ea0bc46c092171c0d1fce16782e305ba363c90b8e12856f0e0c19341a1871208d2001c3ed000503c641888570635001e0ff8ba4800703c4003800303420cf4017820d1062215c2f585ed0bde254c16782b70236049c08a83d31b390b0e02c8238856f001c0d0833d01e200bc849820c8343000c00380f112760cf42f585ef05860b1c16281a1059e0adc059878f0232349c03382d11a450ade16785eb0bda0adc83483b91afe0b446bd43b985aa0b6c70142b79c920b546ce41a1877239246a4878f1b3a02c40d0811b062e481442c85f9056d06863c78d9d0fe6388c01f88231dde18a410781a1105d208e030828501461254772812d13e51e3e2f585ef0f1d0ee62f585ef17c6208c7218d4107721e3c6ca43b997c61fcc1dc8e1a834341fc0d0478f81661e3a411c629041e11e6418882287731a6c2f585ed0cca1b9a161c003000e03c419e82c3057635b468a8be31ad218a4107882f0a820ee423c8d5905fa1b5223cc5eb0bde194411b805500b6354c05e830302310ee62f585ed0bde0b3c8348d5905b6354c05e83b88587000c00380f112760cf416680b7058620c442b8319059e11e46a484032306367223cc2cf0a39100e2f585ef0773017408c42c3841e0ee43178eba8007001c078833d0586000c23c82bb12b6259c18c43b984060844106820f077200e4314862f0805259e05b833d059e0b7417189671a32366401f862f0d2a0c84107811b10721d345eb86b092cf17ac2f78115242e0504691495b85760cf400185eb0bde256c16782e312ce045408d832092cf00bc10688390e9a17ac6cc862f0d2a0c84358811b12ce12c428f49678bd617bc08d813d022a364a4adc33d00060c624a9c139063511e619e80f1000e11e416148a78d320a7223cc00308f11e3e0a0896688f311e418c46218c52193c8d2820e89c3193c33944798bd617bc16782d705ba0b8c7018d7f00ce02cc08c40038406216442a8f1f20fe0844106820f000600bc01c86210bf218a4319862f08060aec23c82d7053911e671e8da91c9a133c2a18478880727b477542c3800e03c419e82c30806083a161c2c3041a100e418885706320b3c20142c38c6635bc3148d690c6a359c01780391a2a0b0c6aa44038bd617bc18c832105c6046c08a8d52870f016c17988a8839b17b42f78b730855001e20180f112760cf42f585ef1abe396c72e81cd058e38bc003882f0a8241fc1c3851d1cda0a646c080b30232019c02a8e0705d222a21c3c3871cda0c1c1858e070fe636021c3c2cf0d320a6414e8d8100120c144548e06839b100c72e8d5f01e224ec19e82bb1cd218bc107882f0a82073416782ff05f20c046c08e071cda016c45441cd867a39a4317820f106a1eec41786b51cba07342708e5b067a0f841f187971cde0e1c0e98dad06da394c20380471cae02dc2b885ef0abe1e3c5b489dd12a60e140de81731c0e1e6e03080288f1f395c2f685ef0f1e1e6c703828b070a2f745d186d31cd91e6e2f685ef0daa39b43698bc88f1f17ac2b885ef0abe2ecc0fe81ff14d244b44f245e18656004446143878bda17bc5b5895b070e10aa270c1cd067a39a4317820f106a1eec43b8e5d1cb613841e183e11ca60cf42f585710abe07bc0f88e57076e0e1470392171b0203d455d8c0b225a28ba270ce5b067a31e21c3c3811aad073619e8e690c5e083c41a87bb1cba344472d85e10bda17bc5c283c307c20f8c729879b0f1e1e5472b81cd070a0e1c70392170daa36047368b8909c2229c48785e9172207cc6404b898bd617bc5c481f318e92e1619e8e690c5e083c41786b51cba17bc5ce8b8512aa2d9c6abc0b7067a15bc2b883c31ca60e8c1bb83250482011c0a98028973b0cf4734862f041e20d443b8e57076e07bc5c3c1f71649100e078893b067a16e42db83fb07ae0f5414f832d1abe396c15d8e690c5e083c41a87bb08062e1c2178c60970f396c19e85ed170e100463c8c80970f0fec2f7842f170d100e2018e570712381c90b86d51b020bd47364403867a17ac2f685ef08062da45ce8ba30da639b45ee8cb38daa0a2a201c5ed080632cc63cc1f307c1001e101856d0ade15c42af8211041a0ee472f80391cde133c0038dac93db)))) (q (q (q (ReplayFast.packedGroup 6 0xacc15a82a50f72033c0ea832513b6253c43681bc849715c42f7855f049606e40e983b487c707dc52c415382a62bb414c80030daa1e543f78375049615c42af83e28fdf17bc0778aed0b7216dc2d587ef07b20ad43dc8c7f171e07cc59447ef80060a6457681530daa1e542b8855f06d2092c1f1c1b903a60f8a36ac257049e093432f80610fdd073612b82e305aa073436a86651c6a094413c80611a4d073612b8ea5039a09e456b415382a62776203842e87c717bc5298a4e876b2b9452c81f716ad0c962f78a5d15d207dc5ad424b9b6609846d241cd9dde09ec752415395f20e04576822304420a64077800304ae0cf43ca83b5039a0f0c15282a70daa0f8c43e886502a6092c4ad86f313ba0c9c38c8a971d0d054e12b82510c2e197c0148153064a39d413d8e8095f315bc2b883a507460f0c0e64aed9576000a54bc5eb0bda31c467386d319992a06332824e94d312540a442999cb629a40778003067a360455d8af91cda2a5c73282991c5e2a0415a8aed1cd12a5e57c8e6d00062aec5348d81152e03bc12b833d0cbe09440308d2b05322a04056802d023a07541f280cb20ee220214ccc3505312be654b800304ae1b543328b73049d2bb6846839a95af29846a44a9794d2000c6c08e571c0e09a47328a9705e60b9c7368bdd1c5d2a5e54b851d1cd92a5e5348d8100062aec077833d186a0a647178a81056a2a5c6d681d7164d2a5e7038e570b6e15bc2b885ab06d20dd472983a30f720e146324a6981de000c19e80ed1cb6395c3f98e0704ce34ac3c784031abe02ac05e81d51c5e14741f28e6d10f21a64174917681df000c2f585ed01de2a5c1e98a691b0239b43f98e071cae099c695878f0806357c05e81d51c5e0ba45934a698bd617b41e980ef00061fcc5348ad715da098416e8ea495db388c70682d704f2380c69180bd08052b5e534800301de2a5c3f98aed1c1a09e4691878f15ae3562576c26104c634c43c78d6115af07545934a69800603bc3f98a68952f1e540014a7980ce0932534cd7b04c2361a4eec5b70ade254e19986fc8fe7095c4a987f31b01254e12b895313ba365432f825100c2361c13c8d1893bb09ec6c3495384ae1fce4a9806716e609323f7c7ef13ba35023f7c27d04f23a72177cc870fbe31ea077c0ef0b7216dc1eb80ef01da1fbc3f986d505de384c16f8e0685df0bbc16d8e5c8fdf03bc1da800301de2aec15a8a690fde29e42dc85b715ae3a3c7508797152e3aa256bc5b90b6e09847088b89152f0dac1ea4a7980062aec15a8e5b1cae29e47038e6907121e5c58d8e6f03ae0dd46d64a699576095c2dc85b714d2093c12683d50cbe01841b58b6b13ba395c13f8d2a93bb09ec13e8d308fdf095c72e8e9304c209e413d89dd1c250ee63ee8c7c876b16e42db8aec81eb377c72d82591c2103be1dc81cd0bde17b4215832d0f16000c2b785710abe0e8c36a80f515f20ddc0dc837b01de1fbc5348ad70ec209ec77783b505c62a5a57cc5ef0bda10ac19685710ade0e8c0e682a700062aec3c5800304ae16dc2b785ed0abe088c07783750fde0cbc5c2876e81eb0ee40e685ef0bda10ac19685710ade0e8c36a8ea5000603d457c8aba81eb3a3c07a82e31cad0ee60018abb07723a3c72b8b671c1a2be407a82e305aa3a9436a8e3495f32be47474b678772395c747800315760b6c07a8af986d20dd457c8ea90f2e3a8207ac5710bde157c6d981b903a603d4529cb8715b50ee60018b6704c20ee45348e108773000c5b3827b04f2098455d82570ae2157c1dc837503722e4420389dc81eb03d452743b58bde0ed40d48a5b0ec236fa07ac5eb0bde294c07a8a489723369428e81a903a6388c1718a4e8773000c5b3827b04f2098455d822304ae15c42af8b9106d206e45ce8b891b4a0ad40d481d30772293a5cec39713b92e462db856f0dfa2be45b58b89170a218c6a287971a992e2670f87971c4d2e1632f895a96d73bac3cb8ef295f316e42db8af896cf000c55d85b90b6e396c56b836906ea39bc3cb8e6915f30ad41ec4ad78bd615c42f7855f037236b40d481d314a6292407a8a4e95770e3c57c8ad71576395a57cc38f04ae37546ed826104f2373c5308d1e95af095c12c826d04de38345308d309577096c1398257071e381c5308d2a93bb093c126865f00c235024b3c06104991e567478e5b14d209847084675a12e0c72077c003056a27740778a690cea259c12b827904f62aec03082510cbe3bac3ca8ef4957735143ca8d5094d3095c72d8e8f04f209ec69a8eb714c301844f6c65f04a127764ee8e5b04c23a3a4eec67504c2259e75087951d5919d673887951cd103be7088e2b0f2a387a067cd6104c23562001c9ed0a3a000c1f689ed019e19d44b380ef13ba29845b549dd8bd617bc4ee4a6194c20b8c0ea8e5a94c317bc5b381f317bd277656b8aef01ea2be24e8c36907b1259e1f685b913da033c33a85b70ae2157c4ee8967037a0da420180bd07b121ee1f6843890eb21d43ef87dd182d21d661187e1183103be0778d810642216442b887510f6362c19e8d8713ba07544b381a502fa0f941ba83bb15f61c046cf40ef8bd617bc08d80ef022a04d46c040ef81de298233ac9ed07da000c2f585ef0cea045408d89d106420cf442c88571e3e21ec90c90ad1bbd274619e8abb1ba919d61f68003019e) (ReplayFast.packedGroup 6 0x146476d50a582061fea84fc217201d425e0338252a11b3674014508b968207cc66a43fd831e0ff484548f38a2a23ca842c18f03bd42062858cb89c1b43d444f8e0ca0d301740144873811e06d22c4c58910e536660e48d98a02f44dc269500f812e06f41488289032a45d27aac17903693bee26391409deb020c6cf814c9de718440144eef8952145426b4eeb8c52085246fca4d042e292a22bc067021d014e22b88df235e46f40294ee58a0244f2706c5d31c193b6e06f81509da302cc0a84ebf8b9a1d5e2c287569d77014424f4eb799460ebc5f84ead99520eac64b416f832a05ba20ec74b083a4532754c64108b5361e23485171b0d3a9682881b49d43027482e47278e4e1c6430f44af8d5212ba74ed02309763d6a29fc43f0a7d3a5e15282ca9d271d2c3e84e8781363a0631b86888f3f1c043cf4e758e4e1c645b24e7182a213bc0a44e6f80923752736c60b229d0d6e80b835b1f711cb6308861d0e5939a633482529bf7182c6fd4e659dbe12ec77c4e5f85121fe41484d318c2e10fc30d84411a6139761598d689cb715fc8424e578166394e02e810e9c9b1234245829100a301448934e4988ba116c84380450c760a422d4c55b0b51390e47b88d49c7b01341154e3586460f62717c4950d1d38ae059810e9c4f18dc148446d849a093c035866882df11b40b7454f8c1e153a711c2910512197c8274e1f87860b1a70dc439085e10343f64e13842e0b32706c57f2101381e10b8c0d1c070f0c1624dff8c8608aa6fdc6130d8937de2b18565074137ce02e809e8bfb17f41f046458c8a012c62e4def8e961f5a6f5c55f0b8d186630786190d89379e25385030da62d643e34de38a0647126efc6430459376e07e91389bab191c1154dd3881a1bba6e7c291223e02826e1c49f224612726dfc469095936ce27c84fd08d2148a6d6c4171f1511462c78450991f36b41d883b3191d36b655283ab155536a600a8017021d369621f852b0af119be5a2866f15fd367e06a80db005136762c9817521d536661988d929b2b15742b581b69b2706440b04d8f8aba15ac0dc4d8b8ac643726a4cffd1ffe12d48014d11813235246884d878942126c31d8c5c928f017401f80a28103251c014407f80fe00040404959832e44b22cdc9590051107e20f859a9b031de421487d29aff145c88045d18ba24622310c2710c4135ee13291fe9ac316bc6b048158c722052564c345159115661ac85589aef108c8cc4d5187ea35425efc5c917bd150e32285429ae719644234d6f8cca47321ccc06b073135b602f921281d302dc0744d6b833e4472108c41b2149080e1018210889f00dc22744db85fa136a37dc6f90c32185437586fb0fb135a61ba909e9acf1cdc2f4439d865a087c10e839c82df14a40b744e38a0e119c2714d658b8e358605f91029abf071c2f7877f0bba171a6aec193037a07148284d59a02a3d5425d900e9aaf05246aac09b0a35354e27e851a9aa31fac6a6c71f0a99352630b86110d15351604b868c9a83242447f879c986b146461a41b1836215e269acf7b1f220d047c04d318dd213f2695c5c50f6d349e4dc86d312f5348e1f5842e9a3f07cc4a54d19881210ba68ac94b03e626ba688c43d087e165c24f49bd937a416a685c7eb07d610e2684cd0903e607c448e4d09929207e448a4cb383e6245263ec3f7087131e60fd894898eb0f242e34c658efe171a4d2cffd1ee20b547f7499b934a140c285899a934b26942838998986b10f421f80990b2e126a611c9930fc2265a60dc1f3129930662cc852b087e1d0c0cb8578982f085c14843d58b2a456a1cec39d0482090c3fd906307a930361f68c0b842e0de2256c0fd095a13da5fbd1f10d8a1a743e84bdf8af6178a2a1c54308c12f7633e912897af02f4353920297671f6c21c4ba396f62c4654781ef16212e760fe8b7a972307dc5264b8f802a00740724793809619043c949c383f2270a5c4c015002e04625c3cc8718f61f846414b85835229324dfc9bf03fe29220f3c1f303ee079a5b9ccff1a121f7c6854b6b816e46025b3c6fd0c3d1aae355861e967f016c8fe47c3840a1f0a58dc061013d2be602491d095db2c1c3b74ad78c7a2a5e024822880df01bc0144a538cbe093a528c6f50655293e138897493cb18f414389db808608a20a9c28502a51fce3f9883690db12e458647f3901201da3f7c809106d1b5630986c88b73075c29a8b0e8b6f16e42db917c8adf07e459f446380c20ed63328252871f00cc23140cf83de2b2a001c5b70b720fb4067917f00050a6624a80a2852f279410a400387da033c2dc85b7053e0f6400183690ae2157c0dc83b5039b073459f81f714a107360f781f3155d000e2db83ed0b72033c14f83d906662dcc167800304ae0cf42b785ed0abe0e3c16282c7039a18dc36a865f239e094c00a80210c3e1a4c3f8868b0eda1c943c98299183618d401e8215105e41fc14b8e2f04de349a36ac78f17c615b418885ab8cbe094a2b6c06100ba0c421dac5ef064b2e9456f81fd14cd0a662b6856f0ae2157c6f38e5f04da3a5a125c1d1052907360e68e571baa096c70341cd839a373c1368e0c839b098412c8dda82a7197c030825281df1a5c14e40cf87da000c14c8153019e07343f940cf80060a643ca8153062a2bb407785b90b6e092c4e88375000616dc2b885ab0abe)) (q (ReplayFast.packedGroup 6 0x21ba0e4c1c9237d2e865d08f29195140268ca868c95af064c0e28ad720a12e86658900917411c4e389872116c9492604b81baa48f16543b8524589de0f4a71ec6471c79490e3f08c149f1f189c7c75241838e1e1421183d68ed704bc595450d8a8241fc28685ff0ed5396e31b86c4948b1c1472d4a37948a1f7c51b523f832205cc53b4bcb858a30fa5ddc06705f609325dcccdd0fc6337a5ceca63173a2b625c9cbb917252e6e0c981e497332ee45cc4b9397262e6a5dccbbb17961c1c5dc4bbb8e061c145dd4b938e022e4a031c19500c50a5e31782969e1306447844c478da6311a3ffc68d0d161d0c3ff4e438b22176c32d435f84e6099c7d2435d8ef2390a1adc35d06be0d6a91ec407208d450e2cc915aa0c7187c34590630e2a0ccc8a14a1f85ba1b5a4f3c895142623ec2aa87c093ab0f9c4ee49c5943e27544e28f2913cd48ee47290ed0082061a877c60b0cbe1ccc3b74c2d8832064c8778c2d03d52856207843693ab28544ea4d6b818e48d22e2c5450b8a35aa91cc217246f2f74145523585960dbc1644a3380da09424f3c9e7146607cc4ea5233886622c232dc7b50e1a1db432d877c81170654045905aa4633cfc47e522f8efe0fc43db47fd8ffa213a916c7231f0f18dc3864f4b88120aba3ebc73f0fad3d2617d865f16611aae295852d0b7616f43554f478c761182688c4b508fe112a22dc48b08b5223e29a844d111e1c2a56fcd1119b9278e05789d38d2e0a6a2b7c00d04a601ac2bc4007800e278c2b789d293c707c40f98a20800f2b7c00389e2948f0ad44f24a3b948e28ec0e881d31ea209647a94a47948e3d1c0ea8f7e948f291c0ea8f8704b23e0a523cf4b04b23d2251dc1d103a63d3a51cca390fc21f8c5234a3994761f7451c522b9ffa3ef412c8fd882db05540b652298dea0ca21b0c63306c200e410947ef80621fbc03d5225803a005c12882a10451488e314821285870e14161521d84b6084a8e0d1c119e2126a8d3c5c503d914fe2cb853f0052022c24d50dd88323e2a6e1c05d234d2b5e0a281c303c903fe0ca80ff03c92abe15e8ad682d705540b54a679d7e370c29149c394ce270c55750d19e661204815446b88d6127a84fc36d208d3afe2ca85229a2333843f08cd48f47005c90e405380a6168e20485a280a7026482d8191032a427c6888d9f029243440da8053214e437400b80bb017a061c1f9887b058a0b2c1b4822318ba3afc6fd87a307b1427e04c81b520b6065c0c880530b2e488c84f9221201d488e029922524460572912c099036a014c82d819101b6061c1f98d18a44702640a4905b032a064486881b50b2e25641fb842f2446427c86e8017030d488e1828289042e488610c8186a43f17242e585cf1691307e60e87e3183d487605e91fea24707cc5e44ebf81321a2c4de40538132014c86884e68fdf1fbc10140538132367402991231b3d1d6e2c2875a98cb1f8c38187391d7d014e029815d87d2386a029c09902a2145c0a48d9d0a52176c02980fb20b606d48688571032a04640ae80bf18c9485e148828b00c20952887c423038e443c377857717ae07b2161c5410d6a0b0c30083289017189c240807f1016112a8dcc7e30fba340a112cdff05960892616cc2d0ac606f40dc805d00820572779cef30455464e02185578c7a08aa1c9c5570725462e2978529030d38f61ba8e3c823b015c016811d00f52efe0e3878517d62f5c1eb44f9a3722efc0ce81ec855b0ab430f439d880e0e720d0c2610341139e68a89608867225450984e688231044219446f89ea13e4237810ea1b316643b64fb78066075c0654fab84e248227bec0ad0199238e02d82db046d23867d58fb704ca3e8a2f4cf7d069a3ee2238c66908e1168e1f4842e8a27144c47045a18a5214b4399455b832643621fec739075e0ff2273c4e909ce15548844117822e17a4485890f0ab620ac2d181de822f169c2d0811703bd13ae3e388e309d544f63c287d09f1f12042254d61872e1012668c2b51bbd144608d851119a90d767c78f9106ba3df2437c86f03863572354c6a9055d19ee340867b1851251e66887df19a51166390859108b1170e2e18d608e8f15ec8c945d18af644f219bc747066d15f62be85d08b1705044a344778b1611da2f0c2090bc115fe2bf918aa2a3179c8a8521386d61bdc399510b8ac2442a901c67b08d612628ffc2cb1bfe0b128fec027003606128fdc3bd07491e263c3878917ba418c3a0876ea3a31e741a987a0a39f14bc296833aa39b2f7414751c599c21f7c66f51a599ca1f7c67148d1875a2342881d103197546665ee8290a31314540a54be98b222fa28c0c021004a10fc08784f6a2ff190c10b86c89b7f145c6df517d842e0dda8bbc85f0635459e07684e4a29f12ac062514b8a56459a288ccbb0a22288a8a0c6c30f7144f62e48536873f17ac1cf513b8996130c27a51398952144c8a54f118c3e418c78851378e96104c3eb51298396171a893c51522753c262b581951e1144961f88c3ea24706548334de78b96379a88fc8b70bc5447604d90a6a207141c6644c5d8c823172875c02f0c5e084a478c3f111e1435e6cf81488a87013c2a148858ac64492422c8851089151e2a390d717cd241e39b89069ddf177406f86c31ddd36660b98d98a1bb05240a885170231014e2cb817b00a542ae131893aa14f) (ReplayFast.packedGroup 6 0x262c0edc96113223ca420580810e9e31642b285cd08163e740ed897f1a4600940108113010224c430e874f0c221cac00d8027067647f42d1822d0692250449141db88163e740768c5f038e172c040874f114a1bc40ed896d01021d3c30d86170fda1bac8a641db838e22940ed892b088214ac6af90dd243e349c27346f198b2159420585cd8aaa24c42e645cb8102172c3a785550b1e16942e6c43d0036009c0bf872d0a95172e2e581fd1295172e20580810e9e10f421f8617123e172c62c8f9d0aca07fc4898519093612640a0809b108e13522e5c91f125a076c0408585125624a46f188b30cf2427449185a587ce161e205842e8aab176c4a244e781021614273899b223d0d2e1a58bea89cf24ac4cd905509d2119c4cc41db81021d3c3ed81db184610ce888834b8aee3c920edc0810fc21f8c3ed8b9d234626ea040c08103b634544af41db8102262c0ed80811e5224bc63c891c83b70204499892b0c36185c4c581c71e52102c4b589f5114a24bc4da898512f21bc436983ff203610bc1d483e71301020649981db09ce02044dc90e113250206499808103b6139c4d3892b06961f6c4b6899086970d2c870897a8697140c2e586d306961ddc2aa8de709c60fec1ff8f9d01da10cc2d288b10b9a378c2ca85871b4a3c8449245558a06172c2a985550bc622dc47d44e79a3e25820edc1db13110d2e2e584a716b2279c3e088b10aa6178a0edc1db122a0d2c10081ff09ce249a1a5cf29122a08041a549159236245c7948914810324cc49a8081126e245e6598916926f02040128021136e245249ac1f9040207fc48f84e792723ca44a1408189ce24ac220852b1abe43844c98081129a3ca44a881fd126a1f7c49b4951929e1f7c4a8408192fe252c04089831e5207f44924081a1c2252c04089971e5226b2498c3e7085d020604089771e5224860fe892081031cec04084e303fa24c461a8f29130d264e39f91bb17d525364ca87df132d24ce60d8963129a26c40fe89931e5224ca60dcc1b136126de2ad841f022526b60fe89369347490c610419f884e15140cf91a68bd30c24089434b83fe247a1a4c3491ef60d141a585e8933b141c2d24915922607f448a49899a12257c48b81ff1271020604089490bae17544c445cd887a26748f789a2810317342e785c9010126a621e89ad23de26da4c4c43d136647bc4d54081887a006c0138025004202048f7894e928b1dfc4a2497390fe44447e5495d8e4a25ca495c92b131125162f781c7229524ae4a289a903e607f44ae8f29125534d61f98e1292e7164c4b943499ef634d41a183491f71416e14391929b4b1d0c2f7819f1b493f4e06e809302a134ae35092109a0b16cc6954cdb99b646946824ce78bb62f4266dcce70fc6336a7d8d05b0b2e432a646c6472425322e09b832099131a5c8fb4c779e3a2efe0958f06952b0dc46ea4a918e0e1d1a461c8c30fc21f8c64648c399161f7c6444205840a195c46146fb8a0e31da1edc3db1e5243847d843db9e5225d41c082cf0462102c54a909f1fa62a4420582cf07fe41b40cc83811f3a041c0e38c5f17d61e145df8bd707b60f9c37d833a977f317c5df4a919e522a4284fc3ad152141b692a8b189ff30a248ba82909f1f00a430b825520d93d860c981be98af0ffc6f34c4f8e3a1ed24e0c9c103e23d825c0c25b1ff10cbe38c832e8e0b313c38291f292e705f42a5470598ae2e044b98c4e8aff1c1439c83ab0afd2fa60be8be8883f064c20f4f6183ea29325bfc3b1161127064e781ef13812de65bf8b7914c511c6857847098ab125429148bf987e22fc1f58c5494c30a145304c579e5230fa62ac7db11a310e461f46f78dee427a45fcc4d117e23425d9c40f10c1234662a87df18ad06360c688d092db102c21b47b387d62eca2a7c77b0f66153a45fc8bf12d92c4604c9067011606d40c88f6092db25b462a4a8f80623e3a45fc8bf187d25b6588878b12da496c54787e324a630fc5cec7db1aed2c5e58b8b9c9f97008401381a31b492dee2c88770962330fc3ed843708322dec4b68b10985b3f541388fca92e30d7c787496d989a496c3f187db0f1630fc4b68c2d12e1496e4b58c3ea2cb1cfc3eb91650fa549667e68f6b05ce3fa292bc66309e61baa830c30715012e4653c814e962f07cc5c8497383e62c5a4b8cb7f03e62c523a4c24f15021d2447e496d92da25cc3f18970952b093c53c824d0c2e00548304a8f951e2a543f18a92844f472c113854ca4ab07f4628525383ee2dfa928c6370d8d478625b91e088df11bc08a524f8c76446a03cc1a500f149362c98bd0889b00ec22642c382aa0b0a528c15514a120a629a80371052113a919c04522a9456e25d8535156944d6407884aa21b0dc482441bf812e06fa3f2c7e5226944262ca910ca1f716543a1915a9acf119c6b3489d913a15f2772c74b0749381604b81489acf1b4c87d45a5a4662f7a2cec73b09c513963f085850a0e16742728895112e22c448685e30b3e359a2cec5850e6e16942ce818899631cdc2714a139caa39441c28e04865f1dec19744e3a3d21b4c4588895142644242714c3d8bba1b0c9174ba182ce115259cc5db0a5230f438e91ef0f62013c260915495572e845558cb11671227644e88951dc932c60fe8cb097d31c945f4524b807e028400e80e2a37f176c2e34ca98b32))) (q (q (ReplayFast.packedGroup 6 0x1f44118d5a869f38b46ad813504da003c90c883110ae0c5c1678837101241dc41a8877006a00ac7008d25035a0d3c1db80770cbe0e0402a825480fb38b4136807d0ad615741c88d25037a06b409c821314f60fcc4ba42139a4a00bc716826d001e082c14882131c8a43ac41b845d1012015403b42138056380432f802f001e14a43c986371c7618d41098835106e21dc40483bb00fe1d3c8f1445d84da082c1068835106221dc42b83b7062e0e041678ff8872338b4136807d001e00ac700806112a235f40958391050a39043149093041d0e46295852f12ea0fcc6cf89ee86db11cc24084831c763bec71f4365805e003c136820d106e20240158e010c420d5472386f11af90d5602b812700f50d3e7208e2d1ab600d410585291a4a0a440988a4f00ee01fc164800908e612040668e3b09623aa203ec07d1b4e06a403e8d8f001e2a9203ec529030615ac2ae852f030e01040de400f867a0d3c1aa8357068238dc6d38e4b1c6201f47208275008e356c297800f06da38ec1b28d24808f011c8c543658652391403e8e4109021cb2194c7af0fb901f629686392146168472783f1117d00ae015807d069e0d0471b83bd1c6101f612d8529065220dc404807d0c6a18bc31986291c7639147258e410f2647b46ad8d25006a0164097807b00ee11cc0d585431b4d05ae265852280fb0ca441b880900fa38ec01e816b1ab60e444a88d2500b20d9409c8e2c87230ca403e8e3b007a35f471682db07210d9612d8b2a82d700ac194882f0d6a01f471d803d06ca20d440f816b0f7642b21b6c5290a5e01041b6818686e716f42df83d882d738dc22e8e4b077a38c41b98da7035207440b5437380820dcc8c5445d9c6e0ef45648e3082e306a40e8853502e10d96194807d1c7600f441b880904b6117469243618f2e1c1203ec837101201f46ad8365107222ac12d852906c217dc69291ed091a390489f86511006392a2fbc03504b6117602c876a86cb01140278d251b4e0164097893e86c301f46ad803504b638fc1b08045009e34946d38059026624fa1b0ce3f1ab620e44558837101216ec29485ad06c23904328867308e6405c22e43618a5247b47a38d2508e60164499407d907222ac41b880904b614a402583611c8247b47a38d2508e600bc02c81ad00f90d86294804b0ca219cc33884730ea644fc725432984b6083c12d852906c900ae12d822f0a5215a42b583a506c20ca441e883100560d9631a862f1c7639143c992191ab500ae194884110ee20f441885690ad608bc1d283611c720e2412d85290a5e487401580391b4e0edc0d28180865315a42b5822f074a0d8471c838904b614a419486b5105e0d9487882391c8217dc90e803d005e38ec8f68d2486cb096c294800100b248749118d250c6a39048f68e3a86c30cf41a091cf1c610ca671c838904b60ca44af82348653255471b8e390712096c30083611c620ca4005896c86c319447208e390d9e391c1c485690ad608bc1d2825b0a5a14bc19d836506ce0fbc1f68da71c96248c1b08e45106e1a944ac896d8466257e16c8e2c92b314a402d80591afa34948f689511c76356c25d876692ab16fc2de83dd07ad254601f852b0a5e02cc834494d9b6e06ac69b49459b6a06ac69949439b5606ac69449418aba37aa49fc25d005e0d540d587f324391b5e42286d68fbb18fc2d045598c161834374435b89723b62087c74f06b500960108025021d0d6e66d87e10fba33621a9c35b06a615647bf83571f310d4e1ad8559069e0d4c7c0472d89761cb249cc69905d224ec49bd099053924d61e58c74926704cc03d493182be0602490c6d9226124664bb891912aa25e40f9893e923324644bc8027020e102c0f5893f0326248248cc979123207fc49f492f8a3228022f4c0b3028613bc03385e88737188c327839b220a19ca14bc035052d092e019824a901700c440547a381661e8a396c03d0e5903ce01680f28bcb0c2c2f2492b8a323f4a494c1971dc9249e2c08ba0924b18b468843cf856a0f3a1a6c34d14a1248e34d9250923f050472b444d8c62113245bc441116d247669880268b8716ec2e144af85822be2061c0c3095d1aa606186a888b3176422c491785f62cc43099210922b0fac892491392b2403a47dd159226d23867268e48916f460401347cb8cbe0a145d981528f831d0432f8fc48eb3182c30a87410cfa2dec39943378f0e0cda396c63522ae080a378c309243518ae31790448c230b5405880ee8bcb1f2c92244e789ce28d456381fb16ad139e27389c903fe2962273c20109cd17365b08ad103fa34022e5c631111d16363b0825f8b1a097c470826104d23eba2c6c58d185a09b413a8fce8b1b3e8c7d0827b1f4d097e12c825f17011556317920e89cf28d40fe89d888ef268c60e439184b204ac18b88591e3e20fc82285f711c50d260e8907c864b0c6485a823483b71d4c60e41cd839a0c920d7c40b020e3e72040c1870052065446d40279a2a076c4c581db069224bc4a48961010215544d581670036009c0c0892b0c36185c20590dd136a25fc4c281fb123a43841c889788103076c4a48349125e2584040892b0bca26cc27389ab02ce1c0483c88a30c56262c2c6843d087e25fc62c89850aca062c39c83b10eb211dc0d7866d222e267a273c1db131602041a489610e9e1bc21a4c9611e52) (ReplayFast.packedGroup 6 0x14d472c81d70a522d42095c10f00fa01c414386310876003c0578207025612c425b82371cd636ac731869906d212547288bcd0dea1934863829a846f0a1c00780af040e0c9434c82bd109608dc6da8eb306d2125473b8bcd0dea19345154237801e02bc15e884d0f760a1c021833d046e0da46dd8495179a2dd46fd4237801e02bc06385bf0b7614ac29785690ad608dc32f806110c2054c01483a1060a031211bc2bd109620fc428869905ae081c19486010dea39cc7048e7d04c212549028237023601540514329945608143268e17092a2f32192c07d045b16fc2de89d11b8904ae087807d050e010c318800f025608b215ec2d7114d08b601b80af1b8a36ac16b8699053a212c427907520ee112c066847302360484051805d1ae104ae0388324821f01c44f280c7059501c614389e50886031c2dd85290b5a0dbc1b182bf07e6136408780711ce63a0c6d78e091ca212ec29a8261180501c62b4856b021e0e8c06385ad088616ec26c828700e214d46d88dab1b8212ec6d18261070a2fb2087c2870c7a15a42b5865f10c2054c3558307074101c606385ad088616ec26c852919820a1c29485690ad612dc25d8e671dc63a7c24a807107463874130838517dd01c6143863d1e15011e2948cc0801f14a40078dd1021e01c402389e520b647b415e82bf06e20dbc1b18e3b1ab639147258e331b4e38c43188828808f003c6e8810f00e204ac7258359065238ec7208e2d0a5215a42ae8e330ede09ec3a98047045a0dbc6d38535138a304c04b81a91581011e0078dd1021e04ac7258e411c661d4c716827b0aba15a43b780471ab60ca471d85bb0b5a190c72284d90976301c10d8c44845b003c6e8810f00e204ac7258e411c661d4c2ae85690ede011c6ad83291c76010c2dd85ad045a08ac15f82811c8a136419d84bb1c620d1464d412b8a5a14a42b4855d0c8e0dc40954359808e356c09a8e2c82571ccc39887a90ee1011e0388e2d12a235f4023812b06c9011e0078dd100e2010c08782bd221a392c1948e3b1c8214a42b4855d008e369c719876f0a6a0d643a98c9c86cb003c6e880710086043c15e910d1c9639041948e3b0c4e14a419e836f06c638cc6d38e310ea614d401d86f5138a223c0a3847d1c7d0ca6720800f1ba201c4021810f1c5a14a42b4856b0aba420c324848d1c7e0d9415e89510d0a08a48868d7d06c60a0404d8e4b0ede04b419443658a52003c6e8908300e2123471f864900a23904021810f1c5a16ec2b4856b0b5a15746ad84d7026e0afc4808229221a0d8c140809b1c961dbc194ce331c620e8c7008753070a2862038ce331a4a043c0078dd10ad615741b28da7037606ac22e8e41098e0ca46ad8049057a0e44038910d153e0d64725432988ba34940078dd1021e0d946d381ab0aba15ac0dd8e2d0a52159c098832900a2420c250851913910ca67168d250262131c22e8e41001e374408783651b4e06ac2ae856b037609e42b38e3b093e202c24084bb153e39141ac83291c95131e22e8e411a4a003c6e8810f06ca369c0d5855d0ad606ec71682790ad20dc4725876f0ea62a1410b8a9288bb34940078dd1021e0d946d381ab0aba15ac0dd8e2d04f216ec296852b0a5216b431e845d1ab6131c141865f14fe187c2d083711c9614d471d8051210641cc24586bb09ad16866ad810f001e37442dd85ad1a7a42c415f8e3b09b2391425d8a7c86cb14a4297856b0aba01341b78364898f380402c802d1c5a04c413c810f035601dc40284c7067638c41a182c2867714b429785690ad647ec19d44c79c5a09e4087800f1ba20cf41b182c31c6111760078dd10c7a349408785690ad6157402482bd155e08b4266828306c6369c0dd8e01074638c40c2c1ab070a2a22087c00f1ba20614192810e877712c402843b783762a32087cda71c66043c6c781a914b10db61c185fd1175043e0878da6834f069c46f43258b7e16f44e84185801e3744294852f0ad615740c2836d0a5214bc0218186830b38dc297852d0b7a16fc1ec833b07020f5c20383971c0206146ad8e331b4e0d440eb8b2c830b38b47198261001e37440c2905b12a239046be865105b60c920c2c00f1ba2012471985290a5e34941db81851b4e06ac1a88a9c876f15ac2ae81bc872314a42b3855d093e1284263805086db01341b2c1bd03090d3e239908284271944471410f83a638da055c2dd215501f632c8390801f003c71940718a520db201ec53509763102015c10f234a335a007c20b00563804007807d1c5a09b4038865f007a20d4418887710ae02ac18b82cf06ca35f417182df1c8e38e41c882c7187e25d43e58d25069e06b410943918a5a14ac31b915e86cb197c3fc8b3107020a141db81ad1a4902ae71680ab1afa04e409a8d2512a2356a055c11b0242049c0968d5b1a4a38fc01f8061050a0a6201ece2d04da003c106820f007a18bc72240719c5a09b403e800f04163904314820f1062215c03882c712ea0c84148812b1afa25446ad8035015501c6716826d001e3904314820f1062215c0388d25007a02ac4a891831af902ae716826d001e01f471b8629041e20dc83b820b0a5614bc6ad82c5026a075452789cf019602ac8d4403d8a5200f401a8e3b0f26356a038ce411c5a09b403e820b0a5201c4148897506ca0b1424087931c7501f60078e2d04da)) (q (ReplayFast.packedGroup 6 0x2bc149833d0b7e16f41f080e110fa21e444083d9065a0b3c16b82d51e3e41fc83b8d9b05363edc53c85f9026208546a382811be9093e2df83dd05260cf42de824f07b20cb407082cf05ae0b5412a80671b35093e1ee80af1b8a0b5c15e907f10aa00446d782930b7e16f41eb832d06d2102412a824f00ce095c4fb8d7086d300446d7832d052616fc2de83d7018e30fc5e58217049e094c6d8830500c235c468d827913ed004614985bf0b7a0c8c00883dd07b10d96111915f05950d6612c8e0a869b0c1c332825704de218469743498c6601e410a433b839e01e603c883686571994183825486533b3c7668665064f14b42959160864b0a04430423587763852116c261070a195c11a420584ca37b2087c205057900460088db1015e00cc0878155006602bc19e832b0c0a0a6c102c079109d0046057833d00220814406822d00660d22116c33d015e0044102882f039e14b42958db51b420dc41168867109a274c14d88c11b821a4c16886431b460ade332861e845b371c37a833d015e081442a8ac9064e0adc6d183811b6e10148308d7104ae0b544fb4205a0fe1ad414d88c1230a1814168832706560e040aa8d71080a368a008c011015e0cf46e28ebd02aa08146fa81cf105e41fc35a829b0c0a0caa102c033015e0dc477f834d021f21a403cd077069100460578293018e0cf42dd85290b5a0b5c15e884b20fe3c7c4328855002201e46da81cf1b420dc46e3800b159236e46d18051210647b42458283021e135a0e7c03504da083203cc8651e3e02bc103833d006605541a688bb06560e041c283830bf6181c10a801300aa01e412b85ab02b3383c71283711b9901e64fb80791aea37346f083050ff1004616b80af057a41fc42a81571096219478f8699040e0cf40088dbd1d6a3bc4019815506e20cac6f685fb04da41120abc27b0631004637a834d065636f4008827b0c9e18943a98608825714b429486390f5228ba03cc0790506085c10e8e0f221a389203cc9750b5608847078a951c4901c631e85bf0b7a01c400580790506085c09584cd13a104ae72a85290ad215ac2ae81bb039e36ac4a183630a6a284c1d18aa680f3002c038800f0c7a01e40958229009a15742b581bb0a5239546d5894320dd04ae03e8631006e10ec057833d0c7a081c29282bf1cb2344c7358699039e0da472886f50536212c432907511d228ac195864d0caa194c0ab81590d161a343a784730e121c2c22587990f1a14cc09541cf9caa3964294856b0aba06ec6d589430a6a075c52a407980e2002c06385ad088616ec26c85290ad6157403c81bb1b563954733894322b501e6038800b1ad618f42b5855d045201340dd80471b5601ce06385ad088616ec26c85290a6a2a3462081ab09763a7a023c0c70b5a110c2dd84d90a52350c01e8d1a801701c422180c70c7a16ec29485ad0016136403980791a8612ec02382291882013429a8d1a808f350c25d80c70b5a110c2dd84d9059648d41f980471a3501e606385ad088616ec26c85290ad6157403c82cb246a0fcc0dd81cf04f208146e08535035629fa102c4bb17e5073e06385ad088616ec26c8e9f1b6212ec023c535008d01e606385ad088616ec26c8529045225d402682791b6200f474f40738016003c0388037015e18f4141821700e604c403c8e9f1c1612ec6449089019901e6007863d00e2002c141821700e614a42b5855d00f2058c29a81ab076d01e6007863d0506085c03982570c621bfc21d85bd0a5a14ac2d680790cb2187c34981cf1c3a368c26687b906c2383a0e7c131015e0b449024073818e16b422185bb09b218c42948d431a4212ec34b8c891882214429a874d1a361acc26687971a65002e00780710c6210ec05785290ad6157403e800b04ae0a0c10b807300f2058c29a81bb03522a3203cc28304ae003c057807906de371468d89391b4501e61418257001e02bc1168699057a214403c8d1b1a420da410286f51a5901e60578131240d01ce6978ea31272382a005c07d001e01c43188037087602bc19e863d040e14a42978073039e34bc6d88ea3026201341b48699057a39cc42586f510ca201c515832b0c9a002c346847300f206020e7c071001e01f4039810f015e073c11b8131064a0da49038dc4864b01c403e800f00e6043c1b942378b7e16f44e88d1a839f01f43188037015e0cf431e852504f209846878d471a3634846998699057a0da432f884b10a22134696868b10ca41d447487bb0dea1a343a7870907c20cac2f0870b08e61e643c681cf02ae19543298533089604ae25985a8821f0dbc15f8db11a3609e44ba40738dfe00dc21d80af0a5215ac2ae81630a6a06ec0878363057e2a344ba81a9040e34bc7398ea300e605543fe82bc821f15742b58163037602bc19e852906f6043c0eb88cd15f629540958d2f1d4604c415e90891f6d04ae2948279129a09841d68d21072e2cd2087c55d0ad606ec2948e8d1a66251413c8a7e80e318c400780af067a010c1438071021e01f40958535046e0c9425884b702e23af475982bd092a38bc5e6884b0e9e37ec474878b0e1d05c629a8037001e02bc29481d70652224c226847306763edc408880d103a41fc15e81711d450cee57d811b062a028c2b68b22865302bc40b8348864b00dc05787671112224c83f8817057a03440eb8ebc846f) (q (ReplayFast.packedGroup 6 0x1162ae85690ede02bc14980c70b7e16ec29585290a5e09ec4ba828b052239241de8061008a026c01480c50612038409b8a0300e21d4c12740e19dce3b243a982d3185d002e008800106ce0d8c06880af067a01f4005803302ae0384770415780fa02bc29485670aba04dc0ab8ded1d36073c41b9077019a12c425b82371dad055e0ab8271053709ec6ec4157826e055c6ec8eeb1062215c18d82d3077a3a420abc157026e02bc038824f0ea60a6c7d583bd1bc10a6e09b80af0a5220dc41c883120ee22ac42b80cd0cee19c418d84b1096e11cc32882d51d5236447638d611c29093e1de8ed282af18a43128df880e30b4c90285ff0bf20c8442c880f2142200c6fc400b9b7636846de8137006a18a413890a08003034405780c70b7614b429585ad001636ec09b80710d3601f46de81570962134c320861f0c9a19946d182d104ca0c6c900885900022f6a0abc0d1001601c403e8dbb0526031c29485670aba055c25b8db9046f317475480450941055e6dd807d1b7a14a42b3855d18860b1410b80511b6236e424c827b08fa2ffa038cdbb1b6a031c2d682930b760b2c6e084d709720754586400b8526031c2dd85ad00e20b2c26b800b03ae3acc75c810f8972310a005c5ad018e16ec03884d705260b2c586800b1d6612e475c400b818e16b41498071059616ec26b8b0d00220cf4294810f02ae0dac02882351dc23b9c0058ed4846b12dc1ad4157806602bc2948157026e12dc25c8fb71be23b64774881123da3c7c6a1826f0419055e2948ee11dc637a414b84bb02623b548f68d3a821f0cf446680c70b5a0a4c03882cb0b76135c5868011021e055c0b8ce9f09723a620abc66d00220344368827b06fe25d4145829100c2055c19484b91d91055e1cb832a821f19b45868529161e159c2b4855d06d601443b78499057e2c545858753088a3b7a038c01101a202bc19e85690aba01f40388eb31dc2075c087836b1d321dbc773827b0ea62c5410b8b00821f00cc070cde900f301e477540718022034403e80c7052614a409b807103ae3ad407082c51bba293c6248a01012e3652070c07d1d6a1a6c296852b0c860dcc30f8e8d0c4a1d4c326866504f619c470788ab05a245da038c0af006604dc065907710ba031c0388b1280ff01f434d833d1d9601fc6f681cf041a09641a68e1880ff0cf432186c70f160f92038c07d0d360a4c296852b058a088c30f866500e23a6c70c826105a20c5a038c32104ca09ec705401181a200440578293018e14b42958daf00e239dc0eb807f1cfa04dc7db907710ba038434d8b13058a088c30f807d0cca39fc70482d104ca0c6a070ce7d018e16ec2d68e830596135c436407f80220cf46d780d100e239dc4668e7903ae00cc0578293018e04d47db8811101a41dc83f885d00fe3a0c1658611117e360c2f28e8a80ff41d4149807f01c212c42628e7b00fa39fc5478d2d028a360c16a8e7304f60c5a070c0e100fa39fa070c83f1e3e0cf40708eeb1bad038634d852d0a56190c8bf861f0cca3824168826504262bbc1858d8280ff1a6c296852b139e0b1410b822300fa187c4e68e7f0cca09947044071806602bc14980711bae01e419e81cf1ce501c629485690aba0dc47398e8900fe39ec03885350ede39fc13d87531826085c625407f806614a40289083096211cc07080cd1022203c403810f1a5a09e40d5807e821f11cc29491ed1cfe09ec3a9867681c304dc0988e7d091a34b2068c011015e0a6c068836301c1034600880af01a20386742810f1b5d034614d824f015e0a4c19e852906d60d6410b822106d203846d88ea31c163a9c01981d7057a212c427883f20ee02ac0688d2f096205c40288e9481c3093c14d8369067a03841c18dc481c3093c14d836906d602bc149852905ae0af4427907f20ee21540ab80e11b46389470c803303ae002c11a80d081c3093c14d836905ae02bc15e907f10aa055c425883f06b2088410b8293067a098405592071152046c09b805501c236f411b82991b750da61b580af052614a47078ebd1d823a34130836912723ad4699800b23da3ac21acc29b06d6093c05783591c1e3af47608e8d04c20da44ba89391d6a0a1c6994359849e02bc19e83591b8a36c46d182d70d32098409a920486b30d641c1ce2105a203821acc2d701c10afe75385351d290a6e057829b1b4237d4087c033021d0a6e127833d006a0a6c41781cf06b2083214dc0af20fe0af471082d11181093e00880af067a093c14d8db51b5e37146d88363057a0e0c6d0429b8022093c15f80af067a0a6c1b983ad06ce3bfc75383911bf10eb60578ebd1d1a37741c8c2bd07071b2c0e7437386d60d8c760429b8022093c15f82930a5a14ac294837305360d8c75a865f050618f400586ab0c3e3ac402886bb20e50a6e008824f06e600cc057833d021e02bc296852b1d4637d477681cf0cbe20bc83f829b0d261a5c30f86371ded0dce01982bf015e0cf41b4836306e63a8c19d8df486e7189415e884b1e3e203c10a836f1bb10da63128ebd1d1a0af489a836e857f02bc149833d1d0a39dc15e884b1e3e203c73981cf1bae0dc474482bf1cfe193c3128368857f0dc4744865f050618f400586ab1cf60afc839436f8c9e0da613d8802849f02bc127865f06d237146de82d7057a41fc42a81571b610da60eb803307ba) (ReplayFast.packedGroup 6 0x4a095c07d06fe0c9c33280f19b9a09c470c40ef819608dc008833d1b0a0a5440880d19e3e48646ec400b8022032c11b8001001e1a9c0058259067a0834418885701a23612005c0c71aea0a54408883f001637b4132821280170f742de85ad00fa002c16687b91be20d846fc40d185b627da022c04500220fb474640458022000400780d11d1a382c1e0804481a3032c0088001001e08bc74683c1117e03c41be812b1d5501ee03d834f1d61032e000800f0d4e032c008833d1b623a6c0688e9101de3a3415883c106e22f5c0228e731d4e3614705815507160994109907b245103be00880d11b62000400783dd03ae01fc35380cb1d3614b429582170446187c3328e0b04ca2bfa068c001001e1a9c06580111d3636c4296852b0a5e15ac2ae8301077e3a340eb80d1042e088c110861f0cca382c1328aef05b6361405e802900ba34bc0dd81a681a30efc18086a70a5a14ac5eb8b051b0a0f0c16d837b1c16191c15b40cb8a5a14ac32c863d0c3d00460088001001e032c15880ae808b15a42b5804481970044000800f0d4e14b429580cb0cca187c10f86471e3235ba065c0110002003c353852d0a56032c30f821f044618f4077897481970044000800f067a14ac297865901de032c7078da301a2075c01988810f7641dc42d82951af202f45eb82210052017419081311a41032e32c80ef0c9a0044000800f067a14ac0658bd712ea05c403c81d707c230fc43e839d107e2c2407088e3070a36341e18d8282e335c40abc121167d032e0778001001e0cf4295852f056a085c11082a5053e00a402a80cb00ba055c0e88dbd1b82346c3118131005a0c8442c880f107e201c3388239076201da0abc55d0ad606ec2b48aef14960b644a683c307462bcc1c28daf035634b2065c16500f227f40eb887d11022bbc41f907705b208e406583810786055a03ccd8900f23ad20b2cd7100f236f20abcaf315de0e1416d8d82821f03bc7078da31af200cc0eb829514622db2077c26104f63862065ceaf1b6e0e3c6c640118002003c35380c70022032c1bf82cd00160c9c32686650516097c1bb8001001e0cf419683c301de073c6ee8da11b9a37840eb838915e503be41788350a821eec06880e11d5e27f46db40e185b20682068ce0f13fa368a065c3ed002101e60908d7a80e3370425d8db88023000400786a70ad215ac00983c106fa0044022c4db077e0e82009c001001e1a9c1bb837f065a136c008c0f1001714b429591628003004406880e10cca0114038800106fe0c9c0638293058a0cf458980cb03ae01e475c81cf0d96002a000c0d101c2199403880450002004414980c70a5a14ac1b58365002503860638071008a000400880d1052615a42ae80ef06d6004c10b82cb00fa1dbc070815704f6043c57f81d706e5055e75a8e1903ae098457f410f84f6076a070c55d0ad21dbc6e38da31b7a09940ed40138ad21574070807d00261dbc6e38dbd0ea6314a070c293018e0384009c55d0ad2043c3b7801318a63b043a98eb4821f14a42b5855d13ca2c4c0dd8c4881df031c038804501a20a4c19e85290ad60dfc16280f10cb201f40878b13019620543b08c491d42413a038c04500020044068833d06c60d9c11b817100e203ba078c28b04be25d2077c3630526031c05782c907e601f4145825f17f102be1f38c3e80e303c409a80af063a216442a8f1f20fe073c0778df100fa37b413d807081e30ef40ab8de102ca073c136812101e105c60088363008a00040688529059e0b5416981710cca0ef40b28de11b1a3b341368b310d2e3c8c25884bb11c23b1a0b8c2d100220d8c11b8045015e0cf46d1833b1b9905968ae83bd1b19055e0578de11d9a073c36580ee821f0a4c06382c9117e37f47148efd039e1b2c64440e19b8e36d42de85ad1b821ee416583608197011406880af0526031c19e8da106fe0b140e788bf105e372c83f80cb13a63702065c69b0c7e1e9c363400b815e3224077861105a6002a05cc27b1b1e3722009c8bf0b5a02bc14982070b7a14a42b4855d03ae2c3c03f80130f6a3c043b687050e022c5203fc42f187d004e29481d7161e24f401980c70b7e16ec295852f0bca04d46c780c51f6e273c52688110292059402180b9002501e606382931bba0b140eb8d8f1709011600880d1052601146d88079018e3a346ec81d7162614b4295821704460b2c34d807d0c3e2bfc74d866504ca382a03cc3631bb1011600080d100f201146d888bf006a02bc19e8e8d1d5623340eb8e910bca36140908295052e20444098e9f1e3e1eec775807e808b00d400880af067a011203cc035041603440578293018e0cf4164807d1b6201e474d404586ce36c41a48ea680173abc7078d611b11000600880d10526031c19e85bb0b5a00041b183670016135c1648237008a03840658171188503862d680c70b76135c6f8810f1bd1032e0e7826d105e20dc83f907712ea16b406385bb09ae02bc294856b13c637047718137019a032c11a8c4923da41747244045808a3ba46f68e9b1dc21a5c25c826d1e4501162ae85690ede0a4c06382c90b5a16ec26b80af0a5a14ac0ab827b008a25d4325828b0cca0ef430f8693049e3bac417907f053a0b3c16980e11d9a08d4791424f84f602bc6f48de1026e01c211bc035006636820abc1711d3e376434b82711e45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14484184d7026a24ba022c6ad0aba00241b885690ede000400783c105620f74009800b018e16ec2d684d9008a015c25d8edd1dae39ec76f8e950d2a193c31182090dea1d4c4b7860880af25d42ae85690ede082c2948c41188a0afc02b8eff1de23b7c74486950c9e188c88386b10902233c6a58541050201ec0ac40578ea60342022c0c70b5a16ec26c855d0ad21dbc6de80711b8e36c43a98c448013004c0058001001e031c19e85bb0ad616b42ae804501e2136400482b107820dc44f281bb00ae25d414180cb1b8a346c6dc80710d2a01cc09540cb8ad215ac1d180cb1a7239ec74a81851c29032e29484bb18822a2c29a82bf0356352a02bc55d0ad606ec06380f10a5237046a18ed91d063be474f80330a6a06ac0b68a7f10360a0c1618e1c8013031c02280f10026002c004805700e2075c056caff042e2c4a02bc00b0026011402b8009818e16b42dd80f109b23ae4758800909760a1c602407b85ba08b202bc0c70b5a01142dd80f109b2004c0ea805680e700b409888cf11ae1d342a0907710be02ac066831b1b4602b416782830cbe2cc46b8405795ee085c58640099d7234cc6da8ebd1d6204c4016862d097600f446988d720ea201c83b844f019a034c004816700ed0116000800f01de197c52382b50ad215ac02b807307ba011445f836b1b2a38a46a78eab1b963a2c1d1818480e7015c000800f079e03bc32f83ef0b7a15a42b585ad0f6a383c1b58e7707463a341c28aaa80af00040078a7509620f3c077865f148e004c00585290f561e9c0228e0f1a6636d475e8ec1026200b40558059107a210c44588090ece01ea022c001001e03bc32f864d148e0ad435080130a5a14ac29489750cfe365484180451b4605c405e8c3f1e9610ba022c52903ae2c3c46f81a9057d004e000800f04ae004c130826300ae01cc15a804480e7004c12c82611bb1015e009825904c23764009826504c609840058001001e031c2dd852b0a5e16b402b8db11d463a7c6978e9b0066075c16e804313ca03c426c8e950c5a12ec01e8b2111ae0a8483b8029052a01746c240578026099413182610002003c6978e8d0562279474d4045a3a634ba009c0450026031c2dd85290b5a015c0398051210603c426b8e19091a09f469040738026015c70e80450416368c019800b1c42385431684bb007a234c46b907520ee1d9c0ac81d7026a034a02bc0450026368c12b8001001e14a415a9073117e385471483cf07de1e9c70785b91c4901160098dcd04da382a01ec69509761ac2009c25700160004007833d0a52004c019803d008a01cc7a4865f0022015c136826f1a5e47b474f85f5019620dc6cd8edd20ee02b409084bb0199032e29491ed067a18bc2fa8695106e20e483b874d0d6212ec1258d9080af197c00882571e9214a46fa8d7500ae235c6f8869501ee37948f680ca81ef03dc095c62d0d610046296852b0021015e09080ad006641dc02b8de5019a03de25884bb1be21a8415c883a80af206483b82e3024202b429491ed0c76347402b80f709be03346f484b108b501ce01e8072808b00f4022865f00e701cc14d8dec80e709b41388e9a808b00f412b804510c201cc065cd1d04f23762039c26d04de34ba022c03d0b7e004c12b800b0002003c2de85690ad60bec17c87d903da01cc129806101960a7c09581d7008a3772095cb091632100456c40cb9bc209bc69b4073807a0cb41bb40479bba09b4746404584de34ca01ec01304ae000400780c70b7614a42d6804501de032c023832500c2073c17c825305424894839864709b201cc75c8ec1007a3ac2039c5690ad60f041d0404781960004007804501de095c09580731a66352c1589073008e34e2039c0cb02560004007804501de004c12b856b0aba09e474682b120e63a9c0dd80731d2904ae1b88d3304f23a32065c001001e0114077801304ae002c063833d0b7616b40eb812b01960dac3239225039e351c6a18d2d1a5e09ec69f836d1e9203c469b8d1709b234e417c82e309762c82065c1d707ba03bc2de852d0a5616b43dc81a70c3e48940e78d471a86352c065879705462cc459482e31a2d073e295852f00861e6a0d3c5ad0b7a0f743dc81d7018e16ec2948649044613645878705161a399429a87971db1068677487971de104ae077825704f209f409581d70066031c1b58e731d3608240aa8f4901e236140d08e94825704ac75341a1815a015c14a843b11d904ae2d685bd07ba1ee406385bb0a523a6c07884d91d2a3a7c15f8797097633d2078c5bb0a5216b402890830916135a077c52d0a561a84321861e808b197c022827904fa3a6a068c5351dad011632f80451a7e09ec69740cb8a5241cc58785351a71011612b8001001e182c02182290a5614bc03082a50051004e009865f1b7a09ec6d84013867a00040078013008a346c13c8db0808b14ac2978043064a018415480288027095c296852b0a5208dc6d0827104de36f468d8f490cbe47b46b88db9015a048431a8215106e41dc066807100231a84854400b801600446d8400b80220004007800b17ae0fb4746800b03ae032c000800f17ae031c1f682cd00fa004411b8045002603bc19e83e101a221f2077c2590409004e19e80131b9a1fd410640458cca0c9c1bf401384ae1bc4078400b808a0f740eb800b01de032c063812b059a) (ReplayFast.packedGroup 6 0x443c920433b8fb60cec19f83470866251a1a3c33b067e0d1c3ed8d77158a07f45aa43478fbe2d4c0fe8ac2867f0cfc556834383fa2cf219fc33b0fb6468a19dcbb703e62d42196cb49198233cc0f98bad1e520cb20e4c29f081246cc1e8877f0fd61ed40e49056865b07f455a40c3818624d2194c7770e76063c20089fb1212242c47f8c330f3a1e848e88346864b05ec04042e78b2a0282164c71b0a990b0e01385eb2295015e161833f00ad0b0e80583511f190afe53c896702910af66ef90490a990ae602c865123390ade7b28fad05aa3ea2158cff305c63da2156c77f07b10aa6141865f212d097e21f844109ea009a069c0d304bd0a8e2ed877b0e2e1ed2127d18f049e377a14ec2db1f910a6e3f081b2852f14a48df429594aa2b840fb8b4e84df07f4135c1f314d5097e58b8ba2849f010c0a441b394e207cc12741b18366462c0d84187803e00540c3424f83ee297a125cc310ed9090602189e520921c3211cc69b0ee508de00b8fb2846b1664782422f882624a2116c73f248d088630a888c843f1dfc10ec5dd2281085643a8c20842730744d18f8b183e3052106c5190d861352105c5170dd5082600a821d1ff1081e23883a283eb270c46e820103ea2e92102c18312620de20f6c2af0d5244a20edc5992189075e30586d483ab07f403b41cf99da111467e41a78e221bf20d0c63b090a15e4344859108c106161e18b6682e3041c0e6416d8b2215e205dc6590d361ba43e787cd17c618ec0b681e302b236a405d85c7098247948f8416d8c7612142bc86890b2211847548da903c213020b2c5d921c9056603283cc82af177426941558b2a126a095c0270dd621ac373410f824e0b54424861082170b1c45f41018f021e0c5b2810081e303c453640f783fa07bc5de40d387b64772068c0d301a103ce0f780f183e607c44e340d383de07cc55140d194ca07f45ca40cd83f627a2065c19301fe438a05cc10b07f902be1128bca815b1fa421b408983ee2b8203fc1f513ad01ee0fb8ae880f307bc5e0407383e629ca038c2c5117d015e1a18f9a808b41440db4033a1622f42009c2e705da3f82007c6432355002e78e826b20010006000800987da02ba000c0090002003c00583c306ed002e19e8013001208dc019820d106a1eec00590ad1d5d002e19e8013001208dc019820d106a1eec005804505c237144fe8ebc808b0cf40098009046e00cc106883110ae239a019c0091b42004c022803307da01e46ee4033808a0fb4004800b1bea00cc6d08237002600040078ddd03ae015c6ba837705160f0c17d8de105c22c9a022c0091b4202bc022405782420222019c0091b420744004803300ae2c4c1f98b4080af368406382cd008b01c46ee40338012002c6d08001001e00cc6ee81d71bea0044589865f1b9a0b7414f8b26806718dc35082b9117e37f43d586c6801302b410b8033008a0024009800b0002003c2b3856900f63af402b80ef0cd608fc695828100e636246ca894505c62a1a03dc0ad042e16fc06380090016000400785670ad215ac03f80ef0cd634ac1408d9503ca04d40a4807b13bd01fe05682170066004c00580b900fe2c4a05cc0ad042e00240388dbc815b00cc02280090026002c000800f12ea0ad402b80ad00f236f2056c00b0026002402280330002003c4ba82b500ae2bfc03fc1d71b8a370403f864f0c4600f4882867080ff14a46e28dc11b72193c0289083096211cc88340578a523ae475e8eb50d2a193c3118671118e22bc01e86b107763ac2019c033008a004c000800f12ea0ad402b80ad1d71015e009803312ea088c000800f056a1d3c02280090a5a14a403f872b00ae36f46e387531b61015e3a785290a5a1cac02b81d715f62c0c38081a101723a9a03fc5ad008a00040078013006625d415a878b0016002406385bb0a5201fc0568eb5073611cc84184d91d6212ec60240ad83aa02b203fcdc51d7a01e60eb8afe80e3075c5894033806601140388217043a000400785bd0a5614bc2b4856b0b5a01e438287b906d60e8c1408241005202f406381350292280203cc033008a087c3a7852d0a521e2c3958f188067085c10e80090002003c295852f006602f4578802900ba0a3a019c0450012004c005807900fe36c47518d2f1d1a361401981d702620226171829514620c6a03fc2811d46361474d8e0b0c9e055a03cc21d043e00240058001001e14b4295852f0ace15a42b5855d00f206ec0448281005219ac1564079808a085c3a785bf018e0024009856b03ca2de403d8281021e059403c81d716fe237a03dc149138101ce6d88ea31d1a36140eb82e3160901c610b821f0e9e0114296852900e21cac3d388d080e30114000800f06f60f0c03f40579d6a3a343a98ec0808b00240058001001e16fc2b385690ad615741588371008a01c402b80ef00f619ac695828103760f9c1df807280af015c774407b856216fc2b385690ad6157432180ef045219ac0219095122e06ec17c83e700e707b40e640718aba00241b885690ede004c03883e717f501c602283710002003c1e082b10012004c005833d00e23ba46e08ef71d063be474f81550dea18941b788c51196150435a88092452128c1c08e1d15e20a046cb8d43035603ca038c001001e0fbc1e740579df21d4c74f40458002003c15880c70b7614a42d686ad008a)) (q (ReplayFast.packedGroup 6 0x166403146399772335213ec27d04c63f7231ac2611e4d18ce13c8fd08773230c64083b918fd18c651a8a3d0fc22902315cb73237230246864627947e28d43f18a3c8c4b189479782792025189613e827b1e4d188609c8bbe85630ac416b82d51eed182680082751fed181e2f98cd48c0b282c2878c7a8c031f442ffc66704a9115e17d84568bfb04f40938f728bf70be421845f9859a22fa2fbc6570dae24ea2fac0ab05ba42da2f2cf711ed63ddc7b78203106627822f0c8071655150e1c48232866f1c6c19b454188722d02248c26120310d5e24a85a88683018432f81530146027c24481970ffd083e33286a705fa0954070c87f0dd100e6258901904b218bc070862b0406083c01c902b06ae3e6c2488543207d0386317882f1072150435a874d23f21ac4070860520420f0c805834111b1170e183812a85b30b642e145cb886230fa2e1c935204116fe0288f3b120113867d885b886ab3ccc81590d10062189c1aa919b09c10a6601f8147053116e680c8439035a2ac2266c0ab108a13322dbc50d105e080a2dac26d203116a632c8287219d1686320911a8afb40e413d90188aef031c81d82cd0976421c815443b89de451a1cfc03f1be50d8e2cc836481e31cfc75f8362819b0334078438f9bb61362194c03f1b9d03360f780cc864b07bc5e141f18bba07c2103cabb040d07ee0a0828883e3145425490a5073d0656383917b15a905be65d8445198902fe0fd81ef189a15dc29a8c9f0aee02fc0fd8d03158e05741f48d190b3206540f8816f155507c6899912d12260644910416f982a05bc1d38e8c832b2aac0ae83e908721fac68c859903e244cc896817502f6065468089af0bae0ca40408d9f0d5a3a5a0f8c5290b3205be60a843b074e1e541c7415d83e228d205fcc4d0aee02fc1ac853519fe327c8c3833b155502fe2bb81fb158e14d40f8815d193e33fc68a8aab02de1dfc2c983e90a520eac7478a350afa0c9404b801d0046072c86b80bf052d15f6747846d08763f420b7c77f07d2102414f816f0c3a0f420b7c77f0bb6164c1f4816e8aef422c0fd44d3897640921a6ccc90da631b20fdccd503f62e542c383e9186d07ee2698cd5177a15dc2a781fb13fe25fc61d83a9081643840d78c2b07a6311c1a6457798a2153e1f485868a731fac63e416f853e102447890570b6e0f4430786f90e2e087c5f38ce702f605bc47a453587d22772269ccd5158e3ca45de433b8756134a081c4a90a2a040c19d45339e3a3ffc23f8ffc86671c641994325812e367419291328a57009c083891c8a4b2b9c84644dfa2aa0b3226bc01709ad0fbe05e82ca86670ccc1f744d99dea053a26bc4ab202d134e2ea81691489133632b8a1e807700ec2e5445b88b62e62106c0df0419131e3c38952834f1cf40d344b38baa249a251c0311249127e1ac8b3c893716d42e1448d8c2a43ba245c71d1c85045e2f38116890b10f458844718ae23c22230c5ed12e511762a7854c88b71d3c5c9416f82de1fea03ac0751e590cee19d814a88a33cdc02243d7894e0f5a022c193038a0112227c1932291037621f844101b9040608087d488671664392817d17d225740da8d8b08650f5e28090fc87a30f4447783d68867117c3b743f18e3a176c29485ef038e1dfc21987b50f620fc485f84508897112c014444d9832236a225c1751b2510ee5558c7b0462305221bc4f7004d10ce2f781c70efe2ce2206c51924050ff612f8c3087f3190c90b43f58da626720e1c1070ab5057e0c985ef0b3235740af81c3231906ee3a181970375020e0ca808303790fce5d7857d17510fbe1fc8c0a869317745e942078af219a4519415f832616643a1834911ca48ec869852f02be081a1f6c97f03990fae0f98bc487cf158c2bb924887cb17743bc91df0f6e1ed435b8e7524610f86157801704510f6e8d48288879b23f435c8f3e87833dac6128fe8877f108c37743bb88520c4a1dbd111084615dc0f543b1858e39bc16543ada22207321d2c58114d90e8e4d386d8874305a444e439d8dca009c5b2439b985244ba1c8c5bf03c90e3e2368fd0871716543b443858ac242ca1c1c015043202447fc4381820e23ca1bec359199d0dde1f6917c86e709647df435986b22d421b8c5970132361a1acc3591e522edc0f98cfc86df1034217436d8b321fac6a891f510f642f40eb922d068e22121b5ced1029d023e0478f5486d3085c489436780860b121b2c73f06c747ac5fb435986b22d421b0c73b18ad0d6e6d9851e86b32afc0fe8cfc86a316bc2e087b4869f0fd42ee871f1aa21af432d434d87fe406a1a4c5ef183232a20ddc5990ede06ec53083a4868f02646a243438fd62852044cb510112333a10fc3f1043d037627e8026811303740444295880e348a137c51901323b6a06ecf2903e62eda044c08901ba25fc14a41d18fb621fc56f40dd811225fc1374089811203740e883428677035c29c41d183a20372196c57503d507461f381f703fa161c57040dd955a0f9c52a858704dd02265a881fd03060224196833b14aa2ab4550892d15862a9c1a38ac512d61cbc560870307563e4413781ff03a227147ab80dd23850d1e39d85cf125a09bc0ff81c70816271486688a5035e2a644958ab909c62aca044c089167a02240fe8aac81130224135c3eb0b0d0226135826f011109ae1358a54867f) (ReplayFast.packedGroup 6 0x33742698cc4835717e42a0866b00be19d4147863915be1de43db85dd0bb601446628cdd19aa26442a688f71ab206ac0f986a5174e01341ba90cd084e3ab20d5c9910c722b7c3bc87b70bb60df42ee854d02c605a40d58c9707ce1c9c353869681af035c2a0805f19aa19d404b871281af19d438a805f13223354144828f009219f434186870f6232ec25180df01ae1a144488f471a9a303c1cd8c290fa601bc5eb830b18da17cc0a1853305a23fc2037c39b0dba187c5838c271132424419a856100dd1b7635386db0f41128e38a805f051e1a1c33e8289132219d408d80e90946146c0a1829d18da0c4437286dd0592303a389c1fd1561128e6628cd51322095c33e86830d0e493c65d8d490a163cb481790230c5a05bc0188ccf23de303c66f839b064242843c888591f7e40cc83a80e90e26128c1688c6c8f631d7439f87ba824b049463b47158a8218e468286750e2a05043c38cd48e2b017c14786750c722b7c3bc87b70bb617742a686451a0a017c12b88f7209e1c543d7cd050ef21edc2ee80e90bb6153428482ac8f430a7463647158a82335438a81430f0f07cc0fe8ba717362ac238ac473023617cc7968fbf204601643f74675896a1502269cd590eaa40dc2698f5c825f04bc78e44a39fde128c7f8449189223c32310c28f00bd04a60948ffe88f30b7423c8202824b18840928f6a8c6b153438686388c6717cc8164579944633540ff8b408aab17cc808453f805e1fcc2aa449184063caa02fc05f1fca401c248826489ab196421d9034853b0a7492c426d80863752097c12f1ea5059e7e68fdf02ce3e9202fc05f04cb10e45fc4167805e3c6a031d0a11f7d017e02f8fcd0f7210e41318265008618cc3b5905b13ca18f402f8fcd1fbe38447078541181e264466f88bd0f2247b46678fe31fb238f438a8f8302ce2ac403180990f620d1c0b787a111ed018e607873f0e1e018c1ce867b225d0996136805f80be1e1c130c26504c2404a02fc2630f5e010c02f82610c661dac2a090150a7e10e482d8c0f0e7e22f48f68d59198a13543d083570fa114fe4f28675087212d666a826783fe288a02fc2630f5e010c02f86330ed610e47a9900320b6303c45e91ed1ffa12ec1338357225e1e846624267a0063d4c7fe84bb09aa331202fd00304c61ebc4f2905b008618cc3b5805f0c6a21ec66a405f8872017a06cc75d0eca099a02fce590006303c39f88bd00c647b42ca849509123ff47ff8579096a017c662899121be03640c8853e8c6710e41ae425b84b63eb2133d0d500c5098e13386328017002c13282631e5d1eee2a68c0e8f733f7413d8fd08f63051c06f887b1fb6117c2f98719198518ce7e686331e1d19d608d82b302823fac14e8f6d0cea184231ac1470be63ffa133c6351e3a099c7fb463584c618d2136cfcd1f4a09b47e847af84b63eb41308fb484b7096c12c8ff6823f047c7a281251e051dae3b5854c8f571efc64347a98b22165484147a18b6244623cec1ff19a91e6e0f281cc8f33289451487e114411e5e214800686bb2b7c1ae86388f2b01ac3ff462990fe35ba302c7c1014f1dc42ca80a688ff1cfc89e435f8c0a31ca12ec25d12e23f4212ec47f04ba0d7c7da447f9e1a096c79342f389524832178c2f308fd09d617882752026096c7e0447f89063caa179c47d08fe3cba13bcf451ece3dd41748f6484eb475c178427384e63f04786827f1f6909ce13b827304ea3cba13bd01304ee3c9a08fc11f025e3c1a176c2ed205e0bcc7af42eb9f863d9417a8fba85d319443148671165e48220b6c52902d90b9617482eb1fc20b947f942e99fda407c1748fd68973158c23642f19fba3e9413a8fd085d70bc41758fc885e712dc81342ed9d3a12e425a8f588027004c7f08fc905da3d9a009c2f300260ba47bb42f39fe60bcc7b4478d86020402134d0011fee10c413483071f9905960b284d48db3264436c4787a00209a47fb413b82763c72094c1291ed51e0e7a9877b823e3daa113c2270a991dce5b18b5f0fc22d5a3b5c71f1ba9089e08583b1044d1d9e35382c88eb31d942bc47538dca009c18091648e7b1cf40714165a10e0594841474d876e0732002c6d700091cf601f82888e6710e456f472d813a07d2395c6590cc21dc22abc0430aae1c345838dd48aaf010c2ab85a9092e2c1c44c47199fb612d47ec470f98da2fe418a8a22835733140d58ab08e173fc41688fda8cdb1a1c14390870a46288c36b866c85a73fac169900c8e1310e460747078c7a23aa382c7590e1906ae0d58d588e0740947b88d7b1fb11c0628590228df30acc8b446f5817a078c08c42d590fe136a08ad11102290a7614e8f6905a23d9a14ec2d505391bbe78382d51e291b5e09e81311eb517f62fe8f2d025a3c1a36ac28b0cca485a194c32905211b3e0218b1a8d9742c42ee854d0f6e39bc88c46b58bba46b22deca41147e1f7c51a45698ad216f43e846b3941a283c3f18a088d63105c3eb42ef85de3212212c4251bdd115e05e84568d5721ec85840018002358a0d5c6a5035619ca352cf971e9a12ec7c9469795be23f431c468b817a0bfc0ac467f86ba2b7a339cf031e6212ec79540059e0604dc002466d9e063cc479584bb198919ae16588be8caf158427e4655947228dc52146538e3630c43b885610cd518ee6418c7b0fc63212031c0a3014e))) (q (q (ReplayFast.packedGroup 6 0x30fc02c82cb042e3de407d85e9206a120c2708cba81f740ec81c8623200e095c81e82d70c9e0c6463688590476203c7568670809307940188c3f059640640248031187e401c7628ec3007226445fc827b04f240e4799865f0c7a1a34030834102a612246cf819b01f507961638c3e806310e401840e98cbe2352018c54100723354126803101d21cfc0f2828305d9079612680e90e7e00e40f2866b0c5244f20f2c0e9049a00e40f2862908fd07962a080e9049a3354119803903ca1bc41138a81033e042a113c0390a8208cc66a824d006203a4024822703cb2fe43eb81e518da0ac4033814105a10796214810a81d300c412680390c7233742a68d050ef21edc2ee85db00a2331428481e50506134c07482ac83cb00c431c854d049a1de43db85db0a1216b401c83991a0a17b44c8823317f20d7471e816103ca19ac314809d0d2e3a4c17c84b883cb191c54b8d9f00c208d2018c24d0a82335401c803108fe06a41db810b83e62e9a018c2db04ae17e4085824d0a8208cc08d80390c72153468287790f6e16bc2ee85db0c8a0794332820f091e06a402a80611afe0edc827803083cb18e43bc839919aa027434b8e9305f2199c12a806703e607945d342db8216093401c862908fe00e4085824d0c522fe41ae809d0d2e09cc17c866710c109362a08cd504662b7c0f98ba705b615041198cd515be303c2a68d4d0e3a333c64b81690072341412682dd0d9638f485886a519890b760f98ba71cde0b6e7b08712849b07cc5d38991021607f43c38ab105f6019c0af8f6104990b663148dd285a327b411a42c9824a288a15cc66505fa220a158c2b1078109fe32f86670f820f54194422780720bf408583070cca2fe44c882270ed6303c36d81010aae18f411a422780720bf408587070c722b7c31a8e75044d099e5c384770c620c541e042358c4a40047fb827f1e3908ce21c8674840f259c13941dd970e11dc31883150c123eb20eac40709b506968b78d6e808f081c0238e5880ef07340d2853e8063075419088591e3e201c24881cd034a01dc018802f1f7907567d68f1d1ffa1fbc7fe8481200106ae3778f1c825317f40948f1c835321fc20241738cbe27b4036879482cf1994314888282cb430c053413d85ea1eaa087d0ed039903ee31e87fe81b348543b840c98e961d22055c0d90469027656f806f9e2e18e202fd0c30f82095201cc43900de3f9481d805f04ae00e481c86510c46401c04e8f63187e0b3416582170156325c80c81350642288c42c8097101e2ac41d9867081573b147618f33026200b419082b910b211cc8688483107e420c84390350f86176425e82d8813b027403780392072401c7f2805f04ae07747bc81410af1027601c862080b712c42bb4059a00e40ec0878ff4807301bc803805f013a15047f2825719aa00e47b18c3f059a0a1c7998059026200b41908859100e075201cc6871976401c7f2903b04ae016c01c8f79050e406479980ab05660b245eb8143207a40d416e86950a0e17da055c059200e3fd416885f5063231b481e8859061620fc2a19020813b01bc7f2805f04ae401c04e8f63187e0b3416582871e6604c42fa903d0cb202ac42c8c8b062e40d416d843b1ef102ae03790071fca02747b1805f04ae30fc16682871e6600b409880590bc2406204ec06f00be401c7f2903b00b63de401c8049050e18f4799901900b2264466e809d05660b243428bd7207a16e489982dd02e603ec636409da00e095c7fa82d1187e0c6410b8859192e20fc1d58232807340ec7f2900700b63de412b8fc7187e0b1c04e8f33007233c204ec62f005e17d4850903d027a135202dc25700b60b6c04e8fc7050e3ccc80c810f024e3fd418f8859107e02ac119903d07121be41809020813b0b6c317831910b2215c78f883f115e483c10188e31e6640ac8fc84b108bd01be21c809d0e9e03247ef8fcd00be095c03785f91ea205947ee8b690c4606aa0b2c0c900de3d442fc866b013a3f7c2a0805f0d0e059419a8cc480df03247ef854100be095c037837519aa3f4431a828b0352059c0a0826683530b2472e80971f0606a455843758c4201be04e80c91fbe017c037803f0cea051c45f80df06e901be064854100de12d40a186071fb50dd666291150e3101be02f809d01923f7c144804913221a0c33e825702ce02dc15980e90d0a1ad40378c0e8357216442b880f115e19dc3388473066a47e20b3cfcd1f923d9c14e909b0c21027621c81ab02ce03247ef805f15be18e43bc854d0f6e17742ed8cc506fa19147ec871902de051c04e84e682cf059c0d54335896212ec8438fd882cf0324787854100be095c56f86390f5e1e740b342c9816e0acc83840d79e9610d2064c4390a82017c06b85f9035603241438cd505920cd46a685dd245e0902164c2870c6a33541648335981e1cfc176cfc50e250b26662871d1a9a333c0288c9702d207fc3528a23012e060a064c0d7035617e4335854100be03241478165932219f434186870f3a288c35a8c0f22ca0e6c1808e610a2a0592064c0d70356150402f80c9051e33144c885f90cd619f43418687210e0bb4339851b09ba0b246078e7107350b264c8854d0e3a1d9c1648ccf0d2605bc7fe84cd2051032666285f9144603247a9866d051d06ae2fc805f15be18e43bc87b70bba176c02881ab050e) (ReplayFast.packedGroup 6 0x3f647de82e92049083e1078f52825b414c0e640e7887e110421b403b825a3d12009c439007615a42f68013005a039c15a806f14ea0f3c2ee8421025d039e01d802d002601bc07380bd05fe28143c2912f0221039e01d802d00261a8406e822701ce18e48978781246d039e06e80e6844f00ec113824d88fe18e2113c03b2262081633f820384ea2fe2058c6a10161048e7b581231ffd07b604b81cc807710e401d40f794b603dc14d8ac6825f1a840f6403b807600b400986a115be303c4c8812e825b3d4c0968f5a826f03ec363412f81f604da02dc12f044e016a09fc2751f9a3eb41749000826b04d43bd41378ca61c3201dc02d002600ec15a88be807710e401d41219f5a083c7b58ffd006a080c29e8f7c81eb04dc0908f72807708cc016863700261a8456f8c0f117e1b0c22f825b01ea1a1c33e8097012200ec28d8145027d00ee33e8687181e47bc3a7802d0c6e097c6188bdd0e361df466286f30eda1ed42b085af09ea33541028ceb199e3e541a990232066111401d40f584b608cc607802d117e1b0c22f801305762b7c31b8bf901ea48ac1268261092a146c0a2868d0e82197427e85af0b7617043da87652176476c51d8b4084c300e425b8cc484b708cc607802d117e1b0c22f8c551446096401c8fbf1ffe40c47ed847920450966662850f19a909367a98f5104b23d3a05bc0b71e8108ce21c825d05122fe2112cc0f0d421b240cd8991209907b63bf81ec826708940998fff0dae3cb2099c133026e3c72113c135025d08967a986d71e0504fe06e877d0e3630c43da876d0b5e195a087c9691861004e21c801280b3010c06c4013802604fc02bc47f181d004e09f802d0026190c02b805900861c3438f90490d72264432940e58086075485e822480b3015c005828f17f1002e00580e51f99015e09f9131002600b402c88bf0d86015c1438687044e08cc28d8109020e31b4172810f085508ce009813f117e015c1438687044e00b41608150844f00b436182c10a4607960028a2280af00b445f86b90026016409f8643044e0794021805720b6051490a871f04be092a113c02d117e1ae43618059027e004c32181e50086416c6f98c5507fa076a107cffd096e3ffa0e7c51b1eb23d6c67481ce83cb098c5fc41d5a17a463a09fc4390e6600b445f81118c722644018400180023962072c00b01c9039e01888be81cb09f478740e384c21ee2002c0051e3a3d4c0998ffe81633cfc89e405b82723c0a009c439002601c402d81fb00b1004e21c80b1002644bc3c0802d0d3a44c4038805b00b2038c265825f246d038e39f836506c62fdc2ca8821001d004e0588071005a038c09f80130986132c072829d05ca02cc20c846e81cb00b40b9863a802702c4071813f00e2004c31d829d05ca02cc20c86ae802702c4071813f00e200b486e8013016636a4012803101c9004e05880e3027e016c14e8a0b024a0a2c14e82570025038e05885690bda01c401680590c7202cc78b877911fa15cc07186b70d7a134489d91d503c20442071c07100b2016c0718cf10519038e0168637016218e447e807100b202cc07386b9238e038a0dfce810ae6158c8e0413f882e0c3a09dc13f0275004e62a835f002502c621c80b1181e069601681738d8622fa058c05b00e20164059873c8027004c7ed8ff120623dcc34c8387016224da037c7d700dd03ae1ad81730b5e1704075419b8e2211720b9c6c902631a7c1ad4127a09a039a08ec4cb01e1016e21c805a81f718fc7c340d7953607f459340778e36196a02dcbf900e20164059802d01ea097413a8637007e015c14c825f0282162c6f9849700b6303c4a88029032246541cd884680b701240164059853a0c44636405780ba15b43d0404984ea097414c803919aa30fc511850f0d86331201ec25b1f9900e67ff83731fb500c635f83cc805f1c6c87f402d807200c4024802f200e00f412b82811e66015c17e86f91ec604c4190885910ae201c30180591ef200b461f81d50b9501660d482b8805b00b48038131023a3df4239805a80af10e4018802f007200f41419039207a193c81d86950092188c803901905023ccc12b899119aa263c4c680591ef20bec03380bd18da0b8481083c3201601dc10d8219042e0acc0148c971ec60d1402b8131207e056c511832110b228ac2dc86f3037e236c39840778a822bc420d810a80b326344c78991050640e481e864f05023ccc12b900705c6049c1aa8c6d063e192411f885914561bcc155403d80720124017803100b2069401c802f009200c402c9007207a00f403b8f7905f62eec5f082e1080e408203bd00705c605ca01ec03900620124803803d1ef23d242be403d806200bc02480392076016481e807705663d8c803803d0d5640aa03bd007122e41cc7bc902b007a3d8c05b8a970c1a035a01ec62d05c6048401e8bd5063901668038ec51d862fe461f829f00b215f2017c43901f6095c0188fc72076401c0248039005e199417e8883041e06a41db805500c23de4799812700ed00be01885411f8e40ec8038c3f059a03ec12b862f009240f466a829f18da0b8c7bc81ff2142288c01781411e6503ee018843901f505ce2fd8be081f703ec7e3416785fa059a07dcbf90b6a401a024c4390091016631e817314a501260188ff50072012412b81e505060a0481c8f332032)) (q (ReplayFast.packedGroup 6 0x7ac0f8809b093a12842c7805083e333a46768cf70a0233e20f5c70b1ffd04860a5829d0122026c53a82b519a217743548f3b202d03be07a843d0e4d005e009802d000a1de4007843918da000436f8017020e07b40a8401781ce052c14e809114ea03bc0f84001801e00b4009869b02421bac32c824f000a1de4009802d0d36003c09086eb0cc21f4c32c843918da000414e8145051d00063bc869b14ea0ad42ee84bf055e1ed410780171ad200048244121801e10e40088c6d000a00b400986df0a2a13bc28b829d1d0229d4145408583d6073201cc9912095004608d800f000a095c01680130d361d3c8478011007201c413e86eb0cb20a34042809b02e6048405e84230231048632692330242089c13b8b3f1fba3d448f08fda84fb00e40388011000a423c3bc878b0bda00b4009869b0dbe439c14c84f117ae0f0c1e486c30d7e069c14b89211d5209f214cc0e70e360d441c284f680730044002800f0ef200b4009869b00721bac32c814d0532177436187b50e3e46dc15e42998d361bac32c908f0ef217b40a880850fca1c342ae87ad1aca41ac0f08118807300b43218011000a004c34d86df007208642ee8349087a00ba10cd0e70dbe190c39f878b0d364484843821904fa1c6c49082790672376a13ec9a7135226844d784450e0100e6073814b0e360a1c3864011801e00b4009869b007200443758659049f0a3404d81730a35004601c8439000a004c36f84ed09de00440a44233867e0732008c09700e20014145802d211e004410785b30f5a42443cd4039800a003c3bc802d00261a6c01c80270dd6185432c81cf0bba1b0c3da871f046500e60168643000a1cfc21c80130d361b7c28a90e709de45fc53a9121210e0a7410c91ef12321c6c13c8c6718b631a46358b1d088a05a42168f92801f10e40028013005a1b94370800f1446093c28f803900760c2c01b424f8dc21b9434d86bd02561b0c372802706160c0408f807100860f946ef400f8026001437280270dc21de4016800f049e1f4c3a28265a09622fa127c30b0299003e00980050dc21b94016869b049e01c4180812b0d7a3554007424f8026001437280270dc200b432180370616099489083e5049d09963618d5684c31a6c32c8bcf0dd613cc0aa424185160a2432c8e86824304847a9423384824732107c5ed1269073e116851a82e303ec362412d8e7e0e2a01cc071060600ea01bc69b0c8604aa002c439181e04b40028733007200b4009869b01f60a3c145870d04ca025c042809b01221eb43d2871d0e3e420c1208cd103b61b0c33087710aba157c1198cc5041e00dc1e98c6d02e20a7201bc6170236095c16786e30636073c42a88570c0600dc3fd8d64806f1c0c25b80371ee508ce21c8c0f005a04b401c828f05161ccc386871f04821b0c009869b0f5a03ec0ed80050122334404d81450a360a743718c6c825b10e4119802d002608e4002869b0cb21b9c08480390e6618dc1308097050e01c41808225021a0a8430e812d23510986119802d0026001434d86591ce21b9a119cc0f005a004c11c80050d36196437381090e6600e41198147117e0aec18682610ae61d741a8919084c31ccc607802d00261a6c32c8239000a1b9c084830d01ce18dc017871b0b5e1db42b091908467303c14482c103360432002c733007200b4009869b000a08e4374866104660984147427b8266098614587711f8a010c2ca9112846700b40098005047200e41458261005a004c002823900721ccc147828b00861a6c374866107aa08cc85e824119a21b0c14e85230076282a119c013005a001411c8733007210e41328c0e800b10e43998039005a004c34d8c0f144609ec181823300e2190c002805d00860a1c38687ad03b619843b88fc505cd001634d800509de465c3738521098a19642ca846a846709ec607802d117e1b0c678802d117e0b04119427b9446303c399802d00261a6c13d811f007609f435f86c318aa3afc28f86e31322221a13eca2304f6047c3998039005a004c60780fb04fa0a2c386871f048109f632c86870b520894038427b981e1ccc01c802d00261a6c07d82650cb21a1c45f86c30582148c14480e724961664125c71b049509960ea828a83b7303c4c8802e821b26445ee40f59202055c890409f8f4a250201cc439007101266028c1118023aa42228226807300e407a8013005a303c5fc80490c86027c005804304520ad4072409f805a12bc3218c0f0d3608e432c86e7021204342778a230266416c021809f03b62644618404997f2303c34d827504ba08e432c805d06061b9c0388109009100e601c826481c71c743c94039807203d4009802d04ea002c3218043045608a415a829d04f642f407182ee84f742f460742798efa1bf48254269804e146c618838a807300e407a802d00261a6c31b82390cb22f3c3738c390a2e35fc36280e704c716bc0174261879e0a74177410f821e1da44b4871a807310e401c4123824a27ca01cc0f5005a303c5fc803904ea190c85e822a8073288c009802d007212bc08f8357007500e601680130d3619643738bcf20b2288c5fc825d18aa096401c40f5805a004c6b9847704ea190c315822b1e722b7a01bc0371efa12dc7f8850d1fb500ee01d80f50245096e160828a827f04fc7a9422b84ea002c021822a81c7038c13442279eb2) (ReplayFast.packedGroup 6 0x421c802d009212bc1028069009600b4002843900020124847873f00261a6c32c8bcf0b2a001c37580170166056403e90da800f001421c804b21f2001a025c02d0872000402484af0096080a034c439000200b402484af0405012e016800508720004024908f0ef2004c31b80690176050418582610f26012c05140bb805a004c00284390002012403480e7179e196431b869b01761bac1318d7e8177012401680130cb218dc00084af0872001487c8af504ba02a61a381cc80d312bc0a3806904ba43e457a40a3a3ca313a04ac5b30f3501a634d865904162f3a024c0050ef2000421c802d00261a6c02480690cfe2fe413a800b0c86010c11582291e761b0c15a8051012a02dc8cb805d1be6028c2cb925709310256511803b053a147c3728c6c80d301240008439000a004c016908f02e601a424d9197016e1cfc3a7808d0e1e04fc04a805d00b10256099800b13e5023605b873f0d3619645e7807d0dd6165427990db0176055434581e300e222dc2ab4069805a004c0028173211e1cfc02480690c16190c31f91eb00e20d442b08ebf060245c2034c02d02e6012421c8069011a001439f8001005a004c34d851f1d7e1b7c08787690e3e08aa034c013005a0014000873f009210e434d8659179e01a4073871b06a2001c6c091010dd501a6009802d000a00040b99121009210e428f8c550dca047c503829d056a09744f74049800a000421c8013005a012404a867f17f209d40058643008608a415a8069016e093c6364095809200b40098005087200040b98069016e025439f80a900ba016410140a98092054204ac49b211e1cfc2f6869b0c6e19645e780a90dd61654083807d02a20d1c049809523fe24d41e18461022902568648fcb20c501a60a68049800210e4002802d0026012433f8bf904ea002c3218043028a08a436182b5053a31b4372830d0852146c04c81cc8093001401680130d3605cc02480b709de1bac04a851a809300b4009800508721cfc024912123d616641194049805a004c002800100d2073c0168013000a0004034869b0d7e03bc36f8517029204b4016923323de1d3c00082b504ea0122096c005000200b4009869b00e20a7448c855681df1b941ce871104d101a65348bce800300b400084390c7201a407780130d36096c09b40ef805a001400084390c7201a4077811d1446004c34d86370cb2248c34382bb01e20484636851103d50486372830b025503c60168637087218e400280e7053a45943cb8c6c81df01a421c80010c7200b4009869b01de037c09b40ef82e218e205ec69b1cb6037c49140958cb208b2034c0050872000431c873f012a02f403480ef04f6288a077c001087201a400286390e7e03bc1468097075903be05e8001087200b40098005012a02dc63683cf049d01a60168013000a025405b8439000218e439f85ed0d3618dc32c807d0d0e1bac03486d90c3a1e048b280ef01e201c43458759030903c60778439017a0a1c0998a2281df001401684390026196434d8095016e1bac08380ef03da0a22077c2871ce102de37280b6817b02540028439000218e401680130d3613bc01380b70dd6182c30a86590d8e48e438240b78dc20c2c181803700e1025604a803b087202dc51140958872000431c802d00261a6c09b80b7005a001400084390c7203c425f84c90e7e004c34d86c1012a31b414e80bd0db2148437585950e5502f62968781041e1f4a04ac0b7000a000421c86390e7e004c3728095061a1484214914303e902de21c80050292025c3a64011893a0bc465d4001800a10e401680130002004432c86df0dc22dac636829d051e05046e14011834a004204ac6e5004e1e32008c095000202f421c8011016e31b45118cf1005a2dac09d81ea816f00b4000809516d610e43d04095817a00b4009869b087200143bc8001012a03bc1468cf1005a000414680b7087200143cb830c816f0aec05b40ef8026001437280bd005a1a6c21c87790002025400880a9057603bc185908f037e1f4a077c257061a10a40778a230e5a04a2077d24f0a0a3f6c8118fbf1ee616dc7f840bd805a004c34d80bd00022dac21c80050ef2025463681fb053902f60098005005a1a6c21c8779000202541208013000a004421c90f9211e0c2c0f6814e812b463c00785dd0f6a26443934011805a00042658439000a004c008851f232e1b9400bcb6b0f41004601680130d360004265800f028e0a22007d17f231d000600284390026003c0008011002e1b7c3308094802f005c0388013001e004400080ef17ae02f421c8005005a288c01c81330e8a444472941158f5a09e2077c011000210e40464017802200040078005087200b4009869b0c86005c0138f3f012b0454046c03b1445005e0168643002200143bc80130d361b7c00b85dd0d8612a43da80ef02ad005e01680110002003c21c8a7518da288c12c81ea802300040028779087217b40168013002201c40b9851f232e148c36f84ed002e288c08f8c55012a023409087b50c7e0c9c89085c7007218743fd412194461eb409a875119b9005e8478687025a1eb4193820e802310e461f8001001e10e401680130d860ad48cb87a08003004c000802d00220902000c001001e10e463680050ef200b4009869b002e1bac32c86630242089c5eb824f8c0e07aa113c6c3056a)))) (q (q (q (ReplayFast.packedGroup 6 0x47c01bc1290062132c075401780020a1401680070d0e288c00b811e805f10e40008285005a18dc32f80070d36012c4c88adf181e288c125802f0252177475f401782d604a2006c0390e19001e0168007006e12bc000800d16d6005c02e82b1018231b45f0863b226e011c103405d801a00b40038037095e000434d86650dd62184128801f0042040c03b8273014a2fe402e8212814b1a6c0b88665000901de34d863700ee02f200bc037005a00345b58001123a00f400b40478cbe18dc4f68a530d1a01ac3a18595008d00360168007006e12bc006808d014a037405b8dd30c7102de00080a5005a12bc358912f0e7e2fe405b827300c200fc06c40b78cbe18dc33d868c814b00b4257808d00020c1c05284350c710296000802d0d3603ec025408d8bda00046d68779073202342b48425226223f45fc867f0ac609cc0308e68811b1de46d68001005a1a6c183804b0fa645b45fc874b08c609ca006c8bf0e1200dc01682bb01be001c257800101de037418980f1011a103c20a800d014a11dc3b98273028e02dc02980f6814b00b407886b90d7e30c4052408d97f2335413981470be60232052c0db005a12bc1a18fc5001a043c1398061028e4854052876901c61262087cc15150607f457f40f18d721afc04280e881df00b435c86bf006e036c00384af0002199418386e700ee03bc21a8ade81df0004332802d0d721afc077899117f2221c1398061242903be1a190bd039101de3328d7300ee2f3a064c1c7039902ee2fd8070810b197c3468595049500de01b8007000210e404280bb049a030606488fc817710e40038bf9181e2b7c0168085006e31b415886a101ba000407d80a9186208d47e289671e7a0732042c02d000200dc21c808500de0be403880dd000e22fc0888bf900aa1cfc124865f00b208d2042c439000e2fe46078adf006e0374000802d01f602a438682350e3e09b403886a105f2001461887c10ee2159404240b7811a13ec0f840a981f6037432f868d0b2a092c051c6b9117d027e35082b50c860f82046cfff1f7e09c481640378002001c0b38665005a1a6c0388643011a00dc04f804b15be303c4c885dd005d027e33286eb10c2462201bc16700e2190c34d91f1224200dc3328a8104a2256c197801523fd00de32186650d360c1c025803715be01dc5e780959322001203bc5171afe165407385af00ed02360008007005a1a6c21a805d8cca418418389f88073027c3b84035806a3d62005cf591f7a40940058ffc806b40a49058fee801700d48cf40078072001c00584390499015607d839a8073002c00380dd000200b43bc88fd00623a4c333843900720076636825505620074502403988720004005800711fa3c5c17c83bb039a025c44240078016000401680070cca1a6c01c863901f647c436380df00961bac28a84a9029613dc142910a8097199437285c28073199434d8431060e104c375832b003e008403081030d8a396c1fc400f80420caa003c02d0d360004332800b0872012c37587790bda01744c8800716d60b5435f82b500723cfc29687d3011a1eb449a84ed10fe052c030832a800f002c3bc802d0d3622fc35f88f9001610e4025805d18da00b434d80010cca046c36180390546001c0078793134a0234009819f039a025c8bc8e2280270adc332825706561b5402a80611d0211cc009408d8d3619943758351184e35fc1cb8e810da9001e003807080d305bc667405d8016012c0008665005a1a6c84780fb00ba0b541e18049004221fc12a405d805a03ec34d80010cca002c02586eb21ce1e2c02e861d087a039c48c8515134a0e8c4d484451341017601680fb0d360004332800b08721cfc3bc83990e3600bc86c809480971de40008665005a1a6c37282fd060e04ac31f91b30f69004e3f781aa80171c2401680010016247401e801316d6005e158843918d9004e01680010016247401e843915be31b41588013002e2814354865f0cce075c3bf80c10bba25043b84013805a0004005891d007a10e463682b1056a1afc36186a115be095c245805d05d6004c30a9199013648cc02585e480bb1a8435f8c31056a0f0c02486150cbe09143e091990e1a1dc4048871f0aca0f24152802903060582025c04b200a04f47fd404b85c60b7c80f404998621c6c13c403d8d3619942ac82210c3d002e00588be802f303c56f801700e203ec112401781ba066c826864305060a0430f877d02961a7c2df91092216354a005c001047e08f4016800b002e03746cf843915be303c35f877d20960ce40d3401780160004016869b060e10d456f8c0f132200b435f82bb000208fc8d9802e8017000411f802d001601c435082fd05f203742188adf181e004e00282850291002e000800785020522002c71b0e1900060058013000e00b4491869b0cb218dc00b800108722fe431c8005009212bc08e82bb007a03c4090870e8093004c0168001179e1a6c0038e5b0cb218dc21c8017144618e40028049016e1bac27786d9095218740469164809300ec24a811e802f005c005c0050872001c31c873f00022fe401680130d3609d400583cf00b2008402e829d18da1b842ab4017802600b40008bcf0d36001c72d8519087202f432c80050c72005c3758469070218dc054851902a1005e32c86370d361b9405b8753004e052c2ab8070800f) (ReplayFast.packedGroup 6 0x264402a40138d36457476d86c6801f00041418005005a0754898869b0cca4574375834904310036000800500ce001c141805f0e1a10e40168c0f18da1c7c006800f04862aac6708ab1192e0ffc1d4900c801f2644141870d181e1eb43d2805f04aa1c6c3a1869f0ee203244a0400d805a0004141870d0872303c3d681d50236001c002800f0cce090c3b8842b0b2a041c0f08151001a12fc28d400f80020a0c0168007001e2644607871f0e221c740ea8257000a019c12a871b2096413487d86a1120201a40094017842e1b1a007c69b1001001e0028001005a0bec1848305047e003c0038285050201c4218878f007e254404e87d70e1a303c4c887110f4a1eb4825904d0169001e002800106120c14003809d00020014003800f05f600b400b829100e21a1c0b58a230a223cb409c8ffe802f0004141870d000a0c2418287d7000e003c11f802d181e264438e81d50e22413402e81e4800f00040038004801f000400282fb002a04240138305005a003c08086431c4d003e0008005001e001c56f401582820a04038400f8002001418283090fae001c0078c0e802700d47fe400f8002001418283090fae001c0848027047e08ec17d802d01f61df4007870d0e221c7c1e8400f820a042411d830505f60aa4343807102862aac66a8ce1174e440c200901c800f0c1421a4005800a003c01780010026259c00a800710fe00aa003c001001e00bc00988610cce01844f68967000e059200ac001001e00bc00988610cca259c0028007005a44dc00a83b9042a1954158831516d61e0a00ac8610cce01844f6805f014d004e00280a9005a0004017800f000a004c21c805680270a041428012800b00040078061005e001c0168005002a21844f686650182099c04f81dc802b00140178001005a005406e843915be1de401888fd1d26199c00e4015801e00041408285005e00b4009c69b0cca038436a40058002003c030802f000e00b4002886110c627b430b80bc800b00040078285005a001c017801301ba03ec00a800518da0ac43508b6b186200ec3b8855d0b2a011a002c001001e0184017828500be0a04003800504fe0ca487d8254800b003c000802f050a00b40038013002a037407d828100e200ec350800518620f52009c061050a017c38682810d36199436a871b21f6006c050400f802e00dc0078013005e000431d862b0c720b641584037801e004c0178007000200b43328a81006e35cc85c86270c7202942098212806f00bc00780010cca09440108a81005a1a6c00986eb0dd200e407d88fa801f004c0178007005a003c5b58037056200f409286b2807b00bc016800f16d600dc1588013000e00f404a8a0a807b00bc016800f16d600dc158801305dd00de016800f0026001c34d80170c4e04a426580771cb60a4200bc013087200e200ac0070079004e0168007005e005c009800101d200dc08f8015014a2a0423b8a2d17f100de5118631145a1d22009c00f000e005400982c8802b00bc0168b6b002e001c06e82b1170e00dc5054013805e00b40078b6b002e001c000869b0cca1bac3748a2d1f161de41cc832b002600545c784cb05e50056160829080270cac03680150d36199437487cf0a3a3a04141807d090e06840948a0b0026269201ec4391445005e0178007000200b421c8017011a24746368a23007a047c5b582b0811b423c06087490ef21a6c33286eb072e094407d81a70042248200bc0170872001c0948a22802f10e40078017000e00b42658a67087a19042458792801f10e4003811f1445001688585230a421adc25f84fd0cca1ba4002908f0826003a02ec8e114cd011e29185210bba1b0c2f5812e805f017421c8639005e00b4023808d095e017421c8bf9009609ca046c05d087218e4003805d0872288c08f8047009700040168adf011a190c4ed86b900960442023c05d008e02a621c863880ef190c16086cc808f000403b8281047e0174003802d08722b7c0548071016e037447e8745008d02de56f869b00962644307804681530bf417c8f1680ef0174003802d00ee2b7c5118129023e132c28f86e501ba00c4075407780ba001c6d681250c61017605d8001000e00bc02e8077016e02a460740b7816e01843eb873f05f201640388fc521bd02ee0008007005e017403b80610176437c86187c104a502ee0168001000e00bc02e8077017602dc06e80710d4202f607d80051862181205dc043217a37fa05bc06105fa0ed486190df0d9e01c2054c00100ee018402e802f000e45cc12986671f8a016486f80ba814b047c257827280ef0174017802d014a047c257827300ed0296017805d000e08d44f94095823a04a203bc05d000e048a02ec02f00021c34016823f0872017406e8055181e1c44132405d81f61a6c0258095181d011e82581268073001c0168c0f144604a408e811e805f00b401780010cbe211c31b8039008e03741cd8c0f01e230fa023c65f108e18dc34d804b132202146074039805a00bc000865f108e18dc00391730b56054c01080390736017409480470b790176000802d0c6e197c017884722e616ac01080390736054c003805d0b7a047c26581310d8901768b980478072197c0548846807316ac010865f108e18dc34685950d3601f45f18c310add00be21c8001050a001c016802f01ba005c56f8a230c72)) (q (ReplayFast.packedGroup 6 0x329c0448361198d00fe0ff800b083e01340328a23038e01dc026800b0b32064c7b0804b0ab63c840e180ff007e03b41fd8aab19c20f4c0058193038a01343f891c5069a1cec3e38fe7121a225c03d85510af617c482184e915ae1494663407b8e7601341a6800b032607148e285cf0926440c04c852518da08c45fa8be522d62ff203bc1ff00eb002c0268a2300e71664437841f0a5501c68698a2480df27145088013142d01a664980131949018e3af90d48097064c0e285ef009630640af404d9e52002a021c0431de500fe2f78a79072211b201ece3d216201347c440158e8243a2005c1fd03fe27240fe8ab103fa25fc0378069007a106405690dd001606bc01f8aab159e2b446478c64801725fc0378069007a1064056819921ba1e142f78015038e0d2c79290e109f215942b5800b06b2060c397816900c63e445558f9f07123e12005c5d90d46002c8da403f807e2ada037c069154900f60fe8ab104d601bc205897f035e43840fe83d315a62aac5688a9b007a2af43ef904080df07f42a787ed0fb625fc03783590b22071c20581af21c231648d081e9033a03e4544802701a62b4c06b8abd219a46a41b08ff9156e17648de406f8af601a43ed8aa515a645ac568406983fa16945584067a10e137a032c52b1235018e298819480c3019437a405f8b2a103202ec00906f5016e004837e80b300241bc4057899e168202ac08102fd01463f5834e8097065c2264041808206c2024c7410919011e2638bdd0edd00fe2818abc807b2b4c1ff8a9a80031f6c00040079eaa00a2002c7770fbe3c844bf83fb000e00340ff89091686001424f403b997a141c665403981220822003c007144900de5cf81ef155100d6017803187c62b92017c1f314dd00b62bd89f0804b4204044401d937e08040fe89ca8037006c0398a5c803707f403d40178a4e174c3fb4015820e0cb41c040138e720cea008cc9719760e84664400f8e76285a006d0f5225632aa002c8ff0009002e73686ea800f289c4e2877721ea25f4002c5d30f3d00060008005005a001c005800d1662218c30586170872004400986f10c72303c363800f01620b12009c001000e0014378800d018210e403389ed14f22b7c86183ec80232cc4333806713da1bc402c863901822b7a006c00b0002001400386f105f60c1421c800d00e20274007c141073e254401f878f001e065c05590c2801f05041cf87c1212d00360008005000e10e418286f1001a01bc607400d800e00b400580431bfe0004002843905f6019c02580e5242a4324154400b8002001c002800d00ce27b4005400d800a10e40008007001e1bc42128c0f0002001400386f1060a10e404e8001001e091c003802d001a12bc21c80050de210945fc82730c6e1a342ca87430eda1eb405181da801f00b4003800d095e0004002843900ce16ac1398bf8801b000400282fb0872001c3788071001a091c2128c0f087226440168439000e000456f8bf90c8608d4042868d0d72165486491ca801b0014000800700ce16ac005c439000e08d45fc40078002001401680070016003c140843900ce18e456f87790022004c038891f0a8a10140064013802e115a008c015028a34ac0d4825f0061003e0058007000200140338011002638ac007863915be1de42a2801a801f0044000800500ce001c0098e2b001e104472f4013801610e400986388037101430040138002002c21c8adf0ef20e640028007005a003c1488e5f0cbe18dc34485c520ce0732008c00b000a00040088012802f06a41df40138c7218ac0d48dd2802300140168007001e01c40008d2b0016019c35f801315be07440d480110161004e0028001001e001c03389051ff1003e007802d000a02cc16080010506002c8388005028610e466a8cdd0c661d542aa40118c2e0952007c00b0152002c0038001000a019c21c8adf0ef2003c47e8e930bfd003e21c8001050600b43218007000a1a6c332915d0dd6101427889910c3e0a8c19780f50d86014424e8069204a0044811400d8bfe23f2005c001001a0a140058007000a019c02f84e6801700b4000800d01f60a14386828104ae001408d8015028a050404d80910d4210e44c88cbb19aa30c431987710b2244fc667800b0892111c23e80631ffd003600380050872003c72f800d10fe303a006c007000a003c72f90fb0002090c148802d001a10e407d8017211e08e46368a23002601c4789816b04be122c3c981390a6632ea00bc007000a003c72f800d000200b41cb801722621de4213869b034e00948cc4017800e00140078e5f21f600041218291005a003421c8a23002601c40b590ed0a2232ec03a8ab0801f00b40008005000e003421c806705061c340078c0f1446005c39f82550ee216446468df7084e38ac02d400f80020a0c016800d0872075402d8a22801b001c0028439001a397c00790ed0b8a0732007c007000a003472f90fb0002090c1488439005a03ec11c8c0f18da003c1cb801300e23c4c0a1825f21da2ac465d848b0f2614cc0d682d28027303c350810d13220cda007cc0f005a03ec002800f00e2050c12f8cd51976122c3be8ccf0f26069c8268cc502de1c02007cc0f0d4208944c88048801b10e40038001005a0a0c006873f0ee21ea40078013002f03ec30980170e09004e39f802d01f62fdc00080050026) (ReplayFast.packedGroup 6 0x19e448885d10a6e154c2c090f315990056040800302320f4c01182a50956068c16586bb186200542d6856712063c4200acc310b2a018c00a8aec800f146400680df010e1fec8ff87a3054e0f2c0148403023214bc00390b10055022e3ed8c7c8067164c0194089a37a46bc16640858e6e16143ad859f120d0206391822308a61b04340864a80e30a94062406b819e2d6a024c28b0092485a026c7fb20ca0a9422540158b2a0052000c06b0001004e5558013193d00761f4804d003a10ba026c04d00e23ca40ae8bbc809b01c402681f303fe27aa031c063201101c679489d900e22b92019c011006501fe5e0800915d101f65e1800915d501ee70f805880ef1f9c0d9407581721622039cafd16ba2d6c59b8b2500a2295a02bc0930292054428b8b88809f1dfc10e85db249a15243768057009e019a00ec40b003901c60fc8b5680df0d9c8ff406980d2000600080be80db292456d8add00a306341ff88712255011605f8051008a02fa035cacb07be2a8a034cd0707be328202fc05f15d101961ef80be80bf07dc52e40478df62c7a00ec047003901465ca83df1781012e1ef80d0808f079c079807f14ad011602280d0803b00740668ae2808b0f7c067403f923e051c0738d9e80770b1416682a70d8900b63af865f04aa01ac036816c8057130416640199862011a004c1ff03e600144f580090f660024002801912d607cc5e387e317890066004800503e600ac5e3400983e600641ac802d001200ec0098aaa807700145e24009801200145cb402d880e348c0168535080e006400483590af600142e7845b007605a429d88a30cf2209445985e309fe2f1c8b588a11706169c20e822f085e0f740ec80c7029a054404b86f0807700145bb402d80320a54004818306b2001439781fd14ca29cc8a983e914c50066685896b00120d640028bc9000a2f1c2bd800522d62e5a004c019005a07cc004800506de2f22016c00f000a00b43f083ea805b07cc00789d500120d642bd80050b9e002c68c808f1b322aac39d8bc512c22e341ff802d16e2025c899816300762eac04580291b7e0dac5da84ff0da6124a01dc96121ee138c5d89127176900b65c6873b075e08c412b802d00a62df2016c6910d1e1d6c7ea84ff12ce2e42007c00f003307cc00289ea801f07cc4b58005003200ac007800a80571f7c5e4401986b200144ea80190056003e2cc8961001e2f1a015c599247e002468c896b000a2aac5e48083011e15ec00285cf0eee1cec4b08b8d00520ffc0c484ff004a13641b580fd01322ed42718baa804b00145be4019800a29ba008ce3d04da06d2007c05106d9002e002802e800f44e461c805f0dd1001600288c9001500160268ce1001601343de8007000a003c0ff87db07e21e64611844e801f07fc00740058f7a0012007c00b009a00fc00387e10f7a0134511800f19b9001e0ff8006801b185c30d86e904bd001e026800b00e20034005804d004e001a006c7bd0019003e005804d00e6001400681c31e420fec2ad80ed083e012c7b081c7001e00440448ca7198e32e40128c6b192a2fd41eb873b0da61f241d3823111360e344298323122a0bdc14982ac8023002c20f81c3009a0d340088cc4801f1f6c61e8c3e801b002c01d800d0032070c0074019809a28944bf806e801f002c869804d0016173c2ad8f2112fe107c07683fb00ee00ac03484e51922004c651400d80ca00340078027001600ec026804b1e42107c00c83fb00ee058c664802d155631b41b08cc4805b15ec005804b000a01342e7802d0da62aac39d87c7121219e422a8443041a30fa016c04d18d9003e01d804d0016173c0228237030e00b450d841f143a281c08984e31e7a003a016c00b009a012c2ad8f21083e03b41fd8077197600b42e78c6d07ea329439d9103069a124a022c027009a002c2e78019138a28745088a1b02d247a445986790e8e1bfc20f8a0700fa003c27140198b32064c7b0855b1e42114402281b7077a0f0c00c8141015d00ee026800b007601c60e18a2280cb002c0e1800c8077002c0028075009a00ec01fd0d3144500ee013800b1b3208440e3804d0b9e01ec015803b0e6e05e40658a1d1436138c503403b80163664108804d0b9e00ac39b803b00ca00fc27191e918d222c42ad84a7112a459a01fc027007d01966338cb7196a0d84651403b8b9e0134108802b0e6e1dfc00585dd0076019427191e9140e318445a88ad226616245ec4065804e366401fc193143a0714752403b8e6e009c6cc81c71436319c65b8ca30ab601141ff86d3226603b44a087c71d6e2fc4252890b046213ac6198392805732ac6658cbd0b3a31ba002c1ff0016107c002400d809a288a002c04d00ca002c0028007889e288a002c00b083e013401f802b0016064c032800519ca28a466981c7038a25fc07f8cad002632646cc9051000d0016026800b00760014026800b00ee00348698a26801b0134005800d121219e447f807080ef01344bf807680e31ddc0268071001500ee026800b007600160e18a27009a002c0e18a25138a013400580051e42074c1fd8e0c807701342e7803b19c631c465f8cb1199900ee026800b0eee0034487803b117232e401291e6801b3c844bf83fb001900ee484890f0cf223fc45c8bdf1e6a00ea038cf3500e101f620d81ba80f7107c005407798d6))) (q (q (ReplayFast.packedGroup 6 0x3c21784070002000c00a80071c3600e410b81810b22007e3928c0d00f60f0c6fd82c5242e03543af802d1f960f6a00dc7db0fd2006a00cc00f003a10bc2038001002a001c70d84390fd21f6c06f801f129201cc01c8d3503021aec36085910e4a006200fc01d01be10bc2038001002a386c21c87e90fb6017c03587251c0e010a007c42f080e000400a80071c3610e400f852f02b60cc40bb8017001e2d5a00bc003042e30343b1876123620a2a000c0151c3610e43f487db002e00bc000802b00f100be00b8027802a00ba00bcb570062005670d8599003a020c003842f07f610e43f487db0812101c00a817d02ea05ec00b803d004e26bc01b402780d214a42cc808301be176422c826f007e00ec27f8515028a03b40138119037a1fec15284ab0f4615c42e382cb0eea1e2435686ff008231fc6778d6719f501062eb8d41010d00f60bd8175003a10bc20384091c36166404184390fd21f6c0208037004e003448e851700790106137803b007b00f4891403f801a05440148097054a01ba01ec5cf03e62aac4b08b8d17561cec6ed84e31769005e0038015003a10bc2038e1b0b32020c01e801716ad00f600e894b006f05ec0ba817d0052367c15282c523fe0b2c10d8dfb0c32411c0264017800e00540bd817502fa007421784070812386c2cc808307f610e43f487db04de00ec0768b63002e2ba44a78b3b168e376c39d818f0b062d342338116802f2b94555801d04de037c21783fb08721f6c895890f1172005c04b815109fe479c5a240178f4634540144015802a0024680801d1c3610e43f48599010610bc2048407002a002400b923f1a06023c1ac800702c60fec3ed8087121219e401f85df006e0fcc043890f105624243bb85e70baa149c0e087f7094a00f448e80291b3e1fec038403f921e20ac01d803d81da2aac5de81c1210900ee06f805d0291005e00a80091c3610e43f487db1a02019464f401596ae2d8400e84390fb6386c3f480070b32020c2178409002a48fc04783590b922d8c20383fb002e177c01b804b09fe33a4006838e806f000c83383710ad6009c0618d9f0ff60b1491a82232181005e00e84390fb6386c3f48599010610bc2048015247e023c1b483590b922d8c2bd840707f6037c1378057009613fc555800d09b2063c01487fb01fa0a9426b80470b6238d200acb5716c20d642bd85c90a4e007421784070812001c0b183fb1c3610e43f487db16c600542ef801700ae012c555912b22a2242433c8455152211d200bc2370b320264242804920ce26f40c88681007a472401d4015803a10e43ed8e1b0fd2001c1ac8b630af6172411b8527085e101c204859901060fec06f804b09fe05440a6809700de100c08c82a7002a1194555915100ad005600680410e6a156461840079c36001c21784390fd21f6c2048407002a005c5ab80450e4a016c10b8023958e01e4192803703de014200bc007002a00bc00b4015803a10bc2048e1b0b2210cc8998873036a06e404180150132064401f80670a961c84008803a802f00c400e842f080e102470d80070b2210e4219913310e606d40dc8083002a02644b38191007e47fc0338aff054a152c779858c800f10bc70d84390fd21f6c2048407000e177c011801700c6003c5ab806d019e01fa036c08100f9003e3f487db003a046c007801b8086006a031c01d085e10e410b837700c6016c19883c5078e03543b082c32352305a021d22716c60f8c03640178046007470d80070bbe10e4217840708120d641fd87e90fb6166491f9145011e29dc0da8d8f0106062c2ba803f00862d5c6818d010bce0fec3bb8087177a070400b4087a2562aaa00bc00307f624244878017105612940ef893501da0b14165891d04461fec86040438236003c90f8b6300862d84025c3590af61ddc0c4873b1555010e27f8ce9001a12b482840239c36001c2ef84390fd21f6c02180228093165404d8687051e012482f8eba8087007421784090b3244cc43981b50372020c0c8803f23fe0a941e583c905864142003c01d085e101c2048e1b08721fa43ed80df0086001c0318087009601fa043c06b010e01f603e8a6d173e01465c5805116dd021e5ab808183de2b1a035c01d0236003c52c81f700ad018e10b8e0306ed001e0218007003a037c217840708120fec70d84390fd21f6c08d8599247e023c8998a77036a020c0c5805d01da051400690510ff6376c15284d70b620f64191806316c2003c680406380c6015c5de406380c62d5c0e081df105a2444681877722561f1463186d3195d018e1ac85d3001e15ec5b18aab008f1ddc39d8f430312242c0238c33072a08c457f405d81be247482887fb054a453a021ce1b08721fa43ed80150047008c03f804300af0024572404b803601aa021c02b15c5008e2e6802316ae00ae02580be804700241f14015803a037c217840908721fa42cc913310e606d40dc808323fe064415283cb0792010c82882c3059a13240064007803a037c217840708120d641fd8e1b08721fa43ed859500ae44748538519057e021c04c800d029a1fec0768007002a376c89c833102c21b4402e818b0dfe1d842898443004600ac03f807d0ba61ddc3e289090cf217441d285368047209c01186790ba22d6c2598aca8057077c2d381c116ae06cc2e8889f0f89008e2e98827105a) (ReplayFast.packedGroup 4 0x41fb833d003a14d4007800918fa1fac029804f0e2e176c2c987a700060054823801702ea346400887bd0b9e001439b81f30019005e0e582a5055900362ed8593009e1e9c04486ff01061f6c2cd83ab0eae13fc00680288023000463e80110002003c0028076802b164c00e88730a8d004600e800118fa1fac02987e707ee10bc00780090b26176c19e877f009e1e9c04480030a8e05d400882cb054a0f2416180548023001406a81f312ca0152001c01d07ee346421780df1dde000c1658e0500c244b2007c00107ee161c01a801d000231f43f5805307ee10bc1fd87e70fb60cf429a85a316c62d7c4a58aab0756003c89980970706058c2bf8359009e164c0ba87a70106367c86b83ef00a9003e5a280030cde2d2c2858084800f1dfc2ed804f0b2600cc3d383b1059a0224152847111b5000e06f86c3043e0044166400187d2161c21784090002000c00a8007003a10bc21c8e1b080e006c0078039042e005c2c88177003d005e8ec8181126211ec2978016801f0064007842f080e005470d84390fd21f6c011401b801e007421784070002000c00a80071c3610e43f487db01be00640118039042e0b141e180590ec61d843928c170516485c0c08d6d0a5e19a200cc027001f10bc20380151c3610e4007801b16ad003e00e84390032)) (q (ReplayFast.packedGroup 3 0x22400a81750dee005c00380971f1d001e4d78006801f002c004801306b1002e5ab800980020fdc2c380350002002c1fb801d18fa3ca421787eb00a6003c00485db0e52164c02780830f4e1c5c00180890a8e05d491e801703e6255c014400f800231f43f58b5f1e522b9400e800118fa1fac02983f70fb6346429a800b1666003c006c217012e00340108ff8801f2d145938aab00ea2bfa006c01d000231f43f5805307ee10bc1998217012e388c148828900f6197c825400b801e002c00e800118fa1fac029800f0012164c1fb85db000a0cf429a804f0f4e1c5c0018089002a05d48238017001a07cc4b18054801b) (q (ReplayFast.packedGroup 2 0x22c29a800b000600041fb8587001202045de4003801233fc001800700020fdc00e8d1900a6161c0048bbd18f633b455580751829001e00e800107ee346400640038002022c29a800900020fdc2c38bbd00060024040800a8007002467f800f003a00041fb8d1900a631f400485db0b26013c04187a70006) (ReplayFast.packedGroup 1 0x300022d04002810a800331340008cd4800700046268003004a2c4a001c1f31625000600085390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30843 : (runProg 6 (evenMask 217) (s30843,get4 s30843 0) p30843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h56 h78 h81 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7655 u88 88),(R u1 Z3 1)⟩,⟨(R u16 Z795 16),(R (R (R Z4809 u22 22) u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1591,(R (R Z5386 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z167,Z3603,Z167,Z167⟩,⟨Z1018,(R Z4947 u112 112),Z1018,Z1018⟩,⟨Z1853,(R Z5580 u112 112),Z1853,Z1853⟩,⟨Z2668,Z6516,Z2668,Z2668⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨Z1189,(R Z5085 u78 78),Z1189,Z1189⟩,⟨Z2050,(R (R (R Z5864 u56 56) u112 112) u120 120),Z2050,Z2050⟩,⟨Z2958,Z6710,Z2958,Z2958⟩⟩,⟨⟨(R Z507 u78 78),(R Z4452 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,(R Z5220 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R Z6124 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),Z7200,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7775,(R u65 Z27 65)⟩,⟨Z926,(R (R Z4863 u32 32) u112 112),Z926,Z926⟩,⟨(R u93 Z1613 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2522,Z6390,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3710,Z189,Z189⟩,⟨Z1071,Z4985,Z1071,Z1071⟩,⟨Z1888,(R Z5646 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R Z6556 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z4068,Z356,Z356⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R Z5107 u78 78),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨(R (R Z2100 u112 112) u120 120),Z5974,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2986,(R Z6823 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4608 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1409 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2307 45),Z6174,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3182,(R Z7399 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z7816,(R u65 Z63 65)⟩,⟨Z970,(R (R Z4900 u56 56) u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5482 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1140,Z5044,Z1140,Z1140⟩,⟨Z1975,(R Z5762 u32 32),Z1975,Z1975⟩,⟨Z2779,Z6594,Z2779,Z2779⟩⟩,⟨⟨Z380,(R Z4140 u78 78),Z380,Z380⟩,⟨Z1309,(R (R (R (R Z5153 u32 32) u56 56) u78 78) u120 120),Z1309,Z1309⟩,⟨Z2200,Z6012,Z2200,Z2200⟩,⟨(R u107 Z3033 107),Z6872,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4736 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1497 93),(R Z5305 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3232,Z7456,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,Z4921,Z994,Z994⟩,⟨Z1781,(R Z5522 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R Z6468 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3825,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1157,(R Z5067 u78 78),Z1157,Z1157⟩,⟨Z2012,(R (R (R Z5785 u32 32) u56 56) u120 120),Z2012,Z2012⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨Z455,(R (R Z4240 u56 56) u120 120),Z455,Z455⟩,⟨Z1327,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R Z6064 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3089,Z7007,Z3089,Z3089⟩⟩,⟨⟨Z764,Z4771,Z764,Z764⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R Z5336 u56 56) u120 120),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨Z2382,Z6318,Z2382,Z2382⟩,⟨Z3270,Z7536,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R Z7695 u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4821 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1600 93),Z5396,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3632,Z175,Z175⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4954 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1873,Z5584,Z1873,Z1873⟩,⟨(R Z2675 u120 120),Z6526,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,⟨Z1193,(R (R Z5090 u22 22) u78 78),Z1193,Z1193⟩,⟨Z2056,(R (R Z5869 u56 56) u120 120),Z2056,Z2056⟩,⟨Z2968,Z6742,Z2968,Z2968⟩⟩,⟨⟨(R Z511 u78 78),(R Z4564 u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1365,Z5228,Z1365,Z1365⟩,⟨(R u43 Z2250 43),Z6134,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7238 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3463,Z7779,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z932 u81 81),(R Z4867 u32 32),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1618,(R (R Z5421 u22 22) u32 32),Z1618,Z1618⟩,⟨(R u49 Z2526 49),Z6398,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3735,Z193,Z193⟩,⟨(R u93 Z1082 93),(R Z4997 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1918 109),(R (R (R Z5668 u32 32) u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z6564 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z4092,Z360,Z360⟩,⟨Z1278,(R Z5113 u78 78),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5982 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2991,(R Z6842 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),(R Z4656 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,(R Z5280 u112 112),Z1416,Z1416⟩,⟨(R u45 Z2312 45),Z6184,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3197,Z7414,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R Z4904 u78 78),Z981,Z981⟩,⟨Z1746,(R (R (R Z5495 u22 22) u56 56) u120 120),Z1746,Z1746⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3795,Z262,Z262⟩,⟨(R Z1144 u88 88),(R Z5048 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R (R (R Z5770 u32 32) u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2783 u120 120),Z6606,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4172 u78 78) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,(R Z5166 u78 78),Z1315,Z1315⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z6903,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4747 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1506 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2330 45),Z6228,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7492,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z4930,Z998,Z998⟩,⟨(R u107 Z1815 107),(R Z5543 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z6480 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3845,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R Z5071 u78 78),Z1161,Z1161⟩,⟨Z2021,(R (R Z5792 u56 56) u120 120),Z2021,Z2021⟩,⟨(R Z2835 u120 120),Z6674,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4300 u56 56) u120 120),Z478,Z478⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6084,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3099,Z7098,Z3099,Z3099⟩⟩,⟨⟨(R Z774 u80 80),(R Z4779 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1547 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6326,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3297,(R Z7569 u88 88),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R Z7735 u92 92),(R u1 Z16 1)⟩,⟨(R Z906 u22 22),(R Z4828 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1604,(R (R Z5404 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6368,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3639,Z179,Z179⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z4962 u22 22) u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1879,(R Z5608 u32 32),Z1879,Z1879⟩,⟨(R Z2680 u120 120),(R Z6538 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z348,Z3886,Z348,Z348⟩,⟨(R Z1197 u88 88),(R (R (R Z5097 u22 22) u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,(R Z5906 u88 88),Z2067,Z2067⟩,⟨Z2973,Z6800,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4576 u32 32) u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨(R u107 Z2271 107),Z6142,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3169,(R Z7255 u92 92),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7784,(R u1 Z39 1)⟩,⟨Z941,(R (R Z4885 u56 56) u120 120),Z941,Z941⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5431 u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),Z6406,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1126,(R (R (R Z5017 u32 32) u56 56) u120 120),Z1126,Z1126⟩,⟨Z1943,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1943,Z1943⟩,⟨(R (R Z2757 u22 22) u56 56),Z6574,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z365,(R (R Z4108 u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1286 93),(R Z5119 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2155,(R Z5992 u92 92),Z2155,Z2155⟩,⟨Z2996,Z6852,Z2996,Z2996⟩⟩,⟨⟨Z593,(R Z4700 u112 112),Z593,Z593⟩,⟨Z1423,(R (R Z5288 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u109 Z2316 109),(R Z6194 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,(R Z7434 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u81 81),(R (R Z4911 u32 32) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1768,(R (R Z5502 u22 22) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2579 49),(R Z6450 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3811,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1149,(R (R Z5052 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1989,(R Z5777 u32 32),Z1989,Z1989⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4188 u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1319,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1319,Z1319⟩,⟨(R u43 Z2212 43),Z6028,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3063,Z6950,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z682 16),(R Z4754 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1513 93),(R Z5321 u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2334 45),Z6298,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z7522 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z1002,Z4934,Z1002,Z1002⟩,⟨Z1833,(R Z5549 u32 32),Z1833,Z1833⟩,⟨(R Z2650 u56 56),(R Z6492 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1166,(R Z5075 u78 78),Z1166,Z1166⟩,⟨Z2038,(R (R Z5819 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2839,Z6682,Z2839,Z2839⟩⟩,⟨⟨Z485,(R Z4360 u22 22),Z485,Z485⟩,⟨Z1351,(R (R Z5204 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u107 Z2237 107),Z6102,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3103 u92 92),Z7138,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4794 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1554 93),(R Z5373 u32 32),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u16 Z2453 16),Z6334,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7599,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7740 u92 92),(R u65 Z21 65)⟩,⟨Z921,Z4846,Z921,Z921⟩,⟨Z1608,(R Z5410 u112 112),Z1608,Z1608⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3686,Z185,Z185⟩,⟨(R Z1065 u22 22),Z4973,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1884,(R Z5616 u32 32),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z6546 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z352,Z3996,Z352,Z352⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R Z5101 u22 22) u78 78),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2088,Z5960,Z2088,Z2088⟩,⟨Z2979,Z6812,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z551 107),Z4592,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z5244,Z1403,Z1403⟩,⟨(R u107 Z2278 107),Z6156,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3177,Z7263,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7790,(R u1 Z43 1)⟩,⟨Z960,(R Z4896 u112 112),Z960,Z960⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z5439 u22 22) u56 56) u120 120),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,Z5036,Z1130,Z1130⟩,⟨Z1959,(R Z5755 u32 32),Z1959,Z1959⟩,⟨Z2769,Z6586,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z370 16),(R Z4124 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1299 93),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨(R u43 Z3009 43),Z6863,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4720 u56 56) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1435 u32 32),Z5300,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2321 109),Z6206,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R Z7451 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R (R Z4917 u56 56) u78 78) u120 120),Z990,Z990⟩,⟨Z1774,Z5509,Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R Z6458 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3817,Z283,Z283⟩,⟨Z1153,(R (R Z5058 u22 22) u78 78),Z1153,Z1153⟩,⟨Z1994,(R (R Z5781 u32 32) u112 112),Z1994,Z1994⟩,⟨Z2827,Z6638,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z423 1),Z4208,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1323,(R (R Z5184 u78 78) u112 112),Z1323,Z1323⟩,⟨(R u43 Z2224 43),Z6048,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3076,Z7002,Z3076,Z3076⟩⟩,⟨⟨Z696,(R (R (R Z4764 u56 56) u78 78) u120 120),Z696,Z696⟩,⟨(R u93 Z1517 93),(R Z5330 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2360 109),(R Z6310 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z7532,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z163,Z3598,Z163,Z163⟩,⟨Z1006,Z4938,Z1006,Z1006⟩,⟨Z1841,Z5571,Z1841,Z1841⟩,⟨(R Z2654 u56 56),Z6502,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨Z1185,(R Z5081 u78 78),Z1185,Z1185⟩,⟨Z2046,(R (R (R Z5843 u56 56) u112 112) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2934 113),Z6694,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,(R Z4404 u112 112),Z499,Z499⟩,⟨(R Z1355 u92 92),(R Z5210 u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2241 107),Z6114,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),Z7144,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4801 u22 22),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1563,(R (R (R Z5378 u32 32) u56 56) u120 120),Z1563,Z1563⟩,⟨(R u49 Z2491 49),Z6342,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,(R (R Z7647 u88 88) u92 92),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R Z7656 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4810 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1592,Z5391,Z1592,Z1592⟩,⟨(R u49 Z2497 49),Z6352,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z172,Z3608,Z172,Z172⟩,⟨Z1019,(R (R Z4948 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1856,(R (R Z5581 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2669,Z6518,Z2669,Z2669⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨Z1190,(R Z5086 u78 78),Z1190,Z1190⟩,⟨Z2051,(R (R (R Z5865 u56 56) u112 112) u120 120),Z2051,Z2051⟩,⟨Z2959,Z6722,Z2959,Z2959⟩⟩,⟨⟨(R Z508 u78 78),(R Z4476 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1361,(R Z5221 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2247 43),Z6126,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z7206,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,Z7776,(R u65 Z28 65)⟩,⟨Z927,(R (R (R Z4864 u32 32) u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1614 93),Z5415,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3715,Z190,Z190⟩,⟨Z1072,(R Z4986 u112 112),Z1072,Z1072⟩,⟨Z1889,(R Z5663 u32 32),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R Z6558 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z4072,Z357,Z357⟩,⟨Z1254,(R Z5109 u78 78),Z1254,Z1254⟩,⟨(R (R Z2101 u112 112) u120 120),Z5976,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2987,(R Z6826 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z559,Z4616,Z559,Z559⟩,⟨(R Z1410 u92 92),Z5257,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2308 45),Z6178,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3186,(R Z7401 u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7841,(R u65 Z64 65)⟩,⟨Z971,Z4901,Z971,Z971⟩,⟨Z1731,(R (R (R Z5484 u22 22) u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,Z5045,Z1141,Z1141⟩,⟨Z1979,(R (R Z5763 u32 32) u112 112),Z1979,Z1979⟩,⟨Z2780,Z6598,Z2780,Z2780⟩⟩,⟨⟨Z383,(R (R Z4152 u32 32) u78 78),Z383,Z383⟩,⟨Z1310,(R (R Z5154 u32 32) u78 78),Z1310,Z1310⟩,⟨Z2201,Z6014,Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z6873,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4741 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1503 93),(R Z5306 u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),Z6220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,Z7458,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R Z4922 u22 22),Z995,Z995⟩,⟨Z1782,(R Z5527 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z6470 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1158,(R (R Z5068 u78 78) u112 112),Z1158,Z1158⟩,⟨Z2017,(R Z5786 u32 32),Z2017,Z2017⟩,⟨Z2832,Z6658,Z2832,Z2832⟩⟩,⟨⟨Z459,Z4244,Z459,Z459⟩,⟨Z1338,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1338,Z1338⟩,⟨(R u107 Z2229 107),Z6066,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3090,Z7008,Z3090,Z3090⟩⟩,⟨⟨Z767,(R Z4774 u32 32),Z767,Z767⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),Z5339,(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6320,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3276,Z7537,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7704,(R u1 Z9 1)⟩,⟨Z883,(R (R Z4822 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1601 93),(R Z5398 u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2506 113),(R Z6362 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3633,Z176,Z176⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4958 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1875,Z5585,Z1875,Z1875⟩,⟨(R Z2676 u120 120),Z6530,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z342,Z3883,Z342,Z342⟩,⟨Z1194,(R (R Z5093 u22 22) u78 78),Z1194,Z1194⟩,⟨Z2060,(R (R Z5870 u56 56) u120 120),Z2060,Z2060⟩,⟨Z2970,Z6758,Z2970,Z2970⟩⟩,⟨⟨Z512,(R (R Z4572 u32 32) u112 112),Z512,Z512⟩,⟨Z1371,(R Z5230 u112 112),Z1371,Z1371⟩,⟨(R u43 Z2251 43),Z6136,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,Z7246,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7781,Z35⟩,⟨(R Z933 u81 81),(R (R Z4872 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1623,(R (R Z5426 u22 22) u112 112),Z1623,Z1623⟩,⟨(R u49 Z2527 49),Z6400,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3737,Z194,Z194⟩,⟨(R u93 Z1083 93),(R (R Z4998 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1925 109),(R Z5669 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z6566 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z361 16),Z4096,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1279 u29 29),(R Z5114 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5984 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2993,Z6849,Z2993,Z2993⟩⟩,⟨⟨Z579,(R Z4676 u112 112),Z579,Z579⟩,⟨Z1417,(R (R Z5281 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2313 109),(R Z6186 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3199,(R (R Z7424 u88 88) u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z4905 u78 78),Z982,Z982⟩,⟨Z1754,(R Z5496 u22 22),Z1754,Z1754⟩,⟨Z2574,Z6442,Z2574,Z2574⟩⟩,⟨⟨(R Z268 u22 22),Z3799,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1145 u88 88),(R Z5049 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1985,(R Z5771 u32 32),Z1985,Z1985⟩,⟨(R Z2784 u120 120),Z6610,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1316,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2205,Z6022,Z2205,Z2205⟩,⟨(R u107 Z3044 107),(R Z6905 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4751 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1507 93),Z5310,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2331 45),Z6230,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,(R (R Z7502 u88 88) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z4931,Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z5545 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z6482 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z299 u78 78),Z3847,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1163,(R Z5072 u78 78),Z1163,Z1163⟩,⟨Z2022,(R (R Z5798 u56 56) u120 120),Z2022,Z2022⟩,⟨(R Z2836 u120 120),Z6676,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z480,(R (R Z4332 u22 22) u32 32),Z480,Z480⟩,⟨Z1342,(R Z5198 u32 32),Z1342,Z1342⟩,⟨(R u107 Z2234 107),Z6088,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3100 u92 92),(R Z7109 u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4780 u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1549 93),Z5349,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6328,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3303,(R Z7588 u92 92),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R Z7736 u92 92),(R u1 Z18 1)⟩,⟨Z907,(R Z4833 u112 112),Z907,Z907⟩,⟨Z1605,Z5405,Z1605,Z1605⟩,⟨(R u113 Z2511 113),Z6372,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3641,Z180,Z180⟩,⟨Z1042,(R Z4963 u22 22),Z1042,Z1042⟩,⟨Z1880,(R Z5610 u32 32),Z1880,Z1880⟩,⟨Z2681,(R Z6540 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z349,Z3976,Z349,Z349⟩,⟨(R Z1198 u88 88),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2076,(R Z5907 u88 88),Z2076,Z2076⟩,⟨Z2975,(R Z6806 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z545 107),(R Z4580 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨(R u107 Z2272 107),Z6148,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3171,Z7258,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7785,(R u1 Z40 1)⟩,⟨Z957,(R Z4889 u112 112),Z957,Z957⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5433 u22 22) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2531 49),(R Z6410 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z5023,Z1127,Z1127⟩,⟨Z1950,(R Z5701 u112 112),Z1950,Z1950⟩,⟨(R Z2759 u22 22),Z6578,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z366,Z4112,Z366,Z366⟩,⟨(R u93 Z1287 93),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2169,Z5994,Z2169,Z2169⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨Z606,(R Z4704 u112 112),Z606,Z606⟩,⟨Z1429,(R Z5293 u112 112),Z1429,Z1429⟩,⟨(R u109 Z2317 109),(R Z6196 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3206,Z7442,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3543,Z87,Z87⟩,⟨(R Z986 u81 81),(R Z4914 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1769,(R (R (R Z5503 u22 22) u56 56) u120 120),Z1769,Z1769⟩,⟨(R u49 Z2586 49),(R Z6452 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3813,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1150,(R (R Z5053 u56 56) u120 120),Z1150,Z1150⟩,⟨Z1991,(R Z5778 u32 32),Z1991,Z1991⟩,⟨Z2807,Z6622,Z2807,Z2807⟩⟩,⟨⟨Z406,Z4192,Z406,Z406⟩,⟨Z1320,(R Z5181 u78 78),Z1320,Z1320⟩,⟨(R u43 Z2213 43),Z6032,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,(R Z6973 u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4758 u32 32) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1514 93),(R (R Z5322 u22 22) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2335 45),Z6300,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3260,(R Z7523 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z149,Z3581,Z149,Z149⟩,⟨Z1003,Z4935,Z1003,Z1003⟩,⟨Z1837,(R (R Z5562 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R Z6494 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z310,Z3860,Z310,Z310⟩,⟨Z1167,(R Z5076 u78 78),Z1167,Z1167⟩,⟨Z2041,(R Z5823 u112 112),Z2041,Z2041⟩,⟨Z2893,Z6684,Z2893,Z2893⟩⟩,⟨⟨Z488,(R Z4364 u22 22),Z488,Z488⟩,⟨Z1352,Z5206,Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z6104,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3104 u92 92),Z7139,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4795 u56 56) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1556,(R Z5374 u32 32),Z1556,Z1556⟩,⟨(R u16 Z2455 16),Z6336,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3318,Z7602,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7745 u92 92),(R u65 Z23 65)⟩,⟨Z922,(R Z4859 u32 32),Z922,Z922⟩,⟨(R u93 Z1610 93),(R Z5411 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2516 113),Z6384,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3688,Z186,Z186⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z4975 u56 56) u120 120),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1885,Z5629,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z6550 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,(R Z4012 u32 32),Z353,Z353⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5103 u78 78),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R (R Z2096 u112 112) u120 120),Z5962,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2983,Z6815,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z554 107),Z4596,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,Z5245,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z6158,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3178,Z7264,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7793,(R u1 Z44 1)⟩,⟨Z967,(R Z4897 u112 112),Z967,Z967⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5449 u22 22) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1131,(R Z5037 u112 112),Z1131,Z1131⟩,⟨Z1962,(R (R (R Z5757 u32 32) u56 56) u120 120),Z1962,Z1962⟩,⟨Z2770,Z6588,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z371 16),(R Z4128 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1304 u81 81),(R Z5136 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,Z6006,Z2178,Z2178⟩,⟨(R u43 Z3018 43),Z6869,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z615 u92 92),Z4732,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u32 32),Z5301,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u109 Z2322 109),Z6210,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3210,Z7453,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3548,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R Z4918 u78 78),Z991,Z991⟩,⟨Z1778,(R Z5511 u32 32),Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z6460 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3818,Z285,Z285⟩,⟨Z1154,(R Z5059 u78 78),Z1154,Z1154⟩,⟨Z1995,(R (R Z5782 u32 32) u112 112),Z1995,Z1995⟩,⟨Z2828,Z6640,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R Z4216 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,(R (R Z5185 u78 78) u112 112),Z1324,Z1324⟩,⟨(R u43 Z2225 43),Z6050,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3077,Z7003,Z3077,Z3077⟩⟩,⟨⟨Z724,(R Z4766 u78 78),Z724,Z724⟩,⟨(R u93 Z1518 93),Z5331,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2361 109),(R Z6312 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3264,Z7533,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z164,Z3599,Z164,Z164⟩,⟨Z1007,(R Z4942 u32 32),Z1007,Z1007⟩,⟨Z1847,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1847,Z1847⟩,⟨Z2662,Z6506,Z2662,Z2662⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1186,(R Z5082 u78 78),Z1186,Z1186⟩,⟨Z2047,(R Z5845 u112 112),Z2047,Z2047⟩,⟨(R u113 Z2937 113),Z6696,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,(R (R Z4408 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1356 u92 92),(R (R Z5217 u22 22) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2243 43),Z6116,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3137 109),Z7191,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4803 u22 22) u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1572,(R Z5379 u32 32),Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6344,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3324,(R Z7652 u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7657 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4813,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1594 u29 29) u32 32),(R (R Z5393 u56 56) u120 120),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u49 Z2499 49),(R Z6354 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z173,Z3613,Z173,Z173⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨Z1866,(R (R Z5582 u56 56) u120 120),Z1866,Z1866⟩,⟨Z2670,Z6522,Z2670,Z2670⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1191,(R (R Z5088 u22 22) u78 78),Z1191,Z1191⟩,⟨Z2053,(R Z5867 u112 112),Z2053,Z2053⟩,⟨Z2962,Z6725,Z2962,Z2962⟩⟩,⟨⟨Z509,(R Z4496 u112 112),Z509,Z509⟩,⟨Z1362,Z5223,Z1362,Z1362⟩,⟨(R u43 Z2248 43),(R Z6130 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7213,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7777,(R u65 Z30 65)⟩,⟨(R Z930 u81 81),(R Z4865 u32 32),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1616,(R Z5418 u22 22),Z1616,Z1616⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3716,Z191,Z191⟩,⟨(R u93 Z1076 93),(R (R Z4987 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1890,(R Z5665 u32 32),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z6560 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4076,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1275 u29 29),(R (R Z5110 u78 78) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2102,Z5978,Z2102,Z2102⟩,⟨Z2988,Z6833,Z2988,Z2988⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R Z1411 u92 92),(R (R Z5272 u32 32) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2309 45),Z6180,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3189,Z7402,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,Z4902,Z972,Z972⟩,⟨Z1742,(R Z5485 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨(R Z1142 u88 88),Z5046,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1981,(R (R (R Z5764 u32 32) u56 56) u120 120),Z1981,Z1981⟩,⟨(R Z2781 u120 120),Z6600,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z386,(R Z4164 u78 78),Z386,Z386⟩,⟨Z1311,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1311,Z1311⟩,⟨Z2202,Z6016,Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z6892,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4745,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1504 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2327 109),Z6222,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3235,Z7459,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,Z4924,Z996,Z996⟩,⟨Z1784,Z5530,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6476 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3842,Z296,Z296⟩,⟨Z1159,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1159,Z1159⟩,⟨Z2018,(R Z5787 u32 32),Z2018,Z2018⟩,⟨Z2833,Z6664,Z2833,Z2833⟩⟩,⟨⟨Z463,Z4252,Z463,Z463⟩,⟨Z1339,(R Z5193 u22 22),Z1339,Z1339⟩,⟨(R u107 Z2230 107),Z6068,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3092,Z7073,Z3092,Z3092⟩⟩,⟨⟨(R Z772 u80 80),Z4777,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5342 u32 32),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6322,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3291,Z7538,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7733 u92 92),(R u1 Z11 1)⟩,⟨(R Z904 u22 22),Z4823,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1602 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2507 113),(R Z6364 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3635,Z177,Z177⟩,⟨(R Z1038 u88 88),(R Z4960 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1876,Z5586,Z1876,Z1876⟩,⟨(R Z2677 u120 120),(R Z6534 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z345,Z3884,Z345,Z345⟩,⟨(R Z1195 u88 88),(R (R Z5094 u22 22) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2062,(R (R Z5871 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2971,Z6784,Z2971,Z2971⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4573 u32 32) u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1381,(R (R Z5231 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u43 Z2252 43),Z6138,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3165,Z7247,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,Z7782,(R u1 Z36 1)⟩,⟨(R Z934 u81 81),(R (R Z4879 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1655,(R (R (R Z5427 u22 22) u56 56) u120 120),Z1655,Z1655⟩,⟨(R u49 Z2528 49),(R Z6402 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),(R Z5015 u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1931 109),(R Z5671 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z6568 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z363,Z4100,Z363,Z363⟩,⟨(R u93 Z1281 93),(R (R Z5117 u32 32) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5986,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2994,Z6850,Z2994,Z2994⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4680 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,Z5286,Z1421,Z1421⟩,⟨(R u109 Z2314 109),(R Z6188 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3201,(R Z7425 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u81 81),(R (R Z4906 u22 22) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1755,(R (R (R (R Z5499 u22 22) u56 56) u112 112) u120 120),Z1755,Z1755⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u22 22),Z3800,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1147 u88 88),(R Z5050 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1986,(R Z5772 u32 32),Z1986,Z1986⟩,⟨Z2785,Z6614,Z2785,Z2785⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4180 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1317,(R Z5176 u78 78),Z1317,Z1317⟩,⟨Z2206,Z6024,Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z6908,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4752 u78 78),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1509 93),(R Z5313 u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2332 45),Z6294,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3252,(R Z7503 u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,(R Z4932 u112 112),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R (R Z5547 u32 32) u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z6484 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1164,(R (R Z5073 u22 22) u78 78),Z1164,Z1164⟩,⟨Z2025,(R (R (R Z5807 u56 56) u112 112) u120 120),Z2025,Z2025⟩,⟨(R Z2837 u120 120),Z6678,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z483,(R (R Z4352 u22 22) u112 112),Z483,Z483⟩,⟨Z1343,Z5201,Z1343,Z1343⟩,⟨(R u107 Z2235 107),Z6092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3101 u92 92),(R Z7128 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z776,Z4785,Z776,Z776⟩,⟨(R u93 Z1550 93),Z5355,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6330,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7597,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z7737 u92 92),(R u65 Z19 65)⟩,⟨(R Z908 u22 22),(R (R Z4834 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1606,(R (R (R Z5408 u56 56) u112 112) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6374,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z183,Z3680,Z183,Z183⟩,⟨(R (R Z1063 u22 22) u29 29),(R Z4964 u22 22),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1882,(R Z5611 u32 32),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z6542 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z350,(R Z3980 u78 78),Z350,Z350⟩,⟨Z1207,(R (R Z5099 u22 22) u78 78),Z1207,Z1207⟩,⟨Z2079,Z5956,Z2079,Z2079⟩,⟨Z2976,Z6809,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z547 107),(R Z4584 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1386,(R Z5242 u112 112),Z1386,Z1386⟩,⟨(R u107 Z2276 107),Z6152,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3173,Z7259,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7786,(R u1 Z41 1)⟩,⟨Z958,(R (R (R Z4894 u56 56) u112 112) u120 120),Z958,Z958⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5435 u22 22),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6412 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,Z5030,Z1128,Z1128⟩,⟨Z1955,(R Z5753 u32 32),Z1955,Z1955⟩,⟨(R (R Z2760 u22 22) u56 56),Z6582,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z367 16),Z4116,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1290,(R Z5132 u78 78),Z1290,Z1290⟩,⟨Z2175,Z5996,Z2175,Z2175⟩,⟨Z2998,Z6857,Z2998,Z2998⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4708 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1433,(R (R Z5294 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R Z7444 u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R Z988 u81 81),(R Z4915 u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1771,(R (R (R Z5504 u22 22) u56 56) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2587 49),(R (R Z6454 u88 88) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3814,Z276,Z276⟩,⟨Z1151,Z5054,Z1151,Z1151⟩,⟨Z1992,(R (R (R (R Z5779 u32 32) u56 56) u112 112) u120 120),Z1992,Z1992⟩,⟨(R Z2809 u56 56),Z6630,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4200,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5182 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2222 43),Z6036,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3070,(R Z6992 u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z685 16),(R Z4762 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1515 93),(R (R (R Z5323 u22 22) u56 56) u120 120),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2336 45),(R Z6304 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3261,(R Z7526 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z159,Z3583,Z159,Z159⟩,⟨Z1004,Z4936,Z1004,Z1004⟩,⟨Z1838,(R Z5567 u112 112),Z1838,Z1838⟩,⟨Z2652,(R Z6496 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1168,(R (R Z5078 u32 32) u78 78),Z1168,Z1168⟩,⟨Z2043,Z5826,Z2043,Z2043⟩,⟨(R u49 Z2902 49),Z6688,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,Z4372,Z489,Z489⟩,⟨Z1353,Z5207,Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z6110,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z7140,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z782 16),(R Z4799 u22 22),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1558,(R Z5376 u32 32),Z1558,Z1558⟩,⟨Z2456,Z6338,Z2456,Z2456⟩,⟨Z3320,Z7604,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7770,(R u65 Z24 65)⟩,⟨Z923,(R Z4861 u32 32),Z923,Z923⟩,⟨(R u93 Z1611 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3707,Z187,Z187⟩,⟨(R Z1068 u29 29),(R Z4981 u32 32),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1886,Z5640,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z6552 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,(R Z4032 u112 112),Z354,Z354⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R Z5105 u32 32) u78 78),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R Z2097 u112 112),Z5970,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2984,(R Z6820 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u107 Z556 107),Z4600,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1407 u92 92),Z5251,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),Z6160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3179,Z7269,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7795,(R u1 Z45 1)⟩,⟨Z968,(R (R Z4898 u56 56) u120 120),Z968,Z968⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5450 u22 22) u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6424,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,(R (R Z5038 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1970,(R Z5758 u32 32),Z1970,Z1970⟩,⟨Z2777,Z6590,Z2777,Z2777⟩⟩,⟨⟨Z372,(R (R Z4131 u22 22) u78 78),Z372,Z372⟩,⟨Z1307,(R (R Z5151 u32 32) u78 78),Z1307,Z1307⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨(R u107 Z3028 107),Z6870,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4733 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6214,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R Z4919 u78 78),Z992,Z992⟩,⟨Z1779,Z5513,Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R Z6464 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z3821,Z286,Z286⟩,⟨Z1155,(R Z5061 u78 78),Z1155,Z1155⟩,⟨Z1996,(R (R (R Z5783 u32 32) u56 56) u120 120),Z1996,Z1996⟩,⟨Z2829,Z6642,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1325,(R (R Z5186 u78 78) u112 112),Z1325,Z1325⟩,⟨(R u107 Z2226 107),Z6052,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3080,Z7004,Z3080,Z3080⟩⟩,⟨⟨(R u16 Z732 16),Z4768,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,Z5333,Z1519,Z1519⟩,⟨(R u109 Z2363 109),Z6314,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3265,Z7534,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z165,Z3601,Z165,Z165⟩,⟨Z1008,Z4944,Z1008,Z1008⟩,⟨Z1849,(R Z5578 u112 112),Z1849,Z1849⟩,⟨Z2663,Z6510,Z2663,Z2663⟩⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,⟨Z1187,(R (R Z5083 u78 78) u112 112),Z1187,Z1187⟩,⟨Z2048,(R (R (R Z5853 u56 56) u112 112) u120 120),Z2048,Z2048⟩,⟨Z2942,Z6698,Z2942,Z2942⟩⟩,⟨⟨Z501,(R Z4432 u32 32),Z501,Z501⟩,⟨(R Z1357 u92 92),(R (R (R Z5218 u22 22) u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2244 43),Z6118,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3139 109),(R Z7192 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4805 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1589,(R Z5380 u32 32),Z1589,Z1589⟩,⟨(R u49 Z2494 49),Z6346,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,(R Z7653 u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z7659 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1599 93),Z5394,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2502 49),(R Z6356 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z1031,(R Z4952 u22 22),Z1031,Z1031⟩,⟨Z1869,(R (R Z5583 u56 56) u120 120),Z1869,Z1869⟩,⟨Z2674,Z6524,Z2674,Z2674⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨Z1192,(R (R Z5089 u22 22) u78 78),Z1192,Z1192⟩,⟨Z2054,(R Z5868 u112 112),Z2054,Z2054⟩,⟨Z2965,Z6739,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),(R Z4556 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1364,(R Z5225 u32 32),Z1364,Z1364⟩,⟨(R u43 Z2249 43),(R Z6132 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7229 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z7778,(R u65 Z32 65)⟩,⟨(R Z931 u81 81),(R Z4866 u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1617,(R Z5419 u22 22),Z1617,Z1617⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3719,Z192,Z192⟩,⟨(R u93 Z1077 93),Z4996,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1892 45),(R Z5666 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R Z6562 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,(R Z4084 u32 32),Z359,Z359⟩,⟨(R Z1276 u29 29),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5980,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R Z6839 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4636 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1415,(R (R (R Z5273 u32 32) u56 56) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2311 45),Z6182,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3195,Z7406,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4903,Z980,Z980⟩,⟨Z1745,(R (R (R Z5490 u22 22) u56 56) u120 120),Z1745,Z1745⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R Z1143 u88 88),(R (R (R Z5047 u56 56) u112 112) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1982,(R Z5768 u32 32),Z1982,Z1982⟩,⟨(R Z2782 u120 120),Z6602,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z392,(R Z4168 u78 78),Z392,Z392⟩,⟨Z1314,(R Z5163 u78 78),Z1314,Z1314⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z6902,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4746 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1505 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),Z6226,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3236,Z7460,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,(R Z4927 u32 32),Z997,Z997⟩,⟨(R u43 Z1789 43),(R Z5542 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6478 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3843,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R Z5070 u78 78),Z1160,Z1160⟩,⟨Z2020,(R Z5788 u32 32),Z2020,Z2020⟩,⟨(R Z2834 u120 120),Z6666,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z472,(R Z4296 u112 112),Z472,Z472⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨(R u107 Z2232 107),Z6076,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3095,Z7086,Z3095,Z3095⟩⟩,⟨⟨(R Z773 u80 80),Z4778,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1546 93),Z5346,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6324,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3294,Z7565,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R Z7734 u92 92),(R u1 Z14 1)⟩,⟨(R Z905 u22 22),Z4824,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1603,Z5402,Z1603,Z1603⟩,⟨(R u113 Z2508 113),Z6366,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3637,Z178,Z178⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4961 u22 22) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1877,(R (R Z5594 u56 56) u120 120),Z1877,Z1877⟩,⟨(R Z2679 u120 120),(R Z6536 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z347,Z3885,Z347,Z347⟩,⟨(R Z1196 u88 88),(R (R Z5096 u22 22) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2064,Z5875,Z2064,Z2064⟩,⟨Z2972,Z6797,Z2972,Z2972⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4575 u32 32) u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1382,Z5233,Z1382,Z1382⟩,⟨(R u107 Z2270 107),Z6140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3167,(R Z7248 u92 92),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7783,(R u1 Z38 1)⟩,⟨Z936,(R Z4884 u112 112),Z936,Z936⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5428 u22 22),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R Z6404 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1091 u81 81),(R (R Z5016 u32 32) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1939,(R Z5688 u112 112),Z1939,Z1939⟩,⟨(R (R Z2756 u22 22) u56 56),Z6570,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4104 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,(R Z5118 u78 78),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5990 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2995,Z6851,Z2995,Z2995⟩⟩,⟨⟨Z589,(R (R (R Z4696 u56 56) u112 112) u120 120),Z589,Z589⟩,⟨Z1422,(R Z5287 u112 112),Z1422,Z1422⟩,⟨(R u109 Z2315 109),Z6190,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3202,(R Z7429 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u81 81),(R Z4907 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,(R (R Z5501 u22 22) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6446,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3810,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1148,(R (R Z5051 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1988,(R (R (R Z5775 u32 32) u56 56) u120 120),Z1988,Z1988⟩,⟨(R Z2786 u120 120),Z6618,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4184 u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1318,(R (R Z5178 u78 78) u112 112),Z1318,Z1318⟩,⟨(R u43 Z2211 43),Z6026,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3052,Z6937,Z3052,Z3052⟩⟩,⟨⟨Z679,(R (R Z4753 u22 22) u78 78),Z679,Z679⟩,⟨(R u93 Z1510 93),(R (R Z5317 u22 22) u32 32),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2333 45),Z6296,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3255,(R Z7507 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨Z1001,(R (R Z4933 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z5548 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,(R Z6488 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,⟨Z1165,(R Z5074 u78 78),Z1165,Z1165⟩,⟨Z2032,(R Z5809 u112 112),Z2032,Z2032⟩,⟨(R Z2838 u120 120),Z6680,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z484,(R Z4359 u22 22),Z484,Z484⟩,⟨Z1350,(R Z5203 u112 112),Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z6096,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3102 u92 92),Z7137,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4789 u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1552 93),Z5357,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3313 u112 112),Z7598,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R Z7739 u92 92),(R u65 Z20 65)⟩,⟨Z920,(R Z4839 u32 32),Z920,Z920⟩,⟨Z1607,(R Z5409 u112 112),Z1607,Z1607⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,Z3684,Z184,Z184⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z4969 u32 32),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1883,(R (R (R Z5613 u32 32) u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R Z6544 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z351,Z3984,Z351,Z351⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R Z5100 u22 22) u78 78),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2082,Z5958,Z2082,Z2082⟩,⟨Z2978,Z6810,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z548 107),(R Z4588 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R (R Z5243 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z6154,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3176,Z7261,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7787,(R u1 Z42 1)⟩,⟨Z959,(R Z4895 u112 112),Z959,Z959⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5438 u22 22) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5032 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1956,(R Z5754 u32 32),Z1956,Z1956⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨Z369,Z4120,Z369,Z369⟩,⟨(R u93 Z1293 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z5998,Z2176,Z2176⟩,⟨(R u43 Z3005 43),Z6860,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4716 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1434 u32 32),(R (R Z5299 u56 56) u120 120),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2320 109),Z6202,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,(R Z7448 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R (R Z4916 u78 78) u112 112),Z989,Z989⟩,⟨Z1772,(R (R (R Z5505 u22 22) u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3816,Z277,Z277⟩,⟨Z1152,(R Z5057 u78 78),Z1152,Z1152⟩,⟨Z1993,(R (R Z5780 u32 32) u112 112),Z1993,Z1993⟩,⟨(R Z2810 u56 56),Z6634,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4204,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),Z1322,Z1322⟩,⟨(R u43 Z2223 43),Z6044,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3075,(R Z6999 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z688,(R (R Z4763 u78 78) u112 112),Z688,Z688⟩,⟨(R u93 Z1516 93),(R Z5324 u22 22),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),Z6306,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3262,Z7531,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z162,Z3585,Z162,Z162⟩,⟨Z1005,(R Z4937 u22 22),Z1005,Z1005⟩,⟨Z1840,(R (R Z5568 u56 56) u120 120),Z1840,Z1840⟩,⟨(R Z2653 u56 56),Z6498,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z323,Z3863,Z323,Z323⟩,⟨Z1174,(R Z5080 u78 78),Z1174,Z1174⟩,⟨Z2044,(R (R (R Z5828 u56 56) u112 112) u120 120),Z2044,Z2044⟩,⟨(R u113 Z2928 113),Z6690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,(R Z4384 u32 32),Z495,Z495⟩,⟨(R Z1354 u92 92),(R Z5209 u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2240 107),Z6112,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),Z7142,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4800 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1560,(R (R Z5377 u32 32) u112 112),Z1560,Z1560⟩,⟨(R u49 Z2490 49),Z6340,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R (R Z7643 u88 88) u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7773,(R u65 Z25 65)⟩,⟨Z924,(R Z4862 u32 32),Z924,Z924⟩,⟨(R u93 Z1612 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6388,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z188,Z3708,Z188,Z188⟩,⟨(R u93 Z1070 93),Z4982,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1887,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z6554 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4052 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5106 u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R (R Z2099 u112 112) u120 120),Z5972,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2985,(R Z6821 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u107 Z557 107),(R Z4604 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1408 u92 92),(R Z5253 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),Z6164,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3181,Z7270,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7796,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4899 u56 56) u120 120),Z969,Z969⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z5469 u22 22) u32 32) u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,(R (R Z5043 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1972,(R Z5759 u32 32),Z1972,Z1972⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z373 16),(R Z4136 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1308,(R (R (R Z5152 u32 32) u78 78) u112 112),Z1308,Z1308⟩,⟨Z2197,Z6010,Z2197,Z2197⟩,⟨(R u107 Z3031 107),Z6871,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4734,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R Z5304 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6216,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3220,Z7455,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R Z4920 u78 78),Z993,Z993⟩,⟨Z1780,(R (R Z5517 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R Z6466 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z1156,(R (R Z5063 u32 32) u78 78),Z1156,Z1156⟩,⟨Z2006,(R (R (R Z5784 u32 32) u56 56) u120 120),Z2006,Z2006⟩,⟨Z2830,Z6646,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),(R Z4236 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R Z6056 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3083,Z7005,Z3083,Z3083⟩⟩,⟨⟨Z750,(R Z4769 u22 22),Z750,Z750⟩,⟨Z1538,(R Z5335 u112 112),Z1538,Z1538⟩,⟨(R (R Z2381 u78 78) u112 112),Z6316,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3267,Z7535,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z166,Z3602,Z166,Z166⟩,⟨Z1009,Z4946,Z1009,Z1009⟩,⟨Z1850,(R Z5579 u112 112),Z1850,Z1850⟩,⟨Z2664,Z6514,Z2664,Z2664⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨Z1188,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1188,Z1188⟩,⟨Z2049,(R (R (R Z5863 u56 56) u112 112) u120 120),Z2049,Z2049⟩,⟨Z2946,Z6702,Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),Z4440,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u92 92),(R Z5219 u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2245 43),Z6120,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7193,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4808 u22 22) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1590,Z5382,Z1590,Z1590⟩,⟨(R u49 Z2495 49),Z6348,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,(R Z7654 u88 88),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30843 ok30843)
