import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958065) (lf 8781587005880947834894) (lf 57349)) (node (lf 10671579283) (lf 92369915805724) (lf 9002947953457562779696) (lf 10671579283)) (node (lf 100617327796375) (lf 7084306415907579953182) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206733) (lf 1004407181648838694) (lf 15101206733) (lf 15101206733))) (node (node (lf 79791760533807327459983364) (lf 2072813) (lf 882795697656070180) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 954875284275494988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 5973385289) (lf 6124958618387998687240) (lf 5973385289) (lf 5973385289))) (node (node (lf 43431850270731) (lf 3522847) (lf 8560036937906308562980) (lf 43431850270731)) (node (lf 3959775243) (lf 9371810759746200797200) (lf 3959775243) (lf 3959775243)) (node (lf 125907840344261) (lf 9298167925027583557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 9003074032256896827400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 8560090982201348735014) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 756691601501437980) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082885) (lf 1062965519932293132) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760168) (lf 8707655913298387664908) (lf 1621353597059760168) (lf 1621353597059760168)))) (node (node (node (lf 1597587) (lf 16443662515) (lf 6125057704176870785044) (lf 1597587)) (node (lf 10551960982613777399822) (lf 819747502097350696) (lf 8707746006181656166450) (lf 10551960982613777399822)) (node (lf 4362543145) (lf 7379562407478526738462) (lf 4362543145) (lf 4362543145)) (node (lf 64327135043605) (lf 950360688256548912) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187435657) (lf 9408965512754617893054) (lf 792727003643379754) (lf 110511187435657)) (node (lf 22542605918217) (lf 1135030262339436640) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405495) (lf 7822284278442500816950) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 828750301493657608) (lf 679963) (lf 679963))) (node (node (lf 1187857) (lf 3326257) (lf 7674638258362913259556) (lf 1187857)) (node (lf 59926403964965) (lf 837753097467166744) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 123158993305676) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351))) (node (node (lf 1237015) (lf 3178857) (lf 6789194546121779052586) (lf 1237015)) (node (lf 12953460881) (lf 900812289282998300) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 950360686377500692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 8781587004781436207116) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221568645) (lf 2023543) (lf 9002776801278559600660) (lf 13221568645)) (node (lf 123705863954585) (lf 900819991971561526) (lf 8707746009480191049784) (lf 123705863954585)) (node (lf 11585104751532957909018) (lf 9371900839435329765406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003002018649834406036) (lf 1098994319501459506) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10403045515) (lf 3318163) (lf 1062946279820984368) (lf 10403045515)) (node (lf 57727649128457) (lf 864770297587531792) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 139650191573046) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 6789149491433807593480) (lf 2056395) (lf 2056395))) (node (node (lf 79724190736521) (lf 3440961) (lf 8560118002699601379364) (lf 79724190736521)) (node (lf 130304007577765) (lf 9371720692151699734552) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 630578720192692232) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1071944681640542220) (lf 7315693637) (lf 7315693637))) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 8560145027595900534826) (lf 10330428896601853558792)) (node (lf 1089971177395601554) (lf 864793387331960860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191291231262545068174) (lf 122607895838776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845393964) (lf 882793497424855054) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 13355786375) (lf 16980599027) (lf 8707691946493453205524) (lf 13355786375)) (node (lf 417827) (lf 1144016570873266234) (lf 9003074065242245660740) (lf 417827)) (node (lf 9224227823600260169882) (lf 105564391079976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827033) (lf 1062965523690389572) (lf 1827033) (lf 1827033))) (node (node (lf 81000834017453136196747268) (lf 3522833) (lf 1062953976402378814) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 7600815242275805528080) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581233) (lf 139650460008506) (lf 1581233) (lf 1581233)) (node (lf 15101305037) (lf 9002812823478508863496) (lf 15101305037) (lf 15101305037))) (node (node (lf 97317584773257) (lf 3359055) (lf 9003074047650059616292) (lf 97317584773257)) (node (lf 4228259855) (lf 7527172385566955733016) (lf 4228259855) (lf 4228259855)) (node (lf 13758980235) (lf 116009215295500) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 8560036924712169029644) (lf 1892455) (lf 1892455))) (node (node (lf 101715631349897) (lf 10939924496) (lf 8707664940288851722288) (lf 101715631349897)) (node (lf 31339772796967) (lf 1144024264971190300) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632502292496) (lf 1004403882979688484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438291535) (lf 8560054940210190172174) (lf 69826438291535) (lf 69826438291535))))) (node (node (node (node (lf 1138821) (lf 15906709681) (lf 738678309751390228) (lf 1138821)) (node (lf 12550627467) (lf 102265520603164) (lf 9003083061446384140336) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 9297915704756752678942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085524113) (lf 950357389318963242) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 79791760605869320014209028) (lf 16980484317) (lf 1071946882005975076) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 13691805772) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 5973286937) (lf 8781289765007005958152) (lf 5973286937) (lf 5973286937))) (node (node (lf 5301854223) (lf 3309861) (lf 6567806592340562624548) (lf 5301854223)) (node (lf 129205167038635) (lf 8265060158517142978576) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 7822338331533634011208) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272225) (lf 6272532573176966791180) (lf 15101272225) (lf 15101272225))) (node (node (lf 1946361877) (lf 3318163) (lf 8560118003799113007142) (lf 1946361877)) (node (lf 35737416605713) (lf 864777994168942620) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 950352989393338382) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353596925313064) (lf 8560090967907697573900) (lf 1621353596925313064) (lf 1621353596925313064)))) (node (node (node (lf 1409359877) (lf 2007157) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 105014166282395) (lf 11275624488) (lf 9002947954557074407474) (lf 105014166282395)) (node (lf 106115288719529) (lf 105563719991326) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726246480931749908) (lf 1044957720908464176) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 7379382255801213173892) (lf 2089185) (lf 882798996190953514) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 17046986878) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 7527172402059630149686) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608356753915930) (lf 1062937482117349384) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 26939175854089) (lf 3359031) (lf 9002803831672416895012) (lf 26939175854089)) (node (lf 59926672416781) (lf 927825091356753944) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 116562057658446) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891))) (node (node (lf 10268893331) (lf 3342697) (lf 8707655929791062081578) (lf 10268893331)) (node (lf 3691405331) (lf 1008898681950502940) (lf 3691405331) (lf 3691405331)) (node (lf 61028331806735) (lf 1062965520469164052) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 8781713105571002810380) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 11074183301) (lf 8523800631) (lf 7674638249566820237332) (lf 11074183301)) (node (lf 106113677861009) (lf 1008906383028650038) (lf 8781587028970692018232) (lf 106113677861009)) (node (lf 12819325099) (lf 138549069316126) (lf 12819325099) (lf 12819325099)) (node (lf 729159) (lf 1044951124375568440) (lf 729159) (lf 729159))) (node (node (lf 13624500363) (lf 3227913) (lf 855781796473192498) (lf 13624500363)) (node (lf 92919941079177) (lf 1008885487810871312) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028280) (lf 105565599039546) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810525) (lf 6494019600652427411464) (lf 1810525) (lf 1810525))) (node (node (lf 88520417992841) (lf 3547567) (lf 7674701308757696561188) (lf 88520417992841)) (node (lf 11611185293) (lf 7600878297068635340824) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 1004393985495842824) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 6567779557548658819084) (lf 6778560549) (lf 6778560549))) (node (node (lf 10330573028832560971784) (lf 3473789) (lf 9002893906963499352106) (lf 10330573028832560971784)) (node (lf 3825623061) (lf 918839882200645660) (lf 3825623061) (lf 3825623061)) (node (lf 1712209) (lf 129756533358700) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1098966279539032078) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11208417415) (lf 17114816747) (lf 9002866873271107174420) (lf 11208417415)) (node (lf 1466531) (lf 12886237248) (lf 9003083079038570184784) (lf 1466531)) (node (lf 16980123821) (lf 7822338313941447966760) (lf 16980123821) (lf 16980123821)) (node (lf 1728711) (lf 1062977069569114216) (lf 1728711) (lf 1728711))) (node (node (lf 112711552835723) (lf 3424537) (lf 1044949473497514064) (lf 112711552835723)) (node (lf 128104984289417) (lf 7527046280379342618640) (lf 128104984289417) (lf 128104984289417)) (node (lf 1597507) (lf 8265042170506912530496) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 8707691939896383438856) (lf 16980353229) (lf 16980353229))) (node (node (lf 7674638247921714299016) (lf 3211601) (lf 6789167522324991524902) (lf 7674638247921714299016)) (node (lf 2886000655) (lf 7822338305145354944536) (lf 2886000655) (lf 2886000655)) (node (lf 8634004080183119200394) (lf 950350790235832332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 6789167508031340363788) (lf 16040927463) (lf 16040927463))) (node (node (lf 6789122479188201341064) (lf 756694357796782104) (lf 7231952435987167510576) (lf 6789122479188201341064)) (node (lf 93696104730989123407855638) (lf 1144026463994478620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 1004417077119418404) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 7010555459613533536270) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1138823) (lf 1908945) (lf 801728704534691860) (lf 1138823)) (node (lf 1279072873654468628) (lf 286748) (lf 8707691962986127622194) (lf 1279072873654468628)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 950373881993625642) (lf 942163) (lf 942163))) (node (node (lf 92919001325703) (lf 14093884496544365527102) (lf 801732003874881574) (lf 92919001325703)) (node (lf 819747502366670982) (lf 13826023502) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705591) (lf 123156845821996) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 6789068426640514777096) (lf 15101272265) (lf 15101272265))) (node (node (lf 113809185431687) (lf 3309863) (lf 7674611236765148987428) (lf 113809185431687)) (node (lf 1053936882281627786) (lf 116557896908816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 9298113886230101524552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 8559928838321111941132) (lf 876645) (lf 876645))) (node (node (lf 117108257235091) (lf 3473761) (lf 9002893904764476096550) (lf 117108257235091)) (node (lf 97318390276241) (lf 954849988058529820) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323533) (lf 1071979316391034894) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 7231952416195958210572) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2483134469) (lf 139104664576213) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 105014032031887) (lf 1144006675268616232) (lf 9003083062545895768114) (lf 105014032031887)) (node (lf 864792845495894168) (lf 7822320294045380313118) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311307415701) (lf 950360688390766642) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7379454317793767399556) (lf 16980385985) (lf 1071950180540858410) (lf 7379454317793767399556)) (node (lf 31339370061861) (lf 7084234350616960499728) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866527) (lf 7822347328837284118582) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 6567779555349635563528) (lf 2056413) (lf 2056413))) (node (node (lf 44531361882121) (lf 3522871) (lf 7674647265562168016932) (lf 44531361882121)) (node (lf 97318390292621) (lf 1143997876691763224) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 123159530176596) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 792721504743063564) (lf 1990819) (lf 1990819))) (node (node (lf 10671546515) (lf 3309933) (lf 8707664936990316838954) (lf 10671546515)) (node (lf 63225610002451) (lf 954857684640038940) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929432590) (lf 122606553661476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 6789068429939049660430) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1105927) (lf 17114783927) (lf 7010564470111323176980) (lf 1105927)) (node (lf 1008894837821472912) (lf 1144014371850010678) (lf 9003056044246666379320) (lf 1008894837821472912)) (node (lf 12550824091) (lf 7084369471799921393704) (lf 12550824091) (lf 12550824091)) (node (lf 974931) (lf 1098994319904112696) (lf 974931) (lf 974931))) (node (node (lf 24740957921293) (lf 3195149) (lf 1098976176351641650) (lf 24740957921293)) (node (lf 128104984289447) (lf 6862900443329807499280) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575609) (lf 113262180548666) (lf 12953575609) (lf 12953575609)) (node (lf 6510321693) (lf 9002776794681489833992) (lf 6510321693) (lf 6510321693))) (node (node (lf 114909770817679) (lf 3293509) (lf 9002866882067200196644) (lf 114909770817679)) (node (lf 8707655931444491223180) (lf 7084387477402337886232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 950357387037261832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 7674584201973245181964) (lf 15638241445) (lf 15638241445))) (node (node (lf 88520954929289) (lf 3383707) (lf 8707908131370195288106) (lf 88520954929289)) (node (lf 7852154901) (lf 12885426204) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 1004393987374891044) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 7674584203072756809742) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 13745036271623) (lf 9372081034555501134010) (lf 9002947938064399990804) (lf 13745036271623)) (node (lf 88255274378863047984037892) (lf 927851487487967304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551351525548) (lf 123156577386536) (lf 138551351525548) (lf 138551351525548)) (node (lf 2023647) (lf 5239505895649074839560) (lf 2023647) (lf 2023647))) (node (node (lf 112711552835717) (lf 3473693) (lf 1071986464424575084) (lf 112711552835717)) (node (lf 8560081976655523119240) (lf 100065222246416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 8781505937789120135176) (lf 1040479) (lf 1040479))) (node (node (lf 1204243) (lf 3391829) (lf 6789194543922755797030) (lf 1204243)) (node (lf 7449436175) (lf 113259898847256) (lf 7449436175) (lf 7449436175)) (node (lf 59928551710733) (lf 950360685840629772) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 8707628891700623392780) (lf 16577847527) (lf 16577847527))) (node (node (lf 7969822190145161576584) (lf 864780748853870616) (lf 9002839867066505691184) (lf 7969822190145161576584)) (node (lf 101717107957911) (lf 1144027563506122780) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448521) (lf 1071972720797663268) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 8781451897892126474254) (lf 17114718415) (lf 17114718415))))) (node (node (node (node (lf 1204363) (lf 1071986469257216176) (lf 1044923084413141012) (lf 1204363)) (node (lf 1302559) (lf 138549404860444) (lf 8560145031993947045938) (lf 1302559)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 1990867) (lf 1071972721200316458) (lf 1990867) (lf 1990867))) (node (node (lf 110510650499205) (lf 17114783983) (lf 936839992696242214) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 15033172003) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309023) (lf 102266795671606) (lf 4228309023) (lf 4228309023)) (node (lf 761931) (lf 738678308946083848) (lf 761931) (lf 761931))) (node (node (lf 927820697673220230) (lf 3309867) (lf 6567833613938326896676) (lf 927820697673220230)) (node (lf 26941055131685) (lf 139647641436176) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 139651399532616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 720657313635139596) (lf 1925349) (lf 1925349))) (node (node (lf 116558434312338) (lf 3162467) (lf 9003056034351061729318) (lf 116558434312338)) (node (lf 11879686289) (lf 1144001175226662940) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 1004392886789505044) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 8781478918390379118604) (lf 1925227) (lf 1925227)))) (node (node (node (lf 4630814725) (lf 138554908754132) (lf 6494019607249497178132) (lf 4630814725)) (node (lf 8191210140627843072142) (lf 11544059948) (lf 8781505964177399201848) (lf 8191210140627843072142)) (node (lf 1531963) (lf 112160789856286) (lf 1531963) (lf 1531963)) (node (lf 134705007206549) (lf 950373882530496562) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 9597722763) (lf 3187075) (lf 855780696961564720) (lf 9597722763)) (node (lf 57728185999397) (lf 756683904920027152) (lf 57728185999397) (lf 57728185999397)) (node (lf 9371810785588751548574) (lf 9371900852629469298742) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 8781388844198808289288) (lf 1826971) (lf 1826971))) (node (node (lf 10035389073414974177288) (lf 3522875) (lf 9002812838871671652388) (lf 10035389073414974177288)) (node (lf 15906218155) (lf 7822176175558769311768) (lf 15906218155) (lf 15906218155)) (node (lf 99135164195684672269221896) (lf 9372081013107238862932) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 882793497290637324) (lf 7852597349) (lf 7852597349))) (node (node (lf 12282159239) (lf 3252619) (lf 7674674290458467172394) (lf 12282159239)) (node (lf 133602945163411) (lf 864791188308672540) (lf 133602945163411) (lf 133602945163411)) (node (lf 113813078204559) (lf 116010289201200) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792429645) (lf 792721504877281294) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 4764803079) (lf 8523849851) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 1008911880453030032) (lf 12483584058) (lf 8707746012778725933118) (lf 1008911880453030032)) (node (lf 105015911276715) (lf 7527136365566029725736) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 1071979319612260414) (lf 581655) (lf 581655))) (node (node (lf 80999653353768227677749252) (lf 3375377) (lf 1044936279357980728) (lf 80999653353768227677749252)) (node (lf 101716705222821) (lf 9371657637358869921808) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953526449) (lf 9371900854828492554298) (lf 12953526449) (lf 12953526449)) (node (lf 8389369933) (lf 8560081958509419560968) (lf 8389369933) (lf 8389369933))) (node (node (lf 114908697043081) (lf 3424585) (lf 8781587017975575740452) (lf 114908697043081)) (node (lf 7449485355) (lf 7379562404179991855128) (lf 7449485355) (lf 7449485355)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 6272640659568023879692) (lf 16443547845) (lf 16443547845))) (node (node (lf 119307817394325) (lf 3506559) (lf 9003074050948594499626) (lf 119307817394325)) (node (lf 7852040213) (lf 927851479636181020) (lf 7852040213) (lf 7852040213)) (node (lf 44535388905489) (lf 1004399484933111844) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 6789149494732342476814) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 40133852274697) (lf 2072827) (lf 792723705108496420) (lf 40133852274697)) (node (lf 774711505958748292) (lf 1135017068199903304) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244535) (lf 139649252048936) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023575) (lf 7674476113383164837896) (lf 2023575) (lf 2023575))) (node (node (lf 918828891648401546) (lf 3408159) (lf 6494001601647080685604) (lf 918828891648401546)) (node (lf 1400875) (lf 7527136352371890192400) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 8781587002582412951560) (lf 2089183) (lf 2089183))) (node (node (lf 10403094675) (lf 3424599) (lf 8707655927592038826022) (lf 10403094675)) (node (lf 7449600015) (lf 9371900836136794882072) (lf 7449600015) (lf 7449600015)) (node (lf 59928551661581) (lf 950367282910494732) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 6789194529629104635916) (lf 15503777959) (lf 15503777959))) (node (node (lf 3959660571) (lf 10201096216) (lf 9002866888664269963312) (lf 3959660571)) (node (lf 101717107859607) (lf 1135030259721961500) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448465) (lf 950352991003951142) (lf 14027448465) (lf 14027448465)) (node (lf 1958121) (lf 9002839848374808018958) (lf 1958121) (lf 1958121)))))) (node (node (node (node (node (lf 90117) (lf 16040730801) (lf 8707908115977032499214) (lf 90117)) (node (lf 10671579275) (lf 94568939094044) (lf 8707908134668730171440) (lf 10671579275)) (node (lf 105015642742935) (lf 7822176178857304195102) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 1062965521677123622) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 79791760605864921497911300) (lf 2072797) (lf 936838893184614436) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 13690830883) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 7527172396562072010796) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973385241) (lf 6493893499862860808200) (lf 5973385241) (lf 5973385241))) (node (node (lf 2080514063) (lf 3178789) (lf 8781397866791225835556) (lf 2080514063)) (node (lf 7181131819) (lf 7527172381168909221904) (lf 7181131819) (lf 7181131819)) (node (lf 112713432342661) (lf 9371954901322555981888) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 5460875833932270125068) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1220629) (lf 3473755) (lf 8781451911086266007590) (lf 1220629)) (node (lf 3288670225) (lf 774706000279355420) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082829) (lf 1062972117002059788) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282128667113555558440) (lf 9002803818478277361676) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 7158066364012550996100) (lf 16577880243) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 837761900606865448) (lf 9002893911361545863218) (lf 10551960982613777367054)) (node (lf 4362543129) (lf 7600923336363444011038) (lf 4362543129) (lf 4362543129)) (node (lf 102762974726248130400632900) (lf 1004403883784994864) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110512261177481) (lf 2089213) (lf 801734202898137130) (lf 110512261177481)) (node (lf 57727112241189) (lf 1144037461594194016) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405471) (lf 8265006136212335362102) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 855771899257929736) (lf 1007691) (lf 1007691))) (node (node (lf 9346855575561) (lf 3326259) (lf 8560081973902582349860) (lf 9346855575561)) (node (lf 59926403964941) (lf 864774695634042904) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 9298167931624653324364) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 6789068428839538032652) (lf 1990887) (lf 1990887))) (node (node (lf 2080579607) (lf 3211625) (lf 7010555475006696325162) (lf 2080579607)) (node (lf 864788446778294416) (lf 918826688060915740) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854107422429315212) (lf 950367283447365652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 9002947933666353479692) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 10000375941) (lf 8523800691) (lf 6567833605142233874452) (lf 10000375941)) (node (lf 106113677910161) (lf 918834390481076278) (lf 9002893914660080746552) (lf 106113677910161)) (node (lf 11585104751532957843482) (lf 123155906297886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9002984002601856041108) (lf 1099000916571226162) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 11476787339) (lf 3326211) (lf 1071953479075741744) (lf 11476787339)) (node (lf 57728185999369) (lf 900799095143366672) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356228145) (lf 7379562422871689527354) (lf 35738356228145) (lf 35738356228145)) (node (lf 1663131) (lf 7674593206973476683784) (lf 1663131) (lf 1663131))) (node (node (lf 88520417992845) (lf 3473729) (lf 8707691955289546227748) (lf 88520417992845)) (node (lf 11879686285) (lf 7084369463003828371480) (lf 11879686285) (lf 11879686285)) (node (lf 128107132035269) (lf 950340894362599432) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605))) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 8707718980185845383210) (lf 10330573011789929414664)) (node (lf 1089973376418857106) (lf 1008908577555300380) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125297806) (lf 122608298491966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824868412175078228012) (lf 936836692953399310) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 10134610055) (lf 16980599019) (lf 8781478922788425629716) (lf 10134610055)) (node (lf 1351843) (lf 900825489529700416) (lf 9003083072441500418116) (lf 1351843)) (node (lf 12953542829) (lf 7527172394363048755240) (lf 12953542829) (lf 12953542829)) (node (lf 1777863) (lf 1098994320709419076) (lf 1777863) (lf 1777863))) (node (node (lf 81000834017453136398098436) (lf 3358995) (lf 1071961175657136190) (lf 81000834017453136398098436)) (node (lf 128104447385737) (lf 8264898028930557345808) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581217) (lf 7527172407557188288576) (lf 1581217) (lf 1581217)) (node (lf 16980386013) (lf 7010591485112017682440) (lf 16980386013) (lf 16980386013))) (node (node (lf 114910844690577) (lf 3408207) (lf 9003083054849314373668) (lf 114910844690577)) (node (lf 7449600049) (lf 109961363914776) (lf 7449600049) (lf 7449600049)) (node (lf 15772278987) (lf 122606285062156) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 9002758782482003574796) (lf 7449944167) (lf 7449944167))) (node (node (lf 119307817394313) (lf 9664225296) (lf 8781451916583824146480) (lf 119307817394313)) (node (lf 34638307680295) (lf 954875276826345500) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396644407632502259728) (lf 950363985986175012) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735143) (lf 8707628892800135020558) (lf 8523735143) (lf 8523735143))))) (node (node (node (node (lf 1204357) (lf 1941713) (lf 747685509006147604) (lf 1204357)) (node (lf 837756402512576650) (lf 105564055535644) (lf 7010591508201761865778) (lf 837756402512576650)) (node (lf 9076653869361651925142) (lf 94568603549726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027399313) (lf 950360687853895722) (lf 14027399313) (lf 14027399313))) (node (node (lf 84122371432583) (lf 2089087) (lf 1098968479770247204) (lf 84122371432583)) (node (lf 127005875314855) (lf 1135019267223158860) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956063) (lf 112161729380396) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 720657313366704136) (lf 15101272277) (lf 15101272277))) (node (node (lf 87420906365067) (lf 3326245) (lf 6789167521225479897124) (lf 87420906365067)) (node (lf 129204227498123) (lf 112159850332176) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 6493893502061884063756) (lf 15101206689) (lf 15101206689))) (node (node (lf 46731190542357) (lf 3375457) (lf 8707691956389057855526) (lf 46731190542357)) (node (lf 35737416572945) (lf 900806791724777500) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323589) (lf 1004396184921784334) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 8707664920497642422284) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 2483101701) (lf 8389566579) (lf 7010501419716539875348) (lf 2483101701)) (node (lf 88521357582479) (lf 13087604776) (lf 8781695112063214223410) (lf 88521357582479)) (node (lf 106115288719513) (lf 9298023791147809767454) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510599237829) (lf 1062965522348212272) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 7379454313395251101828) (lf 2089153) (lf 936842191719497770) (lf 7379454313395251101828)) (node (lf 31338833174537) (lf 17047249022) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117023) (lf 7822320307239519846454) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827037) (lf 1098966279136378888) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898505) (lf 3408183) (lf 6789203550022498926628) (lf 44531361898505)) (node (lf 59926403915789) (lf 954846689523630104) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 123159127523406) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 738678309214519308) (lf 1925315) (lf 1925315))) (node (node (lf 10671562903) (lf 3178861) (lf 9002803834970951778346) (lf 10671562903)) (node (lf 7717969971) (lf 11274616860) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929465414) (lf 90170691575844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 13221666949) (lf 17114783987) (lf 8707655917696434176020) (lf 13221666949)) (node (lf 123705863905425) (lf 12215148598) (lf 9002947957855609290808) (lf 123705863905425)) (node (lf 12819325083) (lf 139648580960286) (lf 12819325083) (lf 12819325083)) (node (lf 974937) (lf 1044957721445335096) (lf 974937) (lf 974937))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 936846589766008882) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 9663905808) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028272) (lf 9371810782835944980538) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 6789167505832317108232) (lf 6510321749) (lf 6510321749))) (node (node (lf 97316511015049) (lf 3178821) (lf 8560145024297365651492) (lf 97316511015049)) (node (lf 15906218149) (lf 7822239225953552613400) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906121) (lf 950352988990685192) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 6789140486433576091660) (lf 15906709733) (lf 15906709733))) (node (node (lf 88520954929301) (lf 3506557) (lf 8560226092389193351210) (lf 88520954929301)) (node (lf 7852204083) (lf 927847081589604380) (lf 7852204083) (lf 7852204083)) (node (lf 44535523156041) (lf 129757338665068) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 6567779558648170446862) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13356032135) (lf 17114816699) (lf 7674728321559367811092) (lf 13356032135)) (node (lf 1351717) (lf 13087801408) (lf 8781713156148537688168) (lf 1351717)) (node (lf 12886425772) (lf 112161460944936) (lf 12886425772) (lf 12886425772)) (node (lf 2023635) (lf 1099005866588143720) (lf 2023635) (lf 2023635))) (node (node (lf 95117487743109) (lf 3375389) (lf 1098992669026058320) (lf 95117487743109)) (node (lf 128105521160329) (lf 94567664025616) (lf 128105521160329) (lf 128105521160329)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 9002839845076273135624) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 7674638256168252850316) (lf 3244369) (lf 8707628905994274553894) (lf 7674638256168252850316)) (node (lf 7449436199) (lf 112160387203096) (lf 7449436199) (lf 7449436199)) (node (lf 1679437) (lf 950352989259120652) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 7010528436916257636364) (lf 16577798375) (lf 16577798375))) (node (node (lf 7969714099905612644488) (lf 774708756306296856) (lf 7674674293757002055728) (lf 7969714099905612644488)) (node (lf 93696104730989123407757334) (lf 954876376337989660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448525) (lf 1044957720103157796) (lf 14027448525) (lf 14027448525)) (node (lf 16040943823) (lf 7674638246268285353998) (lf 16040943823) (lf 16040943823))))) (node (node (node (node (lf 1204359) (lf 1908913) (lf 828750302298963988) (lf 1204359)) (node (lf 1279072873654468620) (lf 1335324) (lf 8781478939281100046386) (lf 1279072873654468620)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 1044951123436044330) (lf 679955) (lf 679955))) (node (node (lf 110511187370119) (lf 14093884494345342271550) (lf 828753601639153702) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 14227767331) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341791) (lf 138550008840236) (lf 4228341791) (lf 4228341791)) (node (lf 15101272217) (lf 7674512142180183867400) (lf 15101272217) (lf 15101272217))) (node (node (lf 113810124972175) (lf 3326247) (lf 8707628904894762926116) (lf 113810124972175)) (node (lf 8633913990596238000266) (lf 123154966773776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 9371900862525073948744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 8707502790911056789516) (lf 876647) (lf 876647))) (node (node (lf 117108257235077) (lf 3490145) (lf 8560226090190170095654) (lf 117108257235077)) (node (lf 11879686313) (lf 1008893184392282140) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629957) (lf 116009215361044) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241449) (lf 7674674273965792755724) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 4630618117) (lf 139104664461525) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 8191075032088930599054) (lf 819749701120606252) (lf 7231979461982978293816) (lf 8191075032088930599054)) (node (lf 105565532897448) (lf 109961766567966) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704738771093) (lf 1004403883919212594) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1006739467) (lf 1843393) (lf 1098971778305130538) (lf 1006739467)) (node (lf 26940786647049) (lf 7526956208386795044880) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551833759) (lf 113261912113206) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 6789140484234552836104) (lf 1810587) (lf 1810587))) (node (node (lf 44533509398541) (lf 3359035) (lf 8560090981101837107236) (lf 44533509398541)) (node (lf 11611234469) (lf 86871619387416) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 9298167936022699835476) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 801728703997820940) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12282159251) (lf 3342701) (lf 9002812842170206535722) (lf 12282159251)) (node (lf 92487031319406406267060242) (lf 11543085084) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644899552838074382) (lf 122606687879206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 738678309348737038) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1006706695) (lf 16577781943) (lf 7231925398996240449556) (lf 1006706695)) (node (lf 1008911880453079192) (lf 864793393975787578) (lf 8781713129760258621496) (lf 1008911880453079192)) (node (lf 16845856947) (lf 100066832859176) (lf 16845856947) (lf 16845856947)) (node (lf 679959) (lf 1099000916973879352) (lf 679959) (lf 679959))) (node (node (lf 42333143965709) (lf 3244301) (lf 855785095008075832) (lf 42333143965709)) (node (lf 101716168335497) (lf 7084261372214724771856) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575601) (lf 8265096210403906191418) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 6789194527430081380360) (lf 6241820749) (lf 6241820749))) (node (node (lf 114910844559503) (lf 3342661) (lf 8707745998485074772004) (lf 114910844559503)) (node (lf 3288686631) (lf 7379535382582227583000) (lf 3288686631) (lf 3288686631)) (node (lf 8560262138234951729288) (lf 950360685572194312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413))) (node (node (lf 101715631349911) (lf 3408255) (lf 8781695107665167712298) (lf 101715631349911)) (node (lf 3825508373) (lf 1135012667535654940) (lf 3825508373) (lf 3825508373)) (node (lf 44535523123217) (lf 950352990869733412) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906480301) (lf 8560027918612425900046) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 13745036271621) (lf 2072701) (lf 9003074038853966594068) (lf 13745036271621)) (node (lf 95119098552453) (lf 954873083104755784) (lf 95119098552453) (lf 95119098552453)) (node (lf 16912957612) (lf 9298167911833444024360) (lf 16912957612) (lf 16912957612)) (node (lf 1826967) (lf 720652915320127496) (lf 1826967) (lf 1826967))) (node (node (lf 774698310208405636) (lf 3490077) (lf 1099008062188847212) (lf 774698310208405636)) (node (lf 8560118005452542083208) (lf 7084387473004291375120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 7822347334334842257472) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 7674728314962298044424) (lf 778271) (lf 778271))) (node (node (lf 3422724115) (lf 3424597) (lf 7010555472807673069606) (lf 3422724115)) (node (lf 4228177935) (lf 8265096191712208519192) (lf 4228177935) (lf 4228177935)) (node (lf 59928820162629) (lf 950363984375562252) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 8781415867995595816972) (lf 16040911047) (lf 16040911047))) (node (node (lf 7969822190145161560200) (lf 1008895936929988632) (lf 8560145030894435418160) (lf 7969822190145161560200)) (node (lf 135802102669491) (lf 1008922871206674460) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858284177) (lf 1071979317867429924) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144045712696983758) (lf 9002812826777043746830) (lf 1144045712696983758) (lf 1144045712696983758))))) (node (node (node (node (lf 1335435) (lf 7852679219) (lf 1062937482922655764) (lf 1335435)) (node (lf 17044242358287) (lf 139648916504604) (lf 8781505960878864318514) (lf 17044242358287)) (node (lf 35737953558569) (lf 8264979101420431556638) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728659) (lf 1071979318270083114) (lf 1728659) (lf 1728659))) (node (node (lf 92919001325701) (lf 17114783935) (lf 1062940782262845478) (lf 92919001325701)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 9297996782744185028662) (lf 8523341879) (lf 8523341879)) (node (lf 1007709) (lf 747685508200841224) (lf 1007709) (lf 1007709))) (node (node (lf 927828394321764490) (lf 3326251) (lf 6789194542823244169252) (lf 927828394321764490)) (node (lf 26941055131661) (lf 711652306021744664) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 113263388508236) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885))) (node (node (lf 954846693886673028) (lf 3195235) (lf 9003074048749571244070) (lf 954846693886673028)) (node (lf 106114751733905) (lf 819747494782369820) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132676) (lf 950350790772703252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 9002839847275296391180) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 9463472261) (lf 134706416615636) (lf 6567806583544469602324) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 13087637548) (lf 9002866893062316474424) (lf 8191210140077751713934)) (node (lf 34638576115755) (lf 113260301500446) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 1044951123972915250) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 10403029131) (lf 3195139) (lf 882802294725836848) (lf 10403029131)) (node (lf 57727112224777) (lf 774698303697944592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287689374) (lf 123157516910646) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1728715) (lf 9002749773083725561864) (lf 1728715) (lf 1728715))) (node (node (lf 10035389090457605750796) (lf 3350935) (lf 7010591500505180471332) (lf 10035389090457605750796)) (node (lf 130303739125901) (lf 92369177608216) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527523827993837576) (lf 138553498501216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258181) (lf 936836692819181580) (lf 7047258181) (lf 7047258181))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 8560118005998136262698) (lf 6715326495144419672198)) (node (lf 133603213598867) (lf 12214255644) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 122607358967856) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 801728704132038670) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 9597689991) (lf 8389615675) (lf 7010591491709087449108) (lf 9597689991)) (node (lf 303139) (lf 12482797626) (lf 9002947961154144174142) (lf 303139)) (node (lf 138001528610995) (lf 7600923341861002149928) (lf 138001528610995) (lf 138001528610995)) (node (lf 974871) (lf 1098994320306765886) (lf 974871) (lf 974871))) (node (node (lf 81000833945388945089052676) (lf 3408145) (lf 1062950677867495480) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 7084306408210998558736) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526433) (lf 123157785346106) (lf 12953526433) (lf 12953526433)) (node (lf 6241755165) (lf 6789203534629336137736) (lf 6241755165) (lf 6241755165))) (node (node (lf 97317584773261) (lf 3391821) (lf 9002947946860493013028) (lf 97317584773261)) (node (lf 4228259879) (lf 7822284261949826400280) (lf 4228259879) (lf 4228259879)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 6494001588452941152268) (lf 16443547813) (lf 16443547813))) (node (node (lf 101715094446217) (lf 3539327) (lf 9003083058147849257002) (lf 101715094446217)) (node (lf 1387139474911428628) (lf 954873077803057180) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 53331750395921) (lf 950357388916310052) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 8781397854696597929998) (lf 1957999) (lf 1957999)))) (node (node (node (lf 40134926016521) (lf 16980599029) (lf 801730904363253796) (lf 40134926016521)) (node (lf 1026915284316102818) (lf 1144024267454660680) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362592315) (lf 7822239236948668891180) (lf 4362592315) (lf 4362592315)) (node (lf 9076798002143725928598) (lf 9002641686692668473352) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 918828891447050372) (lf 3440927) (lf 6567788577942053109796) (lf 918828891447050372)) (node (lf 3959791659) (lf 7600923328666862616592) (lf 3959791659) (lf 3959791659)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 9002947931467330224136) (lf 1826975) (lf 1826975))) (node (node (lf 12013707411) (lf 3473751) (lf 9002803832771928522790) (lf 12013707411)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 936825693877698572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 7010555458514021908492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080595987) (lf 13087473688) (lf 8560172052492199690288) (lf 2080595987)) (node (lf 135802102669479) (lf 1144037459110920220) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 1004396186532397094) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 8560145012202737745934) (lf 16040927441) (lf 16040927441)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1941737) (lf 8781695092272004923406) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 100066497314844) (lf 9003056039848619868208) (lf 12550660251)) (node (lf 135802505322663) (lf 8264898036627138740254) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 950356289807319082) (lf 14027432081) (lf 14027432081))) (node (node (lf 79791760605869319544422404) (lf 16980549869) (lf 1044925284241702948) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 13691543628) (lf 3691323431) (lf 3691323431)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 7674485120582419595272) (lf 6510288969) (lf 6510288969))) (node (node (lf 43432789811215) (lf 3195173) (lf 9002758795676143108132) (lf 43432789811215)) (node (lf 90068884532266470469812234) (lf 109960827043856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 138551351017536) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 720654015100207116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 46730922074131) (lf 3490139) (lf 9002812839971183280166) (lf 46730922074131)) (node (lf 4362477585) (lf 819741997224149020) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871749) (lf 1098994316951322636) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 6789203536828359393292) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1089541) (lf 16846315699) (lf 6493992585651732906004) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 864783498371137576) (lf 8560226096787239862322) (lf 86441664369572064459407374)) (node (lf 3825541145) (lf 7822284265248361283614) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 1004407182319927344) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261243017) (lf 17114833121) (lf 828755800662409258) (lf 110512261243017)) (node (lf 31339370061863) (lf 16912769148) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117051) (lf 105565330604086) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 936836692550746120) (lf 614427) (lf 614427))) (node (node (lf 26939175854093) (lf 3375413) (lf 8707655926492527198244) (lf 26939175854093)) (node (lf 26941055082509) (lf 900803493189877784) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 138552156323916) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547))) (node (node (lf 3691192343) (lf 3228009) (lf 7231916403891613597738) (lf 3691192343)) (node (lf 1466419) (lf 927833887449874460) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 950373880517230612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 8781695091172493295628) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11074117765) (lf 7986896951) (lf 6789194534027151147028) (lf 11074117765)) (node (lf 123705863954577) (lf 954863187500105782) (lf 8560226100085774745656) (lf 123705863954577)) (node (lf 11585104749883086422042) (lf 9298167906335885885470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003002017000365523092) (lf 1004407182856798264) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624270987) (lf 3350935) (lf 1098975076840013872) (lf 13624270987)) (node (lf 97318121824421) (lf 918813493921284112) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047669808) (lf 7527136375461634375738) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056347) (lf 8560036922513145774088) (lf 2056347) (lf 2056347))) (node (node (lf 97316511015053) (lf 3506497) (lf 8781478931584518651940) (lf 97316511015053)) (node (lf 15906250925) (lf 7379517368183718068248) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 122606285029384) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549))) (node (node (lf 10330573028832560988180) (lf 3416479) (lf 8560172049193664806954) (lf 10330573028832560988180)) (node (lf 8929061901273685835922) (lf 12482723868) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125265038) (lf 107762877620292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944442740780) (lf 1062937482520002574) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 11208351879) (lf 16980598971) (lf 9002839851673342902292) (lf 11208351879)) (node (lf 1368227) (lf 918839888039215168) (lf 8781695128555888640080) (lf 1368227)) (node (lf 16980123835) (lf 7822320299542938452008) (lf 16980123835) (lf 16980123835)) (node (lf 2023641) (lf 1062965524495695952) (lf 2023641) (lf 2023641))) (node (node (lf 95117487743115) (lf 3375385) (lf 1098982773421408318) (lf 95117487743115)) (node (lf 101716705222793) (lf 92368640737296) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115288670369) (lf 7600959383852160712768) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 7674674271766769500168) (lf 14832804045) (lf 14832804045))) (node (node (lf 6493974569610265067656) (lf 3457359) (lf 6494019617145101828134) (lf 6493974569610265067656)) (node (lf 7449485327) (lf 9298059816646293913624) (lf 7449485327) (lf 7449485327)) (node (lf 13893197963) (lf 950349690724188172) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 6494019602851450667020) (lf 7047274535) (lf 7047274535))) (node (node (lf 119309428072601) (lf 13087408144) (lf 9002812845468741419056) (lf 119309428072601)) (node (lf 93694038668630720082395158) (lf 1008918473160097820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396644407632368042000) (lf 1004407181514620964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523735119) (lf 8781415869095107444750) (lf 8523735119) (lf 8523735119))))) (node (node (node (node (lf 1335429) (lf 1941681) (lf 765699907515662356) (lf 1335429)) (node (lf 1279038238836817932) (lf 109962102112284) (lf 7231952437086679138354) (lf 1279038238836817932)) (node (lf 9076626847213796245654) (lf 6863008537417445982238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206673) (lf 950363986388828202) (lf 15101206673) (lf 15101206673))) (node (node (lf 92918464454791) (lf 14093884496544902529118) (lf 765703206855852070) (lf 92918464454791)) (node (lf 127004935774343) (lf 1144026466477916236) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228341815) (lf 116559775957036) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 6051198663690790535176) (lf 14564368585) (lf 14564368585))) (node (node (lf 113809185431691) (lf 3162407) (lf 7010528450110397169700) (lf 113809185431691)) (node (lf 837764100167843978) (lf 9298077826646756917264) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907840311429) (lf 113263120072776) (lf 125907840311429) (lf 125907840311429)) (node (lf 8302034753247350751392) (lf 6789041407241773760524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5704458261) (lf 3408225) (lf 9002839861568947552294) (lf 5704458261)) (node (lf 11215908654132547092496) (lf 918821190502694940) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724033677) (lf 1004399483456716814) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 9002812825677532119052) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 4630585349) (lf 8389566565) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 105014166282391) (lf 1134999476013858856) (lf 9003056040948131495986) (lf 105014166282391)) (node (lf 101717107875993) (lf 9371810767442782191646) (lf 101717107875993) (lf 101717107875993)) (node (lf 134705007239381) (lf 1071979318672736304) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 7379454317793297612932) (lf 2072801) (lf 1044928582776586282) (lf 7379454317793297612932)) (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309471) (lf 109963377180726) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643))) (node (node (lf 44533509398543) (lf 3424567) (lf 7010564478907416199204) (lf 44533509398543)) (node (lf 97318390292645) (lf 1008889885857382424) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 747685508469276684) (lf 1925283) (lf 1925283))) (node (node (lf 10268893319) (lf 3195245) (lf 6789203553321033809962) (lf 10268893319)) (node (lf 3959840787) (lf 1134999473395925020) (lf 3959840787) (lf 3959840787)) (node (lf 100948774286038799349235726) (lf 116009483894820) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 9003083041655174840332) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13221798021) (lf 16577880247) (lf 9002803822876323872788) (lf 13221798021)) (node (lf 123708011454617) (lf 13087719478) (lf 8707908139066776682552) (lf 123708011454617)) (node (lf 16845889723) (lf 9372080983420424912926) (lf 16845889723) (lf 16845889723)) (node (lf 729111) (lf 1062965522885083192) (lf 729111) (lf 729111))) (node (node (lf 1155085) (lf 3326217) (lf 1044932980823097394) (lf 1155085)) (node (lf 101716705222823) (lf 1143993478645252112) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047669808) (lf 109963645616186) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 7674611221371986198536) (lf 6510321741) (lf 6510321741))) (node (node (lf 114908697059465) (lf 3195205) (lf 8707718976887310499876) (lf 114908697059465)) (node (lf 130303739076749) (lf 100065759117336) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 950356287525617672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 7010501415318493364236) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122774184073) (lf 3539325) (lf 8781587021274110623786) (lf 84122774184073)) (node (lf 3422855189) (lf 954868679756480540) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412365) (lf 134154579869812) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 6789140487533087719438) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7305658333200028598407) (lf 16846315707) (lf 8707745989688981749780) (lf 7305658333200028598407)) (node (lf 3020234789) (lf 1144019869408149568) (lf 9003083092232709718120) (lf 3020234789)) (node (lf 138551351525548) (lf 113260972589096) (lf 138551351525548) (lf 138551351525548)) (node (lf 1728663) (lf 1099005867393450088) (lf 1728663) (lf 1728663))) (node (node (lf 112709673787525) (lf 3391773) (lf 1062977066146562152) (lf 112709673787525)) (node (lf 6789194545579406164104) (lf 7084369458605781860368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 794719) (lf 7674701293364533772296) (lf 794719) (lf 794719))) (node (node (lf 7674638256168252850312) (lf 3342673) (lf 9002776811174164250662) (lf 7674638256168252850312)) (node (lf 4228210703) (lf 9298077831044803428376) (lf 4228210703) (lf 4228210703)) (node (lf 59928551710789) (lf 1004396184787566604) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 7674611223571009454092) (lf 15638257863) (lf 15638257863))) (node (node (lf 7969822190145161576596) (lf 819744752580083736) (lf 8560118009296671146032) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 1008919572671741980) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858316945) (lf 1062965521542905892) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 9002803819577788989454) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 1335431) (lf 15638077617) (lf 855771900063236116) (lf 1335431)) (node (lf 10478164980977407000588) (lf 548892) (lf 9002839868166017318962) (lf 10478164980977407000588)) (node (lf 4362543159) (lf 9371765731446508404766) (lf 4362543159) (lf 4362543159)) (node (lf 1745107) (lf 1062965521945559082) (lf 1745107) (lf 1745107))) (node (node (lf 84122371432581) (lf 115457101795695841518534718) (lf 855775199403425830) (lf 84122371432581)) (node (lf 1035920284480454790) (lf 14227767363) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341883) (lf 139649520484396) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 8707529810309797806088) (lf 14564270233) (lf 14564270233))) (node (node (lf 711647915559436422) (lf 3162411) (lf 8781415881189735350308) (lf 711647915559436422)) (node (lf 1053944578863022218) (lf 9298167898639304491024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 8781289767206029213708) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83572884127876) (lf 3514795) (lf 8707800042780114944038) (lf 83572884127876)) (node (lf 106114751766673) (lf 10603446300) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 122606285127700) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 8560117989505461846028) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 2483200005) (lf 1135041812513980628) (lf 6567788569145960087572) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 918828892922937388) (lf 7674701319752812838968) (lf 8191210140627843104918)) (node (lf 105565532897432) (lf 9371846796239801221150) (lf 105565532897432) (lf 105565532897432)) (node (lf 134705007206597) (lf 950363986925699122) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 2885787659) (lf 139654889996480) (lf 801737501433020464) (lf 2885787659)) (node (lf 57727649128485) (lf 83572547584016) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327646) (lf 116560447045686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827019) (lf 7674584199774221926408) (lf 1827019) (lf 1827019))) (node (node (lf 44533509398537) (lf 3391803) (lf 8707664933691781955620) (lf 44533509398537)) (node (lf 95119232770189) (lf 7084306412609045069848) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 138552693194836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 828750301762093068) (lf 1876069) (lf 1876069))) (node (node (lf 10671546503) (lf 3162479) (lf 7010591503803715354666) (lf 10671546503)) (node (lf 102816619585683) (lf 1144008871808172060) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858267791) (lf 116009886548010) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 747685508603494414) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1543577607) (lf 1144050111280365750) (lf 7674647256766074994708) (lf 1543577607)) (node (lf 1008911880453079184) (lf 1008908582051905594) (lf 9003074058645175894072) (lf 1008911880453079184)) (node (lf 12550758555) (lf 102265856147496) (lf 12550758555) (lf 12550758555)) (node (lf 778263) (lf 1004417078864248894) (lf 778263) (lf 778263))) (node (node (lf 42334217707533) (lf 3293453) (lf 882806692772347960) (lf 42334217707533)) (node (lf 128105521160359) (lf 8264852992934283558928) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581247) (lf 116560715481146) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 7010555456314998652936) (lf 8389369941) (lf 8389369941))) (node (node (lf 88520417976457) (lf 3293511) (lf 8560226089090658467876) (lf 88520417976457)) (node (lf 4228259883) (lf 7600896311467144855576) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769480) (lf 950373879711924232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 8781388846397831544844) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520954912905) (lf 3441023) (lf 9003056036550084984874) (lf 88520954912905)) (node (lf 7852204069) (lf 1144019866924613660) (lf 7852204069) (lf 7852204069)) (node (lf 53331750412305) (lf 1004396186398179364) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 8707601871202370748430) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 40133315338245) (lf 1711436586065756252) (lf 747687708834709540) (lf 40133315338245)) (node (lf 125905692598437) (lf 13423108168) (lf 125905692598437) (lf 125905692598437)) (node (lf 16913006764) (lf 9371954888128416448552) (lf 16913006764) (lf 16913006764)) (node (lf 2023623) (lf 6493884492663606050824) (lf 2023623) (lf 2023623))) (node (node (lf 918813498284261508) (lf 3522845) (lf 1099009161700474990) (lf 918813498284261508)) (node (lf 8560118009301034123400) (lf 102264245534736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 8265069192104676802624) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 8560226073697495678984) (lf 1843423) (lf 1843423))) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 7674638259462424887334) (lf 82814444134824463330082835)) (node (lf 7449600039) (lf 116558433779736) (lf 7449600039) (lf 7449600039)) (node (lf 44535388872717) (lf 1004407179904008204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 9002776796880513089548) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269787) (lf 10200834072) (lf 8707718983484380266544) (lf 1269787)) (node (lf 105015777091751) (lf 14227767324) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206735) (lf 1098994318561935396) (lf 15101206735) (lf 15101206735)) (node (lf 1958125) (lf 7674674275065304383502) (lf 1958125) (lf 1958125))))) (node (node (node (node (lf 1597579) (lf 16577896691) (lf 1071944682177413140) (lf 1597579)) (node (lf 10551960965571011592206) (lf 10940039198) (lf 9002866889763781591090) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 102265185058846) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 1098994318964588586) (lf 1744981) (lf 1744981))) (node (node (lf 110511187370117) (lf 17114718399) (lf 1071947981517602854) (lf 110511187370117)) (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 9371783759039157452854) (lf 69823216672799) (lf 69823216672799)) (node (lf 761883) (lf 765699906710355976) (lf 761883) (lf 761883))) (node (node (lf 927828394321764486) (lf 3211569) (lf 7010555471708161441828) (lf 927828394321764486)) (node (lf 59926672416811) (lf 756688302966538264) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 9298086866831360507980) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163))) (node (node (lf 116558232961156) (lf 3309923) (lf 9003083055948826001446) (lf 116558232961156)) (node (lf 12953460905) (lf 837761893560287260) (lf 12953460905) (lf 12953460905)) (node (lf 8117504253868195217548) (lf 950352989795991572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 8707718963693170966540) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 10000343173) (lf 1135041812513980628) (lf 6789167512429386874900) (lf 10000343173)) (node (lf 88521357598865) (lf 837769597188259894) (lf 7674728341350577111096) (lf 88521357598865)) (node (lf 11584834533905444192282) (lf 116558836432926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003002018649834406084) (lf 1044957721042681906) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 11476770955) (lf 3252619) (lf 936845490254381104) (lf 11476770955)) (node (lf 31339370061833) (lf 819734300642738192) (lf 31339370061833) (lf 31339370061833)) (node (lf 1144019871287656606) (lf 9371954895824997842998) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 10035389090457605750792) (lf 3375425) (lf 7231952429390097743908) (lf 10035389090457605750792)) (node (lf 11879686309) (lf 7379472332187444281368) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877768) (lf 139653010145376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1044923083876270092) (lf 7047258149) (lf 7047258149))) (node (node (lf 1253401) (lf 3187075) (lf 8707691958588081111082) (lf 1253401)) (node (lf 837769598262853778) (lf 1135007169977434140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405532684431) (lf 116010423418930) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590572) (lf 828750301896310798) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 10134560903) (lf 8523833403) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 319523) (lf 13087752250) (lf 8781695118660283990078) (lf 319523)) (node (lf 102816351084699) (lf 7822284270745919422504) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 1099000917376532542) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81000834017446539126980612) (lf 3457297) (lf 1071957877122252856) (lf 81000834017446539126980612)) (node (lf 128104984289445) (lf 7379454313390888255504) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581241) (lf 9371954898024021098554) (lf 1581241) (lf 1581241)) (node (lf 8389369885) (lf 7674647250169005228040) (lf 8389369885) (lf 8389369885))) (node (node (lf 114909770817677) (lf 3457357) (lf 8781695104366632828964) (lf 114909770817677)) (node (lf 3288653839) (lf 105563317338136) (lf 3288653839) (lf 3288653839)) (node (lf 13893214411) (lf 950340894631034892) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 6789149493632830849036) (lf 15369543845) (lf 15369543845))) (node (node (lf 119307280490633) (lf 1597475) (lf 6789203556619568693296) (lf 119307280490633)) (node (lf 1387172460663029780) (lf 1008916274136809500) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53331750363153) (lf 1004400584444756004) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324303) (lf 6789167509130851991566) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 40134926082057) (lf 16980599021) (lf 828752502127525924) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 927853686511222860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244511) (lf 100067101294636) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777753) (lf 720654014831771656) (lf 1777753) (lf 1777753))) (node (node (lf 918828891648401540) (lf 3473695) (lf 6789149506826970382372) (lf 918828891648401540)) (node (lf 3020251147) (lf 8265006115321614434320) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943859833552900) (lf 9371900858127027437632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 8781695088973470040072) (lf 1843297) (lf 1843297))) (node (node (lf 12013723795) (lf 3490135) (lf 6789203551122010554406) (lf 12013723795)) (node (lf 4362477613) (lf 138548666662936) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 950373879980359692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 7674638245168773726220) (lf 1908841) (lf 1908841))) (node (node (lf 2080595979) (lf 1134996726496591896) (lf 8707746005082144538672) (lf 2080595979)) (node (lf 105015642841255) (lf 16912449564) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432137) (lf 1004399485067329574) (lf 14027432137) (lf 14027432137)) (node (lf 16040927409) (lf 8781505941087655018510) (lf 16040927409) (lf 16040927409)))))) (node (node (node (node (node (lf 1106053) (lf 15906709713) (lf 9003083042754686468110) (lf 1106053)) (node (lf 12550627475) (lf 107214597963804) (lf 9003074054247129382960) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 92369580261406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 1004399485335765034) (lf 15101206729) (lf 15101206729))) (node (node (lf 79791760605869320014209030) (lf 16980549853) (lf 1062939682751217700) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 13690830915) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 6510288921) (lf 8559928836122088685576) (lf 6510288921) (lf 6510288921))) (node (node (lf 5301739535) (lf 3227941) (lf 6494019616045590200356) (lf 5301739535)) (node (lf 102815948431499) (lf 9298059812248247402512) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 139650862661696) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304993) (lf 6051171644292049518604) (lf 15101304993) (lf 15101304993))) (node (node (lf 5704425491) (lf 3539291) (lf 7010591501604692099110) (lf 5704425491)) (node (lf 35737416605737) (lf 837756396002066460) (lf 35737416605737) (lf 35737416605737)) (node (lf 112713566560397) (lf 116009215311886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059530792) (lf 7010564465713276665868) (lf 1621353597059530792) (lf 1621353597059530792)))) (node (node (node (lf 872488965) (lf 9224480056519836713138) (lf 6567779561946705330196) (lf 872488965)) (node (lf 88521357615247) (lf 1008898686447255592) (lf 8781587025672157134898) (lf 88521357615247)) (node (lf 35737953443865) (lf 8265006123018195828766) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 950367285326413872) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 6198790635083801870468) (lf 17114833089) (lf 855777398426681386) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 16913031292) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 9371810780636921724982) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 1044923083607834632) (lf 1007643) (lf 1007643))) (node (node (lf 44531361898509) (lf 3424565) (lf 8781442902787499622436) (lf 44531361898509)) (node (lf 59926672416805) (lf 918817891967795224) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 139651667968076) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 8707529812508821061644) (lf 1892515) (lf 1892515))) (node (node (lf 3691241495) (lf 3309929) (lf 8560081977201117233194) (lf 3691241495)) (node (lf 3959873587) (lf 954855485616750620) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1044951121959649300) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 9003056020057410568204) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221601413) (lf 8523800679) (lf 7010555462912068419604) (lf 13221601413)) (node (lf 123708011454623) (lf 954870335600754742) (lf 8707800052675719594040) (lf 123708011454623)) (node (lf 12819325107) (lf 9371954882630858309662) (lf 12819325107) (lf 12819325107)) (node (lf 729171) (lf 950367285863284792) (lf 729171) (lf 729171))) (node (node (lf 11476885643) (lf 3178761) (lf 828760198708920370) (lf 11476885643)) (node (lf 101716168335525) (lf 927820693310242832) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047669808) (lf 7822284280641524072506) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224371956932425629850) (lf 8781397851398063046664) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 114908697059469) (lf 3522881) (lf 9002839860469435924516) (lf 114908697059469)) (node (lf 130304007577741) (lf 7527091320773662916632) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 1004392885984198664) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517))) (node (node (lf 10330573028832560988168) (lf 3441021) (lf 8707746001783609655338) (lf 10330573028832560988168)) (node (lf 3825623077) (lf 1144016568389681180) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092016033906830) (lf 116011631378500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726093) (lf 1071944681774759950) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13355835527) (lf 17114816755) (lf 7674701299961603538964) (lf 13355835527)) (node (lf 1400995) (lf 1008911880586788928) (lf 9003056057440805912656) (lf 1400995)) (node (lf 16980074669) (lf 109962437656616) (lf 16980074669) (lf 16980074669)) (node (lf 1777815) (lf 1098994321514725456) (lf 1777815) (lf 1777815))) (node (node (lf 112709673787531) (lf 3408153) (lf 1062957274937262148) (lf 112709673787531)) (node (lf 128105521225897) (lf 9371702673355143708688) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953460897) (lf 7822320312737077985344) (lf 12953460897) (lf 12953460897)) (node (lf 16980353237) (lf 8560117987306438590472) (lf 16980353237) (lf 16980353237))) (node (node (lf 7674566190327676371080) (lf 3539279) (lf 6567806593440074252326) (lf 7674566190327676371080)) (node (lf 4228210727) (lf 9371846792941266337816) (lf 4228210727) (lf 4228210727)) (node (lf 15772246155) (lf 1004392886252634124) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007049) (lf 89620398440472) (lf 7010591507102250238000) (lf 119309428007049)) (node (lf 93696104730989123407855654) (lf 13690830876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 950373881590972452) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584176538450182222) (lf 6789194530728616263694) (lf 13503584176538450182222) (lf 13503584176538450182222))))) (node (node (node (node (lf 1597573) (lf 15906513073) (lf 792721505279934484) (lf 1597573)) (node (lf 10478164980977407000588) (lf 112161125400604) (lf 8560118010396182773810) (lf 10478164980977407000588)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 950367284923760682) (lf 696403) (lf 696403))) (node (node (lf 110510650499207) (lf 14093884496544902398014) (lf 792724804620124198) (lf 110510650499207)) (node (lf 127005875298439) (lf 13825761358) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 9371900847131911159852) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 6567707497755597504520) (lf 14564368537) (lf 14564368537))) (node (node (lf 87420906365063) (lf 3211559) (lf 7231889378995314442276) (lf 87420906365063)) (node (lf 1053944578930204834) (lf 113259361976336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377182341) (lf 116561655005256) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 7674485122781442850828) (lf 843877) (lf 843877))) (node (node (lf 5704491029) (lf 3440993) (lf 8560172046994641551398) (lf 5704491029)) (node (lf 106114751766697) (lf 927828389891653660) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301325) (lf 1004407180038225934) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608430249) (lf 7010591487311040937996) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1409392645) (lf 8389566549) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 105014166282383) (lf 1135014319756378152) (lf 9003074055346641010738) (lf 105014166282383)) (node (lf 106115288604825) (lf 7600959365160463040542) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704738771141) (lf 1098994319367241776) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379454317793767399558) (lf 2072769) (lf 1062942981286101034) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 684626310076760080) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 112162400469046) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 6493992579054663139336) (lf 1810635) (lf 1810635))) (node (node (lf 26939175837705) (lf 3506487) (lf 7231925407792333471780) (lf 26939175837705)) (node (lf 11879686315) (lf 10200776728) (lf 11879686315) (lf 11879686315)) (node (lf 1646665) (lf 139651802185806) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 765699906978791436) (lf 1990851) (lf 1990851))) (node (node (lf 12282175639) (lf 3244397) (lf 8560090984400371990570) (lf 12282175639)) (node (lf 7718002739) (lf 1144006672784883740) (lf 7718002739) (lf 7718002739)) (node (lf 100949364644900102929465358) (lf 90170691674148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 720657313769357326) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 7231862348606289805445) (lf 17114783975) (lf 6789203541226405904404) (lf 7231862348606289805445)) (node (lf 864779649745617040) (lf 1135007172595253302) (lf 8781695115361749106744) (lf 864779649745617040)) (node (lf 12550824107) (lf 94569274638376) (lf 12550824107) (lf 12550824107)) (node (lf 680007) (lf 1062972119954849848) (lf 680007) (lf 680007))) (node (node (lf 42332338626571) (lf 3178765) (lf 1062947379332612146) (lf 42332338626571)) (node (lf 97318121824393) (lf 6715326490739862650896) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926222979120) (lf 112162668904506) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389402717) (lf 8707628889501600137224) (lf 8389402717) (lf 8389402717))) (node (node (lf 97317584773263) (lf 3227973) (lf 8781505953182282924068) (lf 97317584773263)) (node (lf 15906218125) (lf 9297978751853001097240) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 1004399483054063624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 7231862344203410636812) (lf 15638241477) (lf 15638241477))) (node (node (lf 101715094462613) (lf 3359103) (lf 9002947950159027896362) (lf 101715094462613)) (node (lf 7852154917) (lf 1008911876090232860) (lf 7852154917) (lf 7852154917)) (node (lf 44535523155985) (lf 134155385176180) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 7010501416418004992014) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1122313) (lf 16846250171) (lf 9002893894868871446548) (lf 1122313)) (node (lf 3020201989) (lf 918844288233209928) (lf 9003083094431732973676) (lf 3020201989)) (node (lf 16913006778) (lf 116559507521576) (lf 16913006778) (lf 16913006778)) (node (lf 1827015) (lf 1099008065611399276) (lf 1827015) (lf 1827015))) (node (node (lf 112711552868493) (lf 3440925) (lf 1099005863165591656) (lf 112711552868493)) (node (lf 8560118009301034123428) (lf 8264961079325340647440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 8707718961494147710984) (lf 778319) (lf 778319))) (node (node (lf 7674638256168252833928) (lf 3375445) (lf 6567833615037838524454) (lf 7674638256168252833928)) (node (lf 7449600043) (lf 7822347312344609701912) (lf 7449600043) (lf 7449600043)) (node (lf 42336231399437) (lf 950357387305697292) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 8560054939110678544396) (lf 15638257831) (lf 15638257831))) (node (node (lf 7969822186296669536392) (lf 837759151089598488) (lf 8707691961886615994416) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 13825064988) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 1062972118612672548) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 6789203537927871021070) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 1597575) (lf 1712305) (lf 936836693356052500) (lf 1597575)) (node (lf 1279072873654419468) (lf 1597468) (lf 7674701316454277955634) (lf 1279072873654419468)) (node (lf 3825655849) (lf 7084387480700872769566) (lf 3825655849) (lf 3825655849)) (node (lf 1728707) (lf 1062972119015325738) (lf 1728707) (lf 1728707))) (node (node (lf 92918464454789) (lf 17114816703) (lf 882796797167697958) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705567) (lf 7084387493895012302902) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008925627771322520) (lf 9002677715489687502856) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7600770206283894702214) (lf 3244331) (lf 9002776810074652622884) (lf 7600770206283894702214)) (node (lf 1417261) (lf 138548129792016) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 138551887888456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 9002650696090946486284) (lf 1892581) (lf 1892581))) (node (node (lf 954846693886673028) (lf 3539297) (lf 8781695105466144456742) (lf 954846693886673028)) (node (lf 12953460909) (lf 1134993975837704220) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 950349691261059092) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 8707691942095406694412) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630683653) (lf 138554908754148) (lf 6789149498030877360148) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 1008900885470511148) (lf 8560145035292481929272) (lf 8191210140627843104910)) (node (lf 105565532782744) (lf 8265060166213724373022) (lf 105565532782744) (lf 105565532782744)) (node (lf 121510330671253) (lf 950367285460631602) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 2885804043) (lf 3162371) (lf 828759099197292592) (lf 2885804043)) (node (lf 31338833158153) (lf 711647907975233552) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019871287689398) (lf 9298113876334496874550) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056415) (lf 8560027915313891016712) (lf 2056415) (lf 2056415))) (node (node (lf 10035244958226898321416) (lf 3506491) (lf 8781451909986754379812) (lf 10035244958226898321416)) (node (lf 11611234445) (lf 7527028270378879615000) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 139652204838996) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 855771899526365196) (lf 7315726437) (lf 7315726437))) (node (node (lf 12282224791) (lf 3482023) (lf 7231952432688632627242) (lf 12282224791)) (node (lf 133603213631667) (lf 837769590141796380) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 122606956314666) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 765699907113009166) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 2617319431) (lf 2056315) (lf 8707664924895688933396) (lf 2617319431)) (node (lf 8265006124671624741008) (lf 12482723875) (lf 9003083065844430651448) (lf 8265006124671624741008)) (node (lf 16845856939) (lf 7379562412976084877352) (lf 16845856939) (lf 16845856939)) (node (lf 974919) (lf 1044957721847988286) (lf 974919) (lf 974919))) (node (node (lf 42334217805837) (lf 3326221) (lf 936849888300892216) (lf 42334217805837)) (node (lf 128104447402121) (lf 86871082516496) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691323553) (lf 9298113878533520130106) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 7674638242969750470664) (lf 6241820701) (lf 6241820701))) (node (node (lf 97316510998665) (lf 3408201) (lf 8707800041680603316260) (lf 97316510998665)) (node (lf 3288686607) (lf 102264782405656) (lf 3288686607) (lf 3288686607)) (node (lf 8560262142083443753096) (lf 1004417075240370184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901))) (node (node (lf 101715631349909) (lf 3473791) (lf 8781713122063677227050) (lf 101715631349909)) (node (lf 7852204053) (lf 918844280247222300) (lf 7852204053) (lf 7852204053)) (node (lf 53331750395977) (lf 950356289404665892) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 8781388847497343172622) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 22541666230281) (lf 1711436586065690716) (lf 765702107344224292) (lf 22541666230281)) (node (lf 125905692565637) (lf 13423370312) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 138549740404776) (lf 1564735) (lf 1564735)) (node (lf 1630359) (lf 6789032397843495747592) (lf 1630359) (lf 1630359))) (node (node (lf 7527046280383705464964) (lf 3359007) (lf 6272640672762163413028) (lf 7527046280383705464964)) (node (lf 8560118009301034107016) (lf 7379562399781945344016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 113262583201856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 8707800026287440527368) (lf 1827023) (lf 1827023))) (node (node (lf 10134659219) (lf 3359063) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 7449403407) (lf 9298113859841822457880) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162573) (lf 882782498349154316) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 6567833600744187363340) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080612379) (lf 10939990040) (lf 8781505959779352690736) (lf 2080612379)) (node (lf 135802505339063) (lf 15033171996) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085573265) (lf 1099000915631702052) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040960209) (lf 8781478919489890746382) (lf 16040960209) (lf 16040960209))))) (node (node (node (node (lf 1335443) (lf 16846332147) (lf 1098966279941685268) (lf 1335443)) (node (lf 10551960982613777399830) (lf 13087522846) (lf 8560172053591711318066) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 9371783745845017919518) (lf 31339772715033) (lf 31339772715033)) (node (lf 48933972254741) (lf 950357389721616432) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 92919001391241) (lf 140204578824383) (lf 1098969579281874982) (lf 92919001391241)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341855) (lf 7600923349557583544374) (lf 8523341855) (lf 8523341855)) (node (lf 778267) (lf 792721504474628104) (lf 778267) (lf 778267))) (node (node (lf 927828394254614662) (lf 3244337) (lf 7231916400593078714404) (lf 927828394254614662)) (node (lf 24741897609229) (lf 819738698689249304) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 116561923440716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 6493920523659648335884) (lf 1876131) (lf 1876131))) (node (node (lf 116558434312324) (lf 3342691) (lf 6567833617236861780010) (lf 116558434312324)) (node (lf 11879653521) (lf 864783491727163420) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 950356288330924052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 8781505939988143390732) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 11074084997) (lf 138554908639444) (lf 8707628896098669903892) (lf 11074084997)) (node (lf 106113677910169) (lf 864791194952532022) (lf 8560172056890246201400) (lf 106113677910169)) (node (lf 11585104751532957909034) (lf 9298113863140357341214) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8117540287063797563540) (lf 1062965522482430002) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13624254603) (lf 3293443) (lf 1044931881311469616) (lf 13624254603)) (node (lf 57728186064937) (lf 837748699420655632) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019321196298398) (lf 138550679928886) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1728667) (lf 6494001586253917896712) (lf 1728667) (lf 1728667))) (node (node (lf 10035389090457605734408) (lf 3408193) (lf 7674674287159932289060) (lf 10035389090457605734408)) (node (lf 97318390243469) (lf 94568200896536) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 139654889193596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1062937482385784844) (lf 7852630117) (lf 7852630117))) (node (node (lf 31337759285257) (lf 3219847) (lf 9002839863767970807850) (lf 31337759285257)) (node (lf 1089973376620322978) (lf 1144014369366392860) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125297862) (lf 122607493185586) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429720636300764741676) (lf 855771899660582926) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208302727) (lf 17114833147) (lf 7674674278363839266836) (lf 11208302727)) (node (lf 352291) (lf 1135009371618508858) (lf 9003056047545201262654) (lf 352291)) (node (lf 138001260109995) (lf 8265006128515753967656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 950373883738456132) (lf 1777875) (lf 1777875))) (node (node (lf 81000834017453136398098442) (lf 3490065) (lf 1098979474886524984) (lf 81000834017453136398098442)) (node (lf 101716168319113) (lf 7527028265980833103888) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953460897) (lf 138550948364346) (lf 12953460897) (lf 12953460897)) (node (lf 15101305045) (lf 8707664918298619166728) (lf 15101305045) (lf 15101305045))) (node (node (lf 114910844559501) (lf 3490125) (lf 8781713118765142343716) (lf 114910844559501)) (node (lf 7449485351) (lf 9371810764144247308312) (lf 7449485351) (lf 7449485351)) (node (lf 15772262603) (lf 87970326142988) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 7674593209172499939340) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 119309428007061) (lf 9663963152) (lf 8560090987698906873904) (lf 119309428007061)) (node (lf 1499191) (lf 13422362652) (lf 1499191) (lf 1499191)) (node (lf 12396576851988690042896) (lf 950360687451242532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735147) (lf 7674611224670521081870) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 79790579942186610048679940) (lf 2072821) (lf 855774099891798052) (lf 79790579942186610048679940)) (node (lf 1026913085091496068) (lf 954875282128011340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956091) (lf 102266124582956) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288981) (lf 6051171642093026263048) (lf 6510288981) (lf 6510288981))) (node (node (lf 1171471) (lf 3490079) (lf 7674593222366639472676) (lf 1171471)) (node (lf 7181017131) (lf 105562780467216) (lf 7181017131) (lf 7181017131)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 9003056017858387312648) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013756563) (lf 3359067) (lf 7674647266661679644710) (lf 12013756563)) (node (lf 3288702993) (lf 139648178307096) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939107644646129676) (lf 1062926485121818636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059760200) (lf 8560081960708442816524) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3959676955) (lf 1144003925751349272) (lf 8560226095687728234544) (lf 3959676955)) (node (lf 135802505322675) (lf 17046683676) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912724066449) (lf 1004403883113906214) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958097) (lf 8560226076996030562318) (lf 1958097) (lf 1958097)))))))
set_option maxRecDepth 524288 in
private def p41026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e49a0831704f609e43ab80451dee0ca473c53419172098c9a08757069609ea9a0c8b911823bec46a83331d9a1e6477b873f25e63bcc97b9305869239e297bc0b50af24bac18252f384c601343ae827ea5231cfc27580330af213f441787c291ab230477d8ef725de3b5c131930104f609e47798717000e01140248e790b3e3a4c2bc83d107ae4bcc76e8ee507de0a623cccef704c61e643cf8ecd06664a4413c48c19dee098c3ad827b04fe0094022804d009239e47798e9311821e7c97b48c19dee1d042bc84eb0f7e26bc4d888bd1182253c46a84fd031e038405a92f786663b32978c9ab0f7d28d67798e791dee167c2bc8a3495d3098c140875d1de61d5c77b92ef1dae39e42cf857925ee2ba24cfc715118a267a967c31725de3b5c1318009017a0a0473c875706523bda45cd2cf1dba4bbc76b826311720c5c48a8ee5058e4bc4761491584c60f241e58e9326823bea45cd2cf1dba4bbc13193051d9a4b5c16382cb1dca3bd41e483cb1d263bec024875b05020d241a58e791dee02d439b879f060a245445c89ab0f7e15ac2bc92c51de54c169778ed704c64c1477693431dca0b1c761835f06ba3be474287ad0186112418a534384c60f241e58e931df60ccc9a0c0490eb60a0299fc6330c7619ec2a8933b89e2019c2de87730a594c169778ed704c60d8c1b08ef91d0a1eb4061833306214b3e9778ed704c64c14749804902f64cec93c82810e3649d499c8311259e030c77683611d094cf62278ecca6774cec1998ecd25de4bd697a8ed68f4b1e8c3d286c6a6733b3499c8ed6a6770ccc76693051d2605ec9778ed704c60ef499cd2d706aa0ff477653378e66008c14787330046214c99ac1b9081d4c169828ecd26670ccc998c26326621c6438d844f07860064189533184c60a04004800b089e0f0c3948312a65f22043ec532d84c61d6c410828100160f02982c2f925de4c149969325a64a3b92996c27507ae3bec410932b90fe20da982d32b1dca0f5c9828efaa6570be4994d2ef264b0b1c96b5305a5de3b5c131875b0502002c98492f5888e0d5477652ef84c60cf49828ee525ea3a4c1e483d7264a3b7477d82c50eb63b0c140800b2612111c9775317858a098c993827d0e2e1c6498b5327800e002414a872106214c9619e9307a6023bcc131827b260e09e2991c33d2643098c3ad827aa63f1e9c18852ef9dda0d9c766837506e64bba974c26325d14c76277804d0eba145298dc4ef009a1d7428b531988b24a9298ac2630ea209ea97cc9bd12294bd619e826300924bd477b875705014bd697c8e7900920cf41318279058a3b0c98a8ecd25ea03cc0ad8ea4a5eb02e497a5315867a098c93c92f91cf202f418852f9867a098c98a92f91d994c5e14a801106214c5619180cd0f6a012419e826305021d7477985790b3e322a2d2c667081d167e2d286af0b3d4c4e2b085a0a62326c4987c98911a94c36469930b9372253a984c82107854c1616c826326023bcc982827b260f012474980451cf2009400484eb04c61c6439a87570eb63bdc77d85790c4213f44a5894f117222f448a89af06223b3412f879f016a0c8c18287c3087221cc239530585b24c0e1318278a603098c026875d04f94bfe4d789079372241a51aca3507920f347728eb525f209ec76b82c725e54bf63d880c906254be697c8e9325fa3b9416c827b04f21c643ad80091df60c4c1e8844f1db94bf61e483d71dba3bec22792fb8eb620841e1800b05014be6024827905020b6438d875b1dca3bec1e58edd089e05ec1e152f7818628d414087190621233e467894b01c2063c27e52f586d23a12979cec3146a0dec978d2d706ba0d7c977ce851df2030c976c7ad06214bae3df8915137a26aa974c44725cf0ef41df800b0e360a02574ce7906f63a140b4812515d14b9636f868b0e194b8e46c92e193a223da08ec6c30b39046e08d801102394b7e588882f162d4b7606486c6a5b7031436352d98eea1e843f952d79d863b5c1a98ecca5ab1bd434886090e194b4e37a86150d1619ea75bc2a9053a3ada746ce8d1d2e0f3475d4e8d87a20f3c74652ad8dee4ab2968d1250ae644822a3c0bd066203ca29fc5470a7e19ea6b9cd731aea19ea967c26908b20f0c394830ea59b1ebc18852cb90de21b439952c9a51e08ec963c2030045155e2918525053115462ab86630aa14b16277863b0eb21462961c7ab0f521b1a960c81d115e20da95fc69503dd4af634a81f092e326343c4c9c512e11e1e3c4870f0f0d4aee10180caa57325cc4dd88eea56f23b495ac9c513194ace2ad857aa5633cac16c8f308cab196c32a888ea55f1bdc290855d0bce1702956c5210b894aae2ae859aa55310bc60352a79d7e3b4c1568ed8a54b1eb418a52a391ee274447252a190a212ea94fc6f303fe2174110929d911e4a6e47f899513b14a660fc844083e71ec436341e983e6199c0f4529788aa031c18952958a6613e42f28969929a26fc4b452938f3e1ef2948c00906214a3e0d8820104754a3637981f7250d4a2e1028234a513105423c83a707d10f761d383dca50f120c93e528583d607b4941c09f08654a06376867f0d961c0293fd27f08461064652527f96ba10545a6527d834e087a93dc6cd0bb615ea05fc0bb017e1b1a93cc72d0e3249de0248280a4eb05ec1e0527384b609c2938c04301e9) (ReplayFast.packedGroup 6 0x132a9f2c6f910d612c445053e3822617029f0c6150dca19029efc6150c814f7627f863ca7b7430c9ecd0a106d6423a9ebc94526e608829eac6150c794f4e4ca8992a7a305ec1de53cf8d0e4eac38053cd83f208429e5c211279323b447353c783ee068c9b1821ea5474a8c0e240b1836a149433d40af815e001c05853c5870a132a9e1c6f30206088a9e0c64d0e014efe0c593778c1e4dda9dec85b10e94eee3f487ed0e654ee620c83e8a7631bc49d853b793a2262a9bcc6f126f14ed637d84a7276706dc11a53b18e02262c4e8937991ee273c9bc49c38de2270a9bdc6dd26f54ebe101810b046524c64a48930a75b4a049d5c4c92753264c9d3c99512894e964c593a393a2273a9d0c6f1109212144475383831e4e0a9cfc98b25014e763788849093a223a9cdc4ad036e4a2a9bdc48b26f54e663438700a72f223c9cac9cf13a224f426449c38d9e4d9c9c089c30c9627144c68700a72707fc42d86f3034e0e9c2478441126a271447c821ea72321242429380a71f14842aa538da56a21d29c5c9c513854e26379847d03fe087a9c3c9c712e6189a9c2c975132a272c43a4973937625ca9c1c6d712e3183c33f862712e24a029c0c6f110b24d9c447937f93864df64e289d2a6f71bc442c93671386271447c89d326f3087c32d888ea6ef189c4b989bb11de084295ad2b513854dd64148874a6e7265447f5371a56e0842476c9c511d94dbe241928d26db132447b936b93a224f29b4c1af10a2102a9b3c85910e94d960fb928d26c708449a5c8f726932744475533d83564a2a972c6f525c94b5e101823484e300e413852cf8dca13fc31f47778ef21ddc33d4ef784ca1de477b4efb84ca10cc1fd867b0ef24d221e1c7290e5a05fc1e14ef9808603ea776c7590c7620fa29fc74f0a7e1e5a766c267017a0cdc1894e85828a03ca3ccc34f269503f607e92d71df603f4967826904ee1e6477683fd078a4bec99e83151d0a3b341b88ef90eea0a4c3fc82f6a67b01946aa82f705214bd63d380bd06760c4a3ccc0fd1dae1e641aa8ecc917322e448247999df603f476b826906c60d843cc4efb9df64cf26aac76f1aa93bee07e92f49d2722143a987d881fb3bec2238e9281f303e400480fc9df73bec7668eed06de200477c4efb889e3a4e9678ee504ee3ad41e983d51d264d6c77d536190e611ba1ffc76b10460ffc44d8854a6b709a49ad535f8eb220da168c76f05a222f29aec0c50b720454031867aa6b705ec98453598e524d5e13483c2a6ab1b7c320534980d60a5299cc0c306214b3e96783ef1d860fb47769349089e4ce29a5c04301f626cc23a52cfa6924b3c134844f088e4d2a9a9c6c7017e161c07d534b9d9a3bb41b6836726963a140328ec2a6a3220423a4951931225429a7c90d12054d362c485990d8d4d2e1b38ec3059a0a429a4c26904ee3ad49a483bf077a20840bd8efb07b23a4a9a4d2cf07da0fbc7768ec309b211ac1979338a68f075c21b534582f64d0e0218194a67f161c363533986ce3b32998c331017a0c32994c79f0f854c963b58732a63314940115307816a0382982c4eb0c4213ea967ced725ae4b3c1f78269260a0a643ba8ef906b23b3422c83631dd94c160328e8506ae3b3422c83611dd94b3e96b83ef259e3b5a1e2c2690e421ca414c801307894bee13492faa59f09a496792fb8022006414c872307894b3e13492fb0532004c03283c51d0a1ca41ab92cea5f71c843ba83151df20d6476652d79dae09a4761835d25ae0d7c1ad8e851df23bb40619318a5df1e6c3de52e78166049406c52cf862a3b32962c68d0cf549de025863b03393bde03582969de7012c96249a5937226926abc209040e008a6aac065053123464df88d0916f22dc00248bb917600123d7c7af0d8d2ba64dc89ae946b0114140c263050126ce444887d017d245627587450c4213f22c9c26324ed16162c985850d8d2356033867a8a3313bc28c48c180d619ea13cc263008a0d2413c48bd80ca0a5245cc9bf12391e6677c8e8501864a9221dc29105260044390831484ef10ec48a831704ee3bec1a588c084ef10ec131827704fe0124749800b122a4cc445c843925de0f4476e83bd06664ce213bc915260a245418b843b0eae23549778ef70eb63bec3cc82770e6a1c5c9798ef309d6098c01985790f7e26bc45e894f09fa4b5c30e8621052a3a4c009819c922b4c1c21dd331117210e4131843b13663b9448a8edd146a3bec1eb8d56946b098c97d49b388764bbc16389b325ae098c99888b908721d6c140800b26123b740248e93008a39e4026800925de3b5c18987a71dee0ca451a49b39df62ba44d98edc95d30b1c21d92ef07a23a4c96b927900924cc445c843904c60c4c05e92cf15d126ce21d9331117210e46aa89b29aaf3a4c024817b05021c6c1e14d5588764cc445c8439085211aa4d9c26325cd10ee9778333264a10ec76e8333266222e421c92ef04c626cc77d83d71d2605ec99c83bc93670ccc21d8edd266222e421c92ef04c6208499c83be88770ccc9948ee507963bec1e48e9326620ccc45c8ecd08763bb413a92ef1dae098c6aa8d5725ae0b2c1ab83591d0a3be403287750532100c202933f13654d0643f883c936721fc41f48c5918a26ca486c9bd12194cc612f8ecd0666098476e825f26623b3246ac33311a922e69778ed704c6)) (q (ReplayFast.packedGroup 6 0x25ec32e48e392f21972461c97d0cb9147e4aa851e82eb238c0ba400591860012a70c765050f0974143532b8e9a4caaa6fc1a7043f1bcc10f549f8d0e1bfe37686fea7bb1a3437293dca89b06ac11a48938de2224a943c6f3250d18f6373863ca8031bd4a0053d18d2a527a96bc6fb25ad4cf613493d0a6731bec99e4915806e24526aac2651aa94c261339338917b099445e52cd84d24c222abc2650aad4a9613392cca52f099c952427f84c609fa288c4ef0a21145e2778516904f18644134edd84ce4a5a0c0c61b030109ee131827a84fb098c13e429784ca0a5a14cc26505310c36133830c8e1b1bd4386429584ca0a52149c26505250a4613282908c8b1854322463f8c2a18fa321c6150c8515a627985688a2713bc289451589de14522e0c6f70b8114b6278852c862b099c18a430f84ce0c3a189c26706250c4613383108b871bdc2e145bf8dee16fa2e2c6f70b89171e37b85c691431be44504eb584ee3ad207ec0fd1db90f0613483c0877b09a41de43bf84d20efa93ac26924e908e637d823884671bec119528b8df64a2a11ac6fb046908de37d823695d31a4457453a7895a513298bc84b274d4bd613392f485a3099416852fd84ce4bf2196c32d262d4a3e37d928ea9bb06a40f5423b8df608eaa6dc5230cf553662ae85a0a9af00ec05354d589664eca31ec615106618f2a69c76b0f2d534637b85210cf5533e24d8408a99b07b40f8819128754ebe37d93aea99712b40db840aa99318847175387905e4e1a574c6f50dc217ec386494f95d2253aa63c6dd279952f641794bca98b07dc9f954c39396257e4ca895ea70f183c36e9386a98325d44e5538790ea063c9c353998dda4e62a5fc10b021e008a47bc9d111ee50a2a5ec6dd26ed52ee0d594208e031bb438054b983ee50a29e5d3cb038152de120939aa96b1bd4120933ca9671bf445a54b18de6068c10f54af8dae062c9e654ad88f6132aa55d3f5038d52a60c193de90c7060c0f6486190c62184399495993762562312c60f03164f3495c8624a94f4fdc0e048e991d226ec4a084c8a94b192c9cb54a3a90e1312a50c997279a23d64a488f4a80b1a1ca02549f835608f405081eaa93b217423f94050c9610849cb49cf93a21bc44e7888ea8b7106ca2d540583f21b44376885d280a1c02a4dc85d0de21244424888ea6fb2124a49944b126b4df449a54998da22174a4bc1f9092e4ec69d894958c9a192c94e549390ba1244a1153e38df614842f993e2a9230e0c142908ea8972174378944aa91f03b4011548d8c1e1892a45c0d3042552260c49467099d521e476893ea90b24f4265548392c2236296ac24b25a94dde0c79376a903063c108547f87a2084245fc005131222faa3ec6d103ee501e3799406a8f7108426452ed84ce4bb2a3cc1a30389190630a86e70c8151de050860b02d951d60668168a4fb1bcc24e927ca8e720340b754298de650a29f5c52127d551c634a80a102de05b405c80fb008e010c2a7867703d551be47688da92eb26544ba48e192922382763c06702313ae677e8eb905463b1a4b0c9d112c12cf603b807b16794c7e01d80f28393099c98f41c1839219340e0546d8936515aa35c18328d31a9c34d8210a8cf07149fa8940a8cb175436886ed0ab6518446c88dd13a226dc4b089910b5a192437f54638c9a192c1f553dd8c2a4f72a30c0d30b9e04ea967c615259d517e02380f2a8bb265c4a384cea8b70e0424084c48c7b141431e542b8d0650aa953d17705864a9aa2cc381099d515e14283eaa8ab17c49565453831608429b6c6f326d94f5e379838502064f5c2655451a71624faa27c6dd0312505c9e481c4a53b1bc494e53978de24e5aa26c6fb036e081411d544b892a223aa24c1f9282d511e33b8675081551162ae86c6a84f064401144098dda1b3c42c9426880f101c33c8408a88723cc4ca89caa53b4a7410f5441835e1a3c0f6539b8df64e6aa1fd36b09954ece35986ab276550f605092bca87702540458022a87310ac0f881ed007a50421f4c1ff07d250de220892b286b271449a46238c1e13dc311492993a224a24bbc9d112ee1972a19c84b109e1ccaa18c6a7273919063478640928f25244a3542f93ae25964db8964a85b01e40e3542b831607129f9c6f3093a4fcaa14c49924f9509e44793a50e01509623c84c8a8470e9c94c54218df612c4945541f87ae070aa0ec6190d8d506e05f8022a83317e42e2541783120842a0ac07903854ffe378884927fd4de60fb8859092e4d26108934926f1504e1089349139d502e37d940aa8231bec253940f00b608e2a07c6fb094e4ed496b820100454fce42c93f324f9503634285dd0dfd502e251928aa81327444e793a0a7331b449cc53c190ba50124c9c93d128a27444ca88f713264f0410f53558c2a4d52a02c47f0de25012a03d3990346265c10f890192922402a02c98b132627444ca8933139e2514221889128070d6426554018dc2180c38653ff8936223a9fec3e9125b26ec49653fb8da21a1c9cc93f9838a4fde4c793f5937623a29f9d29b27394db69b6821ea7e321649ca53ef89124f3a9f6c93d128a27444ca88f71326087c34e8700a72b12149ca93a0a6d74dac4e753cf8de21b449e753eb8fe216fa9dbd3b711ed4fa643488670e654f9e0218195003203ea9d3c61910ce209a47fc8ff274e) (q (ReplayFast.packedGroup 6 0x6ee0bb81baac530124b13c75b0501589600480190335588e0258518ac4321245a6561f8d361c029d2c893274a1bfab0ec76d0ed619eab0dc6cb0c4d58665ba86871a6157ceaf986feac2f1d5c1a68280ac2b1bec37c84beac2706940e2561189ee5232b07c6d50db2347ab06c0090621582e0d18c12ac130c2439949319262276a492d49b274624929fed3fd13a9581e0fc86dd042558167828e7d025e3ee2b01c5210be21552b00c483034e57fe4de84c8abfb029421681af2579513e20c944eabf706244df55cf8312573aafcc7cf255557de4768212abeb4fd4a1555f3939e262aaf8c8f3126d067e37487cf0b3506660cf800b033157be0c589beabdb26442d855eb8ede0a62af4c60502d1579e00480a8abcb0624af1c419137d00164a9800498ff119463f55e1808a03caaefc0c3004501c64cf80710009323ea678c8eabbb21649c355db91ee262aaecc18b0dae07dc9b8d3712731575e4768210abab531cae9d2b72731574614182f4ab9f10640e255cd817a0c42ae5d431131557262f585c2a9af017ca6b55c789e61b1aae2c10904394f0e24f93c2ab871b2c37f55c18fe216faadfd3b7250156f694d8892a99f2124a6755bb905e4ef29ffc85927fd56e63d880c9062156de0ff95b589260882ad9c1ff092e56c642e93b0ab5f1e84399554d820a55342d755ad84fa001c14a55ab92a6242aad4c7550a2949f60fb927cab4f07dc10f55a58a5a19eaaa9c8eb25c22584aa9821cab4702fc0794f519f260f547a855a182060882acfc723106d24e62208939139956762b085a2ab3755fcaccd2b70e01565e9e98700ab2b207c41b5593835a02aaac8c0530009563e05c80f2ab1b21ac450558b835e07c2ac4c5210b7d561e9d792f6ab0b02440d681eaab072634a78c8ed271653c2ac0c6a30af955fe0fb8210aafb4f4c381557b8ab625e2abcc6650cf207aaabbc0470a2555d633c81ecaae71b0c2d055718eb2145aab7c51d283153e6365867f0bae13dca7c556d8222008aa7ed4fd0c4d55ae28b87550b4155a60328298a55717ac95552f18e2a4bc2ab3d3b70dfd559604f81e8aac7027c0f85561876e209aaafc6630cee07baaaec84929e5556e3ca860b073e154417b804b2ab31d7428c50e9a1d242641519082aaaf19e40f8499192ca2642aaac1ab03e1554e32c85acaaa31734a0c554f891e07fca6f554d8d4a0872aa5c05f05dd549634686e70f9e17f496784ff2a4955262598234aa8f011c28a48c38de2069442488c313b22232aa2c0b901ed550e4ac8538aa831b540c6882f0c4d54fe0db88510966102aa9ec0cd0b4554ee42884b3114154e62be953792ba23c2a9ac05b015154ce054953180260652471c9d5034a238aa97c96511f954b643086c6aa57010401d859eaa53166ca2fc0b928bd549e352857aaa4b166c2cf85612a47010c07955218d462232a8fc6a7111d547605f80f6a8634b849d1943124f9546e39995198ac61fac2df55178fd61ccaa8ac2050475544e01e80a8aa2300640ca550f81864bb2a54c829295116ee96185bb0ad154362b0859caa1714742d6497f8f0225fc4d155098abe1b1aa83c0b901f54c9e0dc9326aa0b4dcc111487d90fa1b1aa81c98b25c20872a80d34b043953fe9d28700a9fb1e244c68700a85f50bc2d554fb8b6250bc44854f9a91a1e24a7bc98d0dfd53d60d88022a9e7216444754f1a8d221d2a77c9c710e953b63ac851481fb03f41e38eb4a0d713dc835483f8aba16fa41cc83f0e3620e245cd27311720e32a75c55b0b5953a639e9272930306c40c048bf917e2602a73c74f0a29539634693dea9c71b749de54cd8292025c4db533585124cd2a4fc0bd01f55226026946d8eba0a02a0cc55b0b55504647689aca81f1b44a4f540da7aa4fee0258514a7db1d3c28853eb8ac2008a9e3c5210a994efe0c193e0a6f300f4020863e80c306e4030867aa6ef14842a753478092190a993c1b30045233e27588cea5ef1a3ca6652ef88465222964c74125ed4a562759294a53f1b5c9bb4eb7836e503a4e8c1b72821271636e9378937f1bb49fd49bd8dda4fb24ddc6f3278d26e636b93be93271bb44c949b78df64b224dac84928d925c63658970935b1b74a0b43dd882a0f724d4c497253d26762f893ea93371bdca0c49998dda5032138c74904e1265636e936681631bec058443b84ce10ea4c4c73725dd261e26d934692930a9c75b470584ce4c9a110c6f304410ece376870484c309841d9430584be0c1227cc4eb09f113ee27584fa89fb13ac27e45ad8dde16b2313c60f0c4d18a630786288e071bb4381488f8de2223a112c6f304490876379821c84471bcc11148918de22242446c6f11119225637888948b671bbc2d945b18dde16c22d5c6ef0b5516be37785ae9273252449c497b932a25ea461c9951185237e4ca88de91e7265447948c9937223224bfc9bf12fd22ee4df88ba929b26fc4a64905937e24124c2c9bf135925764db895c91bb26dc46e48e39376238a493c9bb124d25564e2895492b727144ad497993a225e20bac9d102e924ce4e88932927724ec4d4496d927625b24a9c93b12a5147e4c4851e919726244654715937a1c5245bc9bd116d260e4de89b48e2b266438a4981933a1c524bfc99b0e291aa64c386a892fb260c354497b930a1aa24bcc97f0d5125564c086a88cbb) (ReplayFast.packedGroup 6 0x1e02bb4c4cd26d6224abb3c00d01f55b4602296d0aecb1c6413e5761aec236c2bb1c0bd06195d866dd83191b6d5d7e3a8804504f9370e2608dc29c2f36c46e583271b75360e02f81669adb385c6b683211b05385e18f832b1c2d5d766b38dd5064637babadc6f90dea220445a5759829e046ababc3f509795d563b78292aea71dbc1fa8292945f28bc516943aae9b1f6c40c572d8ea20b8c714c03f04f90b5e16b974c9bd7027c1294d598106232c4844c838af2320a6a3cd471ab20acc6f54d47856a351a6a7cdd91a9e0aec7144e238ede0a5a6ffd72d185937f624b8c969ba337447118dd9053e37f26e8d7531ba20ac46ff5753854a0a746f0574d8ede017c14b4d478582351ab93c6f90df65c9cb95974caea31dd4149574f80ca0a42ba6d7270df21bec60b8ccb893e332a6a4cd491bfa353c1508dd89a93352414e82a71a8d35266a482b31ba15d2e3cd87beae9300f405557378ede5cdaba3c05f0529386e02f82909b17362c70d574580be39663b782949c0304941c64d9180a6020a1bccd911c020d8c1bc4e019c0238926c8cd911cb20d847164dc3ae72370aba1d6df11215d063428ce6ae7f1b3cad9573d8916121423f8c0cae7758bc06c57398dea1bec12a5737852a005c399573590b24ec2b99c023051e1032b98c49d0922305ab97c4bb0815525e36e885b292d5cb62478cca9c030d941af8d8f2e1a3802b95c493092a30b2b94c77505295c9e37c86fb0912121c23d8c1eae4b015c14357238a6e1e0a70dce1b06ae3642b90c05b023d37ee3b187829b171bdc37d835906be0d946fd8d8b00ca02e408f52d98c76588a1bcc3751bfa5c341bc8d8c9be74b641ac8df2ae2b1eb4b8a571f81864a5ab8ec6f90dea22d2b8dc1f70da2083ab8cc70307661a6432485acab8719fcae15717a7462242b8ac7750fe5318e2b98c62ae27317c62d85cd18b15c4602d8116ae1f1dd445e570d8dee1becb85c0c300ca047a725d7091c96388c15a8de0ae135c2471482b91bb15c2615882bf1bd5452e8a39251056a47c21f3d14b07aa497a1f2c3e70cb60f92b83c2b505763b4a06dc03309f24c3406d5705805649cab81c7430e264bfc3df57018ec61cf4b2d8713806249ca387c70f0e261efab7fc0832dfb254c46649bf831210944df56fb8d26092ca0056f98fca2242540c51d0ba216b253fca8114fe008ab7bc82107815bd61e983c922315bce3f785270b7d5bc6372855d0bd61f2c284859aaddf15243a780410a2d5bb634285d10dfd5bae0bc80c100455a1e3429686add31a141d956e78bf20e6440c56e580ca5a32b71c6490cb21bfc9db821eadc306dc253824304715b7e4eb89d912ca4f4c2d586490dfd5b763478095032607aab6dc6d12db34eac38056bb883232ea75fc6e70dd21462757ceaf056a0aa41608eac9d5f3abc15d82a31d7d3abeb5d8eaeadaf002c07a40ad807a02b2b6ac22701820452b69c01d001e03eab51c7572d4609f2b68c75704f93c9601a803900623c92b67c8e1132d5b36069813ead97011498155f7abee23e2b64c3d1206d5b1e05f9522ad8b4adc10954f791da53dab61d11722c20c7489456c19eae45841949128ad7f59a40b7409b8136024401156bd8642406ab5dc2af21f15ae6ae99448ad6f105c1429092ad6b2f141d38bbaad670b6c98148f78da207dcabf88f711d55ac6b5896b306420c7c7c556b3a26a0c8c7a456b1a36244241958f66ad5b5ab4b5891e1063244d2b58c31d06424462b57c01903395ab68d8919f064e442282cc0bf2cd203ca813d6ad20b244e41eb9026a0b30f541e99058ad5b485482783d922555aaeb558f4906323ddab55c31f06364462b54cf67233e0c9488456a78eae09eab52c04303395a8e006800f286555a636d80d70429085e3ba9568841b083434e82168ed71dac42a56a18b5e1a6437f569f8f2a580ab4ec6cd0dfd5a6e02380b901e95a6641493dc827301e409c5697934e1e0ab4ac26504c60bc2b49c0490c895a46024804d0c7d5a3e38f800d0e62065441b93dead1b0a64427877511415a2e0848222ad1313fcb1555cbab961c02b43c6cf0dfd5a1641096838ea620dab40d3d52cf64f7ab3fc8370eb218fab3ed3df27aa05ecb3dc04b032956f624e95bd24f959e630587950aa959de4309594aceb1ddc14c413981a6176409c5673a51e59c411d89b70d8614a42e056718cee06d42e0966f8aca008ab36c5c50b8619dc361823aa59f1a34967566b86ba4272b34c043008e18faa17c7e50a3a156ca178894a97f5944a5f92c7aca208e411b81b5258d599e04b808d0045585e0229616accb02e408c5663a9120bc2b30c6870e01597e38d83beacbb028c0b6565b8f06596649d890aacaf081411b55bfa5c252e2a6fd5bf29bd595629481110b81594e193910c90771ca441d562b814658aa204c8490811594610081b1046925c64178970a9fb1b2ca7e564fab5613e2b26c60b02dd26061008980ac9706c4a0556498f06020cb23c8cb134d59164c69398ac870694afd564184021b1ab1fc1a5137d58f601d80f4ac771734b1cc55b0b5d582e0d2960aa9eb06d4a7a5637905e32fa951c18b0d0607dc95156358fca3f1ab19c7b510ed52c60fb94b0ac6315a436352a3834e4a8ca6f5385a70a189ab17c90711a558b63dd8876ac571e5430585509fb70d841b1835b1fb5)))) (q (q (ReplayFast.packedGroup 6 0x62466ab86c6aa87550c4c7588f817205bac46c8390d821ac4aca85090ea6166ac45c6dd042162263678700b10f15c443b535f8c7e4d7c9ef5885890e0882aa9c1050ab6554c1095883a67619ea9ebc1f727ad62060fb8487043d54e60699539291553ae2e694eab0ff2144257987d8fea5632c3dc7f130e137f624e8dfcb0f306b429258778a0a1532c3ac0a52d3d536e42994dab0e722d43ff987190a212bcac6586f8eaa1442c36c1af085a07bab26c3992c9961ae0d780a5085a4afac34c6d92c59530e2e792b28ca74b2c363464f820a156c36c86f303fe11f442d82210c9e23e432989548aff530c2bf53558d164d522f7c6910a4217bc2a7531989e24c62c33c8d9027961960c1977cb0c71d543a5854cafcb0b9c21b52e3a5c604ea327c6f30ab604142e797e5043a193c4aa88f89cf339e43858e72b0c317dcb2a585f8f2a2062c2ec18d270932f624584831979616e4658082b0b3213c450483390664f7ac2bc52b0ef561564b085b2b0a717cc95658518ab625844bc864f2831613e38f8731106d613638c87cd062a0d42c25c7cd0eb60d42acfc7172b3d61261cc9848af4f5e9c17b584986a2202c0b758478e3a1cbc41b57db8e4a1cbc42a97da9aab0bb46aa82f6a46f49347ca8579247d0f9e1f392368b8f171c3ff85c0b08b02e4c205843835e103ac20c05b022960fe2078407109a4d5ab26c0a12c9955660269558b07b012413f583b809255b2c1cc0b9022960de0bd9356b06b4c74bd15833903a20dc38b8854b0630a4414980690eed60be345935529da5df2c16c29500d2102ac15c0c90629149629292c4b0534bf436358278f4e0c4ac12c08d05120bb299bc269076a4cdac11c6650cce1032a73c54329cd60863ab827eb03f01240cd581d8cca199c205581b8e321ca441b58198e520c52c0bc05b014d6056c0890dab02749348a182bb1dd1604680d81bf1d51603e203840f03664d5ac06c2ef2fe20bdac05c6610d8d602641097f2b00f156c2e687e52dbe224ac02c5cd2d39556e051955aaadb1d5c140410d821a55b2c01c6590b6560063ad827e99bb127c2498cdcafff17e42e156978dee148496244ed89da5a5abfec5cd2565552eaa582f6aff74ad49de57f98f921cca2d2c6650b49552eaa580a8afef1c5c14c56238eaa588abfac05f01555fce3ad8836afe3017c14c483b8e3220eabf7c2fb08855fb63538220ae7b4de40f54c9d890611f464e4c15ae7a305460f57eba8a2132abf4c00700120452bf3c6910bde4e3abf2c55b020a0874bf1d52f0b595f861c484ceab031a6cac057df90a6149c96957dd86261c6414057db89e2185c33d57d7afae17345ec57d981ca03ac01154dd8d1e0644a6e57d78b96175c5f652039022202c90157d58cbe19b40f556c3ad865f54193831923b15f569038321235547f67bc857523d546968d283290636471a8d2d1fd06464692be9c7190e421e5abe8c1a9030155d63329574af9f06b403657cd8cd618649ab840caf5306bcbd481f0af9714940364c1588fa3052be4c5550a9e1d3c28c57c793a650d42204a078c1e1b4c4aa4089940e28140114087810e000404457c5835e027c21681f0af8706b404981eaaf83214442583c0af7f11fc23c8bbeacbb182cb2e57bd8bee1c3433186670b825eee3618232ac231b4cb084c1588f211fc60a573784ca5cdab81c32b2e055cc636895caa9171b6ca4555cf834a573a9ebc48727ad5c1e2429730aaff0ae4b83451f8da255fa0bac61302e913b6276851ea6f707dc9bd443f8eb210fa9d0c8592741535e16794d6ad6700fcb59554981860c32aa0c1b72a912676341954084e31be44ce425b84b609c2998c26726615ede0d597b6aefb1a2cbbe463d8d1a18f2bd6c18f2f594ec642c848b27615e762208937286a4dcc4e9979caf7323fc110566f8b8a170c294966eaf6f08fca0552c58c2a4b122d5c5d10a3a16aa2ddc6c7018a16eabdad4bd0d4e4e1abd9c2050df6219437486c6af63081411957af847a06ac0f893af28755eb6365867f2b355eae2ad8a80af53199420657a7902205babd2c6050b394e164179384af471a2c36f93d49dfb13bc27986e10c06166a75ccefd1d720abc15d9102af4317fcbc8579f89de1cbc38e868f106e4f52bc5c681152d465e0e6867aa067409c83283c720653bf677e919705424572757c60b2f212526757978b129244041598ec4af3b07fcbcdc4972f33223cbcbc65b043d067e302819eaf2b5e4c8de832723415e4e18c832123dd5e1e0c6906494fb2144bc34a718bd6067a537ca6f0b9a175c5384a6f94fa1744537419f89de13cc0cf579189de13c405086950a9d5e3e2fc95c0af1b3de47cb831d1ed1570627984f12b815e2e7578ed922460a848bb57898d965b14ae1575f85ba5d7abc3c1af0cf55e16a0792b728915e0e0db840ea6cb063c36b9364af0340441e79008a43748e48a783c724355dfe08685650b814f1e2f893c6aefb1b7c31f443f8c76145a21ec43f0d4e10f2bbdc007032926e634189b8a76f07dc9d84e2d83ee5cd2703c703276e08826c6c69b0d4e501a6c5cd8b1c0e38b41b88d8caef35d546a357778bb233a2bbac0070012047aad6c76f058a1d44ad657739a0e1f9467b5771861a0c3c0049764aedf1ecc39954d782ae535a6a7c05f014d351e6a38d4eaedb1c84188576bacb2) (q (ReplayFast.packedGroup 6 0x41e483e82bf2109670e2128b3eb38340a41e89146b37f66fc15a82b121b166fe85f82b9216d66f63bb95a4b377137421b59b9898249facdbc189137566d60d5823f257966ce36685db0e0566c637786cd2af566be2ad85cf020e16bca419460b35b05e40ca483d8c2a186441e59ab88f65b6acd4c8511141669e2d885af0cae5482cd2c3b507de008c13982f0a8072244a018442af7b044cbde82450d5e1acc2e099a38cee08cacc2c74b0f2d5da6215943c92231f9424483852ed11a662ea954d1316661434c48bb8356090411c40cf89d6243c488894d1176232c27c80cf010566860058009089e0ccc9ac8312919f1d042bc88ceb33f009c39b8579333b14d427c599b80c6019c33d81df0869666627090b6b32f07e494f59958906069c0fb88fea70b20bc9c293818c964e02cc9c48b08461322cc8c7a72611663e12497c4b31b08fc0d7842b257a02744e8597d8da21c02c16c4070e462134c1659438372102ac15c18b13755a8624596a0af871054262549583fe2174a4a83b2ad434e8c970997caa9b2584970954c92cf23f4b5089650c9216c234cc70307661a644b34c9d8d9e1c0a60acc9d18295ef612297bcac3719fcb0d568f840e650aab0c84d2ac158463409610a5f71a54be144598f6260aa1e2c3fd08b24bec1e28314a0b3185482c401f803e5a3a467c033119d4ec636793b0945f027c517542f8b9650bab38c1b12ce1513e0d2944ea593097c9645295805a4a52cc5c55f0f65662636797fb31115fb64c593c3893e4f0abcdc1ff27464b8442e979aa7874b84bf693c2b30f030cc5049678c9a259abf6c1032fd9661634e870292cf04144b385aeb3071fc4c4c5981b1121a14643597fa862659acbec22104461a9c32a597b8bba5ba2cbcc38732ef10842675975902220142cf59738fa665c62fe85a08d431a844bb40fd81fa3b92b00c4152c01273e4e7893cb2df4b849d1889111261a9cbcb49bd891624f44a289bd27464f4cb0fd61f0ca965b642c996b882a4e529e1d3a325c2127c32a93c2b2d31b3c33f9384b2cf262c38159658ea2164a9fbd3f70385658e223840eb157589cc558280a66f0edc99b541f90b221da0e3d41f038d6586787812f1fd5541624f95049b1b34fc6c68cbeb2bf186c30c83c0ab97106c266550590b25be494e89d90c9a4f4cc44529dadf227640849504883f107c4da4d8d8d0e068c24e88492b96363434e929caafb55f44ec595d8346088aae8c7952ba1626637b855d0bd6626441f595ba7520ecacaad2e12b691e463c89954b2b3199c20859578826102acaac78b0e65654e0d681eeab8f185cae3595186fa132aca7c7d30b4165364208524b297175467259498976103aca3c1af085a5cbaca2c6cf26cd650e1da97d0b28315742e152b5a56a21dac9fc55d0bd61682c9ec7950a9957262ae95c88ca7185437b855d0bd65bcc32954458dee5112c9dc50b0c7d64e637b855d0bd65bcc95587cb0f8e5072c9bd6ff09f164d63c184f9326725344d1554d820a553432c85b0ab6b07fcada59318dee5bcca0e4653ade2194ac97c5eb0aba5bcc37b85212a3250743e585012555507639992cb2839347658685d51a395a8647e92e112ca262cb5055b5820656d2138c55d04e1566e368959ab25b0ed40c055438ba2550cb7655dbabb61bfa77acef522aa0a848c955998da25664b8d541b8cda06b4a0d592b8a4e19eac03c6cd300d64a698b93baae635cc467e55578cca555ac93c18b0c4d325e2498c96b1ef0334c7b5925892651f2c91c00d003e0652c90c0bf01f5647e24f8cfcb23b028c1c89896b2374f7c322868d263964663aa8518b22f1a3cac2863f0a16008ac8ad397322763d4264591182f6643e024819c887f012c21f590d86564302c85c9930995267e17a82ed0f260a02491c75d0a2d09864cf892304c164260d784b8b20f18fca7693deb20b565c4a258a788fa122c5e347d78dd203bc3eb98a6b20701249815901834e120c11158ffa7524a02283c6950326141ac7ec3b5033963ee1348265082163e6373861510ca21fc228933f27a963de0b2816f01fe17242d658f5927e23b4a344c9d89163272c79c82926a963c64189560acbb0e7cb2e58978bfe625aa72c6e729c962060d19880b1df1bdc2ae96f12de64b2c36398edacaa355ac75c49f044163a6a6e8022a8af069c24c945692cf259c480821cb1cf1b743dd98bb31cb510c43b58e3893e33b2c70c60b0aa9637e4148642b1bb14142a858db90a212bc9dd958cb1ab027cc6a58d98f4e3b72c6bc5d719cd63561cf816eb1a71b549c258d18f6a5e3419183292341633e285859cb0bb1b54c2e54078d9e501ac66c05b0045632e07597c8b19318140b758c789966316a438212b1871a4cc4d58c1898222d2ab5d56b0b3962fe1ac8442aaef1634abb58bd8c064b92c5dc6db01ae084abb2c045017a0cd4bb28310a5c74b8c11058b9911622d2c5bc08b2fb205aac5ac1ff2f3962ce302859eb1630e1409e58af90022282c56c48728f962ae2848644b15318140b558a78aba17b42d058a581a2084ac51c0a302dd62860328114b13f59a407a45078a0e4de4b349691009d23fe47f821eb13b0c44230556f8b9655baa9bc55b2a6e15eac4dc6e10c021c32c4cc6690d8d625e077816eafd7216cbf58874b0071a94c0158958bd21c32c49c60925c9) (ReplayFast.packedGroup 6 0x34c2e79552b4e7104c0f65a71813e07baad0c4872b4165062449806b1ff63fcca048df91be2512d37c64d3111501e0ff9406ae871b342e69742b4db09a4132840697372e745d7849f09362e049cd8b9ab33b1ceccce5a6bb4d643fc1578ef4b4d709ac15d8ef4b0b30a4cba89858b4d31b9427f859ab4cf029495e5a6588f66542a53d4a70e01698e9d59398b4c30f1c9175a5f802a006c08c5a5d8ac20462d2dc26904ce1182d2cc61926ad695e0d7840f03e207b4d2ac05f2e91694e0d58232b4a310545785a4f818a0462d26cc49105e30f2d25cf3102463a7a606c487090211ec6065a4992a6233404040db8a6a036a53ec6f914f9691e44d867ab487690c83c5a458646441ad21d0a1063e3cc2d20cd05105e33ead1fc47b1839506e0d4941ab47b122c0fb8859272e196c9b65a3b8d26092cbe25a3982b6051411956e182265b82d1bc2dd262968d60bd927509424d5ad19c7eb2b1168c620a936ea9031b5ca4045bd8b7a046ad17c23d29755d661179758b45b0b547115a2b80521ce429a862109f668a6c998784b44f07940e9867aa69f00acb92934f24e567ae16c99eab44b0cf4b594efb9df660c2d11c44f26ad68863a1832b0e25687e0d582412f6168764b093a32832195c44658958dc26252a2bc41728ad5e7642e81ff092e5e72aeac1892ba9686e0ce81eea6e306249b85a1990ba1244be3c3a72f8e526abf7c1f92fdd685e42d97eeb42b216c94c57438fca156cba15a13882a1322d08c685341f641426555978c96565aca0c47f0991542632b85b2a9ab2164d024ec7aa121cca2f4c5e9328116d61208693036e1bd442884b32a82535445d92d70d7e1c3433d85b51d8d683642484853229682e0358294b4130be41a857e38d9e1a1cc8297e29273216c49c8874b40f669c4c549bd927a26f44c9951fa746192ca8f5a05883a4e52a4ad4952f36262acadc4230d0e656c2645a03891665bca425a01a716507acffc7cb0e65550e342851d2a854de69bc990681d303a40788022b3fb1734b4e99b1131567ee1a9835906ae424c86e970f1f7967e63b788bcaedf185c30c86bb0d7a5dbacfbc74f0a2d67d62b9853309f167ce7d9907f06da41dacf8c5a90bbd67be0af80f8b3db0f341e8908a9df70fe477d59eb867a09eaceac79f06093bde3b78ef6af531f4c2cf4ef79dee0a5c034867a8a931524bd4566bb3aa430cb358fc6b3ab67541b28377211d67567dc835f1f695ddebbb8afcb36b33a42e98cf4b29b004400480aab12f049c798589380220024053585383ce152c05757fd836e66a4362823aafc71074a1257cf891626eab09c41d2c255ef61d08249022251c2bd4c74f0f2d50b6344942caef31a5498c80230126153ab8dc1130bf26752b81c20104655b8e809933d218d17de2fb97bcac9b042424382212dc65f8aac9c1ad047a043c119550d81421a5437284ff259e17fc283854f03224c64073950caa6f07b4ac981e8aa03134421a532986424ca202cc05901094dce3a68836a5f7004c00c8118a55305e4105517f8af25c0a088c1110492028426e92bd03d206a4cf580eb03393b0e36586cd0da22f8a6a4c1f72a061c0a497d5990c9a24ba547c82f332d04461ca82490142044413482652c9a51dc06680ff1a922a3ccda97a91d852a3e6a48395049251dc07f964d019a182c05081111a8e625c2158a8f1d87292c50e8a1303ee069c36895f704392a3e215826504d25edc0898a4b14b228a45428a8f074e1734142917e9a93092408898931535351e1318265085e0bb2088ceaf08d20442691c6db0dba348a497c1f72a025c6a088c69501420924a6e99eb2fb203ac0729319035a50f421799ed072a625c088492b8da25c6c112c8ed131a1c0a088c249035a50f4215842f25f6060c066861501421a549548ec302225d4403298310526614c35586f50ede567c9ea8d4709ea24aa088c1ad287a104c97d8183019a028434a97cb01fe051c088854f25ca13d4495892f1a926534112492f995e32ec65985cd210642f41598ea4925731dc6358c6d175631c436c85cd2a6e147a112c1a70932515c495892f12b64dcc112869d03ee2fbc5fb97fd17cd4aa637d810f30625f3a761c249035a50f4215842f0c2a028434a92a9182630e41428ec322eb5de4c184ec3af96051c08892e51876310c2e68ec321fe0acc8ba59eda5e609fc3a88552b3d70924b264e0783ee381acf4c5db01aa6716cd996cfad9e04ea9bad37526a966fecdf99c4adfb1cec29a80872dfa13e2cf3d2b7298d67964e593d32b85678e0f881ed00b600f4b7559e1807e677e3a8827eb3bb559404f859305d9676e30d8615033921f6444887caaeb1cbc0079357033a55d420559d989aa08e2b9ec68f03265cf2cebc821077d67560d593af046605b4100943aa9ef1b6406994f72c0d674e02980270246020ace8c7370eca5c8ace7c2e503c2029ace6c0c30629672e2ea8c9cadcb002408c453d8c9a196429e568dad1a5b940da823ab2af262c4cb8933128e110426483a532ad273e42c848b03ee23fc265865b139d669e4b093a3334d63ce36e88ed2716531cc7993bcb39323ac4e094c729c663ce0c198f2acff1a3c372967f27c14bb62df85c30a520452816d2ed00220a527a7c2b50e253c96792902d1e3600dc7a7502d805e00cc81659c7a236450415490fcb38b))) (q (ReplayFast.packedGroup 6 0x10fc8548923809a0c5ca36443f924602ec83b9ad105ba42b4162908d0eca10fc39b82d905361ed474e853509ea0c5c0b990b3357a012459387851e5e6b5e4d19ad3929a6b2ad68c923017641dc18b9ad1346e42b2d68c0bb20ee0c5cc81843f1d3a02ec83b8317260242a480696cb1e5e667c4a5890d2606002c990827b21661c6cd5e9acf87a2428c1e083df07de4234d66c0570eca0abc1435abda01a0f5c8524923817641dc3da8317355a6aac0229303062e02ec83b87b5355a6aac022962721661cfc21f8e9d0536248c2c987510eba42b48548535357a6b2e016853509f6667430e856b033a006477c4923862e02ec83b87b5355a6aac022843f1d3a4034b7f90a9263a248c2ca98aaadff00a414d8317017641dc3da9aad35560114b1390b30e7e5bfc4a88953134e2334d6390a5037e6b3429a90ad35931d4451a5ac785360b1c170908d215a1d9429a8782adff00a418b80bb20ee1ed4d569aab008a589c859873f260a14d48568751050110fe05d90770f6a0c5c01f843f355a4284d5595a3059242341ae8fb72d7b0504ac755a3862e3afe01f9302887f02ec83b83172d6502ee18b832706420cac8508f2f087e3a740ab80bb09b236de17283a2913f004407948878ad613e21b9c87b110e568a05dc26b35661ed405d83d32d7902ee193832121420cac797843f1d3a055c01d8db70f6a6b3c18b80f901e6563c00c80bb033a0654372868f039a02fc11983730b1a4f5443d9ab686e70c841958f2f087e3a7401d8317064e42840ab87b501e66b3c6db80f90dca02fcac78fb70ac269a4ca682cf211a0ddc1b990b1214e1134269889f097510fe19383212142204c3da826b087e6b1c015832106563cbc19390a10e866b2c15d85351d7e5bfc2b59ac8adff14d415d802b0e866af427c4ebf824205140af8fb72156014cb7f99f488db21fc23a443f86420cac797806f064e42843da846d201a011c6db9acf062e10fcd6883d5079e429485184d902f611d4235819d0dce219431880bf31f203ea21fc0471de618ec21f85950b0e06740cc81a902f24af436384d910f611d2236c32106563cbc19390a11b6e1ed4d678317079a0f64d6990a3216613643ac846d008e11d42358ebf08a24d4a236c87b08a611b2742c0b91d096b4e13583d335656b36042808700a60484ac78fb6b58f6b348405ab3a0fa0c848524173862e4c84b14875b2c4e28d414d8025009a00fcd699aad358e68dc16282d935ae42bc80d90e7356643b4c0a909b04be02d4275876500ae0214463890d116e5c940b983df265a433ad6bc323201a42a485690a5211a14d4ccf81bf00ae6b564a988cd01096b4e14d83171e326aac79f8f391ce668dc16282d90e823cf47968f350a6a1d9402b81bf17c56b46859832121e56b3e6da83211b916b36873832121515af6b5e900cb59742b419090ecb5936ad43d0831735920c8418b80f9101a3cfad64c0f91e5d6b1e75483231d396b1602095a8b58715d40988b0297c71e14b238084964f0c5c2c987350eae6b0a559dac517c52abe55980d501ae2aba559cab301a22c9a5b4c5790c422da2d62c0d516216b0e18b9a37004e0124981829b058a6b0419190ed21ce6acc84d876500ae1e144d189a7129a232c27c80d501056b0685790ad21524234ccf853534531d94d145abf90fe20e2d5bc4e108e96ad6d5a80d101aa2f9ad59d0ed0a6a439a3d0dab111124cbcd59803f0f420c6c74e812f356b2c2c06b8aca8f436ac4444932f0f426aba997d32f1e5e0c64795532f864a0c6c83b47a19e5e1d5c18b932f0f420d647a05ab3b55e430e18b956c91136ac4d57831721423cc418f9079356e2224026956c91130c5c18f90790eae164c80788890fb2606c86287a1218642ec3109ab5063e41e418b87570b26222432186672ada11d4239940b0012001c1b89ab2b57b64cc3c35ab79e620c7c83c8757062e6adcd5dc885106e6ae639487d8b56f0c5c3ab8593201e55b48629693009a42ec3109ab59622034406a8be2b56704547dc5ab1862e03e2d57c317355a03e4d55482588a620949ab5aadb55a0ca419190a0b55b42bc18d90c0b5573cc479f831d1e5d572e1c595cab553108cafd590b83ee1b44c855aa7a602190ad52c24527356a8e9bc81eeb2df122ccb756c58da207e406896c50e0519564e988f910ba19549c4595783f2655aad5d5ab04b56a8611c965125ae60fc039c065023101c60398070ad270134b495a9f89c242e2d4ed5410d8a54ead4dc25904aa06aca8a52a38906107495149bb8dae062c23e89bab1ef53d433d52b38a3a156cc7b92b28b6314742e985b0a9f71f94a7d5a078fca217444855c3b40e570aa84c6a32a116a662ac8a80b52f2124a905a9583ee23fc265865b127a24fc9d188ed352751a4447562d8dba58b2a90d6ed0fca262c4b093a32a4216aad48c6d101a20e24b675a8f83165232d46c48b28f95fbe24a97eeb51762ec3539868b24f1b5cc9354ef92e61a9ca775a89802203d2107c6d70316083aa85c5d32a15530e36d80d329856a1e37386c6a76307dc9d85a85a5c2569ad41c8eb11da4e8c4c69a81911e69fe3258700b4fb08140d5823d046969ee0d5823d2f6169e60fb848b042623ac97093a32b4e196ca795a77a8860852c75c10331d569d642e944b092a274ca1a97eead9f5b3c381555383ee) (q (ReplayFast.packedGroup 6 0xc5c0af83c920f606141b6c3d7211506163a680f91042160c2c7883710f60dcc363800b08a24b32002c0bb01ee10fc1918f2b063a41e402c831700863a147d98053000a36c4016874109ea0db40de819d0c3a1a3c0c28953119a0dbc37393d510f64164090815f010214cc841436f88ea134ccf94185805a1d04cfa818509f90016016874109d6097c00c817101e605140af8fb3210602dc029800533e90db6021802d09d6097c0cc93e7032a18742b5801902e213f40798953028a3ecc05b959081ef01640378055087e0c8c18e831701ee42fc79e90d9008a589c877836d0b261c6c13c82c506de0f2c86643b182a606721b7c17b24ea60dc0ca84472aae610a1b6c317008a589c87790d907ae406207bc43f06461ed418b80f7346e6aaa07bc3173591016602a843f06460c7418b805901ee3a7c739975f1d4d03de18b972d344a42fa02cc0550176421421f831d102641e202ac4f5087e0c8c18e80bb062e015429785350a620db407b805906de09e4981803f1ce50dbe16c82df1d3d016683c8f2b1d32136402c8db686db0db483c8f2b1d32016402180f32b1e65347d983690cb90db6024962906da3cc474f90bd02b203e4079858f00220064054819d03ba4f521b6d629009268947398ea500b203e4079858f003205ce0ce819502a71a3c9ea40f780aa14d421f831d017603dc8048e8b344a403a07bc0bb087e03dc02a853121060c7440b907881ef015429a843f063a1ed40b980f702a605d61eb90b682a703dcd1283d71d4103de8629a251d5501660ab815f1d49015621f8323063a02ec02a805920f209e4798405980aa10fc02c84f506461ed418b815304f203dc2cf8f3709a618141d1415385fa0c8c3cf831d04be0c5c13c80f71e6e134c1d181531e5a1d941b4836b1e0a052c739802d055e05d20a9c0f71e6e054c78283711e821dd44018d830529054e3be84f52e9e052c0a983f51ce6154479d84011e6903de1b3836f06da3cb47a0970f1e09016602a877d09ea10fc19180bb062e3cac02c907507623ecc07b837133e64224269975107460fd40ab815f35663a64841855108030b0c63140f78ad610fc05d831700aa0c8c795805920ea0ec47d980f70242055c0af8e99210600b4029999d12a64c2c466896b010667c4161908920fa5d441fa99f281ef0c5c02a80f68763051407bc4e10745016621f83230f3e0c7412f80bb0eca016407b8e99055e0da417e836b02e903de05d843f06463cac0ab83231e5600ec18b83b080b302ec21f83231e560c5c012802d0801015621f832301760c5c02a8025005a016432e80f71e56100674c81570763563c1b48fb281ef016432e8323063a0b6c1b483b080b30c8c18e90791d3e0b242b68369211d015621f8323063a02ec18b80550eca016483c8f31211e011416382c92c4e42dc86283d7079628d480790b50e3605ec93a8401033a065434781f080b301543b2843f064602ec18b85af00b20b6416290931e5a0114b13909f07ae0f2c51a900b21221c6c0bd9275033a0654347958a80b302ec21f831d0646015402c87650cba014c05b829b0e82097c18b8f2b20ea0b34d5980f709f267d40c2c56b33de420a07bc4eb1296254c45b88cd02e202140de81bf2686402202cc76300b203dc400908881ef1d9418b82c51e5a06147da40598eca0c5c83c8f311f72423c1318045017201941639627216e43141eb83cb146a403c85a871d02f6008a02ac29b0e8210fc191831d01760c5c34f805520f23cc42b680450762589c8629a2b0f0a6b5c80740558d3e13b414d8741087e0c8c18b8055058a3cb47da8785008a02e40a289a301ee2534443405581761a7c276865d05361d0421f83230f3e0c7412f8f2b1f6641d40a28065059a6accb3299350b4e3cac7d980b91b5636bc3a084eb062e15ac2b98ef921061e0c80485b71342268c4d381bf2112260c38a894d1196021c02c87e709f6021409d88430c3e01544bb88d88d3f0a6c3a0843f064602ec18b83690d3e268c4d3894d119613e42b588450cba014c041812111120b1407c8f2a911303e47964845853610fc18e80bb20f2423c44482c90242364474f469f85363a7232ec5af1d360b1474c45af859e0b6c83a456d862e41e47988fb9007e5af2276c29b0e8210fc191879f063a097c05d831705fa0da41b5817507621e0c4d1894d09f215ac2b984ed11123cc40ac90bc89db0b6c7958fb30076055caa243b1862e3a6474f8e731cfa06160228e8482eb1d0427580571d3a26844d189a7121a1c5445b894d11965c9430899f5333a13ec0428083034a0ec4422856d0d06061409d88d911ba25840ba85af0d3e13b432e4e9d8e821e1221fcf2f214a51b48548741087e02ec83b87b5062e05cc98282df05b20b8474e9aad215a5bfcd559aaf358d4c1685987410a5e4c0c13d800b009200fc38d8751201a3a74856803712962434d674f2f817641dc3da83171e5e05cc859930300920f5c8064f2f853651b48548741087e14bc05d90770f6a0c5c9828173346e689416290b3215a3a74846876535821e14d158f2f355f268c806804535a54c1605d907728da42a43a0843f0a5e0a6c3da8317355a6aac0229627216628d43a890ad0f0e268c4a68037201a6b2c74e80a3014a6abc9ee8198806f00dc982546d8176248c83b4b278eba164a21fc0bb20ee) (ReplayFast.packedGroup 6 0x189454f46c98dba531c47a89cd2779189630888ad33c10f763468625142e07e41ee8aa7359e216c54499f30b9a191ca7b8eaf13c90f762778a170da21b9c31f93d5030620a49e688eb11de23b49d18927131a0f745269acb15561c0442e847f0c96223a312c9fb001e00840ca86248c9f11fcafc46258d1a13bc31f8643142e1b24373882927325fec5534613a4ce1c2c877461189de003c01081952ef901c654897ab14ee01c450b44e995122794553864f143d01c603884e9087222b42779ad3151113a60388611037a15ac83a84e88c231b6c2e5855b115222b455681f90a3a10e437789fb04966784bc58a970c1e13dc503897d08e2255c4b1895d073242b429c44e98db65e2c4fd8a9709ee1892038c8a900e1040627b94c280e36af46bd800f003a03d40fc851d0dde13bc274801713ba2a244f28aab0ab6172c36d80d32916554c42e88eb143e357c4b0897930a209042d686110c2635fc6bb87e10fba02a44fd81010e8201c46a04d7b90166af4395871d1af622b43ec4d7bb57a07e43e88aad001e007407a8a8913ca1b6c2ad86ef0ba6522c06988eb1af625e2d5ec4ef001e13cc00e9abcaf575eac53b57fd88f6655abd5ca6b15222a7c34285d135aa156c36698051316265c4b089472f5655bc07f87db142e07e4d6d8aab35b22934d6b97fd143d6b6ec02898b2746217423f888f0ca267f2d6cc47934256b5e0ff964cb5ab2a445358a9f35aa174434283b3132e251ca4289e4b5ab2a2421c84ef033e6b4e2389ad18c0a03bcbd45acf8dca5e7ad65c61709e21a3c53e5ac9814e153ad63c5fd0fa669a2c5ec24531796b06306824525c95ff625997fcb57b1b84300859b357a1672c9ec4ef09e21a44303993cb57b1f4c07959c184b208e281ac119047540ce821903b06a640d2813d033204e0f2c1e799c0b56f1a142e88d90b33b667488e910d06363d32abed57d2935559eab395a6b5670f4c8635aafa256477418c91acb49320bc9c84d5f82421bbc2b5855b0db6522c06980f511d6357c4bc4aad90ba216c55659f38b9a66c44c58c9c9d131f940838e88ab8f2194ae3585d8d066172ae3c6fb040a571acf0c6df2f3d40ce813903307920f348a3579185c66782716c49f1c5929be2e4979114dd67be35e86b70cf56796076809902dd66f63cd87430f7a4bfcb82599db33a0c9418f91a2b33b3dec18c8f6ab2ef3d2c7b483211f2d5e163689784b2ab19c433587b1061a115436359338dce4f52bfcc7cd2ff100de39c8535006d560e9cc81892b055f76199844f2fb92226444836706aa45c2c21c6cf33ca56eac15c1251ce55b960ce80072dc95f1e7bc8f4b06323da2bded3d319395d7e4769606adff622432594f2ad7b1a1c204565facbe09fa927c359249d57ae17695eb05ed5906089899aabcb0694af2561f90ba5f1aafcc687099224f44a0894527464fd49e9961f038924c624888491262526aafbc8492bb7126cc0353e384661b0c9f1559193ae2594ab745038aaa15442819318aac70a7c8f6555790ba62d2aa2c8ad192554f642e90ccaa671b0c2cd551d80120a029dcc4372e1e103a498c9312771539eaac82f0a927183497253b9834a0e9c9dc5485870a52b2a36c84d076e102aa1bc7b52a7950aecaa88ea9f6b3ed4cd9541581a666cc95b820ca7930e2ccbb539f8856562a9a9c84932814cfecb7939ea60b012ca7352b38e0219349c45289af365212943c8b3250d3d062488f40a50f22b423a51c1835612dc11a50cda87e2242856c06f2565427e424849b285d425e34494149ff73fec1ab836123813fee7fd83551fc14246b489626a1131b6c06981f72bee4a1a842c22f0235420646099bca0eb00840078195305d087e0fb851f2696087a80cc61b2c813ed695b948a9e83212442e9493126a22520f9c1f308c13cf627a8f398dd257e2797d18d21fa0f3c8be4f2da1fa0f348be487b8daa21ea753c6b10f65107e0d2841e9d3b3b4c760829d1d653a6e49492889d331f3c2cf4db78e46214c9ab840a9b5f00f4a994dab817249c26c8c6d103ee576a6c1d4af279250aa631c84b077d2cf6016999c93070924ab149778fd21eca45bc09f04a922268f38353230d221e8c482b522e121ee3408626908b08744c5864d0dfd1f9e9678c8a833700f40cd47158d0e573a329c6e50ca51a7e36e99b68cbb182cbde461fa86e0f922d7c01d0042082cae3456d81a62cf473944ed8e461e5a123c2472735134e9909693260510fe36b982a87d321240d3848310ba0e9c1f44401870a1f94cd740c1888e0efa05dc73b0a6213e4c99877e80b308c406092ed0235001618b80bb087e0c7402c9079000a6ada1b7c58d29cd001605d843f00b20c7483c84e1017610fc19180591e560014840831d20f20c5c0238db11b5a3a14235886506de220c1b9c04726a50dbe22599f2830b1d3caa340f78a6e0b0c3c34059800a10fc4918317063a42ec1918f39008a3a1413c8fc1058a0da484b4055808e4cfca8e4005887e0c8c18e80bb062e0154002805901ee3cc4d6490be81ef0b64d1b82791e79016683c88132109001602c8055087e0c7405d80f720f26acc8428005201206fc0c2907505a23ecc1b7881521050dbe029802d0e8214cccfa812b3491061680481bf06463cac18e9079005a1d0402b82ab030a420c2999ad533e906168048db11b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x174451dc6d10212121c70344ef832a1912007c4ef001e00840ca98470c8528ae0c594fc93bb1f944b3c4891125255ed4d9656833f17340cf48e7885e260a461c1f70441229636a9a48908b00148604835abea250238ed9a732cd18462e686cd0c96195c37f89912831083e05092be833f1f94082c6cd0ab65b7cd0e888d1316192c37f4101870a5192038c07109de13cc30b8a5d020204140cf8a1f2f662a9c50b86dd0c22091411e8a9f13f64e644c688ed2716181410786a710ee1ed4c59859b019a1b94106818b152d1846082810109de6b440388a5d033e287c9cd8a4d0202185c08282050df62a4438e8611153e3bf4b7d98bd28022ba49a689fb11522a5c33e8a7710ae2aac307851d0fca230a308c01d0e560c4451d80170e4a4e6c14c8a4d09e6185cbd982050df6001430890af21360da41a98fc5028a4302308c605154e185c9a6861110d62ab455589fb0fc3126cb5e471d820201c452e819f143e00743958311002e1c949cd8299149a041450b84f3152213bc00780210c0a62cc3f0859d152e1b8454f86110ba22ab453b89fb032e58ac0c58a2b050a402a308c80d213242ac1a990bc841f1b444ee8213152e03343f0419f833e27ec08281011522285c1078a9f0da21c74308420f83ee13bc27986030dc21674066820f11d64b84308420f89de083c54b986504191c76970898b2cc117eea08898c833f04140808a912df65e8454f8a770d0a17442fd824914d6285c36886ff13164b8438e8aab2762067c553471da51a2934d6597ad152d17ee5488101020a5bec54f97a114ee1744277800f0e4a1c7400b85fb14561e5cd68860504fa0a5487445fb9522040408296fb153e5e8453b85d1033e1814c6a8a17359e03340fb9789152d04160828a89020201c452e8a91106a2a7c37a86931d5e29dc2e585fb143e06aca5b9a2f2fb517ee080824b152201c452e85fb003a005c10c811f0c1a3f0a41aca17152201c452e8101151204144228a1f03ee007400b8a9100e229740808a89020a211408f8a1f0d9a29bc2fd855b2c9a29ac124883509423efc455849f155520d63928017149a0a64a14952f10692116bdb9a2f047a29ac555939b26a629322fdc0ff021269ec50f410595222a242ad810100e22974392801713f6041454f85cd142e503c4c592e112c217ec3088a1f2736293414c883501fe595c25184b114d64d4c555483589de2a0453b860b2c5642641428a2a8bf727ec5448a910202041454f85cd142e503c4c592e10bf6090c50f8611834607dcae245fb93f62a24548807114ba04040828a9f0b9a285ca07898f27ea262c4b082530bf61c5452645fba74e03fcb1c87db1089173e20e848134c5041650b8105049b22cc535410595121b6c4fd84ef09e218343088a970d06062c08285cb14ee1a44c9e854f145601bc21381c111ce23b43c4820d0aea6a3a082c9fb0c222a5c0c5800f0042065c30686db09de13c4082901714ee0914348993d0a9e287c515806f03ee109c9e5410593f613bc0078021152e065c0c5906a82032a44080810513ca27ec50b800f003a005cd5e85fb151203d453b80a901a6173c03c8e78820b27945488107003a005c08c807114ba041450f8101152209340388a5d020a287c9d38a4d153e285c08089fb152227942ea940f132e251c41a8a6b04b21074b2b8477099120d6395872511561fca126d3a7149a08141268259094608ec33c958d15561f9424d8ffc849b595c7e384b1106904164f2810113f62a7c54885d5020a068c50b81f72a06503a080c07114ba2a44080824d143e2a7c50b86d113ca17540828d4913ca285c3ee87db034e2934422d871106b1f9455547dd8da207dc2ea810512ce5534422424d93ca040450f8a91020a005c00e81170fba09345358a17070a07dcad088fd11ba5184d5e8a888fbb2a44082872b0e4a1f7455587f32c691f7634984ef0e5e185c278871d114a29f450b8aa733c229340fb86dd152e20d4a148fc11f9223e431095d6820301c452e801d002e040454f8119343d04060388a5d0356081400e801702022aac258903487670f042304101952227942ea807114ba5edc53581ab0df613cc30b888b0fba2934bed84850cfa1a5434783b3081229dc54b898d154e256cbd98a1702022a223eec07114ba007400b8119274d01c603888af00e22a4450b87dd11662a7a3eecaa70dba07e442d84ef12ae27ec5568d41359e2a24381898b131a66c432387dc9a832a9c4ab89fb155a2a9cc218a9692af07e44ab9399152e263447689dc955b17542e889e51d5e29da4abc1f910b613bc3439399131a1f7454486e512ad281e33f938693bb1b44a294957a732255c4c6497d830620a436449578dba13bc27988ed2716084ca1b8876924f4dfc43b47e189de13cc37297a48fbb4e2c47686d103f2216cb0399fd10ee15e42718dc48c4b0b84c1e45fb89de003c27880170d2264f43039ac889d308f41eec1ab287901c60388a6b152213a454f8a1703f20f7454b84ef0bf627942ea9789019a034c0688a89147617f4bd445fb9d5e27ecae994ae89d32a4453580710bf627ec50b81f9001e007475788ad357a27945538a8909d2216c1208d5e8bf722b4535807115220f7454b8aa7142e1b5442d860f0dde13bc27981f9295e23ac47a8979139a156c54486e10bf658cc2cd43dd87ba) (q (ReplayFast.packedGroup 6 0x116c6758c6115fe1764309445babea116c91e8579248d2ec6265893d127e4b849d188ed17622ff4a3488c3111e31325d8c93f271623b449e93a325c253cc69386d910ea1a9ca348221173116de22680588a2b5fa405c92ed0aba03d2266c4d7029e08bc12a8801101a225c25e824f035e5d6425d843907ee5f7c409870b23221c1c9aa97a303aa075c26680b92d36157497644cda9b25fa428a931d0e6a13322b2d7050a6e596a266c4bb06f611dc07f8565099a16dc5d88577088e33b48b083cb226933b61ea9a60976333b41ea8bb1056e39ea676cf570796111c7a44bb197620f5473d4bb1ae0a242c49d83d51f5a3e9c4b7c7632e4516de30985b71ea23e8a309c29b117a69ac77a82b91d6916de25e85b70c260f548aa45b78b6e1d8c93483d522b116de3c089a113462434482871322b63ad41e5972522620ff487f44cd899a3e4c9248ee5227e491401382bb0ec65dac93944cd88b63e5c7cc8e771e963e5415d8537337a2f7c6758d19347a30ca22dc5773026494c774924d228614dcb8043f7845e135c44b84bd0976053cbac8813049e095438591910e0e1bf434980172fd20dec23b80ff0b6e25bc406880108b6104c1fa83f703c23d8c97696f300b2006c05c80c3259655ac39a85131da26904d2684cd127a4b8446195f88acb2f9c67896351871116e40081af176215947b196f300b222f422d840c8acb20040d795d72fd219d42df85653082686a5d8c39308e925be25d887308ce55122dbc87f045e053cbac881309ae093c12a870b232220a444b837b08ee03fc8cd85b712de33ecb1a8c3c92df1b6c4b78bb119da30cc624862329822652676c6db06f6273c46188f90f12188c68b4bb18db630a446188f9239233aa4b7c37b12de33b46168b0103ee034c2ec92e292df1b6c1bd8bb112de188a5d8d635186925be4b792e11186312a2dbcbff239e2c445d88bcd17b62e442ec83930b6e01ec5d351cf97fa473c97093a329e6196c1118b94a39f1b4c4b7862317bd47263c48622a33708bc0a797e92eb2204c26b824f04aa1c2c8c8957110521c1c8e4919a912f135c0a7822f04aa1c2c383824f0d265d6444d8f63112d472640688a92556349c6788d2526f630e28cdc22f029e5fa4bac881309ae093c12a870b232255c4383880d11a34aac5f340019342268c48688d129c2000407051918d2a2004b274f638dee1aec9ae4e5f8af2397a02cc5bf00b216e244bc14f113a016444b483d8ea620f244bd759112e16e444e814f045e1c2c2df86bb2ba53b468ed8f631da2466c1b591d89da33b448e4836b23213d8e7b1836b1ee93b462bc929d1da2473c0989294a3b7498c8ed8fad253a49bab68c5771cc15af60a7806531425b5406285b90b7d005e00b801d022959e622390268c471a04311564fab124e3c2b29840ac9b17642eb8b12ac731a54052938eac6b07dcbdc56338a666b0a2dcc6f70cd216e436355f59f2657d47cb55f997fa20bc5fa55f58ae63e42aebc01300320452ae9d5d30aca0452ae9c06300ce1c2437b9a46a5431d9c9a744b5a54212d2ae2c57920d525aeaa68533261625accf85325909a4c92ae0d0bd217642fc83c8f310aea14c483555bbaf8e56ec88d831b221556ee192831f23414cbe9979a42aacf41fc83c84c320f916de1c293c30206619a27dc53509f501ce05c81470b6e01ca4dec48b1379558e01696fc9a931b446a454f78bb653daa4ac47d292941ae01c906aaac30cccbb84a2b8cfe28aa4bbc6dd283d17fe2ff99e490d321a44bb43e9882a0fa2aa9c683351d55363a099f4aa730584ce753298e864ca27a7c3251e9d4a9e30d92a6a53b0c8c94e44fd8e9213f2a97d9a12fb903061f680c0aa070504c2254fd8d06649aa61c5633465514e1759852a86f0b54ba95373903a4dca691c6d11a4545de4369176a8530ce4c6c5419869a5b42a07d5c100e15006bc7807094e329c403853cb917a1c84984537f8dca645a9a9c6ef30a14b2637298aaa58f1bf4beb52a78cda5f3294ec79f25911b5636a95baa4cf028cb3c5177909a63c26fec48b1bf94406024819489fb00e427e50fd85de078417849c98da2559a4aec5db338915f636d857d0d4a1a8cc72948a8afb1b6c069857d2a72257435389c910ed43be06986d911da4e2ca45820d0d4e060c9ba50e983ee6292858c1ab2dba52fa856c1a7043d427601d958ea13321b4ab0508d837e021283ad321354d41ae3a4964f04b540d63a19272a0173b4cb179a209da700c42bb812701b93b1619383291e553a7615382a51d393b06372993a855b0ab476092a7057e0af47624ec1855a3b048b882c123110ab61568ed3054e0aa47734ed3855a3b4c15791ec855b0a9415682ab1db1221e443900b338e0a941569122910f40d444382b1057245da81ad0fd21f20afc880500b853a0a8cab14e938f4e3a4a794c2670012007406192c69e4748a483883c924953a5e7758e9707923b82790cf231e520f2c7904fc98e865c1204ec695013a07aa7e3c3cd35653f061e683d907a64774ceb91f09dfb06dcc1f4e79866658a2703c72f26ad37166e2909d06b242326e2c35f06a642c26bfd4210cf24f926bdc4a30226595a6bbc18327a1357e0ce8023035a4bda6a0d651077a4322556c1093109260e21581af0d1e260a54bc49f25392a46368958294ef156c2e6964c94df) (ReplayFast.packedGroup 6 0xb0c6fc95ad1c25065e2bc8d1e80e700d46e996b3006a0cf46e94035806a0d1c6ce40359b6a144401a836f1c261cf40398ef51c1607840cb82e502c202bc29784e51bf20a8c3b2965b1911139603981611dea382c0f082e5015e13941b786bf0cd219b432f91db008215343038e1b04ae0fd411d41979dea382c03981e10a2236241ec8e1d032e09ac7028617007605541ae8df905a70b4c6a7451187b2387401a836f1c2601cc0cb8ef51c1609ac3b485111b6a07842c58e05056a3224485893b0c2e00ec75a953504ca14bc2368df88b173bd4705807303c209ac0cb876900b60dbc32f82e5312602bc9e381188a233bd4705807307b2387402d80350c2a0104ab8852f239e0dbc709873d00e63bd47058e05056a3224485858b127637e46fd82d30a211da60a581410c2f20f41a8458b86de384c0398041121624ec0cb826b0c2a38141ae8d890b16145c297846c8b171c7c3aa8eb506a111b639e82a3248d0dbe1a38d9d1ea20f6470e434780e600f473d40738d7619a4356865f1a960d1c1b78e110b163624095861700e61d2c3a78e150b36383c2a785730a662c0a039c3471a9611b41508df90ede09940398e0510121ff4bb7446d8c2e0dbc7088d4b0b16362409580530cd21aec2e080731c0a3bd4705834705ce11b40158c8915c22b8c48485d130b5185e0cb8073073238122c5c0731c0a466c6a5834700e638141688df9054200ac644890b118a24244a8836f1c22065c18b86bd0d76186430b86150cd220243fe8e151c3216fc3d987432a9a5d2cd2f87911c1e15ac9f6436f868e01cc40a8e04868f01cc7028d4b1c260d1c29b8768868f384c6a5802b05763224485893b0e7a0d1c70888071bf638621a3c58b1a9600ac15d8c89121624ec39e80731c0a065c77a8e0b026204ac6b58d89068e3854ce8836e900f01cc4018e048b173bd47058d4b005601cc702873d0576322448488cb121624ec2c58769902e38422c5c5370106014c02b8d8906df37e416688bd0ec21e0a039cd4b00563bd470582b31912242c49d80731c220dbc70c835f1bf20d8c70694371c261cf44b7436f9a9601cc708802b05663224485893b06de444c709436f9a9601cc708813500560acc6448909119618543b4836f1f5a09940068df900ae020c297853333ee383a1b7cd4b00e6384409a802b05663224482891d1212232c4a8837b08da065c18b826b0c2a19a432f8e1506a25534707838d0e9e011c1b784c10a2e5f240de80ef04b236d2039cd4b06f601cc2c58e130ff6352c1bd80730b16384c8e48e1880e7352c159837b032e09ac03983511f4e201c70940739a960acc0158c891212232c7d18d8900e6384c3fd8e131dea382c70c835f232101ce159802b191224244658fa31b12242c49d873d1bf638640398df9248f1d943c14fa7832e0c5c1358d6b06a21fdcb808e188b17065c13582d70b160d42236cfa708da352a288d70f1c3111b6702846d0a21472677a8e0b06be37e416a876f06ca22f46c4451180560acc644890b12761aec30a86ad1c22444c70991c90a5e14cc707874f33ee144402388050b41472677a8e0b026a00ac1598c891212232c7d180831b12015c8c8cdf905aa67e2889c2b30a6e1e1a7d3cfa71a95162e30a852f0a6a383c2c5986e9f4f00ac4068e150e86204c70982bb1912242c49d8801102e38644b78e109913065c18b92730e8e1cf470e8f511c2511b63858db4832f464423a88ad032d0b5e30a8fa6832f11b416b91c9032e313c6448d6b222611b2644c32b110238520cbcc891026065a644d1c9110238542368ef51c161aec30a86ad1c260a8c15d8df91a96066c6ce9247007601046b58e0f0b460cac31085791911491e77a8e0b00be473c0cb51db8c2e186c132805f00461afc35d94d7014e052c065419b8c2a186c0ed819aa39f54e46da51c988da3bd4705819723221af430c866b116a200445080c1079e38228cdc14f1b6946460cb8ef51c1613946da446d9c3a3bd4705819709b211b28aac15b04b1065e30a8197357e38720cbce05032e0c946b5911387b23e646ce41979c0a065c62782d79dea382c30a83cf07b238246ce995f085a06620cbcef51c160ad414e82b31c2637e46a582d707de38241e88db5032e36727d6c6190c2e1d2cad74fa78a5e14d429b8e0f2aee38427d1c0530252020a7b1c70f0f010dbe30a804733ee0dbc2978e11026a021a77ac3d307aa367470e8f511c260ae47cc8d6b0c3649dc77a8e0f1ec6352a7ccc04333b53d8e41e8e151ea2384c29a832b2b8920f6442883c9ea318649954ef58c2a186c01e819c9da3186430d844726ad065e30a861b007a065a289c6bb0c2a1ab4ab585129cf739ec6da4eb58076185c30d80b9319939ee30a861b032f07540cb49698cbe602a2efc4f912d2177a4b5c12b0ae625aa626c5330aea2b7c3ca8b0297630c5c18e85931e39225ec68978d063646f2383d8d123dd184e309832506520c6c88946138b6e3d4c18c8f708b6f0c741938f448a2b0c941948dec87ef08bc0a784d704aa225c25e83df07ee1336456845b862e11d21fbc22f09ae225c25e814f049e06bcbac8255097610e41fb97df10261c2c8c887070d265fa41bd8477101a200445684cd10521454a6c94ed305e075c2db86c11ec65af4420881d2fe6075417997e9305e060c07f8bb119e2))) (q (ReplayFast.packedGroup 6 0x25143e1d3a327a65bfa3a0c741278e253c3e1556bb18a1312ab1ccbb177632d4aa2c6d12a735284940553199764a0465a5511911246d2a78d6e320fa0f3c86f54ed862256e418782090d8d3b7676e9828a9c36ab4d55500b8656402a64bc179033930366068c97091a126460b4c97992e303a886d4e129da44341918f4ca9db0cac1908f6aa9c33e748a6831f2385535ecbb83230656442aa5ec0bf1df15126a2494bd23ca0f1c89454bd87aa0f2c88c54a99eee0f2c7c15449a3e2446c1e791dc90671b9c419543783fe11f44c984c8a7db1b74a7852b9831e520495c9610a78f1d0401984f8a6c7030c08c535da6ba04b409a8e7ca6bb3a7c0958fb8a68342f4752812f1e7530d6244848718694bb639e82bb24e54b8e6d485771b494ad637485a0a52b0514b325277800a3cfc857831f210d49be3729444a4c71b94a6c52538dd21672923c7570696164a112c6d1044a08328edd6190cfe1a0c5bd51cfad020662827c3a70832123482784d120a1472627190d2a33723ac3269a84a3230334d04461f882e0e9c30f5113852a423600395308c3f1234142861e9f5b1f4c07785a09f4f07e49b195b49deb22ac42f4eb5822211ca73dd3931975399633f94bc9cbf0a2c2074e1d831e06245ad4e198012544270ac1af21021042709c777082138460c48b5c9c1f0694af14e0d983a5eb466a46ffa56a1bfa705c5dd308538260c68bcc92df25bc2084e058e9e1d349ea4df9931665f26f8c6d12c8a23b4a248cde9ba74b84adb4db58da25ae26cec00b0155362612481af2ed135ae36889989a9f1a1c20e84792db5352e20e9a629a1334c41208c3c9913531caf89a14990b50ec0f54c838d164d7a634c42108462cea42fc85f10d611ba5f1c68f26bd2da636e81f934ee538a59cc82f19692cde0d5824104692c9e032967496071b7442b86b111da4e2c10894a910e92686260846e92df10b477d4951926624f2482c61b34b1231e245979729e5205642e847f101f13249cb95971289185e30b8e5f1cc92026117815104a9201e6d48e6f0c4239823b4c7410f3615e43df473985de221c627470f8c2a19a432f991930de01042aa46178aea5b42272c7630e720afc3c0436f85925d1a16ec22f04a50b5e11784ba80e70d646f84035806a374c16b9791006a374c16b803f00e6381435d86190c2a186c3568e1305ba383c1b78d6b0b163874272819b05be3674c1086211c2a168c2bc8c6905520f446fc8e0907de0f02272c4e5006a374c7098e0b00e6381415f836f1ad60b7470786bb0d5a1d5c70a85a3065215e463582751915139601a8dd305ae162c70e8e0b007e09fc16484e5079638222c5c6190c2a14463ad934086df00d46e982d7007e0d24b138e1d04f23e6416f8d9d07ae382a16ec0351ba61d7416e8615006a374c98d82d70a8a556435d86ad0b420d2ca4442d780e6381401a8dd30d7618543568d4b0c2e06f41b78e130a220b0416b834b1ad63854097870f0b16383a387c5792ac50dbe01a8dd306de382c6a580731c0a1aec30a86ad0ea23d4417082871c3a09e498a92f3307a001c6b5834b1c1e168c6ce8e150af2188463482a707a237e470483ef3459185e01a8dd306de382c6a580731c0a1aec30a86ad0c2e1d447a882e1050e387413c931525e660f40128d6b062e0d2c70785a31b3a04bc70a857916d224544a9818911ae038a30bc0351ba6352c0398e051c260b0416b8d6b0a220c5c1a58e150e6e185c7078535333e15e44a889b1134e1c3c3c14617806a374c35d86150d5a162eaac99712635144670982d7006a374c6a586690cbe522470785530a6a162c41e983b1c3a14446ce458b9c1e35ac0398e050d761ab470a85a30652320a288cd4b006a374c1b78e0b2912383c29a80731c0a18543108c8509ba0df467342d780e638146a582c1006a374c1b78e0b008a0d2416b82791f320a04b139489058e367439a8e1d1c1e37e4d14803686df00d46e980851b3a0dbc6b580450692589c1eb8e1c86df0dbc01a8dd30cbe185433485112ab24c6c2fe85548a2301cc7028d4b025e0dbc70980351ba602146ce81bf057a383cab185791c2a0f5c41e8e1c86df352c01a8dd3082602146ce81bf0cbe19b40f780731c0a0af41b78511059635ac01a8dd30d761ab498a92f30696383c2d18e150af22cda288c41309ca0f2470444e58c32186c335866d26ae658c1e0436f806a374c1a3c75105bb01141a4828085870524c0b42ab8c2a186c336865f34350a1e17099de810b185430d990e80e700d46e9833d006a374c042932100e6352c01a8dd3010a58a46ce802905360b1416c82dd1bf2382c70980570eca0aac7078535211a231c486828707be0f849968e08855700d4a448dd2810b01cc01a8dd31c3a0aac161829b058a0b6416e8df91c16384c39c8b271c261d946a580571c1e00b429a87851342269c48688cb050e106404242c3806a640c6e942ab806a374c1558e0b0586384c3a899ea8587367401a8dd30556382c16c93011c1e18840398d4b0cd2197c3be85350aa60b0cb658d6a8587185464286bb0d5a03341618d090b3a203c2d142c381ae2f6a155c0731a96367401480351ba61854336865f082606fc0f782ab05360b1416e8df91c26015c3b287393456383c98d852f17c50aae0398d4b037e00d46e986152602383c3108b390556) (q (ReplayFast.packedGroup 6 0x59b42588237914611ba0b3c26304d202240898167047a648c11b871f274e14e41cc839f08ea10c44f3c87f204d14e638f8113274e099c13185f90bee05a4037853913ce4d447c049e7990227ac5198a370b9e280a29cc26704c6119c1a887d313ce28fc5338a0b13e214e4b2149e793ce108c4f48a511436590c55149e9884627a45028a491a46062434394a693d3108c242996d14324f3c55049e793fe27b4cb689fc8e3f099c131846b08de0e643e88350846f08f41318265022617dc0ad8155046e0bb42098435274e11ac07789e7153627a44fb4237822617dc11b93a708d603bc38f89e794a6299c5058db513e11c7e38f8a0113ce27cc4f7949d13fd280654d842713d327a450d8db514c127a69f78a09141e1b3440a471f944a28c451389e9140250145114539947e10644f842378862648c398826304ca09a4813887f2656252438f4167801a022408985f90df608dc0b3816d068614e433686772e6e1abc360855d324108de51e81130bf208dc400816a941b535c8de9977063e450a29cd7b108d508de51e8089022617dc52786670cee06dc0d597370d5e1b0c2ae8237096e295429c8aa114922a8c53394d513e514e60ab826304ca14e4b2e84310ff2221c38fca31144a28b4cb68a208a7311dc3ed8a5f0e3e551c23b806f141a348cc91863f1486290434285d72d3a4e944c786571092256429c84f71489297e5368a8d14f6297c4ff4a4194f229cc52088a514c5290e00680151516299453f88a5148528365058a0f141a279c52fc5d732b529562338c46949f033451e87db022617dc11997b1047207d423b8a131552296454d885d2c6a5c5c4754089822633742fc83a1048605b40b5803b0fc228f43f88088947b044c2fc85c313361b0ccd147e18226008cb3897bb2ca902260898243011206accec40898bf2044c12183a102d605b401d81952dc2090c6bd83bd0bf2044c1d0816b02da00ec45785f70fc2005404489e7143624c450447e1949e1f844f789ff26fa27b23f0ca5f14c229543f08a3c94bf062482795d51491293e4fe8a4f14be0624827580baf565a92bffd0b321160c6486257fbaff65fa41938cecaff70f1c1e596c09bb70f648f24d979b2e376c1e88df49b3337746cc83d11bed5fa67a49119065244d2276c71b09d95aae124842f2ac95aa6b5596a8adc756ecb71944882cb5d3c70d8164adc70f1c1e596e28b5f01c466e86f7022616babeecfab07a23e2abebc007002203eab24c0570eca592266ec4f319b95f3635786b301955ea627884f30b7e01c2b45c4f109e601c42fc968aaecf02f4bd4568b8b7e543cadc85c08da72e54b458bee8c471b4c3114cdd89e25cdc0384c4780365d9a60dcc1b19ba125462349c98bae2722be3cfe701663de2430c6c12de62182bcad6172f2a55b2bd5c019001603eab6ad6d520495ea601d80faaf4b1854d4357a18e62213401183b9104d5e5e13c93032f2b00fc0b257378bf21702a38c60b28e15b7e20283fd104e5cdaaf1d6df2bc5465e0ee99db232d5e4e009800703395e3ebac80bd1d895e366708db516fd5e2e8ee912b064e4842bc4c00521b5306e66e8c1aaefb69b4b708071297d578eaf1911aae03010c0229026ad731a3cb80514da29a5ae2bb8d30332062552bacc0052ed25d648605769800a42babacc319210d3b16bac8ec5210e0c9479f5759a0f26434798575382265ffa7c0c6131f01552618695492e47031c119570f828208cab80c6e729124244c9956fd8dce1912a8ec03f05924c0a820c329233d40ee81d903d237e0f448d6503ba07641041e491b2a0770f5c1e5903aa0970f2c793d1ab1eea0ca48ec4f1f9e3e0c6c191904a9e3f3c7c18e8f26a3f30f5c8fc4897861e0c3438c951c8e0f225c38356f5a1224f52929c1192cca15849294f819f025b96b72832b34895b967a383211ec95ae6b5c911cadbf5e54b6f56e39eae0c6c88b56dfa2160c748a156d5aba60c74818561dac3a1e5ab68c7772c3a221ab5fd6bf2da241141e691dcada30f4c1e39042ad7f446cb7a9024ad7b006400580f2ad7347d419091a2ad5f0024b5756b3817a3be2b4dc3cb1bb5596e0ea9653807a0652b27d9ad0d8d59161948e20ac6b1b4410956198652450a8e1d23b20b60f6489d514dac32453418c91c2ac330c74b2955f98eb628d2afac66d0cd6102aaf8c3212095578ebc991a0aba740fc81c8327204557161bd813502526582adbce19335a58c2adac8411351219e433881d114156be3bb9746aa9f123c63b4c75980a127c63a52f185260a544289942a283420c86b83c7219525deb2881b704723bf46db88bc92ab092404a81e8918f231c15b82bd2245231e8f682b322811e7639f92f08ae3122ca798843108e194442c86f10dba07dc9bd89cf118e69e447c938b12aa25dc3ce873f065215c497848c783ee231a247c48f180d189e0c78626a9bf11e4a1189513425123e62a8c7118a61b3c24781ff034e2eac10f954f29be060c47c92e118de23b49c5898b04261b3c42d94e30e02327443b88290cfa15dc9f08c6aab3b1b94ace55ad8492027c1cd99dd05da1d4417a5597a5f65b92abbc3a13191026634680990c165afa04dc42f013607a2ab8d3dd259e20a40c193ecaa4f2634cd9512590d611827c0c613224a46a418f8f8092bf034c479895f2a4e522a4a7c4cb127a) (ReplayFast.packedGroup 6 0x45c670e8cfa987f1f4c302839935a208f49e88c3e9c5b1f4c0d5860535a203bc11e8e2c9e5b140470e8f2c94c332345308d349e5b10e4796846ea09f23ac47692e1131a4aca7ecc38118dd38b61cc943d187f38b461f4f2d9146311a774c8ed1d3724fca424cfda93233f2716c16f02d65bbcb8f88189c3b22ac70e472d8e5a008a70ec50114f6311c69b8e09087208fc9da842b094e69b40d5823925ae59440fc86d1307e55d46db99e30cfa1c044c688ed0422060c0f4809b2e8d38269be8cb490c719f44314c479a6e526461e4c3fa6360d42608c2fb2ed1300e4999422954704bc85b4aa19316263449988ed151b4e2c0e34a8b90ba216c69c4a7fa73207e467d93c11a6d29ee2808a799b6a2dd2530da1712a26992280c50117e91f7611e939a8a03140466a4697847a1814a5f944d012a03b436298af02dd140634b8d1f14c214043ee49678f8e67fa3eec7dd12ce33ec37e8c3d27364e9c256823d162229e4435885130e261ccc5787f12b2e0e1441c8d351a52672c2ea8997240241244a383d7099d29e61c28d370912253c69a4a6786c216ca4b3ccfb1146219461e8205273612b411e9a5b162234dc1c28a710dd2122436884cb128a4f4ccbd87031a1e1754c978d288fbb1f7467d8c3d296668bc5888cb5090234d4d09894527a665ecce58d0f04e234a23eeccfb114621943748967162232d41c286d1187a34dc102841510921f7448887db313234a24b3ca67073e181461e823d31aa03bc646837d12cd299e2198a67040a08f4ac98291196a5adc6374a5f89020a1420d8a5f2b95299e3688c1114ce300a539c82927d9299e240841534260a1452fc93d128a24a49e994630e01259e0d5823d2516112444088448fbb133c49e894527464f4c380864b12cd140653086970a02347a3eac0ef0faa0d42280ca67035e33ec53986fd1072426452f885130e212bcc3998fb0fb6503cc6d87f103ee1b44694848714761f742e8899328f62c446878c6f0a0258aa539ccfb11461b4469b8487137a132c1be84671919299e67d9a31196929961c0990a9433286465c4a618d2e5edc5308c3c94bf297c69b4a6194c22882531c04931f929862328a5f944e34d2527d7b7187928de2fe985e9433289c65b469797ea335451b8b7514321bf468f8a5f149e1bec0db820527364e9c2568259022605440a180710dfa20e484c8cfb14a2144e435885130e2696c3fa93bb3166140428686972676144c33d4a5f946e2dd44518a5119f529563be974d1119294669b8a3d891206242118a3d3229293e9cc898b25c233ecc408c3c94931a94521c3630b6528de51b8cd494832634cbe4a37943228dc51fc4e3273528f632d95fa946f2dd44578a33a7321b44519898d11da07dc4d68d34946730fcd2695829463138c10881f5276928b697095a0944f1b447164a2581ce523a511c5ff297d28864558d369437090c6bd4a1997ea2dd4af28cb4941f56fc4c54a05890a1a1c2648a053409282e068820c9413125c0ff961e940b1a6cc824a03882a11e4b6d94250c9a192c74d893c905b08f451e41fd85f610f20fdd29b0ae1071e0fc9a150dba51fca7140298346122c42c9993105620b4211893d127e25049cb936d25c265bc9c593f50c96211c0fd81fd32ba507c0e394790f36014c01488be9403129ca5f44038806101484049ffa1021ddc42a4977a73625da493c859124e4e724f9c51d093e0424a7d49f18d2609040d581ea93df1b84a2247e180ce19a436385b9349d13f6ad584fc8a73221c156803f3041059e1f78434811338747048b2280c3044c04480610bf2337429c81670fc2131c4008a3c898f05b401d816a845b33741cf966702d90186044823d00c208b440084c693cf0c8c77447efad9245f2263c39908ea044c9d385f9073e14e42fb95c92cda170c4cd86af0cc621fc93f847706f65a042638b3b18f231845d593cf18e1131e8ed89e7098e341c67f8739131624a465287ef16b9279e8ed893d128a24a49e9873916f654c469e87ef834a26d239ccec30e011c7e796903686df20141a8422d811208b429c85f7116908b603081130bf2119c11683112b721fac2e1422d80c2119c11e80890a72059c0898cdd0bf20dbc0aa8527004601142fc84670a4e044c9d3822d086a57aa293d6550aba5f5a116c46702264e9c21885272ea208b4218888124fe578a293c113274e10c423385f92b9259b477c852686df01842338113274e08f4044853902ce33742fc81692cb6599c70d84311d7e0dbcb36852790fe59e21b7c43124fe56ec116c7f90e710186044853902ce044c66e85f908d611bc1cc87d100c259ccb3680eb252e05a401f835080c30224235846f0fae0e6411e853902ce044c66e85f90bee1bec23b822d0a4e1f6c3f79297096e1c7c880834902d200fcb33836f10fe220c011827f25e610dcc8d808f0e364a9c34b935700c221044f3436986d23f748b4835d23410da64f48fe706d245c24f3c4372076279c67f8cc916ba33c46758bd10bae5e124f5d04523e20f448ee49e7886e31a4264893d2746224c69389e713d30d4c1ab8fd893cf47f48f4471f896e4a5c235846f0fa20e6466e835102aa03acbec81950a5201b41fa83fd13cd149e3e88399011214e40b3811319ba17e4b37945513362064075852702d2025c01f984d0f2d14e608985f90fe2)))) (q (q (ReplayFast.packedGroup 6 0x4fe477a851310a24f3c42f87f1114211dcbd693ff1971217e0fb97ad10be52029fcd3f90a2713042899a2f08dd4ffe4178d3aa7f34f3c9b29383ac6e4e0c65d53cf988625c462453a5962625c458b539d83ee3484a15948a8be75844a468d1509ea1a5405085f326ed4e363f89454a6a334846858a6f1a35217e42f8d2aa697304c9eb8af08837106c9b752ef848252ea971cc7d251a302a953c37d19254a8e2408cbea53f08f4ab2519b88f6120464c517d997611e466d4da5870a0e045724d7b870a0df45754b75870a683a2d8caf5199a33441c285b1290630624ddc47b15e9144e454851291d3062c34188e88a27144c5bd89712515217e9a58aac8a2726ec0c584c110be2dd430e8199114620e4237953b0fe201c43ff87f50ff2228c0db84b30df208149cd93a7213209640a481430a26298432f86691b4e35746d28d430aaa14dc9718d0a96eb18740cc84c10dae66e421a8d7b169a063c9b290131666120482d84b1045e2d5c7d881f9279a0e9c5ba88eb06ae24cc21e4d7b898210d4cdc861d0332062c809825304b235ec704839908d535ee260861d033210d4cdc818b208a35ec260861d033210d4cdc901304a6217c258820520b65a341ad9036a2e3214443584af315d364642884b3036e62bc36295411b2208ea704c8011c1126ee0c5861d23b6130436b89bb22e2228cc38919b30e61fd421f8c430e022634476878927160834a349553019a21dc27a85790b3e30e28b8c18b0c3a476c8be960b22e24fe2945c8a316f923a624088e89af7062c30e928b034a10746bd528baac63262796cc4314a33cb438049bb93761b5c6218c1d14a21c024ddc9bb2bb2336a6bdd5ef1af549f624384811825466e69d8b7d2bb231228bec61d250254c45bd92a3188545c620e8cbb2bb2304a796c42328b93ba694783c09c1335fc69c8d91829e09626c1c85109665e0a69ccd3927c935ee6c18cda9a7312c433c95149a6712c410284609a274a5cb8f972299b3004c0d495a499af155ca7340bb8ec602ea669d38d311128b6516948a997307dca40919b253d28b651688ea996f3ba49e64cab8eee22f2647c3e506a610f2646c481275931ce35f8232988f133c9f6893e9813123c6394b79891e30224b8c18f12e12dd6a4094872f8510fe243843e94f7216cbfe4a618dd616ea528d2b7295d23a620e88e92c2528ce5198a5116ea30f4530848728fa22a46984a6196ea28cc5288c3d310224044ed8a93152a34dc5bc8571188129465308a5114662dd46238d312732262c4b08a7b0b9e32d253dcd3114f616bc9cd93a730e2096407f81130fb658ec6944a51946629845ba8c4714a234c2623cc471882122442c94d5196a6a945888385099624f49d1888f18f7196c32592ee94ff1804ca74a61946616bc5ba8cd508f629848ed8d3114fe228c6988cd51a6a5f8cc44885b196a06dc259885132ad29865308c47915234da620c8ad1a692986456885d08f607e469a86dd14c231045888385219a631c3f280cd01a634a468f85f50dc21f4ca6c4c4190ba07e42fb8d292df250444e94c318ba662c260cc0790ba604f246fc8df027530463e9881896f32dd46988c3d351a34da5bbc1070b612dbe9eb8b1080db043c0364a8d83f2084a545c4b112ad293e4a0865b2955291ea1a8a8c946733ec2d7c5af17e928662b187b28b5f28645198a4f0b5d28664578c111a3e28cc2d78b7714322c4454581f72f6e66cc4c592e11156291c62093f3196928662d78a331822347c5bb8a8b2f6e19744558b6f0d0a175c6c88a18951707dc5bc81f71b12118c68785d72dd2263447698bb1919291e69c927d196d29160d681f09443623c0b645af99aa22bc5bb85af14662884455823f1822347c60c8b1107422a2c69b84952e864df45228a472e3632c260cc0d3336638244c6975f1a7116be0fc8b771822347c5198a210b5e2de67da8b108b5f08fc25393b3276a1b140d592d7047210acd3696510b5e52fca1d99e312aa6074021804908e60f0cce6984896ef22cc6984a21915e288460c8b771166334a5bbccd71156289c66c4a21916628844458c471a612dcebf699b2946722cc5194b6f995630c253cc007351128ce5198bf492bb034c4ae4a3394f211946088d1f14f228cc65c8c7b16e62ddc5a588ab16f22dbc58899b313164e8c9ff4b6f9092090c6bd95db16dd31ee65c8c7b1a66579465b4c7b997229e46088d1f115634c43439399131a34442318c8f18f532e65ba8c1114f228cc698939b04862c4468f8189282928ce5198b7498833104a5c8cb89a234e2c4769a8a946728cc6984a7997ea34c453c8cd49957344c68894c5195530464598c109c3b0834a37813e982315ac53d8d308dff1b3c42d86fe94f714045fa469792a21102280d17d14f63cb40d58e1d0a02347c8b88cfb18224a2c259885131f61a5c9a88b108d2f500434b528ba966304645187cf19f606ac21c928b162208f4aa48c11191945c653d8f2d0a0210e468f8c3f162245c495388a326a311eca42893d127e24cc476938b038e34d2959c1330e054a9e28091711a3e10e453d8f2d187e2c44945c6d1290a24f44a293a327a61c0469b864b289547f62ea87029c5b38b44769435271612540e34e2d931a274c24a96fe987f18141cc80ef047a38b40b781db187d46860688389318d45f62808cb51406) (q (ReplayFast.packedGroup 6 0x23b410992e113164acccca55639f6a1402aa4c0710bf25ea2a06c7b333161abca0693deaa631a14380550b832607ba7d6c6051f59520ea4196a0a6db068c211936ca9bf551c321457f8f76035cc73962d0d4a15faa6bc1931d81191e42d81f90da21bb432384c89483147c10f88ed0c9a2902a09c6dd03ee68f49bd857107ae504aa50c41d26dd523e49f93c49d3763cc74d53a5b1e64e94ce4548da5f64a3aa43c42303123832a42c47f0dba07e48d0838528965214bf5953d318e211c421893f0fbe034c3ce9a00a8cf519ccd954798912521aa33d467132d51a698e8350a8cf251c9e24c03882a11e4be194a1127a1a6c601546588f2537cc7a9a12a8b366cca0a8fb524f621d64c681830d4e13d49c598df10e949ee06999b31f6a2634352895b24f5501641493e0a7574eaccd94ec7a5963b1a9e7c10728c916b63688703131626344b08b030b594e062e689912c752c0e30a86a50ab22c0c3635365abda1c0a9a9c38512b94d1e23f86d110ba6a0c9e652d590b21b4423f8a4795426a0cb7f8a4713a5420642e847f21014ae6bbf80609c1b644c706508183123fb62118e0da72e132432d864b28cd335e3f295912df132c63ed975296972d2ca3f8cb119731f94539c61132811cb60c48fea8d5306ac11e93af0df60814432947f2b261b1c39685688c8f5b6c49f89470c8e23b49c586a9310e581a4c8c9910e0525f60c897d0884f109ca2c48c390b61734cf987030c8e262cd078933317e4d4a41ad489268d1b8e967897d27b917ce539893e887f01c437d826529ea4202110c43f044217ca0fdc48b34f2273c09281fb118517ce2f988ad087e1304371846f197210fc2f994b508ee3fb49c08834997310fc65c948f16f932e6a02843e94ff108c5994a498306083241acc49296e32fa416d3a329e51bbe3708a7e844307dc24582208dc75014624460990b26172289c09f073e499cb15879519ad10fe28986e31896535c28986e3189607dca4088ed127e23ac9709365198210fc5bf85f32df6092cd1d8d2718f24ae42108d19099e182405088ad06f605b469f80ff2f6a193410e46e38a2617cc36b818f0dc633849e688f5139a1b5441a46e38a261b8c58c85f314920904349818f0dae52d4d0f94b708ee03fc6609a13127a24fc4b088ed10591b8e524818f0be6144c36b860f0bee5bec6978d27197233840fc93cd257223ac68c86ef25aa216c3718d3e9973144c52485f3354a69f46608477342624fc42f88349493144c2f98b7f0d065ed441ac8ad1a7d1bbe377957a905b084410686a501a6349cc4a8ae91a5e542c68c45f38be64f3c65c93cf14924a042f98e0d132e251c99f85f314924f3c7069281131a23b40c7946913164e8c24496f9112220d466887db105a2d5a9e7ca490be6336c706c85d08fe063c36b93cd11d624cc94c88ed127e4e8c44784c90c960f2cccb4a498be6144c36b8d3d28f23382474d70300c117ce2f98a492502262c24488e90cfe1b5cd07837d1c1a4f3c79ec4671815292647485f30a265eb462548e98be619fc36b88e909124eb49409a0f131626341c293a311da292479e87dd1af625c42338b169e7b3cf4a3f9a509e7b12240c78fed28d25be46594a498be623a4940898d11da262c9d18489275a130493f948127364e9c35382592df2044c2118b7091d317cc289818f12e234fc4748a4919821f7458c9281131a23b410680d108ce3252524c5f3082a3232474c5130be6063c2608b7f11d233049cd93a704b203fc0898a491a5d17ce28986d71a7a063c24493811a7654c462181f7087e52045bd88eb11de4b844b98aad2b42569c6958b130c9a17cca468f3d1a4154e6b159ad11a2a55bc6905531840a144c69e8489270234ec432818f1fda20d465d8b7b0fba2c4c1c284cb127a24fc9d188ed041a51a406996f91122348469587db2a131ba4c4c54fd890a122c609533fa78a2bd2706ce0d267d53ee60e93b119bd53be0fb81f91839539eb7c88911a561f6c41654d7a7ae2c62a57c69530e922de45b986ca513122c94454ab9f02529e224844f0815528e04f986ca87f50242074a65890e2992584c0d71611500e24298c72806132a9e2c48927891e1ea1f89dc8203041c08040878f0e591c04346818d025772a50d4a3279952763f290cca8df12243f2946f13b9523e24488349493108c36b95fb25024eb432c898b131a265c4b088ed128e084452484cea90f0e144a754118b0603e2110d48111d64b84110941129070d94cb7547f822669eaa25d48526d6512a41ac42303166454264865b106951e60c79538a8df5424448545d909256f2a26d409081950ae24297c2a84b06b404581f0940b107450254118916063cd4a54098cf61ddcd05540589124e024dcc6d71371500e49e86a7281126e64dc94ef29f9217e0c7885ea7f312049e253a592664e8c49f9402a707099413182eca7031b5c41793812bb93fb60c78feb882a6832706c3652d41144e45488a30a2532e60c786d70c3a4a04a508e0c991f58ac6034c47a79a23ac4948933191d144e28993a5188e4f5c9e74c479dea311c28993a50c3a54ec3ff87f11002063c65c89711a5a0e142ea81072092565c7f54cb98c3a20e469d8d2b105e0e14083904d2b2e3fb2623c513274a4e0c20a8c4712e24a8c9d64c47831e34ec4178385188d217e41793ec8a27) (ReplayFast.packedGroup 6 0x104c1078d0f0d0a65f4a41898a8b9f61c43f88a771a5116c61108d310da21404043872d1a6e173c2d88c3c8e5b088420a8087345e4dbc61e471589123124323894e8b9f26f4a1885ce8d4b304c5328c528c8f0e04603462b8da218ac1be927d0996683c49e868525c230cc9468cac8c574b8c64385f3a5c21a146fc45cf931615ac39c8703336619f434285cd1622343c69480a12d3e516c63745b1837a1f74a3f8b4b2bee34a2292c1ab047a4ebc642441b95d6321ccd987e6838f66bc6904087810e071c20d8b7b16662dfc36893b1137a122cad992c516ae132c233837d167d10fe3b1897e8837071c21f841b351a29fc9f7443f838e021c62598ad1a79071e04381c716f62dfc368843f16ae205423f885d268e0f2494c8937286a4f4c4e99a80887f071c5bd808716fe081421f852508ce2cfa292c4890da227ec4fb822114660df42659a0f127a24fc32593a311da1e1c4478b710d4e194cc5d8b6a838f021c0e38525147a36d46704525810e34f48408cda838f071c37d8087044228cc30a84c1273608149d3825901fe044c20d843f0dce21943638559147a4e644cb8947131625846979aa908461964d318a43099d10fe04398c08837021c69e83618912521a0e3c0870982071c9cc898f27ea49fc38a9a63091233020e3c0871a7a1cb465d4087883617cc368808729de56fc5ab8b3308f6264ca56928b0da2413c23d947d151a071c1ab8dd31381021e20d80870be61b441108a3330e21fc41b08b3316e207dc2438a77147629045b585d103064b3c5b14361810e61c43f887db1146106c2f986d10d0e4e644c5898d25c225844769881189230ec53f8f2d34c66aa44d683613005106e2608087036e12cc42885f30df208845198615083610fc12c9a9d25ae08e43ed87f101fe046403380650a4a19ec6c1867d082666ac2d88b56887f228c0db84b310a21b4437c82211466185421f8b5716fa11ec5468aa1342a1c041d2867d0d0a102c2088b6308265024b44864716d510fe45181b70966214477a99a90fb61fc46f89399132e251c4c688ed1316258453d8cd13552108c4d6865934c6133c3528a66883717cc04384c11b22228c42881b7096663ec36886f9044228cc30a9871273611d4c3993a70fb61fc43f68259281e03fc087841b16e24e045b59ad10a1213fcc6d852d084f4264317867a88374e9c07f88a330e21fc43ed86d12732262c4c6899712c223b44a38427087e6aa40c48d2d0cb2106c108443fa7322634476898b12c24e6c9d38149021603fca0798710fe21f6c26088a310a206dc25998fb08ea1b44d549583135a196441486a5087e16cc636441b8d4a16ca043c5f30982021c129927d26da352c4b1839f169a2ccc20d8b3a810f17cc26092a3010e173c44483850da20884519862b341e07e434386851f6a631c8d08b6316d6033459f85fd0fa656f2444cab515e2353c57a45cf84b221ac258820512ae35fca1096132d1a1fc40da909526c60d4c8534087a54617cc043862b0b9e36d45a64087a54617cc36884c110d612c470482052d1a22248b99a0f02421a1c3428b4d16c60a1459d80a30f2a3b5404391f291130df41c084c1111249fcd31488990d612c4102968d16762cfc93f8435230e22241af91b524720ccc3f687f930194a8e2f98481169a4e644cb894709824a8c93f84cea54711dc24088a32546466c43582052d1a2d3436884c106fa0d6c261835518fa10d4ac191691052113c1998f2eaa732df420e8cbe9a97352c9b6547d83f2216c2218a8d90b61b441108a33126e24cc9e988f313824e643808703151a531c9de88770cfa15dc0c1882927c22daa9b6c963169a2ccc9598ab4a58b2df4a3e8c489a971b444b18b4d1666106c0fb928d167623e497088ed1316084c38087030d0a03342e498a316c5258ea3e8d4b182518ae5ab8d4b193117ce5bd85f31886121c0fb936c8be718ac1c285f3162518ae45184c108de58444518d3b036e21445bd86f9044228ccc3893a70fb61fc407f84231a56133c962893d127e258447685b30d4a26b22f9c4c1114611bc31584c12c22228c1be8c91070231c469d8d9116f62a6c54f822114664e6c9d3810b0292108c0c4843f0be61322315c4c12c22228c1be8c91070231c469d8d91036e21445bd8a9b153e1be41108a3308f60d841b18cdb040a61c49cd93a70fe21fa43f6810b0292062469592c5087e20a49f689632a7216cc3ac86350ab2507221fd8710ff21fd43f893a7040a21ac42886f90c2a4264c6d827505e21d7c28485050a1e16ec315843ea58b146c28e92c51a29584e2588e092171584665d8b7b2c22519466d5611997612045bd841d098221ac25882051c12228cb4684c912824fd421a818923ce22240e0838108ea46d40378c7106660bb2b05da3115ad57be6259a31198157b669e8cbb1886531469d4c4795ea4d1c58c4c03874e105423d8c471805579623e9a3eabb706bc4b7c96f08154a160d5823d25095766d188a03183957566219a311975572e3428c32ab7f1b44a7793708b9f173c5018b56a8cb0624a3255bd89fe167aad5c1b9051210329d2c1f92749569696581f30e6556861e590b4a41748ec89d83cf24155646872907f079e4322abdd0b5218a0f3c83c556f8da2413c9e65565870a6842ab1d56316214efe41493bea5671b440fb928d11f2))) (q (ReplayFast.packedGroup 6 0x34f40f788a30306622c69d441b8d1e290426481830826083cd5141c7838e09c49d380ff010e1bec0d781010d1e185420d86d10b0217cc315864d09120e149a98a85151251e4d078d250d0a45dc68594db0be2530c31e87328c9b4d4c68d462b8be6160420d86d1038e081408086150dca18ac49e893f128a4e8c47693d30e0235ac325864d288a215c244888e8c9b343424492cf28d6223a315c581278a071a2f9c58108361b440e38271274e03fc2d8c5d50fca1c722c0c41b0da2071c13893a701fe12b404387dd0df606bc080868f0c2a27844f28581161616b458785b10b92175c58294db2d2e1484a61884d0e5a1cca2d8c08704e21f740e3841b0da212242608703132e251cca88aeb08ce62e22d6c7e5270116064f289e101fe08143728653291a2c3c3f2871d0b92174458284ff0a0e237cbbc80b90b39106e0e38271274e03fc04387dd040a06bc0808a9f15362c4c2448385278a24f449f894312c24e8c47688dd28de34ac3298d2101a6522c09d86a70bb2223c68a88412d2d071e0e386d104e24e9c07f80870202106c9a982710202021c2d6858130f6349a2c0c2050d1e185437296f10aba17ac2c094452de62aac55492ca8b5b021c0808271038e1b4420d93a701fe1a3c30a85ad1a4e346cc388a7d0baa1f6c28d93648b5b021c13887dd274e697c0388101038e1b4420d80ff040a1bec34786150dca160469785d5352232542d684671a7d16b62ea9a91192a1b94043868f339616b44c5898d0a3a25843158d190326237cd634581a74e1f7410286fb10d61f8453e441ba74e03fc3ee82050df61a3c30a8b1910d661c453e87db0fe21f8458786e527022c2a0e3c271274e021c3ee82050df6040434786151a7a2c4c435987114fa1f6c3f887e11a560e1437281c684e309c420d85b1020257549a594fd2c161054d188feb34264eac0c1894518724f4c9678d6b1865106e138888b010e040434786fb03565f6c10285b1083632ec5258af10da21224a3c8385278a32fcd0789450dce192c34293d30f0e32b4cd98cb3325e32ba20dc2711116021c080868f0df606acbed82050b6212142c086d10be610547f59a1332d6060c49e89450d4e24a49d193d30e02193434286a52342119c20d46a590922c144ee89b5161e61d457245f3890a17cc20a996d162e2a949d586531a4917ce3688485342665b44a28b171a5a4f4c8fe458184e2121442482050df616c404381010d1e18545898415322a4fc49ca84c9030634ec353869b10ae24fc37391a111da1b1c31f8c912916084c3e88d21019a160493189111a5516c613885b129fa021c080868f2baa1b443528c13137a2904264818308261084629809f03de557c0d092672b4e17cc65646a58b625754d1888890201173ecb68c488b6309c4445808702021a3c26086fb0356081411e93af250a5f6cac996dd030606440118feb149509c62e795ef1146173c2d8808702021a3c352827110ea4d2a138d34b0da2582c9598c49187212041c293f9341e251434293d31866672c1388c3a90eb1b44b05908933663ed493d941510ea3122352d5d50b9f16c404381010d1e185437d82050b9e2aac5548d3d19822c6436886a50dce21943638481070a5f0c4a1894511ba4f4c6b58d190a0e237c69385db279e5b344af8d2f00de13d42f8937691bf158496784ff0bfa0644bbc46a5882a34f45548aab040a040469f848127f24eac4a28d2727a6194cce58d2e8c571b949678b03150234622e7c08702021a3c2608a8b01fe18ac45185cf26a62bc44f288a30da2081443584b134b612043529a130fe225149f293d30cea212c38185c90bae546458294330e5b1e44c3b46a5961e2c5cd0985cd2f7a25122e7c62b0da213045458101010e173c5858d25195e0e142408a5f27f2683c63589450d0a4f4c685870333961e542e496391a35173e10284b110d65a34d2d94bb03561bec347861509821b94d6799830fc21b1ca46867b0abe1584be0884b286604646998be31c0a016c23a832f0666075c1568d551b4a314c20a84810b9d18ae2608a8b01fe021c0d581010d1e32ec58988a3082a12041c297c3127e250c47688dd0b9e34840699461026e04ec1068d2b00de17640c181ef1a2a5a7c21945cfa97612c4435820503561bec34786150dca660c3f0948d0cf65f044258d3317c611d419781d723cd16c60438101098216c42e795ef11be18ac396848703ee1b444c9808702021a3c52084c90306104cd1886a514ee027c65981ef2abe1fc42fc969f0b8a068465680ff0bae3522315c8a30c0a040437288df090e07dc368899328021be4043868f0c2a29042648183082659fc76092cf0e461cc4425862b0fa603bca6c85a119b21584011943b32a5237e0808c131113120420a8a1d0da2021c3479a13127a251449493d30e021c0c342946318660a14050950d180e30e4b4f85cd18751cb6d188cae8b9f1a3c37d81ab040a08f4d1793af250a5f6cac996dd1552509a2d8c0871a7a68bcaea4101844234c428085b11622173c65a810128ce34da080c2210a0261c43f881011a51173e11085b1162234c428084150b9e34dc24293aa8b9f088469885010b622c448448c3d01a6176c2608a8b01fe12041c288df2f8516c61108d310da2140404385b1196a06bc3ee8c3d03ee173c69b89bd0916290426584c90306) (q (ReplayFast.packedGroup 6 0x237cd3442378202088411b83dd19aa280c65a43dd820208dc8cd86d1010e130434783e9047a06ac9d796dd0a4e22d4a0083dd14b2326497b8413099224f44a2892927a61c043429463199a0a149e88c5503224c6493343dd8982040411b919b010e0fa411e8527116a500434786d1250a060c0c893cd11da24fc4c684c90e02104c34297af07ba29d2293c08707d206ac11e96dd275e1a3c080823723361304942819100c201c429385bf914612da293d4bf1a8229641d38a4a87d3021c347823707d2149c31585f287d3228c11b810107d20404a77823723361b44af795b10b7d08de0808087044213040d7863d19aa193461e823d046e0884280856b03f21b4469b93c1102a4d1c39c841310c5193608082210c7a335423d86d1010e56cc69b88a31a6a55bcc858aa103063f64c44867d294518f604381af0c7a08f4b6e864d2802214425998fb297d193608080870c7a08f434797c50da219346708c55091210841c09a0f0c961a14c8a8d7719991936043863d047a1a3cbe281af0da219340c193d103da104c40a8d190d0a66aa326c1f90da208449a388ed18f224fc23d947a8a4b2604292463d810e1a3c080863d183a121cc858a4107021c5231ec0870d1e1a9431e8851020253bc0d786d12bca193450e8c49154262243428c332d2e543461d88c31871193608095e5010e185434786a50c7a214437c94ef035e1b44a1b956f0826060ca51944d074a0f5c210893918ed18f60808087035e1b4431e864d0ca91a96043868f0da204043528c1d1146121c67089bd148251ec38ac18329463152352c8a3010e1a3c0d786d10d4a1936ad9864c8d4b1b446259347102a060c209842103de027c603465598924b54625463da9f63382315c1010da250dc209862b0842553a315d56f03061b44043809f03de557c0d0926727124b844c587010d0a280c65645f38a4e16fe5018c128a4f04041f4d5d9193109c60808087044234c466d8b1303f209c41f4841b1146149a2c0c6052625149e66d8d3d10ba310c23d84c1316a4a2432a83a5070250d46388443328e0d5cada441b820226821f4ccdb08f61a3c54d8a9f047a42c4be284b318e234f442e947b26d6539a138c10119b632ec1388c431cf634ec45183e91a7909c604382211a622a6c54f8101098208f485884b7114634ec36e8cbb010e0884698868f0202336c26092850306300a0e3c0ff1351040620d93d7038e130420d812104aa021c13881af0202310c50f8a1d0da20e142938c3b30f6312c24493c528f2683c49e89451892192c34293a327a61b9c619889333665cf42f885210fb630e446f85be8a4f04842d385d5020e046c7e188171f71106e0e3808704e206bc080868f09821604368841b04aa2b5c0fb84871482264c0c19a730991106e31585810da2021c13881af02021a3c2f985270c7a61ec3268489137a1a94373841a8d4b1b444de93b109122904264947b0306104c43a464d83ee1b44243899314821324a3d8183082669c463c463d83ee1b4424389930d49149e2f9862b0b021b440438271035e0404347863d091226f43268a710d4a149c3eb995114711a9652084c928f6060c2099a7118d919362c086d10be618ac31e89bd276212240438271035e04043479acf1a5a2a9452084c90ca651ec0c184130412081c51781ee8c7b040431e88a314e22aa42938d2e8c7b181408086e504e2021c347861509826b3c3269ad101de1f4c28485a129b21ad436086c30d4a34ba2f9c62b0b02071c1388c3b30f6312c244863d18721c542f98f3c901f1fac1848a188e5b1bdc429992a8be71b441be99510be6683ca8f893c8e2b071c138987b189612242fc8a1d143e1b4404381af02021a3c624871510b2270c216809f073e6a0c40781ef07ae064c0c8820d021a51d231ec1c704e261ec62585f9143a287c04381af02021a3c329855d0a4e082410396550e2a50ec6ab842d2a1518ae2c081c704e213042d3862b03ee18f412a811b090e04247df97b9095e35ec23388b48c7b1b440438271035e0404347863d09124ec44de872d1482132420d818308261084373887583de027c63b472d8da21a3c3728a410992060c20984210c7e4b3c0f784f500de027caa18c668c7b07dc368872d10ea228c31e487594ee349a31ec5a700e21b440438271035e0404347861509821be4257987110a261cc53e87db0ff263ecaed851b076e636c31e935101426372396c1f70da21cb432688a3192a121c4c999508e5b181408086e50b4e01c413880870d1e18542609ad101de1f4c28484ff0b421ad436086c30d4a29bc68c46a5895e61c44289a5b27760edcaed464d898211d2315c5810da2071c1388101010e130456b862b18961f943268a73187119363f28489143a543461986850ba2683c38e837b06fa191c07f8c0b013e03bcaf4462b943a169c03886d10d1e185437c84af30e2228c4288a7d0fb61fd4aed851b076e636c3158c390c7b17344c895508c572874a86967f0a1230cc0c198b30ba203341124581838e09c40808a9d15322a7c54d8b13188607dc24385811a5661ec69e94131a76149c69085f308ce32422f9c6db01ae0df4c6345278dce17e43e787d729b2194c07685271aad16060e38c43090e07dc0438271035e04043478109155a5ee447c88fd12020e04476896513b631c4a37842d013e) (ReplayFast.packedGroup 6 0x40403a86fd1466342461e939b19aa11ec2fb88a9347634a469b8fd90fca54f21d7c221020207dc1d78a2d16210ebe0438221020234d45198075115268ec69b8fd9139d07ee3f092d2820301d408081fb317a021c4549abd075e2a9458b8d3f080208149d3865301fe14a6696841b8fca12241c293c50f0e433449e86570d466152200c075317a2c5c1c2868b313609045be8cdf18f6512a1d7c1fb00ea0404345989b048262f4d5e88a9036e15ac1d78205274e03fc200838508362aa45bf86531a5e131421184ce898b24fc4a188dd183255c468c441b8dba180436f86f5091221649e2893d127e4e8c9c5813b29e6507c06688410f6a168496986c10fc110060fd81010ad601d4c5e88a90d160ebc10284ad0dba626c1209abd0c02278458c865309122164587948d0fca5be486689d31af64e2c09d87d326ea0334b3d859e875f01d41d784011d363382200c3850dba01d42448859278a433449e893f0fbe1f8c9d1938b31e604eca798995283e295c52d80d110861e721d7c07516322bd44dd885927490d86c798b56860727bc2948d568603180c36f86150aba27bcc308207144a633c6ab41fb820201d436f8087115207ec69f8c4903ee122403a93d7162e5bec5be81a3310223fc47e8901254e25944ed87d301de64fc696810928dd07ee080807511521b740fd848727ae0c0458c96fb336e2dfa180c075020207ec9eb86dd26f60c0441496fb26aa0c0c0c197ce83f71b7408080751152312c24481fb070a191c56b9a3b06c107ee03a88a91896216424486dd0dbe132c866893f0fca4e2c09d8c3b283e03343da993e820307ec080808700ea22a469f8d2700ea6b041d7847b04e21004a5b85b519c110060698385075e11dc0db80750802522c10681f50d4e08ec09d80ff127e236c09b84cf037e22a45bf440191da24fc26788a908462dfa1d7c6dd00ea0ebc1c280d3099608de11b98c6875f6b0413841fb8202021c0fd8d3f075b22a403a41fb820201d40fd83ad27ae0eba0fdc07503f6121c1d7c8a918950eb603a827191522c620fdc6dd00ea1834972824b11522dfccdb8c4a82030404244808700ea07ec180860d25ca092c1388d25150e2a0c61c8b6b0ae24a6cc40427180ea0404043848903f60c0430692e504961b6c13883618606216403a836127164dd40c197cf14fe38321b0c8f9127e52c453f84c8860727e44fa9413166509c636d8c49336e2df20fdc2711a4a2a1c5418c390dba07ea180c087162e2b5c4ef89e3282509c636d8075070a034c9eb84cb318e312411bc93f0d4e04ee36e813a82030404043807535820d845b58b7d156a04fe42c86db00ea034c9e2893f027723b49c58a4926e9040603a8087098252dc2374087915a01d6080823719b618ac69e885d04e20e1403a8cbb0be62544a1540758982040411b827119b6106c1108d310dce18ac69e847f070a04ec03a80868277048466d8c4304aa12ec9ce81031f7e42e43e7846b02360d0cc9f4087810e06bc11b8271070a040466d862b1a7a11fc1108d3108361b9c0fc868f0c2a20cc9ef883102761f3c9678d15060224f446c84c5082607bc037813f019a64fc6958107186104fe54f8a9b027e04dc2e980ff1a565724396951686031f3c42e8a9f153624cc4b084430c7a0be469585eb0e5a218439987eb331504ee080823719b618ac69e847f044234c4043841b0dce07e434782711a42034c36d956b082610840f78c71014a4de203ac087035e08dc13883850202336c3158d3d10ba11fc1108d3108361b9c0fc868f0c2a2a7454c8a9f1536060c3528d2101a61b6ca4584012ad623ac6958413084224cc3968c71088611041818301074a0eb41d7807530ea345203ad48b11e2237447593a30db6034c37d81af0de2176409d8e1d00a60dc40378075112a07c44208651108e102c4bc88bf0452156439a952c8d4b088411b8d31030609c41c2810119b618ac69e885d08fe106c37387cf0d4a0834066993f293a34aa352c8ed291d18f63f28b768c57228c20d45f3820208dc66d8cbb22fa508a11bc101044208dc2f98cd503f2558a2f9c2370da204042f9862b19322bd431e84150d4a228c67084852756684c6678945259e4f4c4cc8ccc8d4b040431580870c7a08dc57a85f30d4a32648cd83852f851a960c9818314ba2964368893f128a23b49e9820d1332034c6668527199d18f6080862b046e2bd42f986d10c7a32648cd838527f2683c4a2868527a63334cd992cf199d18f6080862b19be08dc57a85f3030650546678c990da2466c1c293f9341e24fc34293ed2d323332315c5f3046e18f431581f91f6a1b4423d8a03195e0e149679a0f0d0a32b2315c2370be618ac31e464d8bba55f231eca0315e117ce08084c10be611ba315c6d1030632da2f9c0870d1e08dc36881010dce228c2f98af519c218f431f84f524f6333c967862a8c7b040445185f319c208dc57a8a5d14b2021c36881830326505466785270c5733344cc8997128e4cfa2f9c47b114617cc315864d0c79195649b93d3133119360fc86d1278269fca25463d83f23ed43688d27259e559468c462b820208dc3688087188e2c6442e88150792108494c8ae5126e61ac9e99531160917ce0808087046e1b440c18193188e4f349a3941511da2aa45558d27131a149c4cc8d188a4f1f3c1f4c5fd07bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25649fa89cd212e07044ca865b0a7a1094415843f111904e668a885930ba16bc648839703121f4c09c86e500f21a242f592632556033427a820d11d623bc9d1895927ea425c32c865b14aa14ea09ccc911a2a1a24695851d027232ec25381b70242137427184633541069642c885b19c104e637881a5109204e20e2c49519ad04e6ae78271289d04061238075136a33fc03a81bd07d604045199a4113723412080c9a900ea34140c4810119921b24a6399c9092a23bc9d194f319124fd432d864b07960712080c07535822bfc68286df0d1606f400f800f0c2a06dc37a8205274e4e6c25680ff03f6320c104822119e243bc06988db041a23d44e6899510525e8cb3e81010a0a04e467541fb8dbe1bd4426886d03f50fae0de8075086a0fac5198199348220e40c5927f20c90fae03a8c8113526b040de843500ea32940c48419083e126c41683931092069403a89cf13b64fd4496909703820fac675806f2ba1276e47789d53525273e03a8afe883f01d424d841f125a2754aae8d04905b01d46304247848e22b441689bb88d2324245dd7b7138520b6123862b915a26822fac5f1046e5a5a1c7d37d15d9091e1238c91048e4a1a1b7c82f1a7d091e45d82470bea2dec4d08c43085606bc11f84a7276a69b49d9965125ae25dc11c983f071e0a2436a862b0136678cb7596a503ba607402483c305ee0c541b746d58d1e5e7ccf145f596f626ec4d04247848e273c4598075185201d468289a910b2090403a8895199233c424a86d519f617d497246d5abba1b54325882d138117d630385f519d6335c67b49cf91662662123c24708c652dc4dac0751851091e4cc8247166522ee45d89b5138732ec69e937d19b526d64da88bb16f626eebdb8c42936b22ec4d0c07519fd22ee4d088b300ea26d445d8c0f182e4df461648bb896e22ec59b869304821acc38682030d7e06ac37a88952fb6183430388170bea2044d2f811933c60194033805b086619ec4f882f1306660d4acb49b580ea2d445a1937d16bd2686231807518522664a5a8477134201d42da8d07194a341467d885faaba217c4e949a1a96a11dc4d049a980ea341a4d0c2410d2601d4c4d8aff1a0e32946828cf12aba274c42f90ef19f5266603a8b5c9323214c72f497f85120bc24b5c09103d1258ece68168916f10b434788b72881257e216955b30d5254605098e0929f01c40898cdc92835b74c74493f81a22c2249cc0f90dca4162488d3d103224c62480c393086523fe1c2838115c523c630287cf103123961cc80ef319123665a284f7168d230ec5b816c912b0904c61488f895a10d2444c23d216104162e681048c074a94301487589c66a7a430c2a1269d215ebd4966e8b03039c2c048478e6e5d2a421c5b72dc920ce016896a8b6f0ca42db47eb8286563a27dc73b09f51f8e059900a8fbf640c83a4529865614a23ebc2af33a11e764358d328f330cdcb59478780564bb239cc579278d1c560a0909c8db70ce474946d78dae554a362c02d2a991a9e39e8f4e8d4b16bc5e646a18d1e535a32bc5f12985191e3f687e90fe201c4399463dad2a6692315c0212ae9033e01380ce8c07655418845f38ce6506a2b8cf990f3114a60598ed2898b1d4cd5d441d8dba43a2200d605349604a4c1543ad81f23b121b0c82117c50c0605f989e84e31a8447242378cea2134a8d42218ca61b141028301049d082670c948d2ef60462080d5a510a6384a043c2090ac2507203ac22100ea021c62082210202021c65a8075115265b469b413f8206041c61d4087810e26841b0840104e201d436f868b027e06ac12092ef296a687cb9e92e508ee03fc30385f5320e060c11b85291a7d08de13884c5046e034c10688ed127e684a11bd96d1a4d04fe1b0827100ea040409f8cbf1a4a1b6c0698385280622a469f413f86c209c41d6823716d604fc5bf4237898a120436e827100ea535420e8d270992034c1c28236898b09c40808075195e330406988590ae24f121b0c40100ea1a2c3018271070a0404262919b0be6132c49f836116fa519466f436180ea0d841388075083a0694267893f128263cc9fa942d2ae23332262c40100ea1a2c26286038482626a262c401040a17cc13880750dbe185408088a909021314a9c8d3f272a0e1442488570f0e511469644c580ea09c409084010be622a41028615357a13144f7865310ae27dcd028aa8898b09c4262841d16e2173c5bf44c5890209c49f884c916fe34bc1c28107098917ce1388075020232fc2f98e9b193117ce080840104e201d41028a4d149622a43298cc11966173e083841a88031004138807511524f5c2e78c4a880309c408093d7182509c6043840100ea1a2c080827104824b942f98af1162e12041d68b193136181c2fa885910922c2c582942f161d09c62008075020217cc5788b17156a535413845f3b58201d2200c075115a040403a84010b6a2bc456b8b17298a09c2200c075115210022dac24b2925100608080750b6a10040808c1316665354625440188023304a508b7e8b6b040465f8c4929422df22b8c13b127d100636e81f709164dec42c882926aa060c9a443af83225a3a080c0750dfa08840808a330d260ebc68f989b2df62dbc68443af875e040411080750dfa28cc6848c3d273633540438d35152a2a4c2008b110b6a521469b44018442) (ReplayFast.packedGroup 6 0x38a46ac0c3022e277c46a4083804e020a4efc063022d1eb63d68330937726ecb178712937700c4983433186625732423c737108e26ec4d88003261e037a4eec02b2e761e1a2a1c5432639276e1fd867a93a3242c49d8dfa938b1c5c14a446d854611b4b2c9a20938700cc19485790e724c3407149bb81c64c44ba540db8e6e15e406d49b98eaa551a4d0cab9163a01e45d049958166048c06c4979b1c630824bacca3050a317a4acc0a32c561e54b31402980524d9ca28999291e732f4681849d194523be01d9816890b23bcbdf8bc7090a2eda477cbc117aa12445dc48db91b62f042468bb8905720ac473c47b09122f1a46dc47b09022eda461cab116b201ec59a48bb9176040c0848afa91772b4c0838c2291632fa45f085cb17e122360818109158d21b65c68b8b09ee2e4242fc3c30d8d2136c53882b978212545ea47b988fe2b420e3c841038d1ebe22c87ae8de70ca480740d781a2035c58646c9a01e4024193901a8d3f42cc862831b1e851a2e448885d19911a2600290f08c575b54ae983192be118a6002901a821b1abcb2a810d00465f64461832f2f990c0603a8cfa846f010c01e957681e318a445780f1062e11cc315862909c64e6c45983011a7a310c11b8d3a8c5718a4457862a8d030ca479a462b8c5222ccaf680f1062e11cc314830111665aec0c481bd09c61374b259999202644040ca907d00860c9479a44cd864a586220fcebf260601240f443018c520c04078831706c322bc23943018c5211943148301099a1804250841f06c203c418b862b0856310c0fb86810d125dc4cc796ab0d1e298cc0e46819b121a0421582492882060c69d8d2110b255a4a21962c8d130d8420f8629060213343158d8901e21a24340c5af1a761a0468a4689894210acd3681af0492180430a868f359e0fa4a2092f70dca239c2b083a10c0a16042ce816b100a18ec0619099333a56ec4b38c752e125b42300c243273513361b0841f0c520c045bd97b7099a1a2c2d7868f01e20c5c30087df085e1b22300c62909ba03c4314830106c2107c5bd97b7099a1a2c2d786010d121354124831709c251c434f97ab1056127c37986b10d661ee2415c799017a255407d47b9862e453423083c10f6f1c6cd5c46f38d1e0c5cb3499070f32453426295a902a51a7e34f999d1f1e3d3422783c71f0d1b26b5595ad11ce164c0d697f68c030d8420f862906022decbdb84cd0d1616bc07883170dca107426a84dd0c011a7e24e8cba8c031a2c2d79acf153609241f486008d1732ec24e885f1a751a2620f80f101ae34841b0841f0c520c045bd97b7099a03c418b86e5083a033426a8601b59e1a8437286152f6e092427086052aee05ac04586008cb706a497b4601893e66741338457018617b408f44cd883e310a180c301115e18a2180c41f06c203c4180893f0c02196c2668b148c03107c078862b0c5218046214301883e2c4c20f8d3b01e218ac1b0820901e20344314841f0d120c042d7882f031e2da462197b719b50c063479acf18862a6c1804689883e310c314841f1175133669181f70999196e0fb885931ce348220ec68f291242440a9420984121072315c41f16f517b62f6855d31da5112314c9a1083f22cc20f4601862e15f6bdb84728adf20bc5be453d9ea60f3c7c5453b90fe22047958f4324ee0f3c2278f32899b0824109443f82f65a9220fc4cd01e10fae03a80d101ae2be21b0c3611a790fa607392f7035206b451243dd8d420fa21b0c8b313510c0611f81ab2871071618b847281e303c418088b3115e34ea078c0f1038a08dc18088b31a790c0607881c51352268411b88ad048f01d46824237893e1a7a0e2c1c51922091c0e280f1060211a469e8d3b19b6125c11b4303b07e36dc14a430188c6091a138c68f06c24f7a123c1c5134108de4e2979b2aae27041e88994842b0e6407798a8838b22b40e241fb8c2a0c020e2c0f1116601d40e289a9133207ec6824209a78623aa0fdc075041207ecd2089951382272c47981f700ea5204bcd8cc683f701d40fd8cc88413216436e807503ee1bcc1048237348226544e089cb11e625d41238cfb0c1e063c3148979042a15bc678424780ea5bec57f423780ea16d457f420983ee01d41048237348226544e588f32916520468f423783ee01d467890ef11f263aa104c075041269044ca93c313810826300807519021f4c0909abd0d4208249ee984f07b9082635086150c020484d5e81af00ea29a467582092fbe5bc411b92cb06064b4a110c44b08a2102a104c07519ee21642e989f283f75e6cce441c580ea26a468294c5194903c607881c5116226ea0e2c62b01e107060e08adb00fa2bda0e0c07900ee315a09cc07519910406253824312ed03c612381011166310c69d80f11a7a2164c2e8c9115362a7c58985af072e090c09c8d210382345423189c3094e28049d98098838307044e18cdb2dc2071469541c18486286c9cd8d2b213e32ea09cc243153e2a6c47287d30c0a54ac4e894bf0946270a078cd3b024206240de8c911a7a2164c2e85af027203c469080d3041a23d44e68995105216bc34681bd09aa138c231965113864eccb4040f18dca1b8c27f92cf0fa617f466d92ab0b3e128ca4680f1032904e642c8a9d153204840c48d1500f204e469080d32c9a08342be88eb11de23d43db87b92746)) (q (ReplayFast.packedGroup 6 0x11d67508f3502463ef2226cea115463cd2125c24b1bfe329a03cc07915a5092e6fe824a8837081c23043bbab721b1a127c3552149092eb838c0e848301d459741fb89161ee20d4c07511cd00a637e88b3115200a44b6410d8a0a17d205bc3bb08c101e624b8af2805302dc45488b3115a1bd403a8bfd17fe00a4349807904822254237847517ce52dca5a86d91776112422688a527222fd441485b525ca1b7c0fd97a30c0e202ca34407980521a4c03a88ad17fa22a45ff88591426285c05b88b3172a122c03c8acb0c1a5bec12585b50e1a2f9c0b7816d17ea583c0d4847501d65f64086806717de5f2466b8bde835306a40f58183083501e64548075108e2ffa014c075115a2ff44548bff10b202dc4598b2f00f218340148b95048a17dcd60816f02da2fbc07f85e309125be44e989d7271625941278be70ab6335cc3485b317be2ecc28d86913195093e03a9ac117ea1a0c30785f717de09145fe8ae911ca2f7c238851d2736093c5dd402980ea2ff450a8a110afe2f9c36c80288aff068c245807517fa216454b8bef0aba15fc5d9837d3406132c3ed893d0bd24b8407f995c8aff03bc377407980ea2cbc4548bff016e2b2c2bf85cf070a2fbc74f807900ee2f7c5d586912d3d15fe4598075115a22a45ff857f15962cbc05b870b0e1217945f385ef17be01e42ec83851dad17be03a8bfd10b22b2cd028bbb036e284c50b86f50b9e2fbcb4f96030cae17bc5d583810e9e4c943c5853f00ee35322f2c7090e1601d44568bfd11522ffc2bf8b2f1596216405b85e517be01e42e78bef09120e148668ed50fb608bc2f445e580ea173c5f796030aba1fe4ac4457f80ea2744565441b90b24e121bbd4c10c45093e378884911c64e82104d0eb218a04d4755418b825a04cc738413d82623c2a05bc0b7132904ee36e857e826f04ec73b40b7816e204c40688a9116622b403a8bff026e1e1c565413780ea03fc1bd8847172a062c597841b278a2fbc4a197e711ba2f7c03c813d026e17640668be70dc264fa0c5c693048255542378475296e240209dc9e71d9502de40b880d100222a445988ad016e0e7c1c98377190211c457f8d051a0e2f4409d9a1f041230a209dcc8115fe2f44068885916ba093c9d38ca5093655744e988ed027608340c58cfa849f320412785e511761bd47e28e7d1f86361c00281312b72115c22a8f050d8e1b8407c4377816e0e4c1cf881710020dec45488b3115a01d42388bfd15962ffc42c8377343e27465ca8847a78624f49e2437780ea2ffc2448b2f340a43345dd85e3274e093c2f240b7932a01d445688b3115220044098817016e1e1c423870917561bd41d1832f067a27442e286770cea19a4a04837693a301d44e848478f0e0e8c1a188468bcb17942e249d195962ffc7448bee908f01d47528e7d1ce6049c56543779d720ddc4238e86932b22cc45486fd12db03c45e8437786e20ddc75e48479d020a8c73f4787873211d22f2c5c30cc61abc38645e397fe1f945f745e197be01f459745a980ea2f7a05bc0b7250d0aee15d8321063e3ea22b2d1d71ee60cac88a42bba2be0c8c7aa40b7902e204c40088b307320d0c197833d016e159415d8a7515fd0aee80290011e2a3f5c09882bb15b5159618b856514de2bfa2b2c37115fe15947ff81311e2115963b1856513de3f422b2c53702623c1c15d873d13a21e1a05bc33d065e0d0c1cc8317102e204c40688010dfa01d42b280b723a6445415d8a72816f16a405b8a750bc2456493289dd1f41178602985e11eaa3e9401582bb0a6e35643c345e1816e009c4ca88d7118a25b42f0926b22ba1d0c2bb879f0f7d178629b89dd0bca15dc8af45a9a00a400478a8fd7016a04c44ee456580ea205c409880d10021bf42d4837100ea205c409880d100222a437e85650bc2178c7838f11057614dc57387e514cd178e01380b501b2234c46b8907118a25b42f190031fa61d0c2bb974a8bc71e1c29b8fd50aee17922f0cf0f1fa23ffc05a89dc8acb204c40685e102623c1c7888f1305761cdc3b185648bc3205c4098fd11ffe1d8c4f745a994de211c53b85a90bc23d147b782bb0a6e299a2f0c027132a235c4b685e30bc214dc2bb91d094ef44448e580b31ed9211e7f18fe11fbe3c242bb884694eb04ac0918fa094e7475c7f28f73239a1f8c88a4a6f94de3db40958f0894df048c0988fde94cf2b74a2a8ae093b71c5c53343f987f2276a533c7210fb1172e2e585d70b9a339227dc02d09f529969478252816702cc4ee4a63ac2e05ba52fc17d077903ce01d80f314b638649674a5d83625c0a52dc0112bcd296600583bc8b9733a42e58cf494af19b40f74a498286292252ac81d2fe52926032822f3071227e3ba902c8f8b001c44f47c1862e0c42388c7c10e221f12521c1552c7928f67e480571ab128ee02296bd032a4b2219ac0bd066a57824e4c685139128e619f95e0945f0c5c0794a2d8d6654ca50ec0570105286e13d93030e325832501c6b32ae527e60d5823a938b001c4e249f580ca4a524f9cc69084a2d723c0c7650e7a1e04b2c871293e30a4414980112ed927be39e82bb2ed61e1a06dc0b30246036a0e8c1e303a219ea4f1d31d24c64c6a1c0c9e3070a0e0455c49e58dca38124f1cb9f07062b024f0c6fb31ed277ea7a823a891f4c9c20640e3891e2eb206fc0df0006) (q (ReplayFast.packedGroup 6 0x1cc42968855140519666668ce1352e3342313c8af003e08fc0f481ab03e21a3c2d781832f6e189c96f8af52c3625cc4e394e3162d189e00f823f035607a40f8868f03425e4caf58049033a080401096af1a8e16bc0c1867d0cbe4af4bdb86fd1402196414c899f187e189c68b94f91a49196637d87170e421c8c1408871187e1bacb184627834a4e1a311cdc527b517fe003801312bd109e37d974f18e660c20e1c4590d8d068600f823f276a07d40d584a704724ecc2159a6d2f6e22bc36a85af1cca067c66f409b8136381cc0e401f8386007c93f85ff031201d4213401f83861bf400f825900ea17fc9cd81a08bff01d45ae81c383864e644c688ed0312007c343898f27ea573c3118af1141617fc2318c7c8c4728fc2ffc1c30da24e644c688ed031228c453d45f584ea1cca2d9c79f25d60c122d6c61524dd070e0e1846516fa070c4b885af003e2ad410285ad08c62cfa2d6c9f713f6188c3c08b6b0ca62dc20e1c8ab16ae22bc5bf8e2d16f9067e0c79544803f067c03a801f24fe070c0c48427ac7e329200fc19f003e3bd437d81b709662144a9d98fb0b5a4e6c9d381510226050c9dc85b300e203fc3ed80750ade1fd44f78cf10c2a21442cf96890a124cec21398da8b67007c0cf8075133228cc51588a3348116b60cf80750342070e4cc819f9156007e0e1801f00ea067c3439399131e4fd4ae78ca48387007c37d8075033e070c10293a7273603fc0a88113028616b468388652732262c4b080750ade17d451997a50ab22a043f285b30a3619644df8ceb18c21a3493345f5a73226343c480750dae5dcc27a89ef1d3233c22d6c0751a0e1b442b785ad0fca1c742e8824700ea2a442fa8cf12d3233aa2b7c07519ed070e0cf801f00ea06866da8cc8833f007c4cc409990ba1b44523401f848616d403883a1115e007c3439399131a263c3c493f501320624ae7819f0946502c33381a1036a57ec4df81c3082601bc5258cbf18a6118ca5f899d152257ac2d788291069067e53d8099a732263447682430da24ed40fa9416803f090c2da894f003e02645bf82432816199cb2584a30b6a0e8445786d12c42067c24d8b710fca57dca90889313a61e249c5856f0bfe27f45b68a2316c917fe9b388292d021b945b5419f93da2d3c5a494bf2a4221645a285ff033d02665bf88af01322d5a2dac5f90b6a19dc0d892b88b6b044c9d788e8813302643f286d1092a21747a085b5033e2d3c4e989d9140e4e2c9e985af277a5bb44148a7681332d249be8b54803f253c5bf96e10c022dc45ab8243094e4ecc1d088af0da2217424a96f913a627643c493d32dda15bc5b1868d0132007c452456f8da21bf42d791db0ade189a53bd3dd14ed29ee9cc898f27ea1a1cae78db5193129de5b38b4526fa2d4a287c50f0ebd29d60a48258912b1a1444a4a7380ea33c2538c8ab1a7d27ce4578c9292db194c2d7413b827631aa3c0c1070baa1b44068837f2d9d067e5a4819f168d07ee4b68ce080f307ec03c42a385461e024acc29b13e5237e1cf895890df13cc46f452794e2149a2dbc3290b6d203e437880e92a31a544a8497b848625ea3b4c3290ed10a0e1bd82828bdf16bc2f748ef828223ba4dcc597137129beced95b692bf357c0ca46a9ab8e1aa2043c7192819006e00d80868a27257c2894a67adbe5d52529c37b2ff5023604694cc80b301642e14a4f8262313246fc6a111bd16b636685ac8a4f1a842934a158c363362508c2af2c91280e01e919683e721bc0f945b7976216da500c23d2e3527be366938093cf1cbcbd047e18cde1f8229cc29b0a7125ee253977c8e8315e43a0493785424a82141c2831d39179e2ae85e7255e54a4a6c44cb8916132a376c00521c119462eb8af68887228c68342fb8da21bb417d885d092a07e4d3a84430ca224dca1a8ceb27a625ec4e996ed0ab222446588cf69153122c45449dd90ba5fba4ebd4ff2935274614a840693971f4c07786051405270603a8bfe937b2e6403a8c2c932b01d45e2496da99e32624a1cfb519e1240601488b4908b526c42248e789c24cba471c805110d11c618b84708f8727043e189ca91bb309c03a8b928997132c454c93d137a4b849d1869d0d365e62452c243140122560c18847b3ce6222422cc1329322eea3dccc0b29322eca3c3c0750e1b00a45fb470b8cfe5d02384c285181d1bc687f919506563d7a377cf651ef60d9c7ad426984d2099c3ce8a528dbf099caef89b68db31b3c66946938bba176c6714691aa5605ba311cd112a4d183e00288452ed20d54870460d80523242304d393195906f60de89a100f62c92303d3a71dd106f60de80771341091e1238bfc8bef30ac03a8b968497305412545f58c1233ea2dac8911126216442e88491935110e42e844286ef06bc21681ec8053265403a8377165e22b45fe88a917fe2164014806f084612242fa4377932a01d44568bfd11522ffc01485f701425bec2da8bdf17ce583c5fa882f06ee4d9a2fbc8a9132a01d45ff85f71596181c5dd94b713a1181e4ca8075115a2ff4454996d17fd17d6a5285f48bef22cc456846e8beb132452793968bdf309403a8b908bd32bcc03a8abe8bcb2b4c03a8ab68bb32bdc03a8ac28aff28942cf4565994a105c630449797fe2f1424b8b9485770aec2b2455bb3da43441ec907a8a3b42e479b812f1d45) (ReplayFast.packedGroup 6 0x3ee232ec11b2cd5196638d83c08cab208c93a464db1266102304c29305221c8c00983c08bf734742ed85d7160d17d6081949107065d3c7dc45c19c3645d22bdcc71003e2eaa2b7cc71084e2eaa2accacb172a1a645f745579b1a2df2289c3b73059124e2318268888b1a1c0d193f72cc109a60698269088a52640698a70888b337c069c0d3092615bc28984270d1e007c61c885b03f23ed4c738ad7181619741d08c330d0a155c2eb88473312262c4c686ff030620a41e8893311da1ed4b558643088a581c97991908a27034c249851281a7034c249c5590b8215bc2bd885b03ee4e4c65798e71f6a31f457881110926182455085568af710aca4b885b03ee109c4558d2731ce3ed464a8b190222092468c889528811566455857b292e15622f3d35b259a110c0f7456f915615bc66f856f19c2289c2f3456f915615ba2d8dacf07ba613c9ee456f8ade16c42f345f1a0f60f2483e456f8bce525c21386e30be21a3c2b745f1a92e22acbc645e7803e307400f8c490a26109c347801f0dc6179a2b7c56f0d0a22ac68c45e7ab9615ba2e0c8ab0af516c6a4c8d3e8af7289c6704513803e144a2b7d989277e211a2acd92516fd144e6da8b328a0f1a144eb44ff8bf64e62221c0131b39109e2d797ad0b5e19fc00f88af189257744558c4a84d3007c6244211a6fa2b3a09cc3d52011034e00f8c1c80f75fe440785f4803f084409c820500f6109c77a85ad114601d400f80990cb21a3c68285ab19e101ee36880d30ade1754381898b12c2026409c86fd0242109c54580ff0422228c77a807b00ea09a4102801f0d1e185437d8d050b5633c437282fb0d8e6a6467540d380e204e400f821101a6026403a8443345e2bfa221ca6d0c99109e06980991351084603a809901a6110c04c807519f625c468240d3803e1bec3688139040a16c434a8211084e144c43286e72f4a156427f99b30bb6034c4c6895b0af513fe09c85b10422109c09085130d46119ca9244278422007c2d88139013201d428984ff0ad6109c57f44ff89fe109c57c44ff94d2149a213c6e70a0e185411e80a129ba1aa2108c09900ea33ec00f85b1042213fc2e094af2502265c4708695013201d4213838318c1170604c8a73042204842d881390a261ba427f87cf08ce179a27fc4ff042116c609c8205003e026437d86d100ea17c432a868b0d1e16c43498703131a256c28988650dce5e942ac85c101a615ee2bd84f50c7e060ca0a46a380ea026467845b18c2a222c2ae97b30b61170604c80750b8233c2345c075013217c42e0868b14e633ec27b927a8d1701d404c8cea8bd7063ca7c45c1827217c432a851310ca048410286e90aba51143348f390f9e17ac233993f28be170232ac5f109ff1b4427f856f813215ba2f8c139003e026403a86590caa04e2289c88b0b61109e2ed85f112ba5b3407f806f28aa1fe49c74211803e04e4213947f003e195434a80990fba13a421985130df6007c0d584e90fba0284102959327a21a5404c8433042208f4c8e88de8cab026403a8aff0132007c36880750fba195232cd47f15fd19566528cf7352e33aa09cc07b013204e2326cb010c4f08140d5823d275e1f7497b9593250625022d8c099296516ae36894588aaf175cb4344ff820e16c217dc6950a4e17f437284ff27ba21bc2ce988d358e24e20cfd3eb256901ee04c807514d2067c2ab807b03f2026400f807505f6149c4a142fb833e155c03d81f9013201d47da82470dc633c2082c8a3048d01ee0828099003e1b4403a819f0d1e01ec4e78ceb05f635ac4c688ed279a060c45185aa80f7007c0cf868f03f2026436880750aae33ac2ee8d6b2d8a26347da8c8111da33c43e98213279a1b940668183327e18fc67b84f52a8601bc03d986d18c1067e08281f9033e558a2d5c07519d62bfc123868510b653dc36c940519e1155e08284278132273a17dc6d100ea2bfc6758d070c9a32920d0d3d1032202842748eaf035608f4b6e868f275e0682082c01f035608f49d7809900ea0bec757869527a213a405081052dba064453481a1911224440fd926707ea109a082c09900ea33ec33f8a8f048e228c00f809905f601d40d5823d034233dc21c8d072ee6217424a868b020a274c6789435187e277464042fb803e06ac11e93af01321b4403a82fb2dba16d40388a6919d633dca5f92f72dda11dc209898b125224cc4b093a30aae32941d3942307ca10f4351836b0b55155e23b84b3340e341a17dc09900ea1c2c21c801f19d633ec0c78a8f29f2091c67888a3187e341c17d8c80871f0e3c580421185aa155cb3a85530096676a0fdc023263201b20d2c23d2381068608993e2813322ac26e88af003e5edc0d0862701322bd411f81ab0da2326467081fb19be126c33e867f0d0a1f0c0f685af199a4d9c0c18829282a4f7466740998132007c0d086272f6e08fc0d586d10e622c6469f8cc134ce12340d294230caa346204cc85d03f2068400f823f03561b4424a80993506275c431821083f707ec66f46278342007cbdb823f115e16d431386d11d6a1962313c01f0c4e10bc38e4627803e0684bdb823f0da213a42da86270f021962313c3a1003e048404f86268f03007c38ed7b7034222bc38e873183f234fc6608c79034a187a38ec49526fa026604c8cbe8cb3196464c46d781161a3c97b81ed0e4e)))) (q (q (ReplayFast.packedGroup 6 0x1994333981d0442529c34c845308c5003e3728605094269b430a8071001e08dc3398679037206cc2558a2530366234a7688e6846f003c372860507421284d36861500e251b49af8237032a66b40bd840b0ce2214c763896713ca5d6424b88188dab1814d368873035e1a3cb6e83af284a107cd678023144a05ac061932e88bf01c437e845f01f21b5412884e1094221cc03887a1089e511cc0e84070fbe661c762880b100a1e9ccdf87d930c64504057935d15c91b5622f84e300e21a3c3ef80f910e6144e270958b035e07b425080710f423b1422787a71016511c20387d930c6695222fc4e308bd1176d67845c88bf1b94250887300e20eec22f86670cf21f7c255981b0a264d7cb418e192a460c4493b445f90e61384250946d07761b9430a801708be6074203840b26be214c889445f894251b4d36844f08a6117cbac849384f2538222fc0712d4e259cbb0885309250eee37284a134da185403881af0d1e107cb9e9acf28da0eec22ec3dd2d064f721ddc4a1035e51b4ac581ed34da01c4d2b97f5329a19c442984072a46259c93b845f08ba0eea351c4e3294e5e240029811165d1a6627194a72eb1187e03884e32f2e5d622fac3b728da11842e3c67329d9155e28f8c0a8a0f4e6459f44efad2613ba279d48909521ac435984bf0c863864880927902f6627225fd81b3012589cb06846089535224b7a4497889e227c203449380e211cc27094a704425d643d08463a69a4cba154c2a91815109605e9522882f05ec88043e58d0e1a145924395b4aa1032154c1f7144e13fc5a041118c0a3042038c8ab00e20256459807781e22fda038c8af08c609a41548077115e118c1348071012a0e5426e88ab07ca090c088897b01d6025c13997a6822301c423188af04d222ac3c04071915e118c1348bfd00ee22bc04a846304d222ac5ff96ab03062164038998f0d1e65a42d74071915e118c13488ab17fe285c20b855700ee025412484dd013e22ac08883951a8e5aac0c18b9500e20a9c2d7441797fe2eec5048bc4855322bc5fe4165884a105c58f4095915605940788094854f06acac34165915e124c04ac8b3012a2fda080d18d23e20a7415382a9228e3bacbc89250812b01dc26e81650202118c45788ab012a2ff41f2cb2f092e2e54a038bc482cb22bc455809507ca2ff204ac07709ba09242318165035e02543479441284a064426a8302812b01dc0b28463022222bc2d784f309aa06bc03b8249072a1374077957735a20254045931b0a2e0c0c00c984c82cb22ac23180770222092426e81650d1e12a4b0a8507097d12a634780770222092426e8a1709521bec2da81ab2aaa4b5c36b416588c601dc457811104920e5426e85af09e603bc61f957735a205940718095263667dc44345578db21a8c5db45078b6a06ac4a79555275e1b5a279c69917be175c5f344f1882e2eea255d6812cfa06cc20544a997762f145d584170e61129e3728152891f002c010817b091d041e36893b68207040c0838b8e892b1a3c97996913002054a246cabd003e2bba234cacb003e2c4a21dc0f1159101de23480768813155c6244383a7fe34c203bc02900ee118c69d826917f90dde3d7831480ef00a403b423f812229120c0c191030101c60388849177501c65ff94f313a62f7c3c4882f10f5005e27884f300e2005c2e3407780ee22ac23186fe8473531456b409b9632289c56b407797ee22ac2468219047e118c03b8383178a2ffc371988913164e8c499885b3312129c26e8495239221d444883cb06b210f203bc46309ba08fc24684a734da06dc4558077276a08e496b93b32ca23bf4144809b178a2ffc24a8a17165e3adc37182733312434c1ea907e813769b4afe86d50b5e102442c809b030665a204dda6d01360dda204cacd178e382c5f0423f9156123403b84dd08121e0411f81ab17fe1b3cd338bbb178a141c5ef4409af6e0f965ff8bbb165e0f94371840887cb126c5dd43978bfa56f203bc4e300ed0e0e5ca823f165d07d6367849f2a0a4f0c5b9973517de262c5f381f5142e4a044b6407780ee118c21d407780520f944558077013203c203bc3e507060e5c231826900ed0f9645983e509ba12342538976891b118c455848c8707118c1c1843b975609a40148c70870700a41f281af08c6137421d84a7095212341348b131a76336c62186dd0706040c7d3818303d207b41cb86951f726534c20448d97ee2ff45e28b952e7e2ffa21dc463087609a445580f0887713741f29a6d035e118c5fb8acb17fa285c5e286cf11562ffcad98b9527664ed411c998d0daa2f7c2d785dd0d310f9601485f508c60f942bd8b7887cb118c1f282691976118c1f282691a76336c0fc885b0c3d0f965dd85f508c62e545658bc5091a0a1421d84ab17fe526c4ea892d2d6a105c1f2443b978a12341cb843a8beb118c10c85f50052038e604826901c517d60148463072e1f941348cbb0bea2c4a3f2cacb0bea2eea3e1cc45084e2e5a3c0cbc517762cbc4988bfe8e635ad45ca8bff092e069c42493fd10891c7652c965e8dff09a407846e38d0e2fda21dc29b08751b663518495177d10ee1c1828522e610ecba8974f0d53468c8fb83711fd11a8e246849b178d01de5898b7b00ee310a34ccbfd30862f12345c2851709193663c8bab180e5174629407780ee0e0c0818e9f0c9a) (q (ReplayFast.packedGroup 6 0x52ac627420d90a606bc2078723081a111cc1b820c844b0894092812d1f2508967fa81331e1908860c9820d90fe19020fac01f01e104fe1cf82ec827335b4bae411d88422eaa081cbd5093e2e2206bc139202501be0378444801f22bc007409b8f72325200bc3cf20f9003e00782690135003e232800f17fa003c06b80170c022df49cc8189131a23b428f8c4881af005c00781031306035a081c0170742005c00780d700e2324c2158249083e128424b81af0c2a1a3c11b939f2ec25d640a087f52b5e59aa079d6a70925035e2138bfc802f119400b809b801e2ff200bc00f00e227cc457801709c2007c37e8251084e1284038809b08520474079409b89ba007c37e8251084e1284007807118ee035c3ef809b2d4e199433394a729c1035ecdf88050759005e007807113e622bc08184e3073a109c347842b094201c4ac58017027e12a200bc427085651040c98183073a1284347823f2bfa06bc4c8800f003e51b4d3683af00e2005c011978f10161fd44b380d70f42664411288570bf5040e21384e30d1e01c43ef842b077603e428940af80e215f2007c8ab001e16bc2139281131a4e2c417994517fd003e4398071001e02bc1348bb2815f02bc455800f044201c4081898305522eca081c4a1015e10a4d3688ab001e0884038810317062ed40fa8aba820702bc21488ab001e08842508071055269b40d7946d0d1e21cc106967f08ba040a057c00f044201c462780af29121f7c75f930332065a9c99093150c8a1a3c34680450dca670c5d98c8b084a0e8426e923709c642dc1608ea0884b1bf4128856d15d5088603880991765083657585ab191502be27084a1015e1374038800f189e2ecc10699c32392138c0388c4f337e42dc3fc836321b9083603881af0d1e09246c481ed0207060c2ab88ed131a6602057c071001e2ecc26e800f00e2313c37e81030a0e0944ce18aeb131a66fc83e90b711da2044159855721ae3a840c185db0fce02ba081c00f00e2313c271868f035e01c443981ed337e060c402855711da2634c448c9d15d61a142ed8c870b62322a007c87300e2003c239409b947603e2007ca3f09c601c408194890136003c1ce8429094221cc106845f09e61994333981d0b4a0ed4c04951d220213bc37287a10d46202c531420d894210a4038868f331e107409f958a8207138c081809b001e0e7421484a1115621cc03880f3041a6094d368e171d8a5d64bc78457089e5a2ca23981d2b720c4493384250e32606c3cc94de841b6094d36880b0fea2014aa482ef05ee0a2c04b80a31aae0f9410687b50d9e0884c4480cd0e2a5eac4c6885712b64e2ca0f887717d222c4ac040f381e60eb670b8ec52eb2115c227981d127103ce40587f5100a5ea417782f7051603ca081c4e30942003c21481af28da1a3ccc7809b34da0e740388103075a06bc34781ed032608fc1d78873359e5e3c01141038d1e562cafe81af132269b4439880b0fea5a0cbd48967358a054c35780f915961e84cc885c302063ee478281331f85026e271809a884b185437280ed3121026e04d800f073a10a425088ab10e601c4212811d88be12841ce811d0c1d117ea44845508ae113c25f981d0c86386493c8310823b01c4a4484a108520e74405956d2c2e1fd440297a9001200fc17a816f051607243d086e5023a0832212c61510e6109470b8ec52eb2115422b844f017a511cc0e831112721c64c0d81f324ce1b949f394de884b69b436788730f6a202c3fa88052f520bbc17b8289051603cc04b80a31aae083426295a904424f9c321867d311226349c58d11283e349a110d32f332205aa106da6d0c2a1b943e587c712ce4b2c2fa40f381e61e8422787a70392511cc0e87d930c6296a079da6d0c2a1b943e587c701e6259c965932f0b8e51b204dc4e30942003c21481af132251b41d7868f331e69b41ce88ab00e208fc0f6958b0326026c20e813faa3a1b94203844f0f41026e04d813b9d8a1094bac409b90161fd4bd48967004603e43d080c90186170c04d9ab5027e3c12007c4dd09c6117c1d084a100e2083443984a108be088409d83a100e2118c0078bab092e5d64cdf844f2ece204420393cb02d9118e40299bf1755088609d845f07421284455887300e2092420f82372eb206bcb6e868f2b16107ca1283af34da10e430a880b0fea2014aa4822113b6118c38a8857052a14e42078ba3175e2e6c5d28841300d118e0b5999d173622f429c4221a8da69b421c8a2512ce6674add885317365c24a1f413b89c6117c1d084a100e204ec106c7df26065a9c13c981d3342538209dc8ab041a117c11084a1074269b4038849727ce5b4c231866702765d6422780bd080e1c1499344639156117c1d086cf0956199433e94a70d3262240028805131a66fc9c584628957083422f822100e222ac250849727ce5f5c1d0813b2eb21a64227885313a104ee26288050c8666fc27a8c7910b204ea24bc4a1074201c476288e71016113c0b593cb080d083622f8221115601c40d7868f2dba107c0f6958b0306083211bc68f2b1606bc30a844f294e101c33895ae841b0e8443986cf00e208dc06695072ece083430f800511ea20144e699bf08c7507c63c423789420e840388ec511ce276c405844f02d622f4203422189420e8443980710dca1b54269800f89420e8430a800f0cc2) (ReplayFast.packedGroup 6 0x5bda37ac01d0cf6278411592ba86db095406bc0d70dea0f4c1b646f5a1be0f6483e45f18dea3f1c2f846f5a022404c1e390088daf094c06b80892ace0f641e990de81af035c80f45eb805201d436b8c5f18ba17ac62b46d7805201d436b8c5e8dc731a463046d985620af475646d780ea1404bd68c008dab0d648a246a386b2484a34dc6991bbe39441e78e308d331a64b4d8df48d330f1c1ea8e40893f03c424f468389c601c4341438380520e0a341c8e70135127e5fd849f17251a063408f9b079e3e12340c3c707aa3e32330ce272992367a213c42701e118fe997809a8c1b5aa4b5f95bb078e0f24306461f920a217a307c60f237e0f1c8d9460f87aa0f3c8d642a1986a25e2015c02b054228f2218c4dd08611836811831b1e35180638385fb063a0c8ca5445ff8d0242da2fac3d121bd16de2fa85fb079216dc81c45fba0823d9a2facf1f063a0c8c1e48f768bcf179c38345b18e0e171c1e485b08b5716ac2fa921107a249522fac5ab07ae0f2491745e78b8e0f2c9038fab063647622e3d1e11f160c6c8d845b19e3e40fa2d5d07320ae0f2c830457d81e22e4a2b6c7992ece07a22abc4e109c601c4bac809a8a8b0f5cb6144ff89fe0cac903832509fd14f61ea83d920c114e629c90228a5714ac88b4539a0620c8c78d452ba2c20c8c7ab45279baa37bc18e8dd88a47379c6f486c68a2b375c28a8d648a270c941959207079e4782283c4ff0a7a0f3c1938f7689ff3eac1938f82899b5124529978b099a3e6c1e78f4a89ef44c48ad83cb227d13d6b7196a889e745941948f5889df1f4404d44e78d0e108cb6c44d78f3a11ba106c267041a29a2133c4e309c201c404d826704c65d6426e84e104c6099440282ef0a7228a2269c63b0b39119e233809a844724f44a292e127a669bc11144bfa586021a255c01d04ce577a252c7db1b8a4f62188c26506220a4200ac015011612440f4442f885e027c9c18311849201c4217839b2d56027c24883112bd65fdc2c94491803a00442ff431185ea659417641fda936274ca1a849100e2026c1d381fc849b2eec5e2949b17fd034e12a92768043138423c401d897e2a9c50b84ab00522a7c06984ab00e2285c25f8aa7049a1cac3978021003a003c00f8a4d143e07dca6283c1155613fc25289fb2f3e1acc18844bf897e22b454f44bf942e12ac007801f0da2229c5268a1f155665fca2e85c90fb65ea2126c24d00ea285a126c24d097d12ae2558a16897f285c03a8a9f084e29aa255c07514d5125e0d389c886230c4489244938c565ab41e896c288f301c404d84e31d8911ce365868314a1118e88c912907a2409222fc4b9049642e219dc33b293d11766638cc309ee3312222c55f0f4a166a220c441090e332a220cc1f0912305a1fcc479074e132449e894512664f4c1fc8700885322a424584c8884b2174cb5409b8c1a2ecc03a8c81001e31f404d8c93003e302c0fb93f3192a01d44558c8081372ecc03a8c81003e109404d8c7e884b01d44538c8087f31a7434d844087771fc445a43adaa56140a1cac93d128a25849e9971886f333bc03a8be4861f214437c81af0d1e18544b742c1932a3322154c0751595083603a8a12833f01ac1fc418184ce582207cc20d030203e40cf82c1085a119c29187270e4a1c8c39082a88583067c0c08523041a1c9c39287230e420b04b5c82a9051602943c782f285531e4415442c188ce03e2154c9510745067e23280f98302067c6c4800f085601c430a868f035e536c35c86b50df21bd437d820d0e5a1c9c39082210dce149c187811b183603e406582a90c7e07bca20854509ae395421d8d8f024e35d2154c8530e4e1c9439181af032260dcb99419f8302148c39187250e421c9c3c889510c2a1a3c0d794db0e5a1be437d84bb02365c9c6c78dc3117506061bc82c1055208341d1802903020de416082a90d1e18540d7872d0e46119cc1b93570c82110ca6e85e704aa0fb4a46418186f20b04154820d0d1e18540d7872d10a61c9c3928221033e385420886fb0d6a1ae4147811b03020e8c0118343065e032a0cfc37905820aa410683a306f208343478615035e214c39387250e2e0884373846706860d1445184bb0df619ec295887f102e19040a98191033e4fea1bcc2c1055208344298723044206bc347842b075a135c1bc939f072a54da1d6c42b05820aa4106868f10a6139cd2b437989ae68d4a9b42c1841a214c39181af085a0a2c4c8840d0582135cd1a9440858308341c982c086074e6c9ab42c1885a214c0d7828b081a2644223846a85531b9c1068717044221fc440864102a606449fd88530e4e1c9440088130b02008c147985684d3214c391840f081a111cc1b4237980201d45c0420d8d1e18540d788530e4e1c9438b82210dce0834215842d092a08dca6d867b0a5621fc320815303224fec01185610e4e1c94373861510f2220405f86c71aae031c1a8846a846f21fc373820d085a125421582210c82261c0c881db11021d841ef82371b6236cc6a28dcf1c2e1d1c4304251866e573211bc7270e4a1dd414783f507de008c12882372e1a0de211bc6b90d6e0d44230846a841b214c3938725044206bc34786e70c2a08343bb8775051e0a2c3b786fb0df21254725887f0c8206440118881046e094605e80b91b1508de457823708ce12ec181423788d6))) (q (ReplayFast.packedGroup 6 0x7404d41118222026a254c317095126a6cb9809a80f701ec04d40e981d2026a4cfcfad013501c6038809a933b272c04d4999862e286a3e2c3170f89264618b8e28931f0c5ca084593862e164a20ec3170839263618b96b893070c5ca91480f901e026a10ac21501352396472809a83930c5c0e4497b862e64824bcc31730151f563ea809a92ef0c5cbca4973862e51c24b8cc3f013525be18b94bc92db0c5cb634967862e65924afc3172bf1257618b95e0912f0c5c44b495b862e53b238ac3170e29255618b96bc92a30c5c76e494f862e5d8a3f5c3170fd5250e18b98268c070c5c30147318e62026a4a0c317320524e618b931492670c5ccc84929b5a2026a262c3170989244618b8e8486e70c5c1b94055862e015247ac317346d23a618b932091c30c5c51a463d8c7a026a46fc3172b7122ce18b962691630c5c4cf48adb23a026a453d84d01352296c25809a8adb15b404d489f862e5cb244ac3172a1d224eb73809a91130c5cb51487b862e563a43bc3172d4d21d618b962890e30c5c9f34863862e4c22430c3171df1217e18b930090b70c5c97e4849862e4ba2423c3172659211618b92a4906b0c5c93c434b8696026a1a6c34d01350d061a0809a84e709cc04d4281862e0a021a2c34501350cf619e809a869f0d3c04d43498692026a19bc33701350cfe19f809a86870d0c04d43398672026a199c33301350c26184809a865f0cbc04d430b8616026a13dc31704f509f618b827c8fcf0c5c98143a3862e0e8a186c31706191f263e4809a87330e6404d43938726026a3e9c7d301351f6618b87d881f70c5c07d4313862e0c4a1a8c351013509d613a809a8f9b1f3404d446b862e11aa1c8c39101350396072809a81d703ac04d4307860e026a077c0ef01351f96a918f992d5e1b9405f47dfa40241241ec91208fa3055c98f413b80e204ec04d47b9800a421a307c60f2212445c1e5910a8f5f0c7c34046c99f0a0c7c89545138796422a0c0c18100e2026c1d084e32eb106060c0818309ba113c27185f08a0f144c2834479a11a02b20c0c4e3011601c404d83a108f24f9c364401d803a0602153c01d054d01ee00e807a8a4b007429240e9803a03a20fdc01d03f5189e00e86268dbf007436f410d803a04322f6c01d0bd91e4600e89de87bb00741ee478f803a3b1a00dc01d00351e2600e8a248f030074c94408d803a02323b5c01d11111cce00e93248e630074bfc472f803a2802396c01d2ccd1cae00e94f48be700742f9463d803a18f2393c01d0f211c1600e99388d570074a0e465b803a4dfa329c01d3261170e00e86528aff0074c6d456f803a4cda2b6c01d2fb113fe00e932689e30074bd744d1803a5baa263c01d1aad10be00e967688570074a5f441f803a50ea1f4c01d28650e6e00e93e884e300749654267803a26da124c01d0e65008e00e802281c7007430286e50c2a63ba045c08b01c668ec00788ab00ed038e045839b085d0256b6195e307965ab2045c095116615bc133801d0492131c04584dd07d1022e00e84c70dca1a843478605116622bc1d08095049255dc0b5808b083e10ac0ed93e104e2623429280e31aae5f4425584d108c1107e12484c72aee022c30283a102d61a84038809b083e4cbc00e80c30cb612aa263c4f11166131a278c4dd074213c427f841f849201c420f44ff849201c404d978f1d8a13fc77c895489e3137412483a100e251c434788af09e22554ad4864300e21edcb4144f180e222bc3db84f10afe49d42b6457f9156003c078456d803a1374347820d03225ebc45788b3012a038c26a801d0d1e0924a12820d0326355c45583a100e251c4ad4819112be22bc3db89db098a215440587f502a6288435586af0d62280c230852d0956170a27fc07101365e3c07d8ec489e302545d544c7812a15ba24ec65f0cda07c21b7c0711d8a026a1b0c01d0afd0c46435985881e713fcb60409581e6003c455809481e722ac03887050e5603cc05c95071df213744aa40f3803a03cc1d083610e0a1354038809b09e20a6c457872b049251c418887270e5a4534bd584ed07820614beb97b7041a15b4263849d1aae1e5c230874d0d625b0c0a9836e893b007427880f306c21c1426a872b05360c44393876d00e20e84457824928e25eac27683c10ed65f5cbdb820d098e05b46ab84dd08c2374424e86b114061a3c9bc472d93b66612188c0712fae0c42395c3a105360924302872d02da5d3c1d0872d0e0a0d8407984d509e25edc4a4801d041a22bc12484dd0e560fa441c472d89aa1cb2393c3a10e4d1cb614d83a106c213c4045870501420c4407997b70e4e1cb43cb874d0e551cb61d080f306c213c4045870506221c9cbdb88af2b3e1cae00e820d115e0e8412480710136137440283e92d860dbc8a6472789ba221a382c0f309e21c1231fc0710c7d0dbe213836e81e713c41d0829b049201c4079809a8e4b2ce465f456d902205644a444f1803a0d84bdb820d115e0e8414d824900e2112422784dd083e22ac00a849d09e2221c408856d02d605bc061865b287515b600e83e90ad913c6038829b13e1127641c842709e212741b7920a893b0a6c8a58e2302010dbe2d79a4d06de20bc24e8bbc8e0b01c404d824907424cba1b0c07106c11bfe0ca8199009664ca031c01d0ce619b40318d5725b6008a37ed28f274e) (q (ReplayFast.packedGroup 6 0x23c67598e9107b23baa472c9050d35005e86f8017218d22b640e96829153208cc1b40e1806601c448a862112a6235c07080750a0233e2448d0eb21ae0f54841488988a205fc1de485f80521c3241dc447097120c6418902f22b60f5c89f4831906241c41ea905e90630f4c1ec924a8fe7092c25c925b20ce0f648a447ab84e211823d2d017079a432a3aad1c525b24752395c85108211c360eb82528dc348641e7925e8da71b4c8a883d122591b4e1ec83cd24391b06828902b079e41a2328c65122b644c41e8902e8ca3194491483cd20e119ce102846e824b42f479d81251f85196e92d9149079e485a328c3cf07b24152291c6c70a4638e41e78e668c531af4caf84608c175ddc2ed86508c072f2c0828b8e8ab300a4602810518bd1366bd6850089970d141a78168891700a461b810519dd0cc67d783cd1f75088e1a1839f0662136400280bd1472088a23ec02915aa041457e442991c21c64128433588924cc2198c39f041a0d0c235845b12aa6ac43748005066a02f422a8449089e088c3e883312faa196c12881f310763654cf68dbe86630b341a1846b089e112422a80bd08b66ac437484350c060cc4208866d0ce607ca1d2d10520420f4487d43699d1a3ac2111c343000a17c4227894e839746ec92683231f29071e7d88fcd079a3fba082c1050872130423788a300ea2ffc0828439098211bc10c84bb06d21e1c23e94950852132cbce85c908260dec1d283c707960f24a2395f5303a21fc21c846b043200a4872906922a2397412a8253039607541a4867b038e05a208ec0750239086e1eb8628820b01d4082870c8347658c20641058346086c26081048437068c4ca807517fe2ff424588a932a2119a0d1c4c110e600a445a84c110e6116c10d839306d2068c21681af132a086403a820d095e61c4428987b0fea51b49b487db266a529c2bf83b504ea0d442b685588437121c1b4899500ea0474367821900ea10a4264893d1326088c970821b17fe61ec36945c7a5024ea4cbc436986d201d45dd41a38f0e090424381a28b031e943aa87d883471a1c0d184232bfd120e0c8802286d310543c3836900ea10a45ff43698f0e10540d38483043201d4b0084c90d0a24f4970990101fe2f7c9c686d286c3182cc5142e38afe09d417b427d8e6e1d941578782848b5714cb081231ef9090ecdc8b2308322ee2119c687165d08568fa917906ce46a2088c1f312b502de793920706463e0a02ed19f0b8e0c8c7bb404d84c61814026805d00e20e643e9899d042a03bc360824502d208cc12180b705c61e44088889d1169090e02e827c8467017449492f300ba0134302839901de05a410a823d05920b7c451833303ea01c45e88b2f08460da20a2cbb917aa2c8c4988bc080bb248c302805d0f9e01340a286c10dd23ce42cd855f11460a0438b87510fe623c20a2c7cf0c0a0e7c42f82790b3d0176302805d073e217c0a2823334725064516423380ba0e7c42f880d3165051602e839f10be181413181b5036220341b0405d809a1814131845b048629740b5816d00ba051205bc60504c6004400c80e70b020d840b486e5016d0516302804d0d82098c0a2823310be1cac516405d80ba1e220a2c60502d6039c0a246c1808a00fc0b4422d8ea220620a2ca5d045902de051931a809b0514374804d0fa6274402687d3028a16643ab8605016e0e7c4e9816e816f051402685990fa61d5c302899128e501360a286e9021e181405b804c8b1301d400f8d00816f098c22d81c51246090cb258360809b051437286e90dc21acc358810b021e098c0388399125201343ae931b004609f451b88ad045e22d413180b70c8d05162c4814504fb4bcc49441458b121b04005872b0402186c089860504c61bec42f827d0b3e111438b87510286051440c89cf08551cae3ab827d0fa51b06085810f0c0a098c0118789009a167c40686050b12098c08787890216008c026803f1252167c3e787f51392157c4e5816f048a090c11788b5111222822c4c10b021e181413185890d82008c02683608d83098c2c4839f0c0a1cac40c878d0ea21eac2af82490d861b0417182e1146e042c087800b050224a4472931b047a08bc05b80710d82228c418846713ce116493f81f50f5320ac3b8d1b524720d648f3472b8c0a1ea43ed8589073e042c08782630f561b0c4eb807104e61cac01189d90f1a1dd43f6877113ba5944046823d05ea104c21a84110c7a07d45e881f51056132449e93a317fe224442e82c093bb03bc03881130c0a11dc117802931aa22b40fa8bd117ee2fbc5ef85d113b7656c59749d98b1218143d487ab0d86275c13a82730d82098c30287a90492044c3f9810b021e008c451889d016f01c42378333016d275e089810f0c0a098c491859f06c223840a181b10e2e08d44e7c89d0fe51eae302899f1246166a3d4c10b021e1eac3d489ce93ab1fd445045898fa61d5c2c489d3807e0a024e6c01f19fd162608789cd02161f4c302839f0f9e27544e7858913a527563e98605073e1f3c2cc89d382de2746121845a939f1bec80c89c984c6008c3c489c8939b1f4c3ab860513960a023bdc7f50ef5272e36086b1008a2726026859c938f1cec2988763326926fe39d8535142126de0b58deb02d11f960338022862f0c5c3f247d1862e1f423dbc3170f6d026e18b96ca803b) (ReplayFast.packedGroup 6 0xa3406c849704e2077c0e7819f041a01ac2e083fb051e67bc41387308b8301c4219428d833e13bc106802900e2170414687488b8309c406c842d092e077c0eb81cf033e13bc0148071116a1be4b3a8dbd079e3732138c0d9033e13bc10680710b8210d41fd828b04e211ba2e0c071086e0362169c5c101b2125c01e81db05a6036424b81db007a17042658339069e238c4c383cf0fea264435383531ecd1a9e3b282b50e7a1a9c1ae890b12761e0c297835f2a6a3fc24c8d18306b2459a4c3c4cb11c6036424b85c1033e0ce41a787f5130e45b41ac919c930f0ad40ed803d0e7a261c38983531ee9261e3b2890b12760d743c1852f2a6a0d7c80348e3833e0ce41a287f511c60f3c8d5920906d645ea471d16f23c60dac8cf476183b6075c0b745c181b2125c2778339069e00a4038846f10161fd445a879d30e2217c21998d5086903660cf84cb0e7a0ce41a5834f068a5124340860f056a00c438980b512124c3c2e08121117201d406c45c1833e13bc106802900e217043b087498e624c5c45a45c1892e0d2c1a284cb0efa170417b803d05de0d3c0cf94490d021cf415a8713121624ec3c1852f2a9607340ee834b0d3613bc106802900e25d6c45a8777262e1cc22e0c345069e0d2c265819f28921a0419c860f0e7a0ad43898359121624ec3e984ef041a00a403888e310161fd445a93170e621d843c185c124d2489c1e592488b8304cc2eb8ade833f1fd42e08069092e20f4265877d0f9a13bc1a58345005201c4acf9683116a1be4433819f11821d2417b48c18df220e4319959f107a26eca808299039e23023a4c8ad2fe1067e2778295052627240cf805e8b830d2c265877d068a1d24177802900e213bc2e0849703060ce43fa88b508de61c43ce88f6929f14d42988ee48e930d1426584970efa13bc1a5802900e21d2417881db086a1fd4463c8b5115b61c423747498b8201a424b84ef00e21d223aac07108dd1d260c18987086e10cc0e7846f08224e6c23b85591262290403a8c008b83125c41e84cb0efa0ce41a58345053617044a788868b830ad414d84ef00e21d244e48efb0b821adc35c83f508c25c9c712474985362644abf44cb892e13bc19c834b068a01c43a4880509960a6c456883d0eaa26444638ee705623b624c8c4ef2b3e5d1a3aac75513923bea456c29b0fee22b41e7920f1c7a38ec47fcefb03be10da456c29b1cd648148a58e6d05663bec77f81dd086d132e40284cb115a0f3c1a29205067247541ac87f524d922b64028339068a477c8d783590fea48aa3fbc3c707aa48b2265c805092e1f4c19c834f068a3bcc26588ff078e477c8d788ad0fee0d6491548ffa3da48fc7ca91bb132249143fb924e915b48947c4921f1322477a034c4ef1159017e277820d00d2017c17b89c90eee502440e8730899720f43a48805092e13bc19c820d00e2132c3aa88ff00d601a41468731103a19ec4e4c633107123fe03883390e9220143aa883d11fe199433c83fb2ce923fe3a487cd09de264c47f89bb87ea56544ea499380e213bc48048ffab3e0a623aac6fb0df21adc35c975708c25c9c72b44cb89de132cacf829489971f34277883700be01943e98ef30e460a4c1fa880b0fa60ce41a7834509963fec2a891ff1efe47ecb198ed88e93201447f84970fa60ce41a78345005201c43aa91df1efe469c1e783c7006202d490291ed1de647ec3a485751326096c83589bb121214bc03a930f06f21a4c06e4993868a0d2c14d894f9292076ccdd475591fe125c3e9834b069e0d14038875523023d841e783c723324624779918f13220a6c4a481db086d1d5647f84970f9a1f4c19c829d129e26441a991af079e1d524c8c13300621d242ba825b1172242403a930f01bd253e19c834f1ede0dac3fa8fa491ff20141a287b511fe480c8ff48ff91fe202c8c948ff86720d4c1af91cb0fee474a471c8ff18bd22de03884ef08dd125e24b84ef067201c4014846f0f3a22d2416c06b2ce9125e40584968e1f371485c449789de01c424b846e89af04b40938e74848b04ac122413db2c204d409e449789de0d2c0148071092e094c2f8890130fe10d224bc4d709de01c424b81af107a00a4b418839103a22dc347971d2812104436cc4af1169125e1a580710e1e125c219886c86630cc47d944978e1e1f4c1a5834f068a01c421986d90142386c47184968db35afc0b4974f0db220b449846d985061b6438f470f86960d3c1a2802900e21c3c43689b7013e3552436c02904aa17c2387c29b09ae20f43e984ef06720d2c1a78345005201c4acf88390d1e1c3c12a9585053220143fa82f1014a6b146e295c08f4b1e94841470f805263544db81d3116a1be4593880521f91b4e2eb85cd185d135e03884ef12020ce426b834b0ab601c4277846f041a1f343e48071069613bc48083e90f021be41a28463204e1f4c1a7802904a609540f281d3024261c44058271100a10cc14d90fd0eee1de430a8d970e1e499c4a78f250e9222e403a810510d911ee0fa838084e31f343988271104d1106220847b2e55118e23186d320860f3c82646d3879a376a360c6d30d81253e71b83cd1b450c0e060965106060f0224bc559126201d46008c5118b2315c24c84968bd717ac498455b8ab65e0480f48f78ab224c403a8c0111ee3142498cb81020a2e7a48ac89d1b89))))) (q (q (q (ReplayFast.packedGroup 6 0xc40388029117201d426180df21a248742bb8809245108763a182b10e2624249878031024222e403a80df25ce43442bb8ff302a248a20fbc0ab078e0f54209902706860cdca24860f03ee08741ab8ff30286434210ecdab06ae3fca0fbc0ab006633b420983370c1e0d0ca2482b12e02409c3a18071078e0f5434c820d0ad607dc23788730dd24ca44d7890706ae096cb828ff324463b8402d858709a221e436341f7882615ac0198ced066e183c3cf834328920ac43a1843900071efc2d989af0006241c81a40ab878e0f54209869901565c040fb9449064e0c6491791b30676084ea1492f508ae4d320fbc3c707aa07dc26f90d083ef0f541e38413204e02acb8089111fe61a6422d846b10ca042467683212366220c05e84550f321eb41b987d10d8e160c91892231dc220cc91441c98dce25e2055c3c707aa104c0a080ab06564794084922e834f069c1ea83c71c85069e6fb83cb1bb90506340828e8213220402f845b09be04241ea83c721a1042626f8109079641ea084c4df2115032672983cf1bc102ae1928680807344ac01c805f01560324a249aaf064a02f47c240c980be44ac719869b0192183c3d789b30211032602f8e330d3650a4064887d0213116c26f90c68157017c05586c9039246b2055c0ab2256017c137826d242a1d1c813970110c2165c4c187d1122215ac90681211db63fbc0298533326d02ae02f912b1c661a6c8139449355e0c94a1489431f0a115c9a68860807348548958747204e4844084920d007215cc0a08711135e241c98592730d8a13e414d8edb0a6200f490780ab2e8a3cba0a0d21122565e2c190832b235a3e143d69701017a484c48887d11fde20cc76d4109a42244ac813804b02125e2c190832b235a3e1405e8a2f02b6431a084d0270096484490a912b0e8e1a6c1068071021251240d381f71f0a0cdc307879f252626ac4d792f9120e0d5c93997051fde000c76d80b902820c1402d963d087204642ca84d108de21e4a2241f78aee1c4c97f8710834f4844813804b02125124895829b053a0ad41598f2f241e3b6c3b78548821348548958747204e0d0c1978f850c1e00c42bb9329016a26bc4d88907261e49cc29480dd05363fbc09890c71db6075416140ab8ae600e438889af0212241c9858fef24e61b1427c829d1db614bc8ee805b029602aa084c9af1362241c98792730a520a747c2834323b901ae014807110e622d4038821300d6007c5e8406b90e601c408486cf18522f440fb83452f5a01ac5ae4109834e01c45dc8109193d084e439807108de069cc3d8ca4834f01c40d38bd1003e30a45079888834f069c4c592e100e22f4400f94b91851069e36787030b9201c43428ceb07be2f4400f8109034e30a467b80ff03ee4fcc95687f11a0d069e0848071003e30a40fb8e65194a069c10e8cf719f623e447d92e111da24b44c5851f135a060c5ae868f3112192c3428ceb259e1484678948b15fe515c9338c60821301c40848ca5003e30a40fb8e650932069ca5c821f19f6060c1098cf1259e6adc6754213a5c2262c47e8965300a1924a75410980e2007c0848c2880d7007c038846f005261c4c3987db077601ac28085ef19e604244f7406ba2e261c4257801f005201c430a868f14fa0c3c227806b04aa22ec2de8fb91f6e0d547df406b80e212bc18786150d1e29f41d798710fda45c43fc87db10a21be41a5806b22e2214425798710df2017c10683b7089e0d3c323406b8a36083403880cd069203942b68213083e01ac475894905e2258462d955118b10d3e3478615035e0d44452875d04ea190ca048761081d0d2e347861500be08344ce83dd12521b942848e15076e1e3a1a2c1f70da24dc219cd0c920fe0f3480a42d382c205541a842918726017c1a894a730190a2e6d88dc1078e36fa138d1f9208d017e03884ef116e08343e487cd00be24041f4987c833f1a3c0a993fb27bd03660db8a5e80e70f9c03982bf05724472039d13b056a479a034c3fd0c11017e0198447116d00ce402899300e20d141a5833909de03640cf803300d201cc24b87f504e220f402f959f115a0a62138c34506960ce406c806900661fd4138860f06b20a2a147cf4907963d5a145d1370796458a0e7c1d504b101ce37c86f71be63752034c19f01b20ce41a5807100e601a437d86f90d6e1ae4bab84612e4e3792039c033033e036419c834b041a186401a87310eea01ca034c19f092e13bc106802900e201a447f88b5262e1cc40e7828b086902ee2ba85de80d31fd427787cd2d0601a40cf8497005201c445a88c110cd00ce277802900e222d405d834506961f4c24b80d9069e3d1c4059121100a448c3fa9127006637646eb819f041a01c498b8731039e10d41458436839f073c0ef877681770d141a587d3092e03641a78f471016448440291230fea449c019819f0f9a13bc014807100d222d4aca88c1114100cea248ef3223e00cc2ba80ba851b06dc256841084e3442c88d87f50da9067e3fa80d906720d2c1a2819f04e2440c1a9911484e30d7c1ac90f6833f441c87c836b224d03661a5834500e2132c3be80d905a609c41788433033e13bc106802900e21d24265877d04e200a403884ef10a61dec3b988c684e3036424b84ef005201c413881cf03be0a3414782912e520a541fd83f50ef267bccd488b4851f) (q (ReplayFast.packedGroup 6 0x17c2076c07101164cbc2f880ed03290d86014849e86bf14dc4a7923c869f1bb484d83672ed10d2e002981486771f9c13d800b0cb100ee01d804303d10c9677a87f12a750186089823b251e080c0304097812e02342154319a74e29d49cd431797ba2fcca728bf8861b006424741038562040a182c7c30bed069604581a485d35edc31342d189ba6662167c02d137d0b0e1cf8360854f08f4153406d836a01b2132c20d085d096e132825a857f1f2440742b99f020d4215bc4c500bd0ad61f986548567022c942400d8012003400583ac84ef12244e041bd824204b403a81bc844b16a467541c197d6174c5ed418b817e2572096c1c11185049e1128f791fce049c8f54125824a04b478281331f7104b6096989682534d7485e8fc302523a9209ec13d04ee062c26b8e82856313042438489137909161c78ac0827b091409e42a58aba1f2c32942a38e6209243c98818853f3e3c77192352c6648ca116c757045909b600f8b9e84b702e403280228317062cae28276839338fc1e48da88133096c0e4841312be22cc43a882910fe602441c981b08b6071413684c50d423b04455809909426072136c41300121f042d8409988b600a403b829f08322df45978b7f0dba02644938b3284b7096c136875b0f6a072443a895f0b6e22bcc04426d90fe09b214fc029197e32ec5dd8a9116990a3e03a8415177509be4e68bd084db22cc004981b0f8107260e4825a843f1994cac41c989ba096c271895f0392087a12dc87f08b5087e2ff90da843b35c4b228e4c83bb197c52b41c9910a0724109841d1071072644281c903ba084cbf987b7103e20f4a22881d116600fc004800712be00a43fa84e3116a11c49f28257023e57a20c5d5c50315084e44284c50dca20e20eec88511d20a6c45980251246257cbf987b708b615ac3fa880b09ba65d486b90d521ba271c86c41c99246257c35986c303922214bf987b7101616720e4c1dd116600240e4895f0e0e136ca7041f7863a13cc1ad8f6a83bb257c0ee81cd005211ac129845529c10776359841d357d073e4de848918510736102846a83931154186415f879242d20a5c2df2b4504260e4896e81ef0c5cd5840839946007c5dc405b95fa007c560405180ea108c59740338062104c813803300a2016c04180f702aa41ea041c15f0106016c0288033006200a420990270d3213d4bf48109089241ec4998a652cb50426a14810908e1020e209803100a2020c813410990b621f2041c1d520f5016e018805b00620144041816120f5039e4ac86e2810701440188413204e41ec01481ce80a300c4028805b01060144209803101ce13dc7588033204e116c235886502961ba408483172d62237c2d0414b88266ac40a0813107d62b142bb880d2269020e028810900a200c483d815b074200cc22d96b1110600cc235845b10ca1a640e64051882600c407384f71d6200cc89c90270d32512402880832e02052cb56879902be116c23586e910ca0736224811188aa04420afc03109c641ea0a5c15f029621c20afc2bd0ad6165c8978745005a14cc27c8953119a3e8c7e587eb20f502ee10987988107104c27a97e9126605a2028c4130062039c27b8eb1289204d415e80332272409c34c80f7028213d4bf4942900a2020c89796230c6e22042c040838aea293c17b8ade80a350a401381350ad61f3c0e284570b0a44bc3a2853309f202ec4a985a7119a020cce9805126c63f2a07bc98335625abc70c80bd27ba129c4dc96ac81cf00c42098699204e00cc073881710165fa2073c20d01ee057c0ae849101ce1e6443896ad0297022c2b840e782be039c2c785830b221e24b568179108a1b1a07bc98335625abc70c858d094d016e26f907a8067104c01981410062104c19b860f068651241a990fb06ae0d547e5907b149244b2019c0310066104c066805b0c1e0d440a59133039a44dc01991352272104c8138399072603dc40b84f681ef1d8c39f85772e9626bc4d2836b01ee1dfc87d8eb10a5e69520e6c033019a016c4008350829700c4019841300b6183c066835102961ff489b414b86e20dac7e582d121f5016e0188033226a01c489c80290826409c197944900b644dc0a59133039a07dc462892103ba0484097907b039e3ac20fbc79b22721cfc81387bf0ed215ac2bb912f260a13da0eec38d05360a941b290fb33f23f2a0e6c413065e512403a8105084641ec40884f702662e54597823d1595052e01991350f361cfc03884e5134624ec4c289210f7a21cc0a584c3225a1124237414b857e0e34700836306be04847e5912d21f6661c117907a80b7104c1979449006244e401991350e7e1fe489982bf00b61ffc27b405b8aee04cc02d838d00ea037c46988d7134a23147b1405b923e24744d289851ec500c620981f7028202ac0198ced0e8601c41e383d5204e1a6401891e5065e183c3cf80b5043a3fcc02d8ee1056e3f24481890b25f22314cea929308724d8202dc3c707aa016c17482cf0fee0a8c8c2405b80b6052c01e83c707aa605cba481cd03ba14bc6559185053e11b48bf87f724461e2c2a4421d87aa0f1c0198ced006247941e383d5043a0ae440987f6843b1f8c1b89229100648c2018c0310e8601c4158871312124c3c10e825b1172087c03a92e71fe5096e014812f21a2073c770421f8e860ac43898909261e) (ReplayFast.packedGroup 6 0xfac06a407d837a04b455a85d900ea01f44d040558d2a15442aa866f00a9035656080d5179107fe33286750a9e534a02dc14d00b507f63578ea683971594210841518a5072600297690d120dc47e2418984da317a0c3c1f5179e67a45e44159841a00a4305814d0b861a4c245414db36a04de2ee994a8247187c4a840db80f22c02047c07915b1020603c8ae680a700a4d58845b08d609544c797b2805b28340e58707005a689409b402d819e023c3838a0d005a14d40a6815906461ce48b48953058a23344a0827b207a1c5c45e8fdd0246014c06d8189010105667ae82c504f627143f3414d819e023c01684eb0e6e283412e876500ae0564d6683df029a3da43cf836705fa3e3c42481c91f090536067808f055e1c1c191814d0fae205c8dc408f8e0e28340c38323011e46da0c3c707141a023c7c84159922624ec29a827c819f1c1c50691bd1f2e097c05a9a25011e04dc9208535004e13ac39d815924aa4c8c43a829b058a41848c5805703fa243c067894d030e13ea0fec0570eca097cd6683df05fe211c90881c987520eac45f4159811e490439d882902b2250413d87e720c216ac38b8007006e0cec4a583df121a6b3414a918a82b314d414d82c52316055e3b28785029b14d44d189a7129a232c59e80d51439041e45d80751119032e007802904b24e6c2f2810515620d14560407980f2032c0838465162d041e1548afe8197032c1548873020e003c22d806a820f2b2c57880cb003e08e203ccaf500f200a4445814d020e12340fe84250489053657a8079019607fca4c9a191579041e1088ab680f305342f480790196007c5654079829a01e456b885d019604140838ac0829b003c065c029111610ea01fc615019616bc01f40a58c2a186cc0f403f807e053405282db02ae653451c40a5829a0114052815902b600a4155825882b305347cc80a5093a053419f880d019618540ac839f2eca0d2c1d74159814a053419f8045101a032c24e8615075e151c1a5414d901a032c30a803f2636185435d86ad0b46347c40b86171af236042b98d7c8197203430a861b321e05640a680a50c2a00fc98d86190c3619ac336833d0196688c76883c1006a103c19182c51af2357447486211b09056630a803f263618640428511100d0536052814d1c9a38fc19e81c9079621d4737414d829a0564162832d006a0cf44a09323064610ba0acc6150c36643cd1286bb0d5a185401f931b029a168c19e80a503ba19ac336840d0c2a00fc98d88f502b2391c6b88d531b4239242bc8535031a2d820acc1590832088c10e8d6e84470f241f08d9a843b185401f931b1c6e354471d85790a6a2d820acc615007e4c6c0ac821d031a0f2446c8e36843b185401f931b1b46369c6a185790a6a32a20acc615007e4c6c6bc8d5d031a23620a6cf99067e011430a803f2636032c4598806819702940148279344a088c0ee84df22a9029605282d904f1029616c80a5067a4c8cd1289411272032c0ac814d0347186430d86690cd619b432f842f3446111c1e083ef006a35cc1b38d6882b3185401f931b0c32186c73083fb1ab6201c73483c107de14d470182af18c9053616c833d0fce0024cf5871906461f0401a40cb9282186430d93572ac20fec21783230069029643b8340811f248c19e403f807e1854aac892306921aec35689a8807f05641a6808507ba00fc04788b32186052c049c21d090e11b46ae83d71b09023e131815907ba00fc334865f2f221534199808f006a017c2c5802900e2021429786bf0d7a1aec30c861b0cd619b41f380a504fe1c5c24780930046032c0a681e1101211841e088bd03450536014805f068d023e35f86bb0c36023c0a680cb0045123e038848e814b01c405280a3091f09641a343dd8cbe19a42a987510a9e098c247805f06660f721f3c05f00e2186430d846f26ae21cc1f383fb085e1e7c3a044918c2a36846b88e4d1c42391c04480751385123e3ca8938890f08746d483d71cdd11b63da8329043a367c1eb8e2e885f35746c283d11add0fee6d48e6f07a238fa1f3ce631b460f4471b43dd8ff61e2cbb743b381ce10dc6d08e5107a238c21a6c6690cbe68942a988f506790d1e6b08dc91b8e15e41d941598cd2197c0ac83470aa505661a686690cbe5e442a6815935620d221d9c6151ac2371c6e68d93016a03821a6c5fd0d7619a4356865f0b3616742a7854d113e0d321d7c5af16b601d4595426589c609921d6cb2d0b9a2ca21cec93f17ca0354564414182821a047a5438d97fe007c69e426580e209943d388af0fb21d5c3a9838c871f44ac6ee8032871b01c40e284dd089e02ae00b828b0156144c019436386c62f5c2ee8ac486c7176c2eb8ac2849b4e8c126426589c20d8c132863e86c70994038887721860e7401f83630f4205bc4bb85f92ee90d8e45780712186002c3ab87b70fb207143d184a3040a4e6c1d94265ac2e22bc02f81c53562022c43884dd04ca113c36d902684cb585c07642078ea65a0caca934d0f6d03b603884e311ce081c04580ed09ba138c27080712ec25ffc06b8043032a05ec00b83cb0065081e076855709ba138c0388683356225542cc859701ae260cb5281531c3103b603888af038a155c26e880b09c6135427087532d0a20f441c959f04260adc13284610d86081c076836309a618321b1c6b912da))) (q (ReplayFast.packedGroup 6 0xe414b807d10261d343a587510e3600a405680fd04a60a0c00bc0170556422c1e381a7006503f60db81f52a7e214414e40ad830600e403a807d0e9e1d3438d8719041a1fe439381c51106228c0a980f103ea1c2cacd8c28807300e4180818300522fdc5e8829700fa204c3a7874d0ea21c6c38c820d0ff21c9c3c981c5044a2eac44188a302a60a4ca7c8be732ea10fca248387071624a41114039860201f45e88105172a06dc14b88130e9e1d343a587510e361c6410680510332423440887f90e4e1e4c0e280ad175621ccc9985e10cca03f47758eb3053a0f3c01c430180522fdc14b807d0e9e1d343a587510e361c6410688110ff21c9c41881c5044a174444185d711a22fba17fc02904a6035a14ed837268a529c15c429780fa204c3a687510e361c6410684dd052e0a7412f88110ff21c9c0e288a317a2097c08281af085a1c641068029044a2fdc5d58b9517fe0bfc111823d0fba1cbc9d7831508d62fbc3ea8cb917cd0bfe1c585dd0fbe075c85e425f805201d4137825f18510a7626e829c859b06dc395429789ba0a5c14ec793086d0a5e26e829300fa1d3c3a681530ff2220c0e2429386022fd210fc64527aa087c141d837089e4d1415c41c58052231a03ec07d09ba1e4c21940ab80e2138c05540c9819238ca0b8d27f013e054c1768101af260a6203ec8130ea21d3438d807d24ea51243a7874b0e6a1c6438b820d0ff21c9c3c9832d03960a4c0098171052e3cbc0e2810108860a0c0bc82cd04c225f42f5410183963cbc0bc800b2892060c014811308de22d4166897d345e17ac14e8101071e1c941c19a4d048a0f8c85642cd839600a423c828304c2094c00b4261805215ea089c9291106228c43c846704ba1bec0d2819914de4f5408986631335097625c824b2415071612e944908b611acaf181c52f160b3421c8449064e206c905913d228a0f8c27587670f360982149c7190e3649d419682ff0526116c26688832686054cb52429383961c6c93a81830e2e08341a393432d4a0cdc34784f102a664cc35886b308de118423b829305090d1e0e5871b24ea512438b802906a20d1c237834d11690d1e4418467068e054c1ba43479c32229a17fc7170e321c6c93a832d039600a41a3834b06e222d4441846706ea054c17f4375ad5e229a1b8c34706a25124451846f069b1124978920b06b63cba1a5c1cb068e51249a196a5066e129c3078a791b560a5c4f44347899a578cb8080bd145d0cb603884cd065a4d0cb5283418116129cd58432d80e200643e080ec80fb204c3a7874d0e961d4438d8719041a409c19683bf0782113c40887f90e4e1e4c0769027089e0ae40be801932be222422980290396578c23388b50df256343328341088607bc03e88f0868319943218675005224a437586c70ad201842e286d70286540cabc433f805209548a042859e5e23dc014833f12ea0a145208708850b0a145dc433f80ea0414345432dacf20efc813418980522ea40c493ad174d0c6e27097e485ff096400b42fd83de61b452f40e19ef25f1c8f8904523d247bc2bc80e085cf01d45f342db863a4442166d147064e4952155c3d507960e3a154c2a907ae0f248f242a9a09a0f2c821427f816e0f5c13bcf1f207107de37284a883a71c1c2f394a9063a412c2fd415782ae3e341e48f9a82af0f5c1e88f84806f026401b81571e3e0c74bee844706aa3e720e4c2e11271061e1f782c70675055e04c80371ee23c9c78e83d107ae3d9c383844702ae0cec1f781f682af0b1c0fb403786360ca401b40cf819e443415c8289274e45c40ab82b90c26137c22d814f15fe03fc01488171106061cc9f9a5d0b41055e15c917104ed033e15c84df08d500de8ec8037207e248c8e387451282259c8e88157019e0f2c8d8817b2ed201244919101033a07642539933356a022c22d41579246471c0a581571d9d00de49191c70e8a0f5c1e891bd2362052c767815712720cec8e883df07de00dc8b5894b0eca0abc486972482af0a6c17082c723a245ac09cc53502ad04ae7ba83211f55034e1d182d924ee0e8c16c802908b611ac43f88010576205c166825903ae034c32886f1088e0dd488640d388b621fc441802904b2075c0f293df074610b40e9826305b211ac432881701a607d411181cd02720b9c172837b039209fc1fb84472d623a3409581311e060f4478b427f8052034c0fa8223039a116c2358865221a545407f87e1030e15541b1848917f50726014825903ae07940e98413327e168435d85610392111ca46951507821f844119a26839308344c084610a0611dc13c405587460b9c16c82e504c6116c2358865082600a43e29ab10dd2200440b81c90df6073407b9899252a4e9c4ab843508ee111c3209a530ca2079413c85550cd2015213cc1f5044600a40e0805b275a2fec2e78bec83931f1412a9839039109b601482592a8210d2131c8a308b5030e00287b924ee0f6407b901a8173030c05c82b8818f031c96e425faf5a33fa122cb95047304145e8422380f22b3200fc01f00ea30a46528c0d2159087622790268423317c03a8ba8838b21947278e4d228621fc44192550a7a0f3c908844f02f61144506837302125a942539342822311242278110837b11dccd48c0c8167453c92e8f9f1de202cc7fe418180e20e841328099030104b60e2875481ab) (q (ReplayFast.packedGroup 6 0x2c412804900120cf4096871d120a4d5c44188a3035e1ca4276809d0d2a53442a785690cde1b1c10593d1044e07d409e418f804e02ac21b818f003e677c0058825000e4bcc0e4833d06925e4401c802910221fe40ff816902de0b7412988a1045622d472c8467081e1c720c7c02703920cf419980ab00520964062c43701ce4294cfd90b68113096416e8168804f00a405580270f2a02240e4827305c20b2c00f833d0692017c1999791116a21fc441846710221fe406281f5031e07c40fc828104b205a416e87a8850305bc1b541f980a22f420f8d86d03d24a7c2d2822f027b04f4111418f836e08340bd9101033a3bf415381530d1e088c4f181f1210a04f2062c0290156009c0e488b508ce1e5404482e10596007c062817b115244040d79948818b00a40558027039222d4233888310fe1e5404482e10596063c06293de826f05bc03a80f101b604dc9a0418f83920cf41a480290156009c4089791031e094c0b782e1116a119c3ca931b32ea0a0403a80f103f2331406d845d24f50a06014825302de2b2c226934100a2182c5e4418f805202acbc882e1004e072445a84670f2a0224165986d018b12ec2d24089803e222401382e10596072419e834906665e440558029116a21fc441887908ce20443fc933d077e0ef439480190112557c17e868f03d225a498d99750ad2171406284b904960954140802f80ea03c4017818f05390a061a5828120b648ec91986210d4903160fa81a5045e236c1a5829e8113119c1b8834c810f405403dd00f06aa4032031c5e5020a2bfa013c7f9004d015e45099a918c5009e77a82e1003e072419e805f06665e440558039041a228c3ca980908de0714223958d0cca19e442583e9010e49d40f7927f00ae022403a8b2f031a0a4a00fc1c9067a0d2419980ab0072083401480270c4a0124cef99db0596007c237971d116a20443fc87950f1a0e6c3ce81c5069a01ec99593731072606c433868f0c72064422586ab0546018c06287e50cf50a8e4db82552cd501ee199879d041a0e6c024833d00be4c5c151807b10d2662c0fe86c30ace067c230819d11360dd450a434d805249fc1a64375833e0764bc9811f2cd505de0fe8177010e286450a819c82ef676ccd684bf0331007e0e4846710f221fc013804933be0b2c01c8625067a017c19980ab041a00a400f9101033205dc3fc88a30f2a0dd493f83710972092c12990d286e307d41b84375b0461034043873286e349fc46d84b70ee10dae2268222869b094c85b90a506a6424a1a5c28f17a1007e0e4846710f221fc013804933be0b2c01c86250306017c19980ab0ff2228c3ca834b069a007c078434d81562f44055803903920ccc02f80270c4a0124cef82cb10fe21e423387f911461e541a588db051e0936264824d12790d2e0c1820d005206bc2039823081a11dc3998087331600bc5fb8293050f2f9ca7c8224805f01d407881f5148230a2013c0ab004e0b8421987f9038a02ac01382e1086e0a1c0e484670442228c017807501e207d412f829d985233f4663402f815600bc5e84281820a00a40b7823d17262e645c38ec3102900be013841305c20724055843708ce0a1c11088a3035200a45fb93ad0525009e01381c900be0a04096887f0b560ccc81d879f0692055c439833d2f2200e43fc834b05961dbc9798797023a14bc14e8741005e490a1a5c34b051e0474028982330d90d2e14e802f231a0dac92b4347914604b2013c0ab005209bc013432d83ea2f42013c1c9050204b443f8027015600a416841f983f20cb46129281256e5202196d7ad19f90c063208b5c85a3228c67f8bd11852526468342a984be1404078402f87a200ba14ec6a323b90a060e48333015600a423388b50f3a091e03f81bf80ea03760828b9480d700a45e7806b17a501fe0148cff00d6091a02bd03d005f41141ac9062804f0cf41a4805f06665e440ab85ab207602d43cf99d5122e246448d92f92616232498788c5005e015c7489065208a009c097929101ba41742b585770a86417a02bc05f0b560ccc81d879f0692055c05a833d2f220aa402b83cb2522414c97982cb2065015e74b8027025e03742b585770af23c8c2a1906e805f0ccc81d834902ae02d402f85ab067a5e44467802f05020aa41eb83c91dc2488c15e812f037e4bcc03f82cb00ae4612140c34902ae00bc02f85ab066640ec05a833d2f220a0474b91f1248604bc06e856b0aee150c7914281867a0f448ee920d25e60b2c1a987ee839302ac01c81c911ea116c23589670502238404c8881001209fca9785ab02ae0ca415489ea815700e403884dd115e138409688050156113c14b896711c209fe04c8707006e09fa14bc8af025a113c07642518a8a18aa055c80509c201c4055932b01321ca414b825101d90a5e0388099004102ae40284e109ba138c03880390156259c47085ab02ae0ca415482d082af055c79040ab89ba02aa03ec1a7019100e63a8874b0e9a204c03e8297007201c445784d5025a03b42279027099a60743cc9701017a2794517808b033103f61298016815b16e4296403980fa03f40d780ad007201d414b874f0e9a1d4401480d7053a095410788110ff220c40e288a32dfa03c461484d92f5a635a14ec07d007207d42598ef50ff266a207ec0ad007201d414b874d0ea200a413782fe815b) (ReplayFast.packedGroup 6 0x1dbc0f4980f04aa11dc11785c500b6047413c40a18156002401988811106204c034817b053e05f4472820d00521c9c027865703da027412a83ff291901a6472846b26ae1c8c394882309da013c1658069013a028495e97390a7e054cb57843f02270c541a840a1807a15241d8409da57e07b42a0973903a101a609e829e809f0bf434a829e804f220c4408033001202ac1068113027e053423588e51026204445180270e461ca441184ed0772027405086fb01b207d429f813d03e2152c03480eb009d01a606c846b041a05c407281fb00d2063a0f8c6fb0cf602c42a0856d06a205a402784aa827b0bf48e740a185fe0bf416e4027827e053445187f900122394055846b10f2220c0198039306e4d5c09e8019001605fc01380a1041e190403a81050f2e145c4948b950df606f43634027806605349ab817f0032004c004813f102260dc41880ab027a228c3fc881311ca11ac089812110f2220c44088730072083401482ff0df607d40f886c706ee39641a880ef037a1e5c124852f0cae009c5f78be7075a17340c68316837b1c843b696410ad105360898881006600240a6413f822622040198009027e0536233844f1026578a09fc11310f2220c4408033001202ac106846b11ca0e44c12814d027e0bfc09e86fb114607d40de81f10ada1cb4063c0c706a107c637d801902fe0ddc1a882d32e1d06f617683fd031f20ac8e1414d815600240898879110200cc01c881108d60e4404f82ed07fa1dbc106818f0416470c94f824908821fa40de4113910622040198009015600e408988a30f2a20444099825029a11ac0c781f10c824a7c220802f0489082ec128729077215b40b841f183f207d417f418fb04a08340bd9837027e15b4394809f02e3258c1a8414d841a119c2279099076a094415c8283087e1e240cf413f87224d14c1b8e1930320d42089c0ab023a039c45180a190f2220c4408033001202ac01c820d10221fe440980a108ce113c228909904a20ae47cc843f02a603e41b982490d6a1eca050c09d09da1e5ca69876f301e0cb425d409d91ca11ac0d7820f05fa50f427480a11152534404e835102d20b5cb85840e813b06bc10788a902f613a4235820d087e15b40c79878806700240558039041a00a409f888110fe220c43c869b00fa02740f884671026512415c9701017e20443fc88a302260534077817104165f4c50c825d055600cc08e80e7078e02848ad8ebb057a5c4a12ed4490c1e097425d84412415097681384e9211a39641a98f2e82e3072c0b8414d85725c04a249027041a49c4cc5814d041611ec12e420b8e6613fc20688270ede09220a6c20d0396039c39981af081a299c2054113827e228c3fc881110f2002443f869b00fa220c04e888110260ae405f81f1204e02ac01c820d00521e543c6811324e2662c12488270cea1ccc41f820b055600cc14783c701b605348ad420b88ce05c612e81f5096e0a9a089c78d0f2a04fc45187f910fe0274004888110260ae4b8081f108ce409c43c8883015600e410680ef030a082c12488270cca1cccc9981712d4a05e4089420b8572183c3948a19002e03bc34d807d017e5124521814305da082c07e81f503f20d5c1ac8ff6841701f434d90270416076411e829d13fe10142208359243509a60bc96a483e304fc43f8009013a22044098094813b002409f887f00fa1a6c43c8883015602740a0c11108d50276004813f10fe01f434d902710f2220c0558039041a119c142881103e2209c04e826904921ec418581410d8e607495481f5054d09a63c6876f080e0a9c0e581f504b902760f8882708ce409c10684b7061209243b78269061a608c04e802b05b90c2603e869b0f620c2425d41f188ce01f434d820d03e212dc39987b1096a0c263638229002d07c6332846700fa08340a08733054e07d40f842a78696236c9054141865e512419b814100fa1a6c813820d0f620c2c36381792552473c0fa84f1044620ac099865a850b228c09fc0ab00720834014846f08b622d43fc8ef5027e0c2422483e9114104fe055846f005222d43fc98711dea204422d805f1026002401c820d0f3a0ae419e958d08960a149958f51027e49fc12981ada14a42dc0acc35921b904fe41c8ef50df2116c106868f12fa056407280ef0ada005452181ad30f20a9c09f84ec82b320e4347846f041a21b419f81bf0c722bfc36380bf313e21bc0ac4015841a00542b6428588de1e748139701050a03f40ec801681fb00a407e42fd8d2a1a340cc4285a04e060c34d846f2b1a11dc3ce98710df20bf43ca81cb1dee0a1219ec89b07d21184361886885fb409c0c1931708de1e74c388ef50df2116c02f958d08ee0b843c6876f03960a12170c20d02ee0922128c2512bc50b7637f82fe859705f409e8a5f035e1bfa153c82d0cf50a8e22c82b8846308c403380ac853f00a412c80d6853b01f4b9784b903e1082e10697010be507c612e824b055600cc1e39150839300a412a8dcf1b620f546e0418f897611046f28e4507aa397209ed02714be03640d782fe813b06acc84402b836206ac8e7401d803a113c98b402791e240dc814802b20c1007e1e0927502fa083c17f4009804e4bcc00f81c92f2202ac01c802910221fe40ff800908ce111cac688b480135e44013803925e6072400f881103fe0d24cba818f33be)))) (q (q (ReplayFast.packedGroup 6 0xc5202cc20d0c361864d11976e805f0fb41f986950d761b0c05889f901720462013c02f003e00240558029100a204c03682550ab6024402c88b51dea009a02cc8a308ce0162048cec52f1e260a02cc44109765642013c00b00b202ac017802900da0954004801f0ab6077c40988050ff2009c01c820d08de116c45a81c50df210cc3ca878d003a0d4419e804305c101b6409881100b200bc00f800b001200a403681d703c2118c3288089026a11a2044c3691d1a3b841ec8e8e80db02ac02c8089005e07d411186fb102620143fc8811004e007c005800900720834abd855b03b6016c21987950f1a092442a8129017201b400399db3335022645194bb08dd01b601488b503ea220c43c822302520464a8c82312b224ce446d405b885a6a7423d4059805e009c00f800b001202ac01c820d00520c6c21b8259086a0b54175855b211a386440887f90f1a0714124888310f2228c02d81f52736088c094882b023256442b1805880b70454b35403389660b32017c027003e002c00480ab0072083401488110ff22014409802f0df23bd4451846f08b6071421984350f2a1e34d178249003a07f415f835133160cf4075819f0066194402d8075020a2e3436988dc80b7116c014806b1852172c26c848a8067077c0bb402f902620143fc8811004e007c0058009015600e401488b5110621e40178033086e094c175879502de156c0668183037e08945e88cff18521a14acc4033807202ac004800b003e009c40887f9100a204c01488b5110621e4017820d0066119c02d81db0ec2075c02180cd1f32288407d85ed037e01a60c18029009e4f741128bd119fe30a467b85d11255016e23384630c820df4027cbd104be33ea019c0ab00720024005801f004e20443fc8805102600a445a888310f200bc22084bb006500be106802903ea00bc3ca8727086e10cc32b93d1047a06843ee876128ee11ac07780ff17ee07d4014838d0bc62fbc5fa95c30b9a2f9a017c6fb041a00bc21b843505aa0bac3c68249009e0814256828d0cd607ca027c1b70df600a4235804f06a205a40b780890616089c208866b06ed013e23581f500520cdc0778a1910562fdc5f3826f00774b1c4ed402f841a08f439781ab275e00bc3cb97d308661f74235831506a203e401481f517ee11ac0d5823d275e1bec4b881bd17ce4b1c32882690a4500be11e820d085a0bac3c698d502da0924087802f08d60694100856c805f1bec106846734fa1124b5696c32ede662c1e8896f0c55009e00f800b001202ac01c820d005218643949317100a22d4441887910221fe440988270cca19d44208733086610d416a82eb0f2a009c017803b05d251fc03b81f500520a4c3658225071a54845f7403b88ce009c21a86710cca00ec0278761021215ac02d993306e61154225914c80b70aa4122404f897a1b0201dc43508661994014803b0e1a118c9ef81cf020a23cc3858fdb028603cc28397e9074a0f441f1959b177100ee014957902da63540c180ff019a00ec08288f3125e2f4201dc9bd0912126c607402f886a10cc235802f0972092c21a80338d82075cac8402f841a069411e82b300da05e42b698d4804f10d433a86710cf219940148027005e07d411188db17ee00cc0eb865106c617742ea883f17b100ce25b9590805f00a425c824b04aa5642013c467004e256c15c4027805203dcd5884630ca207ac41f825500b607d41c48222803f02ac014932b10fe207423788b50ff24f9400cc45b048d002e019800b10424caa005c033001202ac01c820d00520064237881308b622d4229844f088e017c40887f90df20d44c3888a132be199433c884b109e0fa4be0927510d207f42af85670026002c9af851901ea0a64013961d03fe007c10788ef1a71009e10682ed013e025c17f4019806600240558881110621e4013995f11120064017817b267a119c22787f91026578c15c81cb24fe10fc021809f02a622c41b9825b1b1500be4408033001200bc233844f10260942017c0190066009c00480ab114600ec0fa824b05fe1904017403b91120d2c46d91c3107606941268144803300cc013888932be21e44418009015600e4089803b267a0ef41df8a5f053e190400587231046013c28b88111026228c418801900d207d4111834b012204d447881e301ad024688d8fc1208901a6014836c8033002c00c802903da19ec50a82551e7216e40fa80f504460d2c093404f853e013c04e403b815600240898879110201a4019402790f2220401980090156009c089803b00d3119c227881304a203dc15c403b80d21e54034800911ca02ac2358027022621e444188810066083401480a10e520ee440888131146024406380230076096412a822103ea0c541a880e9087e20c41b18bf6818f02fc06341138df6072201dc091041a00ec011822102260a7ca89807503ea224406d811526b9024614482ed012236bc14f4113800e08840fc829f2a264d14140403b88d604f401d8199053d00ee01d8112827b08340ce802312d60a7a050c06900122394055846b004e00cc01c983726ae0a7c3208019001605fc28b80d710f2220c4408009015600e410697390d8e20443c68249102611143d880f506a101a60138883110200cc00480ab007200a440887f91026228c034817b07720a7c418864101421e5ca6984430eda) (q (ReplayFast.packedGroup 6 0x24c411c80bc818701d402740bd805223742f785c71711018e300802d03a60f2c19480b6800f22bc23580cd0186001c440888310fe018c049803f1b59024e35d86150a2a248c2d180850126068c1948661032e389a031c0cd000e22040318005017a3b1406ac83501b5017601b80b700ba0f4413b40bd81b2113c43c888310fe02f2031c0d9089e21e4441887f00c602f605e811080c7036403180c310f2220c0888db1073e2502068c57305b64b42066c8af08d6220c43c8007018600140668dad1b620442066c0070852001205ecdbf1b2a0f446e74069a18e17d48094063800e21fc0318069000a02f44c1895d0ab501a603180c3000e21e444180052666113c7668db110b6187a031c007115e2204441887f00d203341d182c505b26894491837b000a4ccc06f96fd02ae07a403187b10b460fac0148ab3155e0354239839c80c707a4014886308d61124203895700c611d4068824281bf20d400280db812e1f02066c8af0186001c43c8883000a36b46d8814080d3220476280cd10fe220c43c8881000e030c034883501b235846b1895a81b3001400340cd90fe220c43c8881000e030c03480cd000a20d41948dbb1b72256a066c8811d8901a60348ec50652001499986f3218a0f4485a406980d200149998f431e660f4478c40699eae359c28a88431e360f440348f488187001c19088af110211ac066800706422204bb480c3115e11ac43c888310fe09ac2ad8f990222373c1e78dbe819b113cbb440c3915e11ac003832b04d614ea058c45108d502b605680b1245e0f3483940b187b20f3c82b40ada2c240c41e89134815766b40a98c96800f001c457888110f2220c43f90f31b96372484383d9079e406c86780ab24ee02fc21f802310c211ac31898f8815722bc227846a804710fc0a99344802305ec1068ec52f1e5d640218023089e0042003c881110621fc0048923000e43b487380ab21b60b6416f82c721823aa484d837f059d02ae879892307ae0f2c80d90cf009205ec0b940a18b3e027e2dd8818812f38644c696ae800f22bc4408009012e001c87640978136568c09083a321823cfc0978ea8800f027404d8941110221fc0048007089e0cec223809707de0d3a04bc02d00db086c8794007910221fcad1894100da248c04b853504f61cd438b87e7004a001c14a8a1121350276457846a812f498483683d1244101b67808e9507a23b7a034c44f10b6048a02cc8af17821f3c23581050732267c0778b87009a0a8a02bcbb7178e281459040398326120a017d31101bd009e295812b063e0cac8ec401fa1ba0d64852401384e2479a008c01100264d64189401995fe108c55a400ba23e454c18e910e801302ac0058027005e00241f69501088e222409688a3034a20ea004c02f102620144088027003e002c00480ab003204b44418879114600e421a8889034a015a01cc90508d600e402c86fb018e116430f831480c324d421e4059848a11ac19b812d00ea03c402789b5068a2d743b0864080af015c096403987de0fc409682b90072015e2208047048a01d40788c2900ea0d1452081830601011e0df804e807311ac07580ef041a00a403081f5085620ac169823d0286099cbe58bd117ee00ec5f34019805e204c40287f9004e007c0058009015600e4229844f057200640e299a92132220c233914d008e016402b93a702864e6a02bc10304be015a02cc3ef00b259f410f868d03090166320819f03ae25ca02bc2b1323e30a2023d9a9041a15accc582490f1a10dcd3e80f902060d8415884d91851006640280091026009c22782b9019a114c017801f001602ac01c820d005210cc21a995f0f2a69f400c88b51106119c8a6810306c20ac4150825f0d0a011c320868f2cd2067c2f68068808f073cb988ca0803300bc00580ab086a69f44518018805f204c40287f9004e00240558039041a00a402c86fb00da00bc77a99a900ae2284caf8889089e255c425884f07d25f040fe82b901721e3cb6b402f80da01640178813100a1fe44088027003e002c00480ab007200a445a81f5110621e404b8467089e11444ab82b910f61f14d5880472a12494a04bc6fb120a036404b809d09da10dcb0e81e5060502761f783df08d6024401482eb085a0964104882b21c2425483f90e31d461cfc49b409781b2241437d8433086a22241df83bd0f1a27e411a8823002602b4d13406d804e002c05583ed088e16fc0964059902620143fc8811004e007c0058009015600a412a8059086610d4175809700da111c1a3883a80db01b477a958d00ad025e15a957880db00a412a8063041222d443c806d08ce113c70b80c280db4cf422f824b0fe604d47514059805202ac12a802f102620143fc8811004e002c0048039038a0fc41f783ed1106228c02c975908ce11043874059812200a412a844f08d6241419b966b0172016437b993f00da0baca29961c8123088c03a80da80db00a412a93410a3a01b403a869301e101b61b1884d11b9016601482552e2204dc11186032682174c2ea8bdc805f204c40287f9004e002c00480ab00721e543c58437086606bc34a81c507de0fcc441887911460164a68802f0052095432e402f8f2a10cc1f98437035e1a54a6881f50f2a10cc21b86fb07e61a5405883ed005e1b1c228820300da04641c0882b0d5101b610184510786) (ReplayFast.packedGroup 6 0x1b3438187010b92173433e868707ca4e3c5b8400180a20d44135802d07be01d40148259012200bc024908d008a0a6c1c284cf216e42fc95890a12182251416382df016a4f4c8478e9f32f666cc000827c808b10dc053844c805f403c78c9013025e10dc16f8e8a805b01d4cdc8485005a00bc5df885d1fda2c7a017c075074e00bc1ed89251661003600388af1102220c43f810500ea119c10682c117fe2e540d5800d17ea054c24a875d008a02442128bbb01f2173c5f7993f021a067a022c68f0ed608f4be284b6801b01d45ff82c131fe041403a8b95023a0034048823d009a0b0c1434037914601140038467115e341c66480f103ea526461440239102001c1a888af004600dc7088045915e2f4201bc037031a090201bc075165e21fc441800708ce060c4ca88af1146041403a802917ea2fdc5ff8b95323611fc9ee804d32b608942ee8090806b01d40038467165e2f14457807504862eec03a802917ee00be34383f8805b01d40148057178500ae03a84251775008e0c1887f0c82002c457887f03061904027807500522fdc01188af000e228c233887f030619040278075090a0a3c9d6402390fe060c32088af009e001c451887f0306190423388af005201d4011802b00162fdc03a9281132e251c9e48baa805721fc45781830c820a4c440800706a221fc457846703061904451802325e60244494810500ea083401482c117ee2ffc5ca8be70cfe1b2c42e847f27a21cbc96395f317de178c3084027805e1c42011c10500ea10b4149800d01224a7c5ca400d80ea00a41608bf717fe19fc365847f16e9002e4578292800f00ac0138007115e220443c888310fe11ac01680350572008c00584930086217c0eb87eb032a4e9ca80928e801721fc4418879110222bc013802b0012001c016803500465b0c15c846b0162111c022862b07b2011c320803703c20f6415c80290016188400682550bde057408285510d4a33e467384d90bae03448ab400d83ca104c01489f9047a03fc43d826300a66ac4048800d03ea51143528bf303822fac1ca97e0808f00ac013887f110200d400382b9110621e4457802d004611ac014825304b2050c05e404583ae4d12011d6c30572094404a95e30162008c1ea80378a4e0dca01ac8af0056009c003888110f2220c43f8009124600d402480ab006e011c02a81d700890156235910102f61184447803e808f00a442f8253008b2634c88803f80c6179a01bc0350b261c5c43f8883124622bc2358049012e02ac4a080091102001c013802b005a21e4014898310c2008c0ae8155288a166c230803f0aa21ad442f825305ea26340ec8403020100d6491800910fe220c44088af000e009c015802d10f200d401b803f808a1bec05f897b009a257201bc8af10fe5bf40234035924611ac02e803704fe111c05b814b030e0854377873f064646948b291a71d920abc09c402d88d600d4016826b010a00fc01b80931c5500fe04286190cbe11ac014809b008a1fac01f831d07f6111ccaf860704aa528c129403f808a1fac04d80850c32197c23580291b3e38bc1eb83d11c42387c0a580c132be181cc368252805b00d415c96c31f3218ac1ec8ded063a375a015c027115e220443f802b08d6113c0168f99010a141c28a402d915e001c0158879110621fc06a846b089e044437d885f00f900ae015889700564ccc13580271102220c43f802d007e024c1fd403f805621fc49196fd115e21e444180470df60442016c4290057009c457888110f2220c43f846b089e118c05683271b2e3664088402780aa001c457888110f2220c43f800908d60224015803f005a009c0a7823d274e49fa013c00910fe2204457800700aa0224015888310f200fc0139a25005a0734235802904b20e8c4c682c500ca12c425681f5069501960d58461322207bc2d2828f009d009e01681cd08d600a401383d505560f5c223853902f6596c04e83a300ca0bcc0678628813b053c11e823b0cce1bfa032c6fb04b20e8c4ab81ab03b20bcc03280cf2ce900fe0e686fb08d600a40ad9ab104b20e8c07b803f2cf2255c38a82f303ba51144fa403f807e062a015c8af0112073437d846b00aa21e4441887f005600fc088402b8892113c37d869b204e07cc431823b0cce00aa044c8af08d60154003888110f2220c43f8009005209540ad8089018600b422780c90d360272064c02904aa056c4cc802c818703240448007115e00a412a816102b6058c02a888110fe002406180d312460332069c02707aa0aac1eb853902f6067402580cd8aa217ac210804e81870224457846b00aa21fc22789990d3622bc2358879110621fc06140c9801221fc4418879110222bc02a846b0052001c12a816302b6053c044861504a6107404e864102a6012c0c8820d023a228c400885701865dcc15d40c3889e069c088409d805a113c06481108113001c4578029073e095202ac007115e21fc014805510be094c320804680ab001c061823d115e0734440887910fe20040449ab100aa1f14a84833526c627e2044c007018608f445788a30122205c23581d70df6027417282d9110221e4441887f01a6113c08880890ca204c421740c3915e11ac00388af005209640a780bda74e10d204ec007115e0e8c0a7809d017a08f49d38430817b001c457887f00521c3412986410186))) (q (ReplayFast.packedGroup 6 0x94000812d002a001c21b80291c12002422d84350632081413693a70216043c31e879d1dea54ec3f6802717ce00040968015000e10d49d380ff1dea54ec3ed832513de2fba013c9290a16143441c801c804b00044804015800200a445a80070002002400a927f01ce06dc259820d005204b422d8e09063251b41714015800e00040148015025a3824258939b2cae35fc10b90d3216e0d6c8494015800219cc00a8007041a0024014812d08b6096470484b100be00bc01388190fda1fa444c80252a2a0524085802d05ea085c148827304ea15bca65402d825a12c4a8a93b906220ab413040139032185401680130c5a18bc050402d8c2a0e5c2a886350b75009610684b1005209640178ef50cce19dc11581b7036205a4b469653004a1bf43ce83330e3e071c1ae96be804b594c30a86fb041a5a04321802d0d5e010419986f4802b001c000820d001200a401182050962005401a845b04b200bc0138024806b00a4000800703f200c68ed85892f6a28ca017c14301ca03ac3c840278ffe054469c40259072116c0cc80291c1200b402f84b110d6081401295150292009a016c05f204e00ae2278350804f206409086fb009a2984aac8d531c920d7c24840258052382422d805f033212c44358205107208ac0db81692d1a009402683332ab20384a888027231a0d747fc4027b4821204392402580be08741694015804612c443582050df6001c000820d28424e6cb2b8d7f2ca219b40da927f0fe21fd440087ff002a10ac22d820d005215b43488a60802b599408c9625002a3cd485b813321ad008e000812c802b20e455a92df2f0e2c42009c899310500362848928800f001c000845b00ea01fa005c05f0002002401483bb1125001e0038105172a00a45fb81ab0002116c0968007041a002401488b5284268bc258895700160714192987322e24bec00686150d1e0c3c53e844f076e019c99d857f2cca141445285512cb6190a006c12d0052002c8b89873064a68bc41c8bfd08d22fbc14983850baa20bc900400b851e2eec0058c8d0525002e5fe86cf345e11a45dd86fb041a12041c293ab341e2f9c34282fb0449001e000845b00d5000601b800b0002001c1c9811c8017228c006800106f622bc43f80910f0e133c4a293d3250265eccd9800b05ce4f74112400d800e0e64000c00d115e2f44000800d01b900064518029071a001c45188af08ce000417c800d0026005401582c0802b12140148bc101062f541d380612935004e0038001066621fc0098023002a0f141fa8016802b00040db8013000e119c0118d13066622bc43f8009002a0a6c4a4888707da10dc10681db03ce118c292805a802b0004009800708ce008c22c88a3001a0ccc4578879110621fc0048015175610b4177401588ee00a40128b9f04222ebc5ce80151639009637d82ef05e20fb42ad803d0336593a011c00708ce0004009845908ee228c37d800d066e0ccc457888110f2220c43f8873001200a416b82290d8e5e94334890511ca104c1fa8023031210b41788bd104b2066405197370f0e04841fd842f0076009a011c87f000e119c000833311ca241430d88af00120a6c4a4965b03c20eca009c8a3001a001c23388af0026008c012882b0536001c0008333115e21fc0048073008a10da012c01310fe220c43c8881115e001c23380010666003445181b7005e089c101882b252e009488e8fcf06ca453a012c013000e220c43c84670002008c01688a3115e0034415887f06661bec44081b7005e1b0c10183150c3e1b04b2d9297044e0cdc4398009005200c4370920b0e7a0114ce099ad0242009402580b329d21d8c48588c5127626243c192590a6a3bba017c6fb047602e44158459062a1b1c30f8e351cb60f3c6f1402d8df6186c10081c280471bec00380010666119c4408879110621fc01188e51dfa031c10083768047004c006800700020ccc45780090052008c01782588047004c0db800700020ccc457820d001208f421b808d05e1004e0db88a30df6003400380010666119c4578879110621fc79482350d8620ac18a861f2b210036457802900ea2734003846700ea008a000c001001a004c0038467004722bc01482d11991004e4578029139900364578bd10003000403a8013114600345ff88af000e119c451802904b20d240d4800708ce01d45e2878700ea21fc597801590ba108c32784e7099267b434e8696801b00040038013006a03bc45180750692119c457888110f2220c43f8009005201440df800d02aa0b9c0d484c9128a4f4c0168bf6801b03bc07580e5041a00340ca856d002a10dc06b40158e5a25fa009c8a300ea2ffc03a800708ce2f143c38075000e00041a48467115e220443c888310fe002423f885d005606fc00a8091004600bc022801307fa0e14a24401380ea00bc022807317560bdc0ea8385002501160eb83f507de1b02017d0fd175625240f0888680470d241c290b92af643341fe84a4802b01d41a4820d047a039407580ef0b6a10ac00a842d07ea003420f8949174632e45d2400d8df6186c006401581de08f437d834911ca0054006c20114ba051c04f4001805200dc03a8bf7114600dc0118881000e0d4423388af110600240068051000200bc03a823300a20b9c3668701132e251c0d484c8805f041403a804d00b22c6c3278b98805b) (q (ReplayFast.packedGroup 6 0x84c15b981b306618cc40582a511aa049200ac0030002001c0c18023003200a427084e309ba15f400a8615011600340768457089e01c400b828b0276084cc0d895a801b000c00384d509c601c400080290b261c6c00e800d24ea003c455857c803b59440579100801b000c27080710132248c0038183000200a400680190afa00541a0800f03062ccc6098e0f172900664558002801b001c0018071248e138404c802309ba002401f845708aa003445580070092491c00184e100e20264491818309c60004014857d002a4f74253959d0b5a4234c59808f0152045c2004015805216bc18284270cfe634c42c8b98801b000c27084e309ba001c03892470132000462480130f7630e2005c0390d1e08fa003c00309ba138c27080710002001c3fa800b0132585c00f93330d3e06b41eb900f005a4032005c0d72d0a17c2003c00309ba138c2708071000e0a5c2f840078132007c99980050015000e0148007001a094c000845b0005002e0369788800700640058003003a0ccc00a8025010e00ac0ba90c4805700ac1eb824f21a500ae86290b306aa4392012c00b0032005400f800306660074012802f07ae42dc852802b113a0562017c00b0032005400f800306660074807900d00562274016c359203900ae223800d097500960058019002a007c22380030666007400690c5216612ec44e835921e9007e034801f203e0f24868401f87960f5c808401580060ccc00c800b003a001c0008025004660240158015113a12bc93f801e802b0004006802d0046567c0018a5530120094199834904e609d402f8019000e083400480312b1a56ac3ff927f002900ae807815f216d0066000801908b6017a00cc00108b600740168003058e0ccc00c8007086a000c01682c7003a00041068009005222d440c8851113a1fb4096802b213200cc323402b841a02643ad980904e60ccc20881b90061002e0018007082e000401488b50016000c0178875069239e4923801d000e00040968199087200ac31d90c121423cc494e90ba80331ffc311400b800600bc43a8349000e00b400e800d0592002c09084012bae4402005c001005222d400580030002006443397f2803300b400182c9058e21d41a48e79003a003400387ff0fe205bc08d8019214a42dc1ab8fbc801700b400182c71cf200740068035006e12ec005889d035900de00080290db1002e00188751cf200b416380350692001c052800d09761be401680070002006441c800b058618cc2014035803a003400384bd113a00d2018c4c70f5500be00180010062000409680030002116c0168275005e0b1c0248007335a00dc0008029224a22d201bc01d000e00041068029116a1e042578035a4fe06b2018c45b066500be001802f0062001c0168001041a00a445a8435262e15fc019c45b04e900c60008029116a000c0008471066600b413a801d041a1e04311402f803a0004019845b004a04b4015c00306660124003886b335a245423040278066004c19485ff1e660f2c7a14013a19e43cc1e590da8007000c0c18013005a0074006800700020024013802f24fe00c401594f08063567cc06402f8006002400e802d004e0bdc01e8001005222d4009800710a200bc09694a70366594a017c05f06a24d1409699ad095e4492013c001005222d40018013003a00340038435004621ac257987b30e6423470c811f004e4d0c9a283370835009e01781250061000e009801d001a001c0008029025a000c19b844f060e17c445a843530f661cc017811b0662049408385e4800700040968035002600740038029000617c445a8435095e0ce401383cd00f5009e85a83552145000e000812d00be111c01d8003203601048574003800204b421c8447007600b414d80370006009c410883710721d6430e84fd2151000e3a1879f000500ee00e8007201e428485c83d3216e10d41f78367211d00de000812d088e011401d8036808b0004096844700820d5480a4041800e0f4c1a98355212a059c869403b8002009c41088370ffe1d648558573215100de0008007006e40341e981c5086a429201bc35506b2438a01ac01d20f200d40118447089e41fc1aa9076806b004c00e800d000e000401488b5025a17c421a9079005212bcc3d987306721e941aa9077066e0c1c7958133005e00c6065847c805f05bcb90816a805b004c017801d001a001c004802904a600b401899be8057017c17f80fd268a00aa019d0c52b4242da018c333018900be0038436805b1564498802d046d007600e8013000e0e4c21b4027a1660f64806401d80260e4c013801c805b04141a28b34804f001c073401d80260cbc1a1805f001a001c00080090052205c1cc8257002b436c014812d04a610e479a90d9214a435c39b80b50aee16ca009c00108b50036000845b00be04b410280150df6001c10680090052009477a8e09096210dc21a826d2a7606dcaa08319274e61cc3f6802f0216043c31e80330f3a0b1c00686df004e004c41c81990062298432880ad005a10bc2bb83788027017c00480130a1e0072016c001025a00942588205002a001c1368435274e043c0db843700523824004845b0632042c31e879d0df63bd4a9d9873041a55040178033058e003401686de801b1fb477a805f000204b4004861b325a0664009801d0ebe003431b85ba805b) (ReplayFast.packedGroup 4 0x6800309ba135427184e100e2000401488ab0012248c04c8007248e002c00289833562386425396ae800b01c42c981830432022c9a288710332004c30281f7000a08b433e981d00ee102444a959b0d9e05b40378b2e80170264a709333004d00260058003001a086407688ab09ba135427184e100e200041068009000e0044cdf80210276005c02187990c0a20e409680e310325c543ed82ef080e1932005c003001a086407680010012138427184dd1156099440587c72852003c0968457089e022c3e58071041a001c00b99bf051620f441c86390c66567c9608207288a006c46a800b024a0202007c003101603b445584dd09c613840008007025a113c0cc8615001e0a2c05d400f80e224cc0b5812500f22c62006c00309ba135427184e1000200240148007004600340079651015e4e6cb29934305ee22ac0fa801510160a040b2857a802b0004001800d001e001c26a80af09c659449a184e106dd003e00188ab0006008c01484e109c613742be8015001a03b422a844f000e00040048019001e42340dd81990c2a083400b99bf05163bb4acf98330c7218cc0c0867b0e0a323c29640198006008c01484e109c613742be800f000e00540cc86151c3200340768455089e01c4000820d1306023c00b828b0276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41026 : (runProg 6 (evenMask 217) (s41026,get4 s41026 0) p41026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s41026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u120 Z2875 120) 128),Z7160,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R Z4126 u78 78),Z7676,(R u109 Z657 109)⟩,⟨Z1400,Z5198,Z1400,Z1400⟩,⟨(R u120 Z2089 120),Z6372,(R u120 Z2089 120),(R u120 Z2089 120)⟩⟩,⟨⟨Z163,(R u128 (R u94 Z3199 94) 128),(R Z7300 u16 16),Z163⟩,⟨(R Z934 u90 90),Z4628,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u23 Z1577 23),(R (R Z5470 u60 60) u124 124),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u43 Z2244 43),Z6734,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z304,Z3467,Z7406,Z304⟩,⟨(R u23 Z1056 23),Z4867,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1769,Z5781,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),Z6879,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z455,Z3735,Z7517,Z455⟩,⟨(R u23 Z1206 23),(R Z5057 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1970,Z6086,Z1970,Z1970⟩,⟨(R (R Z2650 u56 56) u60 60),Z6978,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2928 113),Z7188,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4266,Z7714,(R Z748 u16 16)⟩,⟨(R u26 Z1424 26),Z5268,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2175,Z6454,Z2175,Z2175⟩⟩,⟨⟨Z185,Z3263,(R Z7320 u16 16),Z185⟩,⟨Z992,Z4702,Z992,Z992⟩,⟨Z1599,Z5666,Z1599,Z1599⟩,⟨(R u45 Z2308 45),(R Z6769 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z353,Z3551,Z7428,Z353⟩,⟨Z1102,(R Z4910 u78 78),Z1102,Z1102⟩,⟨(R u107 Z1815 107),(R (R Z5829 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6906,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z512,Z3793,Z7568,Z512⟩,⟨(R u120 Z1247 120),(R Z5079 u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1993,Z6194,Z1993,Z1993⟩,⟨(R u113 Z2708 113),Z7024,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2999,Z7225,(R u65 Z65 65)⟩,⟨Z810,Z4478,Z7750,Z810⟩,⟨(R Z1489 u30 30),Z5302,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2204,Z6526,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z231 65),Z3326,(R Z7339 u16 16),(R u65 Z231 65)⟩,⟨Z1008,(R Z4758 u78 78),Z1008,Z1008⟩,⟨Z1625,(R (R Z5706 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6796,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z380,Z3616,Z7448,Z380⟩,⟨Z1134,Z4965,Z1134,Z1134⟩,⟨Z1873,Z5953,Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R Z6929 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3873,Z7607,(R Z586 u16 16)⟩,⟨(R Z1304 u90 90),(R Z5138 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R Z6256 u16 16),Z2044,Z2044⟩,⟨(R Z2758 u56 56),(R Z7061 u16 16),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3137 109),Z7253,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4550,Z7828,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1518,(R (R Z5379 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2227 107),Z6638,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z272,Z3399,(R Z7373 u16 16),Z272⟩,⟨Z1030,Z4792,Z1030,Z1030⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R Z5751 u60 60) u124 124),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 Z2357 109),Z6837,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z396,Z3680,Z7484,Z396⟩,⟨(R u23 Z1156 23),Z5021,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1925 109),(R Z6038 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2575,Z6954,Z2575,Z2575⟩⟩,⟨⟨Z608,(R (R Z4038 u60 60) u124 124),Z7639,Z608⟩,⟨Z1362,(R Z5164 u78 78),Z1362,Z1362⟩,⟨(R Z2073 u56 56),Z6312,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2804,Z7102,Z2804,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2879 120),(R Z7173 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4146 u78 78),Z7685,(R u109 Z664 109)⟩,⟨Z1408,Z5206,Z1408,Z1408⟩,⟨Z2093,Z6406,Z2093,Z2093⟩⟩,⟨⟨Z167,(R u94 Z3204 94),(R Z7304 u16 16),Z167⟩,⟨Z970,(R (R Z4640 u60 60) u124 124),Z970,Z970⟩,⟨(R u23 Z1581 23),Z5482,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u43 Z2251 43),Z6745,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u23 Z320 23),Z3495,Z7412,(R u23 Z320 23)⟩,⟨Z1077,Z4878,Z1077,Z1077⟩,⟨Z1774,Z5790,Z1774,Z1774⟩,⟨(R u128 Z2480 128),Z6888,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u26 Z471 26),Z3756,Z7526,(R u26 Z471 26)⟩,⟨Z1215,(R Z5063 u78 78),Z1215,Z1215⟩,⟨Z1979,Z6118,Z1979,Z1979⟩,⟨(R (R Z2654 u56 56) u60 60),Z6987,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2946,Z7192,(R u1 Z37 1)⟩,⟨Z753,(R (R Z4302 u60 60) u124 124),Z7721,Z753⟩,⟨Z1444,(R (R Z5274 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2180,Z6476,Z2180,Z2180⟩⟩,⟨⟨Z189,(R u128 (R u120 Z3298 120) 128),(R Z7325 u16 16),Z189⟩,⟨Z996,(R (R Z4726 u60 60) u124 124),Z996,Z996⟩,⟨Z1605,Z5672,Z1605,Z1605⟩,⟨(R u45 Z2312 45),(R Z6775 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z359,Z3572,Z7432,Z359⟩,⟨Z1111,(R Z4914 u78 78),Z1111,Z1111⟩,⟨(R u107 Z1828 107),(R (R Z5840 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6915,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3800,Z7574,(R u107 Z542 107)⟩,⟨(R u26 Z1257 26),(R Z5083 u78 78),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2006,Z6218,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z7031,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u43 Z3018 43),Z7232,(R u65 Z69 65)⟩,⟨Z820,Z4494,Z7756,Z820⟩,⟨(R u94 Z1494 94),(R (R Z5310 u60 60) u124 124),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2212 43),Z6550,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3353,(R Z7345 u16 16),(R u65 Z239 65)⟩,⟨Z1018,(R Z4763 u78 78),Z1018,Z1018⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5714 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2329,Z6806,Z2329,Z2329⟩⟩,⟨⟨Z384,Z3620,Z7462,Z384⟩,⟨(R u94 Z1138 94),Z4995,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u49 Z2532 49),Z6935,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3877,Z7616,(R Z591 u16 16)⟩,⟨(R u26 Z1310 26),(R Z5149 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2049,(R Z6278 u16 16),Z2049,Z2049⟩,⟨(R u120 Z2764 120),(R Z7066 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3145 109),Z7270,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4578 u60 60) u124 124),Z7840,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1560 94),Z5391,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2232 107),Z6674,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z283,Z3434,(R Z7383 u16 16),Z283⟩,⟨Z1034,Z4805,Z1034,Z1034⟩,⟨Z1678,Z5756,Z1678,Z1678⟩,⟨(R u109 Z2363 109),Z6844,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z402,Z3690,Z7491,Z402⟩,⟨(R u23 Z1160 23),Z5030,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1939,Z6046,Z1939,Z1939⟩,⟨(R u113 Z2602 113),Z6961,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z612,Z4058,Z7645,Z612⟩,⟨Z1383,(R Z5171 u78 78),Z1383,Z1383⟩,⟨Z2077,Z6328,Z2077,Z2077⟩,⟨(R u120 Z2815 120),Z7110,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u120 Z2883 120) 128),(R Z7177 u16 16),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4177 u60 60) u78 78) u124 124),Z7693,(R (R Z694 u16 16) u30 30)⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6426,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z175,(R Z3235 u64 64),(R Z7309 u16 16),Z175⟩,⟨(R Z983 u87 87),(R (R Z4664 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1585,(R (R Z5500 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u107 Z2273 107),Z6754,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z333,Z3505,Z7417,Z333⟩,⟨(R Z1091 u87 87),(R (R Z4891 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,Z5805,Z1778,Z1778⟩,⟨(R u49 Z2491 49),Z6896,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z489,Z3761,Z7550,Z489⟩,⟨Z1239,(R Z5067 u78 78),Z1239,Z1239⟩,⟨Z1985,Z6160,Z1985,Z1985⟩,⟨(R u120 Z2666 120),Z6994,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2978,Z7198,(R u1 Z41 1)⟩,⟨Z764,Z4310,Z7730,Z764⟩,⟨(R Z1460 u90 90),Z5279,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2196,Z6494,Z2196,Z2196⟩⟩,⟨⟨Z193,(R u128 Z3306 128),(R Z7329 u16 16),Z193⟩,⟨Z1000,Z4741,Z1000,Z1000⟩,⟨Z1614,Z5687,Z1614,Z1614⟩,⟨(R u109 Z2316 109),Z6782,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z366,Z3579,Z7438,Z366⟩,⟨Z1124,(R Z4920 u78 78),Z1124,Z1124⟩,⟨Z1849,(R (R Z5854 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6920 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3816,Z7584,(R u107 Z551 107)⟩,⟨Z1270,(R Z5096 u78 78),Z1270,Z1270⟩,⟨Z2021,(R Z6236 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z7043,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z3044 107),Z7240,Z88⟩,⟨(R Z825 u78 78),Z4510,Z7761,(R Z825 u78 78)⟩,⟨(R u94 Z1498 94),Z5353,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2217 43),Z6562,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z261,Z3373,(R Z7351 u16 16),Z261⟩,⟨Z1022,Z4773,Z1022,Z1022⟩,⟨(R u94 Z1652 94),(R (R Z5735 u60 60) u124 124),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2333 45),Z6816,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z388,Z3639,Z7466,Z388⟩,⟨Z1144,Z5002,Z1144,Z1144⟩,⟨Z1886,Z5986,Z1886,Z1886⟩,⟨(R u113 Z2552 113),Z6940,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z596,Z3881,Z7623,Z596⟩,⟨(R u26 Z1317 26),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z6296,Z2054,Z2054⟩,⟨(R u120 Z2775 120),Z7076,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨Z146,Z3153,Z7281,Z146⟩,⟨Z906,Z4596,Z906,Z906⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R Z5409 u60 60) u124 124),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u107 Z2236 107),Z6713,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z292,Z3455,(R Z7392 u16 16),Z292⟩,⟨Z1038,(R (R Z4846 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5765 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6860,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z406,Z3708,Z7502,Z406⟩,⟨(R u23 Z1164 23),(R (R Z5039 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1953,Z6062,Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z6967,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z616,Z4082,Z7650,Z616⟩,⟨Z1389,(R Z5177 u78 78),Z1389,Z1389⟩,⟨(R u120 Z2081 120),Z6338,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2821 120),Z7125,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z2889 120),(R Z7183 u16 16),(R u65 Z28 65)⟩,⟨Z724,(R Z4182 u78 78),Z7707,Z724⟩,⟨(R u26 Z1416 26),Z5262,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6438,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z180,(R u128 Z3242 128),(R Z7314 u16 16),Z180⟩,⟨(R Z988 u87 87),(R (R Z4697 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1589 23),(R (R Z5660 u60 60) u124 124),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2299 45),(R Z6764 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3524,Z7423,(R Z349 u87 87)⟩,⟨Z1096,(R (R Z4902 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1782,(R (R Z5815 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6901 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3765,Z7559,(R (R Z508 u78 78) u90 90)⟩,⟨(R u120 Z1243 120),(R Z5072 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1989,Z6176,Z1989,Z1989⟩,⟨Z2681,Z6998,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2995 u90 90) u124 124),Z7215,(R u1 Z45 1)⟩,⟨Z775,(R (R Z4358 u60 60) u124 124),Z7745,Z775⟩,⟨Z1466,(R (R Z5289 u60 60) u124 124),Z1466,Z1466⟩,⟨Z2200,Z6510,Z2200,Z2200⟩⟩,⟨⟨(R u65 Z221 65),Z3318,(R Z7335 u16 16),(R u65 Z221 65)⟩,⟨Z1004,(R Z4752 u78 78),Z1004,Z1004⟩,⟨Z1621,Z5697,Z1621,Z1621⟩,⟨(R u109 Z2321 109),Z6790,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3596,Z7442,(R Z375 u16 16)⟩,⟨(R u94 Z1130 94),Z4946,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1859,Z5862,Z1859,Z1859⟩,⟨(R u49 Z2524 49),(R Z6925 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3854,Z7591,(R u107 Z558 107)⟩,⟨Z1296,(R Z5128 u78 78),Z1296,Z1296⟩,⟨Z2035,(R Z6246 u16 16),Z2035,Z2035⟩,⟨Z2751,(R Z7056 u16 16),Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 Z3108 45),Z7246,(R u1 Z92 1)⟩,⟨(R Z829 u78 78),(R (R Z4542 u60 60) u124 124),Z7799,(R Z829 u78 78)⟩,⟨Z1503,Z5374,Z1503,Z1503⟩,⟨(R u43 Z2223 43),Z6620,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z268,Z3392,(R Z7357 u16 16),Z268⟩,⟨Z1026,Z4783,Z1026,Z1026⟩,⟨(R u94 Z1662 94),Z5742,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 Z2337 45),Z6824,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z392,Z3654,Z7476,Z392⟩,⟨(R u23 Z1152 23),Z5012,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z6946,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z604,Z3885,Z7628,Z604⟩,⟨(R u26 Z1327 26),(R Z5158 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2062,Z6304,Z2062,Z2062⟩,⟨Z2785,Z7085,Z2785,Z2785⟩⟩⟩,⟨⟨⟨Z159,(R u128 (R u94 Z3188 94) 128),(R Z7295 u16 16),Z159⟩,⟨(R Z930 u90 90),Z4614,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,(R (R Z5416 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u107 Z2240 107),Z6725,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3462,Z7399,(R Z297 u78 78)⟩,⟨Z1042,Z4860,Z1042,Z1042⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6871,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,Z7508,(R u65 Z437 65)⟩,⟨(R u23 Z1168 23),Z5046,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6972,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4111 u60 60) u124 124),Z7665,(R u45 Z628 45)⟩,⟨Z1394,(R Z5185 u78 78),Z1394,Z1394⟩,⟨(R u120 Z2085 120),Z6350,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7135,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z2876 120),Z7163,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R Z4130 u78 78),Z7678,(R u109 Z659 109)⟩,⟨Z1403,Z5202,Z1403,Z1403⟩,⟨Z2090,Z6386,Z2090,Z2090⟩⟩,⟨⟨Z164,(R u128 (R u94 Z3200 94) 128),(R Z7301 u16 16),Z164⟩,⟨Z936,(R (R Z4637 u60 60) u124 124),Z936,Z936⟩,⟨Z1578,Z5473,Z1578,Z1578⟩,⟨(R u43 Z2246 43),Z6736,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u23 Z308 23),Z3488,Z7408,(R u23 Z308 23)⟩,⟨(R u23 Z1057 23),Z4868,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z6884,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z459,Z3738,Z7519,Z459⟩,⟨(R u23 Z1207 23),(R Z5058 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1973,Z6088,Z1973,Z1973⟩,⟨(R Z2651 u56 56),Z6980,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2934 113),Z7189,(R u65 Z34 65)⟩,⟨(R Z749 u16 16),Z4270,Z7716,(R Z749 u16 16)⟩,⟨(R u26 Z1425 26),Z5270,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2176,Z6456,Z2176,Z2176⟩⟩,⟨⟨Z186,(R u128 (R u120 Z3292 120) 128),(R Z7321 u16 16),Z186⟩,⟨Z993,Z4706,Z993,Z993⟩,⟨Z1601,Z5667,Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R Z6771 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z354,Z3561,Z7429,Z354⟩,⟨Z1105,(R Z4911 u78 78),Z1105,Z1105⟩,⟨(R u107 Z1818 107),Z5830,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6907,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3794,Z7570,(R u43 Z519 43)⟩,⟨(R Z1248 u87 87),(R Z5080 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1994,Z6206,Z1994,Z1994⟩,⟨(R u113 Z2712 113),Z7025,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u43 Z3011 43),Z7227,(R u65 Z66 65)⟩,⟨Z811,Z4482,Z7752,Z811⟩,⟨(R Z1490 u30 30),(R (R Z5304 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2205,Z6528,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z232 65),Z3327,(R Z7340 u16 16),(R u65 Z232 65)⟩,⟨Z1009,(R Z4759 u78 78),Z1009,Z1009⟩,⟨Z1630,Z5708,Z1630,Z1630⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z381,Z3617,Z7449,Z381⟩,⟨(R u94 Z1135 94),Z4992,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1875,Z5962,Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3874,Z7608,(R Z587 u16 16)⟩,⟨(R Z1305 u90 90),(R Z5143 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2046,(R Z6264 u16 16),Z2046,Z2046⟩,⟨Z2759,(R Z7062 u16 16),Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3139 109),Z7254,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4554,Z7830,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1547 94),Z5382,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2228 107),Z6646,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z273,Z3401,(R Z7374 u16 16),Z273⟩,⟨Z1031,Z4794,Z1031,Z1031⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5753,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 Z2358 109),Z6840,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z399,Z3682,Z7486,Z399⟩,⟨(R u23 Z1157 23),(R (R Z5026 u60 60) u124 124),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 Z1930 109),(R Z6040 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z6957,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z609,(R (R Z4039 u60 60) u124 124),Z7640,Z609⟩,⟨Z1371,(R Z5166 u78 78),Z1371,Z1371⟩,⟨(R Z2074 u56 56),Z6318,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u23 Z2805 23),Z7103,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u120 Z2880 120) 128),(R Z7174 u16 16),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),(R Z4150 u78 78),Z7689,(R Z665 u78 78)⟩,⟨Z1409,(R (R Z5219 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u120 Z2094 120),Z6410,(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨Z172,Z3211,(R Z7305 u16 16),Z172⟩,⟨Z971,Z4642,Z971,Z971⟩,⟨Z1582,(R (R Z5485 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u107 Z2269 107),(R Z6748 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z328,Z3496,Z7413,Z328⟩,⟨Z1078,(R (R Z4880 u60 60) u124 124),Z1078,Z1078⟩,⟨Z1775,(R (R Z5793 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u128 Z2481 128),Z6889,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z472,Z3758,Z7527,Z472⟩,⟨Z1218,(R Z5064 u78 78),Z1218,Z1218⟩,⟨Z1981,Z6120,Z1981,Z1981⟩,⟨(R u120 Z2660 120),Z6988,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u26 Z2953 26),Z7194,(R u1 Z38 1)⟩,⟨Z755,(R (R Z4304 u60 60) u124 124),Z7724,Z755⟩,⟨Z1445,Z5275,Z1445,Z1445⟩,⟨Z2192,Z6478,Z2192,Z2192⟩⟩,⟨⟨Z190,(R u128 (R u120 Z3299 120) 128),(R Z7326 u16 16),Z190⟩,⟨Z997,(R (R Z4728 u60 60) u124 124),Z997,Z997⟩,⟨Z1608,Z5674,Z1608,Z1608⟩,⟨(R u109 Z2313 109),(R Z6777 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z360,Z3574,Z7434,Z360⟩,⟨Z1114,(R Z4915 u78 78),Z1114,Z1114⟩,⟨(R u107 Z1830 107),(R (R Z5844 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),(R Z6917 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3810,Z7576,(R u107 Z545 107)⟩,⟨(R u26 Z1258 26),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2017,(R Z6233 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z7032,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3037 107),Z7234,(R u65 Z70 65)⟩,⟨Z821,(R (R Z4502 u60 60) u124 124),Z7757,Z821⟩,⟨(R u94 Z1495 94),(R (R Z5311 u60 60) u124 124),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2213 43),Z6552,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z244,Z3357,(R Z7347 u16 16),Z244⟩,⟨Z1019,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1019,Z1019⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5716,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),Z6808,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z385,Z3632,Z7463,Z385⟩,⟨(R u94 Z1139 94),Z4996,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1883,Z5978,Z1883,Z1883⟩,⟨(R u113 Z2549 113),Z6936,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z592,Z3878,Z7618,Z592⟩,⟨(R u26 Z1311 26),(R Z5150 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2050,(R Z6280 u16 16),Z2050,Z2050⟩,⟨(R u120 Z2772 120),Z7071,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3147 109),Z7272,(R u65 Z130 65)⟩,⟨Z883,(R (R Z4580 u60 60) u124 124),Z7843,Z883⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R (R Z5394 u60 60) u124 124),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u107 Z2233 107),Z6682,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z285,Z3451,(R Z7386 u16 16),Z285⟩,⟨Z1035,(R (R Z4810 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5758 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2381 u78 78),Z6846,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z403,Z3691,Z7497,Z403⟩,⟨(R u23 Z1161 23),(R (R Z5033 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6963,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z613,Z4062,Z7646,Z613⟩,⟨Z1385,(R Z5172 u78 78),Z1385,Z1385⟩,⟨(R u120 Z2078 120),Z6332,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2816 120),Z7112,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u120 Z2884 120) 128),(R Z7178 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4178 u60 60) u78 78) u124 124),Z7694,(R (R Z695 u16 16) u30 30)⟩,⟨Z1413,(R (R Z5255 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6430,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z176,(R Z3236 u64 64),(R Z7310 u16 16),Z176⟩,⟨(R Z984 u87 87),(R (R Z4681 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1586 23),(R (R Z5506 u60 60) u124 124),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u107 Z2275 107),Z6758,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z335,Z3506,Z7419,Z335⟩,⟨Z1093,(R (R Z4895 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1779,Z5806,Z1779,Z1779⟩,⟨(R u49 Z2495 49),Z6897,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z500,Z3762,Z7552,Z500⟩,⟨(R u120 Z1240 120),(R Z5068 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1986,(R Z6170 u16 16),Z1986,Z1986⟩,⟨(R u120 Z2667 120),Z6995,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2989,Z7200,(R u1 Z42 1)⟩,⟨Z772,Z4322,Z7741,Z772⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5282 u60 60) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2197,Z6496,Z2197,Z2197⟩⟩,⟨⟨(R u1 Z195 1),(R u128 (R u120 Z3310 120) 128),(R Z7330 u16 16),(R u1 Z195 1)⟩,⟨Z1001,Z4743,Z1001,Z1001⟩,⟨Z1617,(R (R Z5690 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2317 109),Z6783,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z369,Z3589,Z7439,Z369⟩,⟨(R u94 Z1126 94),(R (R Z4934 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1850,Z5855,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R Z6921 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3817,Z7586,(R u107 Z554 107)⟩,⟨Z1280,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1280,Z1280⟩,⟨Z2022,(R Z6240 u16 16),Z2022,Z2022⟩,⟨Z2731,(R Z7053 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u107 Z3045 107),Z7241,(R u1 Z89 1)⟩,⟨(R Z826 u78 78),Z4514,Z7763,(R Z826 u78 78)⟩,⟨(R u94 Z1499 94),(R (R Z5360 u60 60) u124 124),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2218 43),Z6564,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z262,Z3375,(R Z7354 u16 16),Z262⟩,⟨Z1023,Z4774,Z1023,Z1023⟩,⟨(R u94 Z1653 94),Z5738,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2334 45),Z6819,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z389,Z3641,Z7470,Z389⟩,⟨(R u23 Z1149 23),Z5003,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1887,Z5990,Z1887,Z1887⟩,⟨(R u113 Z2553 113),Z6942,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z597,Z3882,Z7624,Z597⟩,⟨(R u26 Z1321 26),(R Z5155 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2056,Z6298,Z2056,Z2056⟩,⟨(R u120 Z2776 120),Z7077,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨Z152,Z3158,Z7288,Z152⟩,⟨Z921,Z4598,Z921,Z921⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5410,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u107 Z2237 107),(R Z6715 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3456,(R Z7393 u16 16),(R Z294 u78 78)⟩,⟨Z1039,Z4849,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5768,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6863,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3710,Z7504,(R u1 Z414 1)⟩,⟨(R u23 Z1165 23),Z5042,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z6968,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z617,Z4102,Z7662,Z617⟩,⟨Z1390,(R Z5178 u78 78),Z1390,Z1390⟩,⟨Z2082,Z6340,Z2082,Z2082⟩,⟨(R Z2839 u87 87),Z7126,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u49 Z2902 49),(R Z7184 u16 16),(R u65 Z29 65)⟩,⟨Z735,(R Z4186 u78 78),Z7709,Z735⟩,⟨Z1418,Z5263,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6440,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z181,(R u128 Z3244 128),(R Z7316 u16 16),Z181⟩,⟨Z989,(R (R Z4698 u60 60) u124 124),Z989,Z989⟩,⟨(R u23 Z1590 23),Z5661,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2300 45),(R Z6765 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3525,Z7424,(R Z350 u87 87)⟩,⟨Z1098,(R Z4904 u78 78),Z1098,Z1098⟩,⟨Z1784,(R (R Z5820 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z6902,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3767,Z7562,(R Z509 u90 90)⟩,⟨Z1244,(R Z5076 u78 78),Z1244,Z1244⟩,⟨Z1990,Z6178,Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6999,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2996 u90 90) u124 124),Z7216,(R u65 Z62 65)⟩,⟨Z776,(R (R Z4360 u60 60) u124 124),Z7746,Z776⟩,⟨Z1477,(R (R Z5295 u60 60) u124 124),Z1477,Z1477⟩,⟨Z2201,Z6514,Z2201,Z2201⟩⟩,⟨⟨(R u65 Z225 65),Z3319,(R Z7336 u16 16),(R u65 Z225 65)⟩,⟨Z1005,(R Z4753 u78 78),Z1005,Z1005⟩,⟨(R Z1622 u87 87),(R (R Z5699 u60 60) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2322 109),Z6791,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3613,Z7445,(R Z377 u16 16)⟩,⟨Z1131,(R (R Z4949 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1861,(R (R Z5866 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u49 Z2525 49),(R Z6926 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z559,Z3861,Z7592,Z559⟩,⟨Z1299,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1299,Z1299⟩,⟨Z2038,(R Z6248 u16 16),Z2038,Z2038⟩,⟨Z2754,(R Z7057 u16 16),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z3115 45),Z7249,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4543 u60 60) u124 124),Z7806,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1505,Z5375,Z1505,Z1505⟩,⟨(R u43 Z2224 43),Z6622,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z269,Z3393,(R Z7358 u16 16),Z269⟩,⟨Z1027,Z4789,Z1027,Z1027⟩,⟨(R u94 Z1663 94),(R (R Z5744 u60 60) u124 124),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 Z2338 45),Z6829,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z393,Z3672,Z7477,Z393⟩,⟨(R u23 Z1153 23),Z5015,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),Z6947,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z605,Z3886,Z7630,Z605⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5159 u78 78),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2064,Z6306,Z2064,Z2064⟩,⟨Z2787,Z7092,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z160,(R u94 Z3191 94),(R Z7296 u16 16),Z160⟩,⟨(R Z931 u90 90),Z4618,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u23 Z1574 23),Z5448,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2241 107),Z6729,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3463,Z7400,(R Z298 u78 78)⟩,⟨(R u23 Z1044 23),Z4861,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1755,(R (R Z5776 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6872,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,Z7510,(R u65 Z440 65)⟩,⟨Z1201,(R (R Z5048 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1965,Z6077,Z1965,Z1965⟩,⟨Z2626,Z6974,Z2626,Z2626⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4112 u60 60) u124 124),Z7668,(R u45 Z631 45)⟩,⟨Z1395,(R Z5186 u78 78),Z1395,Z1395⟩,⟨Z2086,Z6352,Z2086,Z2086⟩,⟨(R u120 Z2872 120),Z7147,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u120 Z2877 120) 128),Z7164,(R u1 Z18 1)⟩,⟨(R u109 Z660 109),(R Z4142 u78 78),Z7680,(R u109 Z660 109)⟩,⟨Z1404,Z5203,Z1404,Z1404⟩,⟨(R u120 Z2091 120),Z6402,(R u120 Z2091 120),(R u120 Z2091 120)⟩⟩,⟨⟨Z165,(R u94 Z3202 94),(R Z7302 u16 16),Z165⟩,⟨(R u23 Z941 23),(R (R Z4638 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u43 Z2247 43),Z6742,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z309,Z3489,Z7409,Z309⟩,⟨Z1067,(R (R Z4873 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1771,(R (R Z5786 u60 60) u124 124),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6885 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z463,Z3739,Z7520,Z463⟩,⟨(R u23 Z1209 23),(R Z5061 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1975,Z6094,Z1975,Z1975⟩,⟨(R Z2652 u60 60),Z6982,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2937 113),Z7190,Z35⟩,⟨Z750,Z4274,Z7718,Z750⟩,⟨(R u26 Z1427 26),Z5271,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2177,Z6464,Z2177,Z2177⟩⟩,⟨⟨Z187,(R u128 Z3293 128),(R Z7322 u16 16),Z187⟩,⟨Z994,(R (R Z4722 u60 60) u124 124),Z994,Z994⟩,⟨Z1602,(R (R Z5669 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z6773 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z356,Z3563,Z7430,Z356⟩,⟨Z1107,(R Z4912 u78 78),Z1107,Z1107⟩,⟨(R u107 Z1819 107),(R (R Z5835 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6910,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3795,Z7571,(R u43 Z522 43)⟩,⟨Z1254,(R Z5081 u78 78),Z1254,Z1254⟩,⟨Z1995,Z6210,Z1995,Z1995⟩,⟨(R u113 Z2713 113),Z7028,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u43 Z3015 43),Z7228,(R u65 Z67 65)⟩,⟨Z812,Z4490,Z7754,Z812⟩,⟨(R Z1491 u30 30),Z5305,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2206,Z6540,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z233 65),Z3328,(R Z7341 u16 16),(R u65 Z233 65)⟩,⟨Z1016,(R Z4760 u78 78),Z1016,Z1016⟩,⟨(R (R Z1646 u16 16) u30 30),Z5709,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2327 109),Z6801,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z382,Z3618,Z7450,Z382⟩,⟨(R u94 Z1136 94),Z4993,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1876,(R Z5968 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3875,Z7613,(R Z588 u16 16)⟩,⟨Z1306,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1306,Z1306⟩,⟨Z2047,(R Z6265 u16 16),Z2047,Z2047⟩,⟨(R Z2760 u56 56),(R Z7064 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3141 109),Z7255,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4558,Z7834,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1549 94),Z5384,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2229 107),Z6658,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z276,Z3432,(R Z7375 u16 16),Z276⟩,⟨Z1032,(R (R Z4796 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1668,Z5754,Z1668,Z1668⟩,⟨(R u109 Z2360 109),Z6842,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z400,Z3684,Z7489,Z400⟩,⟨(R u23 Z1158 23),Z5027,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1931 109),Z6042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),Z6959,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z610,(R (R Z4040 u60 60) u124 124),Z7641,Z610⟩,⟨Z1381,(R Z5167 u78 78),Z1381,Z1381⟩,⟨(R Z2075 u56 56),Z6320,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u23 Z2807 23),Z7104,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u120 Z2881 120) 128),(R Z7175 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4154 u78 78),Z7690,(R (R Z692 u16 16) u30 30)⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨(R u120 Z2095 120),Z6418,(R u120 Z2095 120),(R u120 Z2095 120)⟩⟩,⟨⟨Z173,(R Z3232 u64 64),(R Z7307 u16 16),Z173⟩,⟨Z972,Z4646,Z972,Z972⟩,⟨(R u23 Z1583 23),(R (R Z5496 u60 60) u124 124),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u107 Z2270 107),Z6749,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z330,Z3498,Z7415,Z330⟩,⟨(R Z1089 u87 87),Z4881,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1776,(R (R Z5799 u60 60) u124 124),Z1776,Z1776⟩,⟨Z2483,Z6891,Z2483,Z2483⟩⟩,⟨⟨(R u26 Z475 26),Z3759,Z7529,(R u26 Z475 26)⟩,⟨(R Z1227 u56 56),(R Z5065 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1982,Z6124,Z1982,Z1982⟩,⟨(R u120 Z2661 120),Z6990,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u26 Z2964 26),Z7195,(R u1 Z39 1)⟩,⟨Z756,Z4306,Z7725,Z756⟩,⟨Z1447,Z5276,Z1447,Z1447⟩,⟨Z2193,Z6484,Z2193,Z2193⟩⟩,⟨⟨Z191,(R u128 (R u120 Z3304 120) 128),(R Z7327 u16 16),Z191⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨Z1610,(R (R Z5677 u60 60) u124 124),Z1610,Z1610⟩,⟨(R u109 Z2314 109),Z6779,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z363,Z3575,Z7436,Z363⟩,⟨Z1122,(R Z4916 u78 78),Z1122,Z1122⟩,⟨Z1833,(R (R Z5850 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R Z6918 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3811,Z7578,(R u107 Z547 107)⟩,⟨(R u26 Z1260 26),(R Z5086 u78 78),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2018,(R Z6234 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z7034,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3041 107),Z7236,(R u65 Z71 65)⟩,⟨Z822,(R (R Z4504 u60 60) u124 124),Z7759,Z822⟩,⟨(R u94 Z1496 94),Z5312,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2214 43),Z6554,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z247,Z3359,(R Z7348 u16 16),Z247⟩,⟨Z1020,(R Z4767 u78 78),Z1020,Z1020⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5722 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6812,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z386,Z3633,Z7464,Z386⟩,⟨Z1140,(R (R Z4999 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1884,Z5982,Z1884,Z1884⟩,⟨(R u113 Z2550 113),Z6938,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z593,Z3879,Z7620,Z593⟩,⟨(R u26 Z1315 26),(R Z5151 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,(R Z6286 u16 16),Z2051,Z2051⟩,⟨(R u120 Z2773 120),Z7072,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3150 109),Z7274,Z139⟩,⟨(R u26 Z894 26),Z4586,Z7846,(R u26 Z894 26)⟩,⟨(R u94 (R Z1567 u90 90) 94),(R (R Z5400 u60 60) u124 124),(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u107 Z2234 107),Z6684,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z286,Z3452,(R Z7388 u16 16),Z286⟩,⟨Z1036,Z4839,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5760,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6857,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z404,Z3696,Z7499,Z404⟩,⟨(R u23 Z1162 23),Z5034,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1949,Z6052,Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6965,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z614,Z4074,Z7647,Z614⟩,⟨Z1387,(R Z5173 u78 78),Z1387,Z1387⟩,⟨Z2079,Z6334,Z2079,Z2079⟩,⟨(R u120 Z2818 120),Z7116,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2885 120),(R Z7180 u16 16),(R u65 Z26 65)⟩,⟨(R Z696 u30 30),(R (R (R Z4179 u60 60) u78 78) u124 124),Z7695,(R Z696 u30 30)⟩,⟨(R u26 Z1414 26),Z5257,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6434,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z178,Z3237,(R Z7312 u16 16),Z178⟩,⟨(R Z985 u87 87),(R (R Z4683 u60 60) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1587 23),(R (R Z5507 u60 60) u124 124),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u107 Z2277 107),Z6760,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z347 u87 87),Z3517,Z7420,(R Z347 u87 87)⟩,⟨(R Z1094 u87 87),Z4896,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,(R (R Z5808 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6898,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3763,Z7553,(R (R Z506 u78 78) u90 90)⟩,⟨Z1241,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1241,Z1241⟩,⟨Z1987,(R Z6172 u16 16),Z1987,Z1987⟩,⟨(R u120 Z2673 120),Z6996,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2993 u124 124),Z7204,(R u1 Z43 1)⟩,⟨Z773,Z4338,Z7742,Z773⟩,⟨(R (R Z1462 u90 90) u124 124),Z5284,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2198,Z6502,Z2198,Z2198⟩⟩,⟨⟨(R u1 Z200 1),(R u128 (R Z3313 u124 124) 128),(R Z7332 u16 16),(R u1 Z200 1)⟩,⟨Z1002,(R (R Z4748 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z1619 u87 87),(R (R Z5695 u60 60) u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2319 109),Z6787,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z372,Z3591,Z7440,Z372⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨Z1853,(R (R Z5860 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2522,(R Z6922 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u107 Z556 107),Z3818,Z7589,(R u107 Z556 107)⟩,⟨Z1292,(R Z5101 u78 78),Z1292,Z1292⟩,⟨Z2029,(R Z6242 u16 16),Z2029,Z2029⟩,⟨Z2734,(R Z7054 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3047 u124 124),Z7242,(R u1 Z90 1)⟩,⟨(R Z827 u78 78),Z4534,Z7764,(R Z827 u78 78)⟩,⟨(R u94 Z1500 94),(R (R Z5370 u60 60) u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2221 43),Z6608,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z263,Z3378,(R Z7355 u16 16),Z263⟩,⟨Z1024,Z4779,Z1024,Z1024⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5740 u60 60) u124 124),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 Z2335 45),Z6821,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z390,Z3649,Z7474,Z390⟩,⟨(R u23 Z1150 23),Z5005,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R u113 Z2554 113),Z6943,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z602,Z3883,Z7625,Z602⟩,⟨(R u26 Z1322 26),(R Z5156 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2058,Z6300,Z2058,Z2058⟩,⟨Z2779,Z7078,Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z154,(R (R Z3181 u30 30) u64 64),(R Z7293 u16 16),Z154⟩,⟨Z922,(R (R Z4610 u60 60) u124 124),Z922,Z922⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5411,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u107 Z2238 107),Z6719,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3458,(R Z7395 u16 16),(R Z295 u78 78)⟩,⟨Z1040,(R (R Z4856 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1731,Z5769,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6869,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z429,Z3713,Z7506,Z429⟩,⟨(R u23 Z1166 23),(R (R Z5044 u60 60) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1956,Z6072,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6969,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z618,(R (R Z4109 u60 60) u124 124),Z7663,Z618⟩,⟨Z1391,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1391,Z1391⟩,⟨(R u120 Z2083 120),Z6342,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7131,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u113 Z2921 113),(R Z7185 u16 16),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R (R Z4242 u60 60) u124 124),Z7710,(R Z746 u16 16)⟩,⟨Z1419,(R (R Z5265 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2155,Z6442,Z2155,Z2155⟩⟩,⟨⟨Z182,(R u128 Z3246 128),(R Z7317 u16 16),Z182⟩,⟨Z990,(R (R Z4699 u60 60) u124 124),Z990,Z990⟩,⟨Z1591,Z5662,Z1591,Z1591⟩,⟨(R u45 Z2301 45),(R Z6766 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3546,Z7426,(R Z351 u87 87)⟩,⟨Z1099,(R Z4905 u78 78),Z1099,Z1099⟩,⟨(R u43 Z1789 43),Z5821,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6904,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3773,Z7564,(R (R Z510 u78 78) u90 90)⟩,⟨(R u120 Z1245 120),(R Z5077 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1991,Z6182,Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z7012,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2997 u90 90),Z7217,(R u65 Z63 65)⟩,⟨Z808,Z4470,Z7748,Z808⟩,⟨(R Z1487 u30 30),(R (R Z5300 u60 60) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2202,Z6516,Z2202,Z2202⟩⟩,⟨⟨(R u65 Z226 65),Z3322,(R Z7337 u16 16),(R u65 Z226 65)⟩,⟨Z1006,(R Z4756 u78 78),Z1006,Z1006⟩,⟨(R Z1623 u87 87),Z5701,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3614,Z7446,(R Z378 u16 16)⟩,⟨(R u94 Z1132 94),Z4957,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1862,(R (R Z5867 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z6927 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z565,Z3866,Z7593,Z565⟩,⟨(R Z1301 u90 90),(R Z5136 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2041,(R Z6250 u16 16),Z2041,Z2041⟩,⟨(R Z2756 u56 56),(R Z7058 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 Z3121 45),Z7250,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4544 u60 60) u124 124),Z7809,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5376,Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z6624,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z270,Z3395,(R Z7359 u16 16),Z270⟩,⟨Z1028,Z4790,Z1028,Z1028⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5746,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 Z2339 45),Z6833,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z394,Z3675,Z7480,Z394⟩,⟨(R u23 Z1154 23),(R (R Z5018 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1918 109),Z6034,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),Z6949,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z606,(R (R Z3962 u60 60) u124 124),Z7633,Z606⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5160 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2067,Z6308,Z2067,Z2067⟩,⟨Z2801,Z7097,Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z161,(R u94 Z3193 94),(R Z7297 u16 16),Z161⟩,⟨Z932,Z4624,Z932,Z932⟩,⟨Z1575,(R (R Z5451 u60 60) u124 124),Z1575,Z1575⟩,⟨Z2242,(R Z6732 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R Z299 u78 78),Z3464,Z7401,(R Z299 u78 78)⟩,⟨(R u23 Z1045 23),Z4863,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1756,Z5778,Z1756,Z1756⟩,⟨Z2435,Z6875,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z446 65),Z3722,Z7512,(R u65 Z446 65)⟩,⟨(R u23 Z1203 23),(R (R Z5054 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1967,Z6078,Z1967,Z1967⟩,⟨Z2628,Z6976,Z2628,Z2628⟩⟩,⟨⟨(R u45 Z633 45),Z4114,Z7669,(R u45 Z633 45)⟩,⟨Z1397,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1397,Z1397⟩,⟨(R u120 Z2087 120),Z6356,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2873 120),Z7149,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2878 120),Z7170,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R Z4144 u78 78),Z7683,(R u109 Z663 109)⟩,⟨Z1407,(R (R Z5205 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u120 Z2092 120),Z6404,(R u120 Z2092 120),(R u120 Z2092 120)⟩⟩,⟨⟨Z166,(R u94 Z3203 94),(R Z7303 u16 16),Z166⟩,⟨Z960,(R (R Z4639 u60 60) u124 124),Z960,Z960⟩,⟨(R u23 Z1580 23),(R (R Z5478 u60 60) u124 124),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u43 Z2249 43),Z6743,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u23 Z310 23),Z3491,Z7411,(R u23 Z310 23)⟩,⟨Z1076,Z4874,Z1076,Z1076⟩,⟨Z1772,(R (R Z5787 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u128 Z2477 128),Z6886,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u26 Z469 26),Z3741,Z7523,(R u26 Z469 26)⟩,⟨Z1212,(R Z5062 u78 78),Z1212,Z1212⟩,⟨Z1976,(R Z6106 u16 16),Z1976,Z1976⟩,⟨(R (R Z2653 u56 56) u60 60),Z6984,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2942,Z7191,(R u1 Z36 1)⟩,⟨Z752,Z4294,Z7720,Z752⟩,⟨Z1430,Z5272,Z1430,Z1430⟩,⟨Z2178,Z6466,Z2178,Z2178⟩⟩,⟨⟨Z188,(R u128 Z3294 128),(R Z7324 u16 16),Z188⟩,⟨Z995,(R (R Z4724 u60 60) u124 124),Z995,Z995⟩,⟨Z1604,Z5671,Z1604,Z1604⟩,⟨(R u45 Z2311 45),(R Z6774 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z357,Z3566,Z7431,Z357⟩,⟨Z1108,(R Z4913 u78 78),Z1108,Z1108⟩,⟨(R u107 Z1827 107),(R (R Z5836 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),Z6913,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3799,Z7573,(R u43 Z531 43)⟩,⟨(R u26 Z1255 26),(R Z5082 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1996,Z6214,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u43 Z3016 43),Z7230,(R u65 Z68 65)⟩,⟨Z813,Z4492,Z7755,Z813⟩,⟨(R u94 Z1493 94),Z5306,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2210 43),Z6542,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3351,(R Z7343 u16 16),(R u65 Z237 65)⟩,⟨Z1017,(R Z4761 u78 78),Z1017,Z1017⟩,⟨(R (R Z1647 u30 30) u64 64),Z5711,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2328 109),Z6803,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z383,Z3619,Z7451,Z383⟩,⟨Z1137,Z4994,Z1137,Z1137⟩,⟨Z1877,Z5972,Z1877,Z1877⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3876,Z7614,(R Z590 u16 16)⟩,⟨(R u26 Z1309 26),(R Z5147 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2048,(R Z6266 u16 16),Z2048,Z2048⟩,⟨(R u120 Z2763 120),(R Z7065 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3143 109),Z7266,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4570,Z7835,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1554 94),(R (R Z5387 u60 60) u124 124),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2230 107),Z6666,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z277,Z3433,(R Z7379 u16 16),Z277⟩,⟨Z1033,Z4798,Z1033,Z1033⟩,⟨(R u128 Z1671 128),Z5755,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2361 109),Z6843,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z401,Z3688,Z7490,Z401⟩,⟨(R u23 Z1159 23),Z5028,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1936 109),Z6044,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z611,(R Z4050 u78 78),Z7644,Z611⟩,⟨Z1382,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1382,Z1382⟩,⟨Z2076,Z6326,Z2076,Z2076⟩,⟨(R Z2808 u56 56),Z7108,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2882 120),(R Z7176 u16 16),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4158 u78 78),Z7692,(R Z693 u16 16)⟩,⟨Z1411,Z5248,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6422,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z174,(R Z3234 u64 64),(R Z7308 u16 16),Z174⟩,⟨Z982,(R (R Z4662 u60 60) u124 124),Z982,Z982⟩,⟨Z1584,Z5498,Z1584,Z1584⟩,⟨(R u107 Z2272 107),Z6753,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z331,Z3500,Z7416,Z331⟩,⟨(R Z1090 u87 87),(R (R Z4886 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1777,(R (R Z5804 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u49 Z2490 49),Z6895,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u26 Z478 26),Z3760,Z7547,(R u26 Z478 26)⟩,⟨Z1238,(R Z5066 u78 78),Z1238,Z1238⟩,⟨Z1984,Z6140,Z1984,Z1984⟩,⟨Z2664,Z6993,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u26 Z2965 26),Z7196,(R u1 Z40 1)⟩,⟨Z758,Z4308,Z7728,Z758⟩,⟨Z1456,Z5278,Z1456,Z1456⟩,⟨Z2195,Z6486,Z2195,Z2195⟩⟩,⟨⟨Z192,(R u128 (R u120 Z3305 120) 128),(R Z7328 u16 16),Z192⟩,⟨Z999,(R Z4733 u78 78),Z999,Z999⟩,⟨Z1611,(R (R Z5684 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z6781,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z365,Z3578,Z7437,Z365⟩,⟨(R u94 Z1123 94),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1837,(R (R Z5851 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R Z6919 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3813,Z7583,(R u107 Z548 107)⟩,⟨(R u26 Z1261 26),(R Z5087 u78 78),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2020,(R Z6235 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R Z7037 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨Z87,(R u107 Z3042 107),Z7238,Z87⟩,⟨(R Z824 u78 78),Z4506,Z7760,(R Z824 u78 78)⟩,⟨(R u94 Z1497 94),(R (R Z5324 u60 60) u124 124),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2216 43),Z6556,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z251,Z3372,(R Z7349 u16 16),Z251⟩,⟨Z1021,Z4772,Z1021,Z1021⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5729 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2332 45),Z6814,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z387,Z3635,Z7465,Z387⟩,⟨(R u94 Z1141 94),Z5000,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨(R u113 Z2551 113),Z6939,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z594,Z3880,Z7621,Z594⟩,⟨(R u26 Z1316 26),(R Z5152 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2053,(R Z6288 u16 16),Z2053,Z2053⟩,⟨(R u120 Z2774 120),Z7074,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨Z141,(R u109 Z3151 109),Z7276,Z141⟩,⟨(R u26 Z900 26),Z4592,Z7849,(R u26 Z900 26)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R (R Z5405 u60 60) u124 124),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u107 Z2235 107),Z6694,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z289,Z3454,(R Z7390 u16 16),Z289⟩,⟨Z1037,Z4844,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5763,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6859,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z405,Z3707,Z7501,Z405⟩,⟨(R u23 Z1163 23),Z5036,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1950,Z6058,Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6966,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z615,Z4078,Z7648,Z615⟩,⟨Z1388,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1388,Z1388⟩,⟨Z2080,Z6336,Z2080,Z2080⟩,⟨(R u120 Z2819 120),Z7118,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z2886 120) 128),(R Z7182 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4180 u60 60) u78 78) u124 124),Z7706,(R (R Z697 u16 16) u30 30)⟩,⟨(R u26 Z1415 26),Z5258,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6436,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z179,(R u128 Z3241 128),(R Z7313 u16 16),Z179⟩,⟨Z986,(R (R Z4684 u60 60) u124 124),Z986,Z986⟩,⟨Z1588,Z5653,Z1588,Z1588⟩,⟨(R Z2294 u124 124),Z6762,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z348,Z3521,Z7421,Z348⟩,⟨Z1095,(R (R Z4901 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1781,(R (R Z5814 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2506 113),Z6899,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3764,Z7558,(R Z507 u78 78)⟩,⟨(R u120 Z1242 120),(R Z5071 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1988,Z6174,Z1988,Z1988⟩,⟨(R Z2678 u124 124),Z6997,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2994 u90 90) u124 124),Z7205,(R u1 Z44 1)⟩,⟨Z774,Z4350,Z7743,Z774⟩,⟨(R (R Z1465 u90 90) u124 124),Z5287,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2199,Z6506,Z2199,Z2199⟩⟩,⟨⟨(R u1 Z206 1),Z3317,(R Z7333 u16 16),(R u1 Z206 1)⟩,⟨Z1003,(R Z4751 u78 78),Z1003,Z1003⟩,⟨(R Z1620 u87 87),Z5696,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2320 109),Z6788,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3595,Z7441,(R Z374 u16 16)⟩,⟨(R u94 Z1129 94),Z4944,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1856,(R (R Z5861 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z6924 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3830,Z7590,(R u107 Z557 107)⟩,⟨Z1293,(R Z5127 u78 78),Z1293,Z1293⟩,⟨Z2032,(R Z6244 u16 16),Z2032,Z2032⟩,⟨Z2742,(R Z7055 u16 16),Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3105,Z7244,(R u1 Z91 1)⟩,⟨Z828,(R (R Z4541 u60 60) u124 124),Z7766,Z828⟩,⟨(R u94 Z1501 94),Z5373,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2222 43),Z6612,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z267,Z3380,(R Z7356 u16 16),Z267⟩,⟨Z1025,(R (R Z4781 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨(R u45 Z2336 45),Z6823,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z391,Z3653,Z7475,Z391⟩,⟨(R u23 Z1151 23),(R (R Z5009 u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1889,Z6008,Z1889,Z1889⟩,⟨(R u113 Z2555 113),Z6944,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z603,Z3884,Z7627,Z603⟩,⟨(R u26 Z1323 26),(R Z5157 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2060,Z6302,Z2060,Z2060⟩,⟨Z2780,Z7079,Z2780,Z2780⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3182 u30 30) u64 64),(R Z7294 u16 16),Z158⟩,⟨Z928,(R (R Z4612 u60 60) u124 124),Z928,Z928⟩,⟨Z1572,(R (R Z5415 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u107 Z2239 107),Z6721,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z296,Z3460,Z7398,Z296⟩,⟨Z1041,Z4859,Z1041,Z1041⟩,⟨Z1742,(R (R Z5771 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6870,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z7507,(R u65 Z434 65)⟩,⟨(R u23 Z1167 23),Z5045,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1959,Z6073,Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z6971,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4110 u60 60) u124 124),Z7664,(R u45 Z622 45)⟩,⟨Z1393,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1393,Z1393⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨(R u120 Z2869 120),Z7134,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u113 Z2924 113),(R Z7186 u16 16),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R (R Z4244 u60 60) u124 124),Z7713,(R Z747 u16 16)⟩,⟨Z1421,Z5267,Z1421,Z1421⟩,⟨Z2170,Z6450,Z2170,Z2170⟩⟩,⟨⟨Z184,Z3252,(R Z7318 u16 16),Z184⟩,⟨Z991,(R (R Z4700 u60 60) u124 124),Z991,Z991⟩,⟨(R u23 Z1592 23),Z5665,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2305 45),(R Z6767 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3547,Z7427,(R Z352 u87 87)⟩,⟨Z1101,(R Z4909 u78 78),Z1101,Z1101⟩,⟨Z1807,(R (R Z5825 u60 60) u124 124),Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6905,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3774,Z7567,(R (R Z511 u78 78) u90 90)⟩,⟨(R u120 Z1246 120),(R Z5078 u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1992,Z6186,Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z7013,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2998 u90 90) u124 124),Z7223,(R u65 Z64 65)⟩,⟨Z809,Z4474,Z7749,Z809⟩,⟨(R Z1488 u30 30),Z5301,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2203,Z6518,Z2203,Z2203⟩⟩,⟨⟨(R u65 Z227 65),Z3325,(R Z7338 u16 16),(R u65 Z227 65)⟩,⟨Z1007,(R Z4757 u78 78),Z1007,Z1007⟩,⟨(R Z1624 u87 87),(R (R Z5705 u60 60) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2324 109),Z6794,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3615,Z7447,(R Z379 u16 16)⟩,⟨Z1133,(R (R Z4963 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1866,(R (R Z5872 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z6928 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z579,Z3868,Z7595,Z579⟩,⟨(R Z1302 u90 90),(R Z5137 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2043,(R Z6252 u16 16),Z2043,Z2043⟩,⟨(R Z2757 u56 56),(R Z7060 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3134 109),Z7251,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4546,Z7810,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z5377,Z1510,Z1510⟩,⟨(R u107 Z2226 107),Z6630,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z271,Z3397,(R Z7360 u16 16),Z271⟩,⟨Z1029,Z4791,Z1029,Z1029⟩,⟨(R u94 Z1665 94),(R (R Z5750 u60 60) u124 124),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2356 109),Z6835,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z395,Z3677,Z7483,Z395⟩,⟨(R u23 Z1155 23),Z5020,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1924 109),(R Z6037 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2574,Z6953,Z2574,Z2574⟩⟩,⟨⟨Z607,(R (R Z4037 u60 60) u124 124),Z7638,Z607⟩,⟨Z1360,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1360,Z1360⟩,⟨(R Z2072 u56 56),Z6310,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u23 Z2802 23),Z7101,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨Z162,(R u128 (R u94 Z3197 94) 128),(R Z7299 u16 16),Z162⟩,⟨(R Z933 u90 90),Z4626,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R (R Z5461 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u43 Z2243 43),Z6733,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z300,Z3465,Z7405,Z300⟩,⟨(R u23 Z1046 23),(R (R Z4865 u60 60) u124 124),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1768,(R (R Z5780 u60 60) u124 124),Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z6876,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,Z7516,(R u65 Z449 65)⟩,⟨(R u23 Z1204 23),(R (R Z5055 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1968,Z6085,Z1968,Z1968⟩,⟨(R (R Z2649 u56 56) u60 60),Z6977,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4118,Z7673,(R u45 Z634 45)⟩,⟨Z1399,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1399,Z1399⟩,⟨Z2088,Z6364,Z2088,Z2088⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7158,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41026 ok41026)
