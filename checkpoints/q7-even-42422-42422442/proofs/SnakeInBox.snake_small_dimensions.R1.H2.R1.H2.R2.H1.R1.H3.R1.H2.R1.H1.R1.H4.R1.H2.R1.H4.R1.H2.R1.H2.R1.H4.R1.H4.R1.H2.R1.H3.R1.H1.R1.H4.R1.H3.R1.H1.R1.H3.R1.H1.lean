import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s36524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072827) (lf 8560054943508725055508) (lf 57349)) (node (lf 101716168335525) (lf 12886237248) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 113263388508236) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 116009617293350) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3318163) (lf 747687702123823140) (lf 92918464454789)) (node (lf 16040583335) (lf 918841538581725238) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 9150404808059149271080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 738665108095467528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3277117) (lf 140748628918310) (lf 1204243)) (node (lf 34638441930791) (lf 13691387980) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 7600923349557583544374) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503521126143666995278) (lf 855758700152324104) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 123708011454623) (lf 3342701) (lf 882806686598266936) (lf 123708011454623)) (node (lf 35738356211743) (lf 105563719991326) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 9150666030031676768320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306159701) (lf 107756703416332) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1204363) (lf 139105067245805) (lf 936842191719497770) (lf 1204363)) (node (lf 128104984289417) (lf 16107044931) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 136354475212896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 950357389721616432) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3293455) (lf 9002803831672416895012) (lf 10403045515)) (node (lf 11879686289) (lf 954870335869190202) (lf 11879686289) (lf 11879686289)) (node (lf 1062970472298815684) (lf 8855337967672552390696) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449960491) (lf 6789068426640514777096) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408773) (lf 3408201) (lf 8560145027595900534826) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 864783497096069160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 9298239977124063477814) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 8781587002582412951560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1315106069458231330) (lf 3252619) (lf 140750239547452) (lf 1315106069458231330)) (node (lf 12819325087) (lf 123156577386536) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 116007603634184) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028053) (lf 140753326931980) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10000343173) (lf 16577847487) (lf 936849888300892216) (lf 10000343173)) (node (lf 15772000427) (lf 1080971123556745246) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 7379517371482252951582) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 950367285863284792) (lf 7449927719) (lf 7449927719))) (node (node (lf 1216014782356905994) (lf 3309861) (lf 1153025969217847332) (lf 1216014782356905994)) (node (lf 132503030800529) (lf 1135012670153392192) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434573) (lf 1135007173199233078) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 6567788562548890320904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 3424597) (lf 1044931877553012784) (lf 1269907)) (node (lf 16711622825) (lf 131952939237488) (lf 16711622825) (lf 16711622825)) (node (lf 1777875) (lf 8855355991966666555450) (lf 1777875) (lf 1777875)) (node (lf 132507192107217) (lf 792714901499052044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10847144912192639614982) (lf 3383707) (lf 140753461166140) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 109963377180726) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 116009617113100) (lf 1843297) (lf 1843297)) (node (lf 16712130743) (lf 8781388847497343172622) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134610055) (lf 141304224751857) (lf 1062963872007028816) (lf 10134610055)) (node (lf 12819243179) (lf 109964250415176) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 8855355976573503766558) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 17180549180) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 88520417992841) (lf 3309873) (lf 6789194543922755797030) (lf 88520417992841)) (node (lf 16443187379) (lf 1117009268907638868) (lf 16443187379) (lf 16443187379)) (node (lf 132505178595473) (lf 1117004869317623884) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104396091565) (lf 7674638242969750470664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302559) (lf 3514795) (lf 1153035865627951152) (lf 1302559)) (node (lf 105015911211163) (lf 1080973871396290632) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 9298059838636526469184) (lf 8120967257) (lf 8120967257)) (node (lf 132506789224625) (lf 91263491948556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 26940786663433) (lf 131954482741360) (lf 8707908152260916215888) (lf 26940786663433)) (node (lf 55531042086981) (lf 138550948364346) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 116008006680590) (lf 843877) (lf 843877)) (node (lf 141303956283609) (lf 1062927584633257998) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 155655) (lf 2056435) (lf 140747420958740) (lf 155655)) (node (lf 128104984289447) (lf 13691543628) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 136353133035596) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 950356289807319082) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3211529) (lf 8560036937906308562980) (lf 900799099506311300)) (node (lf 1071961176731369638) (lf 1080971125167358006) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114897932) (lf 7600896320263237877800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 882780298318807048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013707411) (lf 3408193) (lf 1153035864956862502) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 16107307120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 7822320307239519846454) (lf 1745107) (lf 1745107)) (node (lf 16175194343) (lf 1062924286098374664) (lf 16175194343) (lf 16175194343))) (node (node (lf 123708011454609) (lf 3285391) (lf 1071957873766400056) (lf 123708011454609)) (node (lf 12953575611) (lf 116558836432926) (lf 12953575611) (lf 12953575611)) (node (lf 1810587) (lf 8265060189303468556360) (lf 1810587) (lf 1810587)) (node (lf 68727329300565) (lf 130849266171916) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609606975724) (lf 855780696961564720) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 16912769148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 138555109113976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 950373882396278832) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820593553129611) (lf 3227925) (lf 7674647265562168016932) (lf 909820593553129611)) (node (lf 16174686377) (lf 1080971125435793466) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 9150503887250951602216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 87970057519112) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3293515) (lf 8560226092389193351210) (lf 3691241495)) (node (lf 66524816023607) (lf 954855489643642920) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 7822284280641524072506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 1153049057083326472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95119098552453) (lf 3449251) (lf 1071964470836232252) (lf 95119098552453)) (node (lf 1564831) (lf 12215222326) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 950356287525617672) (lf 15101305037) (lf 15101305037)) (node (lf 139104664461525) (lf 7674512145478718750734) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 140753999085758) (lf 107762877497404) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 878301994170105896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906121) (lf 8855256897381701435422) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 1071972722139840568) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3227943) (lf 1153029267752779812) (lf 113809185431691)) (node (lf 11289668611578869858322) (lf 954873085252239432) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 1080966176693944378) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788193594314408012) (lf 8560036922513145774088) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10671579275) (lf 3424599) (lf 7231979457584931782704) (lf 10671579275)) (node (lf 34638710399019) (lf 1116992772810670134) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 8855392020763685584954) (lf 1728711) (lf 1728711)) (node (lf 132507192074417) (lf 114359947362316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100616656707719) (lf 1597584) (lf 8560226103384309628990) (lf 100616656707719)) (node (lf 1153027620231119024) (lf 123157516910646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 116010825220108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2023607) (lf 6494019603950962294798) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13356032135) (lf 141304224555201) (lf 1062977066146562152) (lf 13356032135)) (node (lf 11879637135) (lf 131952939393136) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 9298113863140357341214) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 1044951125180874820) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114909770817679) (lf 3277107) (lf 8560081975002093977638) (lf 114909770817679)) (node (lf 12416491669) (lf 1117024662070427760) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353741) (lf 1117024660526923888) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 1153018270757289992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777367054) (lf 3309923) (lf 1153049059767681072) (lf 10551960982613777367054)) (node (lf 1126004372998078634) (lf 1008918476381487180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 9298077853035035983936) (lf 16711885013) (lf 16711885013)) (node (lf 8892402629997261095088) (lf 1044928579017981964) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727112241161) (lf 10940039198) (lf 1153051260938453072) (lf 57727112241161)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 116009886548010) (lf 876647) (lf 876647)) (node (lf 141303956054201) (lf 8781532962685419290638) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 855774099891798052) (lf 1138821)) (node (lf 101716705222821) (lf 14228414548) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 131955220676686) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 950363986388828202) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812294115631236) (lf 3178765) (lf 6567833613938326896676) (lf 900812294115631236)) (node (lf 1450033) (lf 878307492936286266) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 7527136365566029725736) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 140746615259144) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243039678052057092) (lf 3547567) (lf 7674638261661448142890) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 837756401773658142) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9150503894947532996662) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 7231979435594699227144) (lf 16175194319) (lf 16175194319))) (node (node (lf 352291) (lf 3482023) (lf 8560226100085774745656) (lf 352291)) (node (lf 12953575583) (lf 138549069316126) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 9150512914241415659596) (lf 2056395) (lf 2056395)) (node (lf 13724936103172250566740) (lf 1044939574134423564) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 2483101701) (lf 1153060609204256988) (lf 1062946279820984368) (lf 2483101701)) (node (lf 1400875) (lf 107213927727134) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7600815249972386922526) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 140751649767472) (lf 15906676901) (lf 15906676901))) (node (node (lf 147339658502154) (lf 3408159) (lf 8560118002699601379364) (lf 147339658502154)) (node (lf 106114751766697) (lf 927847087293972544) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071971074416656582) (lf 9150512894450206359592) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040943819) (lf 6493992579054663139336) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3457357) (lf 7674647272159237783600) (lf 12282224791)) (node (lf 1405189058262908968) (lf 1134999474738790440) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 729111) (lf 9298023806540972556346) (lf 729111) (lf 729111)) (node (lf 62129722499121) (lf 87970459795468) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611185285) (lf 3219847) (lf 1071971067906097212) (lf 11611185285)) (node (lf 35738356228145) (lf 13691617356) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 828737104602660872) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618513108) (lf 936836692953399310) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1006706695) (lf 17249050849) (lf 130852622024764) (lf 1006706695)) (node (lf 130304007577765) (lf 1116999921246863400) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 7379562407478526738462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 116011630624828) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3195179) (lf 1153035864822644772) (lf 10671497359)) (node (lf 12550856883) (lf 1135017070347386952) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 954873083708735560) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873069) (lf 765686707470549000) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10805797013) (lf 3440987) (lf 7674728336952530599984) (lf 10805797013)) (node (lf 33539064422427) (lf 1080966174814896186) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 9298239979323086733370) (lf 1630359) (lf 1630359)) (node (lf 141303419347177) (lf 747687700647411724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15503515783) (lf 11543904323) (lf 8781587035567761784900) (lf 15503515783)) (node (lf 1153027619828400288) (lf 105565599039546) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123709622460577) (lf 127557509644300) (lf 123709622460577) (lf 123709622460577)) (node (lf 13872496543863466164312) (lf 7674638246268285353998) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1188989884648439812) (lf 9482761497348356702400) (lf 1071986464424575084) (lf 1188989884648439812)) (node (lf 16040468623) (lf 136352529481848) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162635) (lf 918828893258481704) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404841) (lf 1062965524495695952) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114910844559497) (lf 3506487) (lf 828753594928267302) (lf 114910844559497)) (node (lf 101167016476820) (lf 1135043458626453624) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085524113) (lf 7527109351664846848054) (lf 123709085524113) (lf 123709085524113)) (node (lf 8855504637150434525356) (lf 7010591485112017682440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 855771900802187406) (lf 3228009) (lf 1044932977064640562) (lf 855771900802187406)) (node (lf 68723839311931) (lf 1080977169931173966) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867454554312) (lf 9150512907644345892928) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1990771) (lf 936845484885409804) (lf 1990771) (lf 1990771))) (node (node (lf 31338833158153) (lf 1409187) (lf 1153051262549065832) (lf 31338833158153)) (node (lf 125908377247941) (lf 138551351017536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 17181179987) (lf 1892581) (lf 1892581)) (node (lf 9445854497302812229816) (lf 1153035863346249742) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 1071946882005975076) (lf 1138823)) (node (lf 128105521160357) (lf 15033172035) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 131955623329876) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1062965521945559082) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3293453) (lf 7231916400593078714404) (lf 2885787659)) (node (lf 167133284016168) (lf 918841538850160698) (lf 167133284016168) (lf 167133284016168)) (node (lf 990906280989769924) (lf 8855301938875533361192) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925227) (lf 6789041405042750504968) (lf 1925227) (lf 1925227))) (node (node (lf 14295408787) (lf 3260741) (lf 936842186350624810) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1008893187614048286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 8855392018564662329398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958119) (lf 7674728314962298044424) (lf 1958119) (lf 1958119))) (node (node (lf 1400995) (lf 3228021) (lf 882809985133166652) (lf 1400995)) (node (lf 105015911309471) (lf 105564391079976) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 9298239989218691383372) (lf 1810525) (lf 1810525)) (node (lf 139104664576213) (lf 1071971067906097164) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 17249001711) (lf 140749435043890) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 918841536971112478) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035269) (lf 819749700785061918) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1062965522482430002) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3178789) (lf 1098968476816998436) (lf 43432789794827)) (node (lf 132504104607917) (lf 1008911880586788928) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071970524325265550) (lf 837769597792239670) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 2080595987) (lf 3457359) (lf 8560118009296671146032) (lf 2080595987)) (node (lf 136902151184567) (lf 112161729937484) (lf 136902151184567) (lf 136902151184567)) (node (lf 974919) (lf 8855337977568157040698) (lf 974919) (lf 974919)) (node (lf 13577312605488242360368) (lf 78069352218636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10846928731713944436742) (lf 3441021) (lf 140753058463804) (lf 10846928731713944436742)) (node (lf 1441187619047669808) (lf 16644407416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2072797) (lf 1044951121154342920) (lf 2072797) (lf 2072797)) (node (lf 8121147447) (lf 6125057700878335901710) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9597689991) (lf 17249018049) (lf 936856485370658884) (lf 9597689991)) (node (lf 129754184655018) (lf 100067102187574) (lf 129754184655018) (lf 129754184655018)) (node (lf 5302231115) (lf 9150449838557864919070) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 129756532932668) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671480967) (lf 3326251) (lf 765703200144965670) (lf 10671480967)) (node (lf 16308986035) (lf 1008918479804039244) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595529) (lf 927853684967718988) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091621) (lf 6789194527430081380360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 120957017735316) (lf 3408225) (lf 8560226095687728234544) (lf 120957017735316)) (node (lf 94905178124558541550665754) (lf 1080969473349779520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 7822320312737077985344) (lf 6510288981) (lf 6510288981)) (node (lf 141303419347121) (lf 1044925280483049484) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31338833174565) (lf 109962102702152) (lf 1153049061109858372) (lf 31338833174565)) (node (lf 1630403) (lf 116560715481146) (lf 1630403) (lf 1630403)) (node (lf 1013430876934635680) (lf 950352989393338382) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 13872496542763149099064) (lf 1153018271159943182) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1188989886728839172) (lf 3252619) (lf 6272640672762163413028) (lf 1188989886728839172)) (node (lf 12819193999) (lf 864791194952532022) (lf 12819193999) (lf 12819193999)) (node (lf 44535388872717) (lf 1135001675372658728) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 140753326932051) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 936845489248256136) (lf 3391803) (lf 936839987327369254) (lf 936845489248256136)) (node (lf 134152767963284) (lf 12214992950) (lf 134152767963284) (lf 134152767963284)) (node (lf 8265082710607389065360) (lf 9150422830154240180278) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999))) (node (node (lf 12953329823) (lf 3195245) (lf 1153025970157371442) (lf 12953329823)) (node (lf 173731159212093) (lf 92369580261406) (lf 173731159212093) (lf 173731159212093)) (node (lf 761883) (lf 9298113881832055013440) (lf 761883) (lf 761883)) (node (lf 16846315699) (lf 1098975073886666764) (lf 16846315699) (lf 16846315699))) (node (node (lf 57728186064937) (lf 12214362166) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 950352991003951142) (lf 1876131) (lf 1876131)) (node (lf 2056315) (lf 1153051256509267982) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90117) (lf 16980599027) (lf 7674638249566820237332) (lf 90117)) (node (lf 92919941079177) (lf 13087801408) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912860231) (lf 116561923440716) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 950367284655325222) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3350935) (lf 7010510435711887654948) (lf 110510650499205)) (node (lf 16040386703) (lf 954870335600754742) (lf 16040386703) (lf 16040386703)) (node (lf 100344237589254090412032012) (lf 7084387486198430908456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 792708304429219848) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 3326269) (lf 8560145025396877279270) (lf 3422724115)) (node (lf 34638441930775) (lf 13825605710) (lf 34638441930775) (lf 34638441930775)) (node (lf 696403) (lf 8265006136212335362102) (lf 696403) (lf 696403)) (node (lf 1648379043718709326) (lf 882780298319200264) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 12953329809) (lf 3162479) (lf 936849882932019256) (lf 12953329809)) (node (lf 34638576148511) (lf 109961766567966) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 9298239982621621616704) (lf 1810643) (lf 1810643)) (node (lf 68727329415253) (lf 114354578489356) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335435) (lf 141304224719085) (lf 140748898172970) (lf 1335435)) (node (lf 128105521160329) (lf 16107724912) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 138553498501216) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 950360688256548912) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3326223) (lf 1153018272636338212) (lf 11476787339)) (node (lf 16174686381) (lf 1008908582051905594) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 9150485872852442087464) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 7674512142180183867400) (lf 8255266859) (lf 8255266859))) (node (node (lf 1237015) (lf 3424585) (lf 1153025969620500522) (lf 1237015)) (node (lf 9076653868811560468630) (lf 900812294115098664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 9298276005921082507318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946257) (lf 9002947931467330224136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348921001831055364) (lf 3375481) (lf 936856480001851452) (lf 10773348921001831055364)) (node (lf 12819292319) (lf 131952670539816) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 950349690455752712) (lf 8389369941) (lf 8389369941)) (node (lf 16980582645) (lf 140753461166092) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11074084997) (lf 140754267586798) (lf 1044936279357980728) (lf 11074084997)) (node (lf 102815948431499) (lf 1116999920575774750) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668971721) (lf 7527091324072197799966) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 950373882933149752) (lf 6912794663) (lf 6912794663))) (node (node (lf 1216014782356905990) (lf 3326245) (lf 7674728330355460833316) (lf 1216014782356905990)) (node (lf 132504104607889) (lf 918844288233209928) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 918836590108311610) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792429645) (lf 6789149491433807593480) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1269899) (lf 3473749) (lf 1062946276330930224) (lf 1269899)) (node (lf 1116998273120780456) (lf 136350985748600) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777863) (lf 7822347331036307374138) (lf 1777863) (lf 1777863)) (node (lf 132507192107185) (lf 882786895388639244) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282306727) (lf 1179683) (lf 140753863868476) (lf 12282306727)) (node (lf 141300197695649) (lf 112162400469046) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 116009885581324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2023667) (lf 6494001589552452780046) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208351879) (lf 141304224751841) (lf 1071971071261786192) (lf 11208351879)) (node (lf 11879669903) (lf 112163273670732) (lf 11879669903) (lf 11879669903)) (node (lf 15772262603) (lf 8265069173412979130398) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 17181597756) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 97316511015049) (lf 3162419) (lf 792724797909237798) (lf 97316511015049)) (node (lf 12013838485) (lf 1080987068958376032) (lf 12013838485) (lf 12013838485)) (node (lf 123709085556937) (lf 1135019267827138636) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 8560081958509419560968) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960965571011592206) (lf 3539297) (lf 8707908134668730171440) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 1117002668415320136) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 8265060184905422045248) (lf 8120901705) (lf 8120901705)) (node (lf 141303419117745) (lf 855775192826560524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57727649128487) (lf 136350381768824) (lf 8781695128555888640080) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 936826793389326350) (lf 876645) (lf 876645)) (node (lf 141303956283577) (lf 140747018305550) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 8781587009179482718228) (lf 155659)) (node (lf 101716168335497) (lf 13691805772) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 138552156323916) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 950357389318963242) (lf 1597603) (lf 1597603))) (node (node (lf 7379454313395251101828) (lf 3227913) (lf 1153012775078117412) (lf 7379454313395251101828)) (node (lf 1071953479747289230) (lf 1116999922186387510) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323595) (lf 7822257249148155150376) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 936823494652559368) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 9003074048749571244070) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 16644178040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 1071931485487333384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1008911880453079184) (lf 3342703) (lf 140749836877880) (lf 1008911880453079184)) (node (lf 12953575607) (lf 123155906297886) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 8855355999663247949896) (lf 1728715) (lf 1728715)) (node (lf 13724936103172250681444) (lf 134148203708428) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1089541) (lf 1153060609606975708) (lf 882802294725836848) (lf 1089541)) (node (lf 8560118005452542083208) (lf 16913031292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754491495030974873608) (lf 6862945487022662680606) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241445) (lf 1062965522348212272) (lf 15638241445) (lf 15638241445))) (node (node (lf 147335430619140) (lf 3277077) (lf 8560090981101837107236) (lf 147335430619140)) (node (lf 12953460881) (lf 1116999922454822970) (lf 12953460881) (lf 12953460881)) (node (lf 100948774286038799349235726) (lf 9298077839840896450600) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 936836692550746120) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3375437) (lf 1153035865225297962) (lf 10671546515)) (node (lf 66524279136297) (lf 1008898685172187176) (lf 66524279136297) (lf 66524279136297)) (node (lf 729171) (lf 8265006138411358617658) (lf 729171) (lf 729171)) (node (lf 62129856716849) (lf 8781713103371979554824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 125905692598437) (lf 3506553) (lf 140750642249788) (lf 125905692598437)) (node (lf 1581121) (lf 12483657786) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 950357387037261832) (lf 16980386013) (lf 16980386013)) (node (lf 16980549861) (lf 738678309348737038) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221798021) (lf 137455464202430) (lf 114359947362364) (lf 13221798021)) (node (lf 97318390292645) (lf 837761900606865448) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 9150404802561591132190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1098994319904112696) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3309863) (lf 8560226089090658467876) (lf 87420906365063)) (node (lf 11289920815357227327522) (lf 1008916280780783688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 1116994973712973882) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788191944845590604) (lf 1153012773199069192) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12550660251) (lf 3539287) (lf 8560145030894435418160) (lf 12550660251)) (node (lf 33539064487979) (lf 1135007171320184886) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 9150593969139103825978) (lf 2023635) (lf 2023635)) (node (lf 141303419363537) (lf 127554087092236) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 127005875314855) (lf 89620802043934) (lf 8707908142365311565886) (lf 127005875314855)) (node (lf 1153027620231119008) (lf 131953610063926) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457315920) (lf 14160461836) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16577781943) (lf 7231889366900686536718) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7305658333200028598407) (lf 141303956250849) (lf 1071984265401319528) (lf 7305658333200028598407)) (node (lf 16040468647) (lf 131952938975299) (lf 16040468647) (lf 16040468647)) (node (lf 8634004080183119200394) (lf 9298167906335885885470) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 1062965523690389572) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114910844559503) (lf 3309875) (lf 1153018272770555942) (lf 114910844559503)) (node (lf 16443187365) (lf 1135039055815114787) (lf 16443187365) (lf 16443187365)) (node (lf 123709085556881) (lf 1135039059036438640) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127393965) (lf 7674647250169005228040) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86441664369572064459407374) (lf 3342691) (lf 8781713125362212110384) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 1080976070419546188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 7822347334334842257472) (lf 15101272265) (lf 15101272265)) (node (lf 9445818464107209818288) (lf 96761050169356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31339370061861) (lf 13087522846) (lf 1153052360450097232) (lf 31339370061861)) (node (lf 125907840344261) (lf 123158187999296) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 116010826072120) (lf 942183) (lf 942183)) (node (lf 136904835801273) (lf 1153029266276384782) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 882795697656070180) (lf 1204357)) (node (lf 97318121808009) (lf 14228676692) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 136353267253326) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 950367284923760682) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3195149) (lf 6789194542823244169252) (lf 1138699)) (node (lf 62126769446953) (lf 900822190994817082) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306960662733) (lf 7600923341861002149928) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 6051171642093026263048) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243039678052057092) (lf 3178821) (lf 8560081977201117233194) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 864777999537930270) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 9298077847537477845046) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943823) (lf 7674701293364533772296) (lf 16040943823) (lf 16040943823))) (node (node (lf 417827) (lf 3506545) (lf 1153035866164822072) (lf 417827)) (node (lf 1581247) (lf 11544100904) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 8855392030659290234956) (lf 1663131) (lf 1663131)) (node (lf 139104933028083) (lf 1071964470836232204) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630585349) (lf 17249034487) (lf 1071953479075741744) (lf 4630585349)) (node (lf 1342104577679573002) (lf 864780749256523806) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128107132035271) (lf 7822176178857304195102) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 950360688390766642) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006482449645572) (lf 3440927) (lf 1153022670682914852) (lf 1207006482449645572)) (node (lf 97318390276241) (lf 927848738507571264) (lf 97318390276241) (lf 97318390276241)) (node (lf 936862535504150670) (lf 8855392010868080934952) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3490125) (lf 8560090987698906873904) (lf 12282159239)) (node (lf 12953526455) (lf 100067102031926) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 7527172404258653405242) (lf 680007) (lf 680007)) (node (lf 62129454063665) (lf 738668406630367244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15369347237) (lf 3375485) (lf 140751447654460) (lf 15369347237)) (node (lf 35738222010417) (lf 14228488276) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 116007604027400) (lf 1810645) (lf 1810645)) (node (lf 2023543) (lf 1071944681774759950) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 17249050817) (lf 17181179964) (lf 2617319431)) (node (lf 96768634470564) (lf 1134999476013858856) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560262142083443769480) (lf 7527136360068471586846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 116012436029500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 3244331) (lf 1153049058962374692) (lf 13892722831)) (node (lf 12282388627) (lf 927853686511222860) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 1008916279237279816) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639757) (lf 7231889363602151653384) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832378005) (lf 3490139) (lf 8560172052492199690288) (lf 14832378005)) (node (lf 67624059232299) (lf 1116994971833925690) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 9298276008120105762874) (lf 2023575) (lf 2023575)) (node (lf 132507057856721) (lf 792723697592205324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8486322021408760414342) (lf 13087637648) (lf 9002947964452679057476) (lf 8486322021408760414342)) (node (lf 565315) (lf 109963645616186) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 129756532932620) (lf 141302345441441) (lf 141302345441441)) (node (lf 13872496543863466164280) (lf 8560081961807954444302) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 1099008062188847212) (lf 9740205152082650513412)) (node (lf 12819194023) (lf 138551552737404) (lf 12819194023) (lf 12819194023)) (node (lf 59928551710789) (lf 954857690277511208) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 1062977069569114216) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844690577) (lf 3178809) (lf 8560118003799113007142) (lf 114910844690577)) (node (lf 134152768077988) (lf 10604380190) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178546321) (lf 7822257256844736544822) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298240007368015970476) (lf 7231952413996934955016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 855771900802154638) (lf 3309929) (lf 1062947375842558002) (lf 855771900802154638)) (node (lf 173727132655674) (lf 1080987065535823968) (lf 173727132655674) (lf 173727132655674)) (node (lf 761939) (lf 9298086860234290741312) (lf 761939) (lf 761939)) (node (lf 7986913395) (lf 1044931877552914444) (lf 7986913395) (lf 7986913395))) (node (node (lf 57728185999397) (lf 1597612) (lf 1153052362060709992) (lf 57728185999397)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 950352990869733412) (lf 1925349) (lf 1925349)) (node (lf 9187586568371679461560) (lf 8781695092272004923406) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204359) (lf 14020088513050675216444) (lf 140748495519780) (lf 1204359)) (node (lf 128104447385737) (lf 15033983072) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 136353669906516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1071972721200316458) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3326221) (lf 7674638258362913259556) (lf 5033271307)) (node (lf 1369155863667154984) (lf 927843788759089210) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1062963875027697860) (lf 9150449844055423057960) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976939) (lf 7674485120582419595272) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220741) (lf 3293509) (lf 1044928579018129450) (lf 1220741)) (node (lf 9076653869361651925158) (lf 1116979578671136798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 9150539923744552026166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911055) (lf 1153029265873731592) (lf 16040911055) (lf 16040911055))) (node (node (lf 1466531) (lf 3277173) (lf 936853181466918972) (lf 1466531)) (node (lf 12819325111) (lf 109962437656616) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 9150593980134220103758) (lf 6510321749) (lf 6510321749)) (node (lf 16980549875) (lf 140751447654412) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483200005) (lf 17249001663) (lf 101165807665208) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 954870333990141982) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 1008900885134966814) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1071972721737187378) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794823) (lf 3195173) (lf 140748494700580) (lf 43432789794823)) (node (lf 132503030833297) (lf 1080969474624847936) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 918834391085056054) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 8781388844198808289288) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080595979) (lf 3490127) (lf 1153022671488221232) (lf 2080595979)) (node (lf 136901614297257) (lf 113261241565262) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 7600977394952135344186) (lf 581655) (lf 581655)) (node (lf 13577312604388730732592) (lf 936826793187459084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10847144912192706764834) (lf 3473789) (lf 1071986461069115452) (lf 10847144912192706764834)) (node (lf 106115691389089) (lf 16912842876) (lf 106115691389089) (lf 106115691389089)) (node (lf 794719) (lf 1062965519663857672) (lf 794719) (lf 794719)) (node (lf 16712130803) (lf 6493992582353198022670) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10134560903) (lf 17248952545) (lf 1044942876427747396) (lf 10134560903)) (node (lf 129753983303844) (lf 107214598930486) (lf 129753983303844) (lf 129753983303844)) (node (lf 7181279307) (lf 9298023791147809767454) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 129749620613180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706439) (lf 3178801) (lf 7010528451209908797478) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1080976073842098252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 954875282731991116) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057823949) (lf 792708305234821128) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14765260954) (lf 3440993) (lf 8707800048277673082928) (lf 14765260954)) (node (lf 94905178124558541550600218) (lf 1135012668878323776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 8265042170506912530496) (lf 5973385289) (lf 5973385289)) (node (lf 132507057660081) (lf 1062939679260966924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 22542605918217) (lf 109964250185800) (lf 1153051260133146692) (lf 22542605918217)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691488) (lf 950356287928270862) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141303956300009) (lf 7674647253467540111374) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 92918464454791) (lf 3260675) (lf 6494001601647080685604) (lf 92918464454791)) (node (lf 16040583339) (lf 878307492667850806) (lf 16040583339) (lf 16040583339)) (node (lf 59928820162573) (lf 6863008542915004121128) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 140753327775852) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 936845490254913678) (lf 3178813) (lf 1044926379994873894) (lf 936845490254913678)) (node (lf 1499191) (lf 12483428410) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 9297996782744185028662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856929871) (lf 8781478916191355863048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 15100813471) (lf 3244397) (lf 8560226096787239862322) (lf 15100813471)) (node (lf 1564735) (lf 11544018974) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 8855446067257749012544) (lf 1007691) (lf 1007691)) (node (lf 9224480056519836713138) (lf 140749299908620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727649128457) (lf 13087719478) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 131954818023496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 950356289538883622) (lf 1925351) (lf 1925351)) (node (lf 8389615731) (lf 936836693356052500) (lf 8389615731) (lf 8389615731)))))) (node (node (node (node (node (lf 155653) (lf 16980599019) (lf 8560081965106489327636) (lf 155653)) (node (lf 128104447402149) (lf 13423108168) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181895) (lf 123158993305676) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 1062965521677123622) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3514795) (lf 7231871364596804927524) (lf 110512261177481)) (node (lf 16040583311) (lf 1008906383028650038) (lf 16040583311) (lf 16040583311)) (node (lf 100344827885064449117683724) (lf 7379535391378320605224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 828737101985054728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3350935) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 65425170178103) (lf 14228258900) (lf 65425170178103) (lf 65425170178103)) (node (lf 942163) (lf 9150449851752004452406) (lf 942163) (lf 942163)) (node (lf 1648379043718676558) (lf 936823494652952584) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 15100813457) (lf 3211631) (lf 1044936275599523896) (lf 15100813457)) (node (lf 12953575611) (lf 112160789856286) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 9298276011418640646208) (lf 1810635) (lf 1810635)) (node (lf 68727597867093) (lf 127550328635404) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597579) (lf 141304224653533) (lf 828759099197292592) (lf 1597579)) (node (lf 6789194545579406164104) (lf 16644333688) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333745161) (lf 136355548954736) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 116010288382000) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3178773) (lf 801730897652367396) (lf 11476885643)) (node (lf 12953460905) (lf 1008913531397734458) (lf 12953460905) (lf 12953460905)) (node (lf 61028331806735) (lf 8265060171711282511912) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 792721504474628104) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080563219) (lf 3457353) (lf 7674728333653995716650) (lf 2080563219)) (node (lf 1515577) (lf 918826692624613416) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 7379562422871689527354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 1153035862943596552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1315106069256880132) (lf 3408249) (lf 1044942872669356092) (lf 1315106069256880132)) (node (lf 1564855) (lf 136350717116456) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 950350789967396872) (lf 8389369933) (lf 8389369933)) (node (lf 16712114405) (lf 6272559595874242691086) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13221568645) (lf 140754267586750) (lf 140749837697080) (lf 13221568645)) (node (lf 12550758539) (lf 1135014319085289502) (lf 12550758539) (lf 12550758539)) (node (lf 119311039013001) (lf 7822239229252087496734) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1044951124375568440) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3162407) (lf 8560172045895129923620) (lf 87420906365067)) (node (lf 8855301943827363070096) (lf 927851487487967304) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843434569) (lf 954865387127341114) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788193594314408036) (lf 747672308961034248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1532059) (lf 3490133) (lf 1071953475719888944) (lf 1532059)) (node (lf 1531963) (lf 900819990696493110) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 8855364999165921312826) (lf 2023641) (lf 2023641)) (node (lf 141303419363561) (lf 90170691190796) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11342766215) (lf 1335440) (lf 7674728344649111994430) (lf 11342766215)) (node (lf 141300197630113) (lf 113261912113206) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 116010288283660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16577880247) (lf 747675607495917582) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355835527) (lf 141304224686305) (lf 1098992669026058320) (lf 13355835527)) (node (lf 16040468651) (lf 116561320181844) (lf 16040468651) (lf 16040468651)) (node (lf 13758980235) (lf 8855364983772758523934) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 17180647484) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114908697059465) (lf 3195187) (lf 7010555472807673069606) (lf 114908697059465)) (node (lf 16443138213) (lf 1117015865977405536) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 1008919577772163150) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 8707655911099364409352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777399830) (lf 3162467) (lf 8781695110963702595632) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 1135017066924834888) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 8855355995265201438784) (lf 15101272277) (lf 15101272277)) (node (lf 9445818464107210014928) (lf 1062940778772611084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31338833174537) (lf 136352529252472) (lf 1153049061915164752) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 936826794194632718) (lf 942181) (lf 942181)) (node (lf 141303956185305) (lf 8560145012202737745934) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056379) (lf 747687708834709540) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 13825761358) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 950360687853895722) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3293449) (lf 6567806592340562624548) (lf 900812293645844612)) (node (lf 1071961176731369614) (lf 864793393975787578) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886871749) (lf 9150422822457658785832) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 1044909887320064008) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3506497) (lf 1153051258119880742) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 16912613500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 9298059833138968330294) (lf 1990867) (lf 1990867)) (node (lf 16175194319) (lf 1098953083654209544) (lf 16175194319) (lf 16175194319))) (node (node (lf 303139) (lf 3375473) (lf 7674701319752812838968) (lf 303139)) (node (lf 106115691372703) (lf 131951999451166) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 8855365006862502707272) (lf 2056403) (lf 2056403)) (node (lf 13724918087124272316500) (lf 17180360716) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 872488965) (lf 1153060609606910172) (lf 936845490254381104) (lf 872488965)) (node (lf 8560118009301034123400) (lf 756694358199435294) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 7084306415907579953182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 1071972721602969648) (lf 16443613413) (lf 16443613413))) (node (node (lf 1207006482449645572) (lf 3293461) (lf 828752495416639524) (lf 1207006482449645572)) (node (lf 16174817457) (lf 900825489529700416) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465358) (lf 8265069178910537269288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 140748226887688) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3391821) (lf 9003056036550084984874) (lf 12282159251)) (node (lf 66524816023593) (lf 1080956279210246184) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 8855301948771138011194) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 1153051256106614792) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342749829) (lf 3539321) (lf 1044949469739221052) (lf 11342749829)) (node (lf 35738356260921) (lf 12886310976) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843421) (lf 828737103797354504) (lf 1843421) (lf 1843421)) (node (lf 16980549845) (lf 792721504877281294) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 882795696851320965) (lf 17249050873) (lf 127554087092284) (lf 882795696851320965)) (node (lf 130304007577771) (lf 900827139132686376) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 9297978755151535980574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 140751649833016) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3326247) (lf 8707800041680603316260) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 1080973874818842696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 918844286689706056) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788193594314358860) (lf 6494019600652427411464) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12550627475) (lf 3359067) (lf 8707718983484380266544) (lf 12550627475)) (node (lf 33539064487963) (lf 900822189719748666) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 9298167921729048674362) (lf 1728663) (lf 1728663)) (node (lf 141303419363505) (lf 130852622024716) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282290311) (lf 107212988088350) (lf 8781695118660283990078) (lf 12282290311)) (node (lf 1153027620231053472) (lf 136351656640566) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123709890896033) (lf 116011630624780) (lf 123709890896033) (lf 123709890896033)) (node (lf 2039929) (lf 9002776797980024717326) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 1099005863165591656) (lf 1122313)) (node (lf 12819243151) (lf 131954482970736) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 9298239963929923944478) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1098994320709419076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97317584773257) (lf 3359031) (lf 7674647266661679644710) (lf 97317584773257)) (node (lf 16443187349) (lf 1135039055815114819) (lf 16443187349) (lf 16443187349)) (node (lf 132505178579089) (lf 7084387493895012302902) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167116) (lf 8560090965708674318344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 720663361889681550) (lf 3178857) (lf 1153051258790969392) (lf 720663361889681550)) (node (lf 1126004372998013082) (lf 1135019265948090444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 8265069192104676802624) (lf 16711950553) (lf 16711950553)) (node (lf 9445818464106941382832) (lf 855780690384781324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 26940786647049) (lf 11275624488) (lf 1153055658985029712) (lf 26940786647049)) (node (lf 112713432342661) (lf 131954281152576) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 116012436684880) (lf 942187) (lf 942187)) (node (lf 9445854497302812360920) (lf 8560226076996030562318) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1335429) (lf 68727329366077) (lf 936838893184614436) (lf 1335429)) (node (lf 128104984289445) (lf 15033172003) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 138552290541646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 950373881993625642) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3244301) (lf 792723698397610020) (lf 1006739467)) (node (lf 167130062790696) (lf 900827140340645946) (lf 167130062790696) (lf 167130062790696)) (node (lf 130306960629957) (lf 7822284270745919422504) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 6124958618387998687240) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 151738241949700) (lf 3195205) (lf 8560090984400371990570) (lf 151738241949700)) (node (lf 101717107859607) (lf 900806796556959774) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 7822347328837284118582) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958123) (lf 8560145008904202862600) (lf 1958123) (lf 1958123))) (node (node (lf 1351843) (lf 3178869) (lf 1153049060304551992) (lf 1351843)) (node (lf 12953575583) (lf 100066832859176) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 9298113888429124780108) (lf 2056347) (lf 2056347)) (node (lf 136905641320661) (lf 140750642249740) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409392645) (lf 17249034479) (lf 140749300826160) (lf 1409392645)) (node (lf 1342130966965346338) (lf 900809546275553310) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912455614601) (lf 8264898036627138740254) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 950367285460631602) (lf 16443547813) (lf 16443547813))) (node (node (lf 147339658502148) (lf 3490079) (lf 1044925280483246116) (lf 147339658502148)) (node (lf 132503030833321) (lf 954868685058244672) (lf 132503030833321) (lf 132503030833321)) (node (lf 1071971074416656526) (lf 9150593959243499175976) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 15772246187) (lf 738665109706276872) (lf 15772246187) (lf 15772246187))) (node (node (lf 819742003734659206) (lf 3359055) (lf 828759092486406192) (lf 819742003734659206)) (node (lf 12416639145) (lf 105564660170816) (lf 12416639145) (lf 12416639145)) (node (lf 974931) (lf 7600959380553625829434) (lf 974931) (lf 974931)) (node (lf 13577312605488510992464) (lf 747675606019325964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8412490009117514285188) (lf 3391869) (lf 1062977062656868412) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 15033794656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 950367282642059272) (lf 16980353229) (lf 16980353229)) (node (lf 8121147507) (lf 1098966279539032078) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2617368583) (lf 17249018097) (lf 936853186835775550) (lf 2617368583)) (node (lf 1062946280693907620) (lf 1134999473396146216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443753096) (lf 7822284265248361283614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 127557509644348) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3260715) (lf 8781713118765142343716) (lf 10671480971)) (node (lf 16308953267) (lf 954875282128011340) (lf 16308953267) (lf 16308953267)) (node (lf 114912858316945) (lf 1080973873275338824) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127639725) (lf 7674611221371986198536) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10738679956) (lf 3318163) (lf 8707746005082144538672) (lf 10738679956)) (node (lf 34638576115755) (lf 1135009370343440442) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004269683425430) (lf 7527172407557188288576) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 132507057856689) (lf 882795691481792524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1384489) (lf 107214598701110) (lf 1153035866970128452) (lf 1384489)) (node (lf 614467) (lf 112162668904506) (lf 614467) (lf 614467)) (node (lf 141302345375905) (lf 134154579509260) (lf 141302345375905) (lf 141302345375905)) (node (lf 13872496543863466033208) (lf 8707655914397899292686) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9740205152082650513412) (lf 3195139) (lf 140753327358060) (lf 9740205152082650513412)) (node (lf 11476983951) (lf 837769597188259894) (lf 11476983951) (lf 11476983951)) (node (lf 42336231399437) (lf 1080958479844114472) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1099005866588143720) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 792721505079378056) (lf 3211577) (lf 1153022670817132582) (lf 792721505079378056)) (node (lf 134152768077972) (lf 11275468840) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353681) (lf 8264979114614571089974) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298226494919463764140) (lf 7674674271766769500168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 855771350710796430) (lf 3342697) (lf 140749434224690) (lf 855771350710796430)) (node (lf 1423205656265465914) (lf 1117015862554853472) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 8855392024062220468288) (lf 761931) (lf 761931)) (node (lf 7852679219) (lf 1062946276330831884) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727112224777) (lf 12214255651) (lf 1153055660595642472) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 113263120072776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 950356289404665892) (lf 1990885) (lf 1990885)) (node (lf 9445854497302006923448) (lf 1153049057485979662) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1335431) (lf 14020088513050138345532) (lf 936839992696242214) (lf 1335431)) (node (lf 101716705222793) (lf 16107044899) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 138552693194836) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1098994318964588586) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3162383) (lf 8560081973902582349860) (lf 2885804043)) (node (lf 11879686313) (lf 927848738104918074) (lf 11879686313) (lf 11879686313)) (node (lf 1062970472298815690) (lf 9298023796645367906344) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742795) (lf 8781289765007005958152) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295408773) (lf 3342661) (lf 1098971775351881770) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1134993977180651550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 9298113876334496874550) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958095) (lf 8560226073697495678984) (lf 1958095) (lf 1958095))) (node (node (lf 1351717) (lf 3309941) (lf 1044939574134423612) (lf 1351717)) (node (lf 12819325087) (lf 112161460944936) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 9298167932724164952142) (lf 6510321741) (lf 6510321741)) (node (lf 16443662549) (lf 140753058463756) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 17248936127) (lf 855785095008075832) (lf 4630683653)) (node (lf 12550774955) (lf 1008895937332641822) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906181) (lf 6863008537417445982238) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1098994319501459506) (lf 7047274567) (lf 7047274567))) (node (node (lf 1215988393071165446) (lf 3227941) (lf 7674701308757696561188) (lf 1215988393071165446)) (node (lf 106114751733905) (lf 1080971125838446656) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 1080963977670688822) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 1153011673687425032) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3959676955) (lf 3375445) (lf 882802288551755824) (lf 3959676955)) (node (lf 12953526441) (lf 116559776448596) (lf 12953526441) (lf 12953526441)) (node (lf 974871) (lf 7822338323837052616762) (lf 974871) (lf 974871)) (node (lf 132507192107241) (lf 1071934784021839884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10847144904496058220550) (lf 3506557) (lf 1099008059235991612) (lf 10847144904496058220550)) (node (lf 141300197744801) (lf 102266795671606) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 1071972718918615048) (lf 778319) (lf 778319)) (node (lf 2040055) (lf 7231862345302922264590) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11208302727) (lf 17248952513) (lf 140750643003460) (lf 11208302727)) (node (lf 129754184655012) (lf 102266125443130) (lf 129754184655012) (lf 129754184655012)) (node (lf 5167996939) (lf 9298059819944828796958) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 130856044576828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892837519) (lf 3211569) (lf 7231889380094826070054) (lf 13892837519)) (node (lf 12416606373) (lf 1117004870861127756) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353743) (lf 1008918478260535372) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823917) (lf 7010555456314998652936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14765211796) (lf 3473761) (lf 8781587024572645507120) (lf 14765211796)) (node (lf 94905178124557991190806554) (lf 918844284810657864) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901717) (lf 8855337980866691924032) (lf 8120901717) (lf 8120901717)) (node (lf 141303419314385) (lf 1071946878649925644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 57727112241189) (lf 112163273441356) (lf 1153052359644790852) (lf 57727112241189)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 950357387439915022) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 136905775456441) (lf 828740400788733966) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 6567788577942053109796) (lf 110510650499207)) (node (lf 16040419471) (lf 900819991971561526) (lf 16040419471) (lf 16040419471)) (node (lf 51132458639373) (lf 7084369471799921393704) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 140753864646772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7674638256168252850312) (lf 3195197) (lf 1062940778772791334) (lf 7674638256168252850312)) (node (lf 34638441930803) (lf 12886081600) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 7379562420672666271798) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897103) (lf 9002839845076273135624) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 106113677910161) (lf 3260781) (lf 1153035865762168882) (lf 106113677910161)) (node (lf 35738356244535) (lf 100066161770526) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 9150593972437638709312) (lf 614427) (lf 614427)) (node (lf 2007157) (lf 101159096745996) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999369) (lf 12483584058) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 136352864600136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 950357389050527782) (lf 1990887) (lf 1990887)) (node (lf 8389615675) (lf 6493992585651732906004) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 1062930883168141332) (lf 90119)) (node (lf 101716705222823) (lf 13423370312) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 131955086458956) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1098994318696153126) (lf 1925283) (lf 1925283))) (node (node (lf 756683911430455428) (lf 3178761) (lf 7674593222366639472676) (lf 756683911430455428)) (node (lf 855780697633505422) (lf 1008913531129298998) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947084) (lf 7527109343968265453608) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 74770817318920) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3375425) (lf 8560226090190170095654) (lf 10403094675)) (node (lf 34638307680295) (lf 15033565280) (lf 34638307680295) (lf 34638307680295)) (node (lf 679955) (lf 9298023804341949300790) (lf 679955) (lf 679955)) (node (lf 16175194347) (lf 1044909887320457224) (lf 16175194347) (lf 16175194347))) (node (node (lf 15101075617) (lf 3244399) (lf 1062950674377441336) (lf 15101075617)) (node (lf 106115691405471) (lf 113260301500446) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 7600977402648716738632) (lf 2056413) (lf 2056413)) (node (lf 66528306045013) (lf 129749620326412) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1597587) (lf 9445872513900345131228) (lf 96767761154096) (lf 1597587)) (node (lf 8560118009301034123428) (lf 16644595832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 138554572243056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 950367285326413872) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3195157) (lf 7010564478907416199204) (lf 13624500363)) (node (lf 11879653521) (lf 1080966176089964602) (lf 11879653521) (lf 11879653521)) (node (lf 61028197556239) (lf 8855355982071061905448) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 828750301493657608) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3490121) (lf 8560172049193664806954) (lf 2080563207)) (node (lf 35737953558569) (lf 927833891879370792) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 7600923351756606799930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 8781695088973470040072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611218085) (lf 3424633) (lf 1062957271447273532) (lf 11611218085)) (node (lf 12819292319) (lf 138549740404776) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 950352988990685192) (lf 15101305045) (lf 15101305045)) (node (lf 16712114389) (lf 6493920524759159963662) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074183301) (lf 140754267521214) (lf 104464342564924) (lf 11074183301)) (node (lf 15772115115) (lf 819747502097350696) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 8264961087021922041886) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1062965522885083192) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3211559) (lf 8781532974780047196196) (lf 9731956875)) (node (lf 1466419) (lf 954873083104755784) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1008908582655885370) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 7674593206973476683784) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671579283) (lf 3359063) (lf 140749300006960) (lf 10671579283)) (node (lf 34638710399027) (lf 1008906381753581622) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 8265096210403906191418) (lf 1777815) (lf 1777815)) (node (lf 132507192074449) (lf 96767761055756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15503532199) (lf 1179715) (lf 8560172060188781084734) (lf 15503532199)) (node (lf 869299194036617376) (lf 116560447045686) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348696) (lf 116010422517772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2023655) (lf 7674593210272011567118) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208417415) (lf 141304224686273) (lf 140751448309840) (lf 11208417415)) (node (lf 12819243175) (lf 123158389948512) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 8855392005370522796062) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 950373883738456132) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97317584773263) (lf 3227955) (lf 7674638259462424887334) (lf 97317584773263)) (node (lf 16443138197) (lf 1135030264486920288) (lf 16443138197) (lf 16443138197)) (node (lf 114912724066449) (lf 1080987067414872160) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127590573) (lf 8781442887394336833544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399822) (lf 3228003) (lf 9003056039848619868208) (lf 10551960982613777399822)) (node (lf 855786745484361882) (lf 927853683088670796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 9150503900445091135552) (lf 14564368585) (lf 14564368585)) (node (lf 9445818464107210014896) (lf 792726996127137804) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57728185999399) (lf 138551552508028) (lf 8781713142954398154832) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 113262583201856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 950352989795991572) (lf 827427) (lf 827427)) (node (lf 141303956185273) (lf 7674728318260832927758) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 792723705108496420) (lf 1106053)) (node (lf 128104447402121) (lf 13826023502) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 123159127523406) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 116009885728810) (lf 1876069) (lf 1876069))) (node (node (lf 900812294115631238) (lf 3326217) (lf 765702100633337892) (lf 900812294115631238)) (node (lf 1071961176731336846) (lf 864793387533336634) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 121510062301381) (lf 9297996775047603634216) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 1071931485486940168) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 151734014066692) (lf 3522881) (lf 6567833617236861780010) (lf 151734014066692)) (node (lf 105015777091763) (lf 819742003264143390) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 8265060179407863906358) (lf 1728659) (lf 1728659)) (node (lf 1974511) (lf 140746615652360) (lf 1974511) (lf 1974511))) (node (node (lf 319523) (lf 3457393) (lf 1153029269094957112) (lf 319523)) (node (lf 12953575607) (lf 136350046027806) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 8855365009061525962828) (lf 1728667) (lf 1728667)) (node (lf 13724936101522781798484) (lf 936853181466918924) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1409359877) (lf 1139548161054703836) (lf 1044931881311469616) (lf 1409359877)) (node (lf 8560118009301034107016) (lf 94568940027934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 7527028273677414498334) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1098994319367241776) (lf 15906676933) (lf 15906676933))) (node (node (lf 1207006482449645572) (lf 3359007) (lf 7010591500505180471332) (lf 1207006482449645572)) (node (lf 16174686353) (lf 900827140743299136) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967695) (lf 8855364989270316662824) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3440973) (lf 801737494722134064) (lf 10671546503)) (node (lf 11511308769138242404392) (lf 1116985076229275688) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974937) (lf 9150449853951027707962) (lf 974937) (lf 974937)) (node (lf 62129722695729) (lf 1153055654153191432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15369314469) (lf 3187075) (lf 1062963868517138492) (lf 15369314469)) (node (lf 35738356260913) (lf 13423181896) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 950360685572194312) (lf 14832804045) (lf 14832804045)) (node (lf 16443547861) (lf 882793497424855054) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 17249050865) (lf 129753110380604) (lf 1105927)) (node (lf 130303739125925) (lf 1080971124227833896) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9297996769550045495326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 116011227922492) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3162411) (lf 8781587017975575740452) (lf 113809185431687)) (node (lf 11289920815357025861650) (lf 1117002671837872200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 927851485944463432) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 6789167505832317108232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12550627467) (lf 3391835) (lf 8781505959779352690736) (lf 12550627467)) (node (lf 67624059232307) (lf 1008908580776837178) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 9150666026733141884986) (lf 2023623) (lf 2023623)) (node (lf 132507191877809) (lf 17181179916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15503646887) (lf 107213659177000) (lf 8781713133058793504830) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 138550679928886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441489) (lf 116012436029452) (lf 141302345441489) (lf 141302345441489)) (node (lf 66528306077753) (lf 7231916388498450808846) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1188972292462395396) (lf 141303419248833) (lf 140753058922600) (lf 1188972292462395396)) (node (lf 16040583345) (lf 136350985904248) (lf 16040583345) (lf 16040583345)) (node (lf 44535388921925) (lf 864785697729937448) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 140751649931332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114909770817673) (lf 3424567) (lf 8560090982201348735014) (lf 114909770817673)) (node (lf 16443023509) (lf 1135039060579942512) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353737) (lf 7379535399074901999670) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 828737102253850632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 855771900802187414) (lf 3211625) (lf 1153052358302613552) (lf 855771900802187414)) (node (lf 1126002723126591642) (lf 1008919575893114958) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 8855365002464456196160) (lf 16711885001) (lf 16711885001)) (node (lf 9445818463007429755056) (lf 882802288551657484) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 57727649128485) (lf 13087604776) (lf 8781713156148537688168) (lf 57727649128485)) (node (lf 117111478853765) (lf 136352327729216) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 129753110380627) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812360888) (lf 9002947934765865107470) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 1044925284241702948) (lf 1597573)) (node (lf 101716168319113) (lf 15033720928) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 123159530176596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 1044951123436044330) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812045835) (lf 3260685) (lf 7010555471708161441828) (lf 1812045835)) (node (lf 1369155863667154984) (lf 918836589504331834) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8707854109071898132676) (lf 8265006128515753967656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 6493893499862860808200) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1220755) (lf 3227973) (lf 1153019372550635562) (lf 1220755)) (node (lf 105015642841255) (lf 918821195066474526) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 8781505937789120135176) (lf 16040911055) (lf 16040911055))) (node (node (lf 1368227) (lf 3195253) (lf 1153051259327840312) (lf 1368227)) (node (lf 12819325111) (lf 102265856147496) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867216195738) (lf 9298167931624653324364) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16712114419) (lf 1044949469739221004) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2483134469) (lf 17249034431) (lf 936846589766008882) (lf 2483134469)) (node (lf 1342130965958639626) (lf 900827138461597726) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128106595147913) (lf 9297915704756752678942) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1044951123972915250) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3522847) (lf 1062939679261163556) (lf 1171471)) (node (lf 106114751766673) (lf 954870336271843392) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071971074416623758) (lf 9298275998224501112872) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224444023324234301610) (lf 7231862342004387381256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 3408207) (lf 7010591507102250238000) (lf 1269787)) (node (lf 16711622839) (lf 109962706681928) (lf 16711622839) (lf 16711622839)) (node (lf 679959) (lf 7822320309438543102010) (lf 679959) (lf 679959)) (node (lf 13577312605488510795824) (lf 792711602964119564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1368103) (lf 3416479) (lf 1071984262045827132) (lf 1368103)) (node (lf 1441187619047702576) (lf 16107536496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810637) (lf 950373879711924232) (lf 1810637) (lf 1810637)) (node (lf 8121147495) (lf 140748226936846) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4764852231) (lf 17249018081) (lf 140750240350270) (lf 4764852231)) (node (lf 1062946280693907620) (lf 1135014319756378152) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 8265006123018195828766) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 129749620514876) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892706443) (lf 3309867) (lf 1153055656032239652) (lf 13892706443)) (node (lf 12550824083) (lf 954875284275494988) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 1117002670294368328) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307900154029) (lf 8560054936911655288840) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120957017735316) (lf 3375457) (lf 1153029268558086192) (lf 120957017735316)) (node (lf 34638576050203) (lf 918839886764146752) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 7600959383852160712768) (lf 1777753) (lf 1777753)) (node (lf 141303419347153) (lf 936838887815544844) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26940786663461) (lf 107214867136570) (lf 9003056050843736145988) (lf 26940786663461)) (node (lf 1614019) (lf 113262180548666) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 17181597708) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 13872496543862660726840) (lf 9002803819577788989454) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1188989886728839174) (lf 3219847) (lf 140753864228980) (lf 1188989886728839174)) (node (lf 16040419495) (lf 878304194132918326) (lf 16040419495) (lf 16040419495)) (node (lf 59928820162629) (lf 1116987276863143976) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 1099008065611399276) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 936836693155233928) (lf 3359035) (lf 855775192826740774) (lf 936836693155233928)) (node (lf 134152365310100) (lf 1409168) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906966728) (lf 8855274924974350483510) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298240007367613317292) (lf 8560117987306438590472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805829777) (lf 3178861) (lf 8560145031993947045938) (lf 10805829777)) (node (lf 173731159187514) (lf 1135030261064368224) (lf 173731159187514) (lf 173731159187514)) (node (lf 1007709) (lf 9150539929242110165056) (lf 1007709) (lf 1007709)) (node (lf 16443662515) (lf 1071953475719790604) (lf 16443662515) (lf 16443662515))) (node (node (lf 31339370061833) (lf 12215148598) (lf 1153052362329145452) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1044951123033391140) (lf 1876163) (lf 1876163)) (node (lf 9445854496202495295672) (lf 8781713106670514438158) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1597575) (lf 14020088509751603462204) (lf 140748629737510) (lf 1597575)) (node (lf 128105521225897) (lf 16107462768) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745221) (lf 131956428636256) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 140751649718314) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3211535) (lf 8781442902787499622436) (lf 5033287691)) (node (lf 12953460909) (lf 954865386523361338) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472097464516) (lf 7527172394363048755240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 1152999579059339272) (lf 7315742763) (lf 7315742763))) (node (node (lf 1745045) (lf 3375433) (lf 140748897353770) (lf 1745045)) (node (lf 9076626847213796245654) (lf 819747500822282280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 9150593966940080570422) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 8707800026287440527368) (lf 1974385) (lf 1974385))) (node (node (lf 1315073083908046852) (lf 3342709) (lf 1062953972912341052) (lf 1315073083908046852)) (node (lf 1564859) (lf 116559507521576) (lf 1564859) (lf 1564859)) (node (lf 8389402717) (lf 9298276022413756923988) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 1071986461069115404) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630814725) (lf 16846282943) (lf 882806692772347960) (lf 4630814725)) (node (lf 11611234443) (lf 1008913529518686238) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 7084369466302363254814) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 116010825252920) (lf 7047274535) (lf 7047274535))) (node (node (lf 1216014781350232070) (lf 3260709) (lf 8560145024297365651492) (lf 1216014781350232070)) (node (lf 132504104607913) (lf 1116998271643877440) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412365) (lf 1116992774689718326) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930661) (lf 6494001586253917896712) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1302683) (lf 3391829) (lf 936845484885508144) (lf 1302683)) (node (lf 16711688377) (lf 123156846215264) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038938879508502) (lf 8265060181606887161914) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363565) (lf 738671705165299724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88859811120682653817520134) (lf 3539325) (lf 140753326932028) (lf 88859811120682653817520134)) (node (lf 106115288670369) (lf 105565330604086) (lf 106115288670369) (lf 106115288670369)) (node (lf 778271) (lf 1098994316682887176) (lf 778271) (lf 778271)) (node (lf 16712130791) (lf 7674584203072756809742) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13355786375) (lf 17248821441) (lf 1044949473497514064) (lf 13355786375)) (node (lf 11879669927) (lf 107214867365946) (lf 11879669927) (lf 11879669927)) (node (lf 99740291179273090748661770) (lf 7600977379558972555294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 134154579509308) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600770206283894702214) (lf 3244337) (lf 8560054953404329705510) (lf 7600770206283894702214)) (node (lf 12416606357) (lf 1135019269370642508) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573265) (lf 1080976072298594380) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091597) (lf 7231916385199915925512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14765260948) (lf 3490145) (lf 9002947953457562779696) (lf 14765260948)) (node (lf 105015911276715) (lf 927851484065415240) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 9150485886046581620800) (lf 6510288969) (lf 6510288969)) (node (lf 141303419314353) (lf 792724797103849484) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31339370061863) (lf 123158389719136) (lf 1153055658179723332) (lf 31339370061863)) (node (lf 46734412161093) (lf 136351925076026) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214162190496) (lf 950360685974847502) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 141303956283625) (lf 1044913185855340558) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 110512261111943) (lf 3293443) (lf 6789149506826970382372) (lf 110512261111943)) (node (lf 12819161231) (lf 900827140072210486) (lf 12819161231) (lf 12819161231)) (node (lf 59928551661581) (lf 7822239234749645635624) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 639585914816921608) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936845490254913672) (lf 3244349) (lf 1098969576328626214) (lf 936845490254913672)) (node (lf 31339772796967) (lf 13422952520) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 7527136373262611120182) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1648379043718709350) (lf 1153022668803866632) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 123705863954577) (lf 3309933) (lf 1153055656971763762) (lf 123705863954577)) (node (lf 35738356244511) (lf 102265185058846) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 9298167925027583557696) (lf 1007643) (lf 1007643)) (node (lf 68727597867123) (lf 140749836845068) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 97318121824421) (lf 13087752250) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 950360687585460262) (lf 1892547) (lf 1892547)) (node (lf 8255332411) (lf 7231862348601457147924) (lf 8255332411) (lf 8255332411)))))))
set_option maxRecDepth 524288 in
private def p36524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c20986f70f22265443988c50472494c77a87cf0c26128475181e70c7e0f1433384130dee1e444ce8881115a002247ac3d7009618dc1fc40098472494c25080091d45229e41e8f208def144428a8f1908ab0f5c025863707f50f1611c925309423a8c4b6896f10e621dc46288a700133a2c01a8ef503ce18fc0c7810f001206f21b2cec7031e1284751823924a63bd41b281d5042a3c7430987cf0c7e0f1428885151e320f5c025863707f6104c33386f712d90f167638365042a3c7431f823924a63bd43e7861303aa1df42508ea31b6e338c78c83d7009618dc22a86630cce1c7c20983fb07f216bc29285690aca31c419788f510ee265c3c888131e4a3aac1e2887098e31c7c7638f1d0c7e3bd43e78613031e0eac7928871102631c43c84455831e25b44b7887310ee23144538455000249ca671c365042a3c7431f823924a63bd43e7861303aa063c2508ea3007a338c38f866312da25bc4398877118a229c22a92738012044a671c4a11d4600f41b282151e3a18fc11c92531dea1f3c0ea818f0dee338a938c5690a4d338e1e98613122625b44ca83e70cc61e4423686c1102649ca1b2c4a11d4608e49298ef524a23c641e9861f007a14541b28f1d0f9e18fc0f38ce30f22204c93888c510e6244c4b683e70cc611b438f86c124e71bcc78f52719dea079c31f926f831e06ea936c8811159338e0f3863f031e31c64ca86f790e623140dd436589423a8c11c92511e32145430f8c711dd61df40ca862b036a00447458ce31e4a336c1b2926d1daa204c04c86f708da496a66dce8b1e3236dc78f849b08fe336c2d98528a4db08e49288f1909423a8c28a862b18e23bac0ca81b51d16338c79280110c3e063c1b28ed50132496c23686f10bf61a6434787cd0f2208dc4ca8825935e233a1b2c6ad0dde0924412836502b9338e7828e8b1e321df43aa875f1e3e126c40a847f19c6336c2d9883098e3063c2508ea30472494c77a81030eea0bfc16688e310e6244c4ca8c7124a23c641e9861f007a14543c683e50f9a1f3c2098f1d1e4a1d7c34a4c718472494c77a82ff031e1dd42508ea302060b344728877118e075410a8f1d0c7e06ea250c23924a63bd40ca804709423c7c31881b503aa07fc10a82e305de3b1c78e8f051dd63c8c0c7863f05fe184c3ba8c7110263c943ac86ef0d5a3b541a581bb059649ae46389b111c949961338f12a4bf064c004804f059a0bec0e94c718eea064c11c925324be3bd2250ce8b09423b54023823924a63bd417182ef1e0a3bac791881503261dd430c8c7124a2497e0ea81ff042a3b1c78e82ff0f9e1e2c4ca8873118a238c22a8009059931c67918eeb0d7208e49298ef5032a3c6424d847f18e206d40ff82151d8e3c7417f87cf197633843e0831f0a8e1fca638c23924a63bd431581af1e3a31c40f3825f1d8d128604c925f1e09126e250858509354976911815c8473497478c863704a23c7c7828e8b04963b540d880990d3e497c75182391dd60b9479186191e462054751803501321a7c6db92650d9649a6059926792fe22664aa8898a4cb0f5c23683f907fa498e2b392618b66149211cc03507ae02640c8834b020608e4467887311222294059811308da14441fe525f8d3e064417482e305de3bd47758f230696186440a87750472233c469887310f223ec4ca88e706ea1e2c19482caa4bb3a2c1258ed50132094478f869f03223c1430d847f0072496c775834b0472233c4399246a4b700e41e982e305ca3a8c791851501660f9c92cc89524ab268448b52538422494478c92550056011c75182dd05d63bac7918f050326040c3ba85150226494c4525257813202ca92ac21124a23c640ca81b505d20b74175860f0c623a8c7758f231e0a3c7c081851503261dd440a878f132a494e43988e3059e0d2c1a38ed504c23c4a928c195009618dc0da524f92f649364d088bca497187401d81a4a4931ad40538248a48f2244059496790f2259c2f752458d8e233c4d78976a48718ec3315241852203e459c523f8b4e15942ec46f38de617cc37b4b71832201540de4b67938222ba5afcb5f16ce132c25e8b7096bf2d9c5b084c116bd48f61968329172948ee1958bbe96cf2d9c5b584c516b948e6029863f037948de08d815e99af31dc32f8cd6a46b08b4112862b0d1948ce0d8811b05f148c60a180a70b2d174e4d389a9121517462e985d110861644258492593222492917c56b09e2176234bc0cb08791a5634b85f10d2948b628485650aa948ae0f181d71d7110f609f816c886310f42188554a4530dbc408c811101e18320a3c14702ea489e0a4802888ab18fc0df444f88aa150c227522587ae147c31983fc8d631ac43578596a44705040a18028a4432564335c9b7127d19a633585e10cd1487e4db895889071164241493b88d212e2115c195032e08aa442c88512754876203846109a212ca90dc807243308f41b65217880e12da90ac40709ae12ca909c80d108d484627185a90bad483e403882ea41b1ce4363520b9d7e3b640f38ee286d316e40af436786d216541b341478256051c0ba52098c4e1a32903c6d30dcb1b9430652058daa1b9c3065203829605ba8fec38123f948062dd85590b36171a8ffc13f02dd47f60948164a3f73c8478f87251dc147e60c681a29d1347e401b80311d1147e67aa802d1d6d) (ReplayFast.packedGroup 6 0x179c75183731dea1c7c4148f1d0e8a3c8416e869b1dd61b14081897b10f222a47458035021d20a61b28f231e0a3c7c40a8ea306e63bd40048ee10caa1da416e8eeb03261dd408188291e260d1c1d782cf06ea31e4471482986ca3c8c3ba8f05102a18640048ee1032609ec1408ed51d8e0d2c0f1863f14aa25aa37bc3471daa09ec78945e786e60ba477a43bd9052161c41843739e0a0d9479181951b6e3a2c1de863106e6178c2f285e70c26187c78e8f1924a2093c76a8099046e233c469887310f2224447386f71d460b8c775834b05963c9417d82ff0ea2220476346f79d160264365c03501550dce1de83651e4600247708db71e4a1bdc02580471e323a8c28a88a71e3a1d446db80091dc20d9479186f7008e3a8c0258f190a2a229c78e8f0507a600ac00b86cb1e4a204c1de86310766065463781df1d8e220432586910d1e104c3e683e5122e2464590887910fa3bac47f899b062e0dcc3c68f130ee20d2430686ad1da931be023804b036231cc37985af0a51229e023804b03f21f3c0d88c768def3c141b28f231e4a0ef431880091dc20ecc0ca8db718de093c76a81910dee0b8c77587750696499446788d310e621e446d88e705960bec17f8ec7114e220478e81f90529220632581d30d1e019c03487e50fb6155237bce8b077a31bc1278ed50132064478280091dc20ecc751803518e20d2444086f69333233c4399284914f1c7c3a8829703f23c7244bc5110a2a0ff478c48819e263c9435088a68d970ef43188e8b00123b8478283b306ca3c8c365888118de093c1718ed51d46064404c803506f223ec47f890110e621e443e88cf1332225c11b80b30bda11b43c785110a2a3c644bec3d707f922061de80091dc23c141d983651e4600ac02580471e323a8c1e9851506f223fc43c891713320f943c884130f9a1f3c78e8f250ea21a52365c32506ca3bac3658c6f008e0bd2365c193077a00247708f050766093c4408ed4877b0ef402583d700123b8478283b306ca3c8c78f881519b606cc30c86cb08da0ff447a85110ace25f41718eeb0eea31d43c7497d9b6e4982365c0091dc23c141d983651e463c7c40a8cdb036618641bc88ff120221e443e899912fa1b2c36685ed25254a561eb83651e463c1478f88150c32002477081951b6e1b2c36686990e3e1cbc8fd8f1d0c8a183434787bb24e320243bd43bd80123b8478283b306ca3c8c78f881519b606cc30c8e8b1e320f4c01c847f24e23a8c1718eeb0eea4a541f18413077a21f44be86cd0e3e1cbc8fd8f1d0c8a1a421decf1907a63a2c01c8f1f08fe0d94791861900123b8478283b3102a336c0d992711d460b8c7758775252a0f8c209849b1202266c1ba878b068e1f343e78f131d563c747928693077a192c64881df1d8d4a561b28f231e0a3c7c40a861900123b8448b891910f221f44bd899b0d9a4a4e3c5871f0e5e47ec3e68f1d25231914347528f92324a264c4899aa4e311fc01c83d3102a186428a837907ce495447f4cdb86ca3c8c9288c6f1e32011c751851519b522061a5926511020dd263cc9af11f531d64cc887911fe0de24bcc6c5052e4a2c4bc4c6f80123b8478283b306ca3c8c0ca81b50c5618c478e8f1f0e5e07e440a8c7518de31e4433876e98ef31cc9388c769643040c48c811190fa22ac08843659e0a3a2c1b280091dc20bbc17582e51d463bd4775803507664a221b2c36500123b8417582e51dea3bac1d983471e2609e413980f91d8e077c17f8b1f07162c82946c893251726c446e52419d163c640048ee1032a0d141a382491e261ab413c8f1f09364902944c10306e623fc43c88a9021d0d9676a819100123b84782836524ca233c17588731dea23ec943c3b306e50d9676a834b06c94a1644880aa9303220c4c05283935e2312920c47f24814a0623680b2a4ff1cfc79248c990f223224b5d27d0d3e23642f7888312d549f634f8234a4f71bb493cc6a90d56165a93bc8c5135e236a93ac8db05314996745925b813208ca250c8c7047326c446840098012499400484a124b608e2250c1910941496e250925386923c1211cc2390012494c77a8e8b1e0a0eb412f8c711da9128612f8ed480133c142508f1300123c8c92d834706c9496e11c8ec709423c4c92d8ed524a63bd41d68301031e09941318f211d36190402a81c1118a21cc939c8fb06e523a643e88e8a4b708e49298ef509423c4c1d68ec7031e0d24671ce8b18e302641b982331103209447d44a19d8e063c2508ea30472494c77a88811e3e3c141308ed518e200ac0258e8b1e32026430d847f24b602cc775889102060bfc1a5887311c60b22638c0091e463c141308ed50c6a3b1c0c784a11d4608e49298ef5032a06d40ea821505ca3c74775863f02060bfc1a582c911ca21dc46381ba915b238c4d788f291033b1c0048f231e4a18d40c7823924a63bd43ac88230dde1a6435386ad1e423b54320826d1d36027402a823711a221dc46381c105fe0d961728eea80133b1c0c7823924a63bd40ca836506023c4c0048f1d042a18ac0da802b1d1609841378ed51e421a8404c86f7815608dc1e2c8251121002611c92531dea0c047898f05031e18fc0f380091026205478f8f250c621d6437786990d5a3b541368e9b013a2dc4463887711a208da004c23924a63bd40f3863f0f9e184c2508ea3078a)) (q (ReplayFast.packedGroup 6 0x1a2c3f948cf8b7220aa1f3c3d308fe0f9a44bc8251171220e4aa891a90ef4a0c45c41a5831a0692439c8bd134223fc1bb483f8c7e199a407c40b00511fde1e9851507c91e2e04a80aa8bcf1c7c37643658ace155217ec73d0d210b5e0c68617034906ee03481d2829f0124912400986ca069c78282d71daa053c34f8f1f0c621a8479086990bda178c1b281bb040a3c741008ef500123b841d982fd1e260d2493f86ef1e4a204c41183751e46240c3e7878b1106267a17ec1bb05ae3b540a786a105023c820a7c3650376081478e82fd0c763c84782814f0bce3c4a3f7c7ef0a8a1fda17ecf0506ca06ec1028f1d04023bd40ea80091dc20ecc17e82e51e46184c3e7814f1e26179c7908729052e198c46f86c5934225c22f3c2810375053e16b8ed524a6053a17ec2d71daa3bac1a5814f86ca06bc0048ee10376080477a83b3040a3c7416b8ed50322075411a88cf10e6236c47d829706ea1c7c394872f10263c8478f86a70ddd05360a7814d005106ee17e82dd1dd63b1c1b281d505ae3b540c8800905fa086478e863f0bce234443b88c703760c1c7898b711d36233c43988db1dc20a1479087290531179e763836505fa086478e863f05ae3b540ea85e706963c122f3c191046a08cc2f68007001606f493582ce85fb0b5c7638ed503220d940ea8ef50bce0bf477582ff0376231c43b88d111ca3c141a5899d0bda08d217ec5e71dea0b5c7638ed503220d940ea82fd1e260c040dd88c710ee2344929926485fb002477a8ee105fa179c16b8ec71daa0d940ea8f0505ca3c8c3628f1f0d3e205440788e28d8b0d94004822d0c561b14353873d132a1bbc41f86f10b6a20f441546c58bce0d940048ef505ae3b1c76a81d51dc23c8435088970d8a238e0c888c5119e06f40038236912f002417e8ee090f326c444945e79e0a3bd476386411e420b5c76a85e724a63c9441e8f12901f21cc47d83788bcf002477083b305ae3b540c88ce286bf234c4648b7085af002477085e71dea0b5c17ec3b31e090b5e16b8f1311c60b5c78989950bce3bd41b281d500123b840ca82fd05fe3bac1af82e51e0a3c8c407824904f61a643568f1f23f6186440a8978901f179c77a818f06ca07540048ee101463a6c14a9277112d0bf616b8f13132a002417e80a301f22cd41c58b3285fb063c16b8f130bce3bd41b281d500123b8413d82791d36225c462887311b623ec14b871f13a247ea16bc5e71dea0d940ea8a5510e6231416b89191d8d0b5e16b827506ca081478e899500123b8407c8b4104ee1ca479042d794aa21cc46289950bce3bd41b281d500120b5c05180f9166a2464763820504ee21743b642d794aa21cc4628a6b0e3e0dec1b281af035a26542f38ef503aa0024770819504920d1448c82971d8e237446f8205038a070c13b81c710ee21e478e876911fa25c416b82fd1dd60b947828f2306ea184c48b42d794b600a430682d7101d29ae2f38ef506ca075400486ad0d663c843b482051d8e063c18086410375295646d8a5493a30d940d78995032a1ab412486ef068a204c4e84a5586ca075400482951dc127461ba8f04901f18244078029029a0daa4cec18f05fe0b2a4cac1a706c9225e48c80551e26225c0de496b918a1b164d788db0529179e36286b30bcd1b161b282011d8e063c10c8f1d00123b847908729034e0bac16e8f051e463bac30987750bce1ab478f8769102a29ac36245e79e0a179c16e8eeb068e3c4c1748ea302060d940d3834504323c741008ec70c7e063c0ea8009032a09244b582790126231c74d80f91d1621dc02a89d1006a21d643a800c8bcf26542f3499b8c621bba4cbc9a111fd26564ca836504023b1c0c782eb05d23c8c751877502060b3a4cac36503aa080476382191e3a18fc4728877118e25ae0c781bb037a0c1c02a8f1304f23a6a44bc641112d24660c78301037606e432080551e4209f474d491790261bbc792871f0e7e1d447908f1d0f9e490a471c2731d8d22064cb89b112dd1bde93b829a87fb0f4c30f851507cd0dce24a848d0b2d0d961b28f2306e63bd437b83fd008e3a8c1b28f2300963c6428a8f05005600441b98ef503620b7477581930206044c452887311c60b3c1a592411da921f64d788e287fb3c941b28f2306e63bd41fe86f78eea179a1fec3731dea0ff42f3c2dd1dd50ff643e86f706ca3c8c7828f1f102a18642f38ea300123b840c982c70206220443988e3059e0d2c1a38ed51e260ff431586371e3a3c6439783d30d8a225e13d8f2087fb3c142f38ea302060d94791887d1e3e205430c8e8b006a225c28885151e320f5c1fe85b5105e229e2c8849c912f1e3c089926d133922061b28f231e0a21f478f88150c32179c7518977132a1e3c28885151e320f5c31b83fd08da4a5243ec5e71d460dcc77a8f0506ca3c8c0ca8631036a093c16e8ed51dd606441a5877502060b3c932882991ce268446946f78bce3a8c1b98ef51e0a0d9479180091dc23c7c30c8815105221f478e872f15da33ac5758aef05ba06cc775877502061b1479086f711c621cc4bb89950d9a1e3c23688968def0b3c1a586f68d8b1a6c31d86c490fb20a41b28f231e0a3c7c40a861906e63bd4004862b0fce1a3c16e86390c8a3bac79091fb03261dd434d8aed0d8b1b142f78977135e2592414c3651e463c1478f88150c32) (q (ReplayFast.packedGroup 6 0x6d60ca81b483a7065c0e945298a1214a2291c5090a45149e284852688d70f6c23543f787ae0fda1fcc3d707f109260cc824885b7066c16d53718ad64dc21c6c1790719482e400920aa6370e3c98d52718f8649c2924c199249148462b59210a72b16b40c292e0a72716b40c284f510b617729c8c045093114962b485b30a12047c292538f87be10a29c6c10d27114e2e095843ca71316dc0ab538788b21202292c7a70a4905260a48028a70b16e43d18801109a20aa9c1c0d102960e740bb8170a52b0e9c94a53818c4e1ec42fe868e98ef1f1c63b537f90624de4416537d8f361c1a9bdc5b302b54c462d98509023e4c429bcc6cf25e520c636c87ab10614dde2038554a6eb23e44585373886e15529b8c5a909c61762499c96112654dbe4a289bca6db1be439a536b8c561a429b4c7bd10aa336e4068cda8197248421340c5818a032c01445c78b76171a9b3c32b0f721f529b2c7fd18e922be29888aea6c719843eb4805900a200c30653618b2a20ba491c9a912454d7e427880124854d7625e8cdca6b720041d4932ea6a31c3c9a848e79342239a9accaef0fad4a5e3e087a3252d4d5e3e486f926ab0e9442552cb8e1a210c2a780d325954d4e19587b90fad267e1d3899ea6a30ea442345198a061462575c5bf15d522be2df83b9120e242c4e089a9115e269c0b2934f8a7a1f5a9a6c6a725e54d2e19683b8a69319743308cd4a68f0f7c8ec5345880210b29a1c8af1382268c3eb5341864e0a4c1dc533f8f7a1fc299ec3df084d21fe006895510fd47ee40391faa677189430651fb873e4cba1cbc39723f54ce6281810d0a354cde20392b6928b25844a253358d2a41ba49ac9c112694cce40387a310554cc61498b408a43142429048c58a122312997c84f265b1c3c423498f9322263a995c5470aa61fc2994c7ab105d482e42687bd10892bb687481fd241526d62df8aec86370c6c4da52bda60e1f52090c12125794c9e32d842ca64b16c44175323901a4c86425931f8e1e21c218dc9b713490c6618c855306354c7642e83caa6371f2498b42d1828a0b4498cc80d06d547ee40391faa62f214c97253158b0e16241b553138a061e1428d53118f5a1492987c371076927461cd89d0a61b05140ac530b828a056a575c16515d60ee2984c86f25c14c1e33589a4a60b219c16183d098eb16ec2b0859f18e9498e2849262a6070e4c1e353018b5a4ad442f85470bb523e64db88f8a5ff140c1ef851691db270447652fd8e2a4bca97dc39320ad4be61768158a5ef151c95a52f58802251e4e089470a7d4bce3e187c70c194bb60bc92eca5e320ac41692ef8d4e18b437852eda56a0e542a988449d470e0475192a291fb16e447e52618a124982975c4ef1e4715ac2eb4ea3915e0dc47514911873e0daa487c911121d257e4af83711e4524e64c88938a5d316dc36f92e789da1272972c80110894b8e3d685b110554b8627a85dca5bf21a496d52dd90a24b6e2d585daa5b3158c96bc65b0fad4b560bd92ce871b04fc1c645c38abe133c2e152d387be1202968c64b0d214b3e09883a323fd4b3606a8028a597138425b52c98b5213a42eb52c781a64872936c907121a27044b088af12be49b40b248b7922222da962c5a909d61762961c595105523be4d488eea5831efc3dd860ca57f16b495352bd823200a295dc5b925752bb657681649e473c8c1da52bb900e20aa95cc907121a27044b088af12be05942bc85c6a4070e7490152b78e1a12c295ac39523fd1a5e34b88aea567202c404860ca4e3143493848b5916a3c8c1db52b1874a0c72957c80d0742212a956c5090b5e1492955c145255316dc0ae52a78a121492290c3e90a414a962db84d508c21262951c1291d154a862cf85bb120e255c4d983b70b921cc440e529fa07a0ecc814529582624a5294ec5090a414a6e4b0895e904f16e44135299830a176a94bc3370fe14a560bb91fea5270ea4945c70f109102462058554811f023c0078090a4ff0ea44224c718cf231c217ec6450c4a0bf2936c5310b8d499638a87190c19494e3cb87a50c19490e3878842a483052c0b852258ffa0dc440d521f8b7220b28fdc2d106d51c2642187078e0e1c2430646979382255a1c6c38d026205ba0b6c12f0d2d05260a480c502d93c8e4b0890c9e3f15bc34287f490db15b44364f198b6a1b7c4164eeb821a0562763c08708a10e661cc8131240521b60c3886c9d47270448383b49d3726dc4da4e8b8b7e0dfc09e816490db16b443685da9b6f25144b089bd103524fe2178921927e26dc490494193522502675c5030ab2146c671d2212401336e1cf884498f320343de885907122112590c56d164131de322884298eb206c2e38c73a43e26d2638c7bd0cda18344058707108531be3c9879f0c192cd64b088b4964316ac43185da95df257c4b089aa95db0ed4575c8af1382241a535c5690fe1068e01f81a294ab159c2d98522918b16bc1f485228ca301cc46289af110d193e328864f0aa92746406899f8f9221120ddc1970ca206ea4cec2410c19265e43e88b8932b189434749798c4e1a3a449c9b111261e2a4b8c18d06aa49f248dc295251622ea052c0a50b2d22f64cb88bc92331d54312864b04121a3a48bc6a111c9240e03085548ba3150c2a285d09203262448048fd900220aa472c09d046d238e3e088d18ade) (ReplayFast.packedGroup 6 0x1462a62c7d529872bbc2e254c18f0a501aa5fc09d046552f626e85dca53316b494c54bb847a094aa5cc2b104b952de2ae87850b46501aa5ac4e90bb952ce2b585daa96308e446e5319870204a44d483b494ab051498c43ef87de047452a54af93021b1aa56c697290d52ae2da86df092d52a63c287d4a94f15bc342844aa94b13b407c53bd8ab64ef2051c0a30051528e31283bca94317bc489549f868e0dd24cdc6ad133552763ad85d6a9371c443b654998f924a2aa4bc38926594df69be88428e134de4384549591fa16e44298801105a18b40a2838924260db498b86a70332152c979949387b6165aa48c85d0712523e3879212a91b145ca45c3dd093152261c283c8a90f166c2e254858d2e4802a41c675100952061c9871d109151fe5b39416a8fb1fd442288490f4a1914959547b8aa605d2a3cc1cd005151de900838328eb04f44ab947396ce4cbaa38c1c3044d51be33b86830c1951b60e28224a69b23f440088530b7220b43169317269a211a47ec85311f951ae353860ca8d30e4c42253bf80224efaa33d25907c5519638e884aa8c716dc2cb545da8ba2eb2a30c2a50791517e2db849ea8bb060c57b545b801e074aa2cc1ed2275515e0d29455923a230a38bc6870fdd1c4e38b87130c19514e31783f8926326cc40b44838b42120c4988516a8a31ff44a4544f87ba127a99fc857267d5136232849e935b22dc4d6544b901a212aa24c95312464e6a9fec6c127fa1202a23c9bd25361722a22c3df207d4de636c9378a88711644a454418f761deaa1fc593093950f631983faa877100495c54398b36156426483df277550de0678028a7834f0428d54358b6e4a94230943387f618bc24e543182ea036606a80d9005150be3309352a85b16dc0af542ba7ee20baa14c8550f7a1fd2a13c1c500d55096426880128471ef442146818d021832a10c71d0971507e31b897ca83b417c80e81dd2029506e49c895ca83312fc95c54178706505609e932ea8271be44254c6f8e321c5463754118d4e1bc2a07c94f0dfd50362a784b8a817200442793e0a8131c64329493f87be168449f8518a80f4af428d5405a6de205aa01c5ad02b5500627785ad0ad617620b7c13102dd4ffe3de87f2a7fb15ec40b53fb8efa145a9fcc5b9023e05729fbc591093d1f2e0e587cb0ca54fd635c8766a7e7011404453f18f920e9c425527f900249fa9f5c145100e4faa9f7c05901114fb61d48091901a2112030c06101214fae416882b0b2e18b435586f0a6731df499c53e98a7a1f529f3c4630c191f163e282d50ef54f962b29310a7c7214440093e18f920e944224397828a0e5a9efc627241217f43d849218e3a12d2096c9210a2d042e096810aa7bb4bcc42153db87ba126a9ecc40709654f5e2b39310a7ab0f7c9e253d388ca12629e8c04507ed4f3e31686eea79b15b443585de935f04cc4d753cb821a05729e4c97d0c5e18cc41753c78efa20ba9e2c59b0f0a4804910d2210a2d4f0e28c93c18cd625642e353bf8b6e49729dec3df0a321204498c93112854eee28c866b12b21712065c5a107be032c28c488589521cd44428992a77304fc0ad4157827e055a9dbc12b00514ed61d4920aa76702a401453b1854e03d29d7c6550fe5042e169810aa75b18cc1fc416f874e05ba983d3070a2d4eae2b685ad0bb14ea630b91f8a74f166c3c293a58b8a488428d4ceb99d614a29d1c87f12994e7631483f8a7374e743e8539992a64e649cd83dd0efa14a29d0c8e105294e7e57785caa73b14e4213539b8cb61f629ccc92312a6196c21385390fad4cde4008842a5731164254527d85c6081418f526d80920fe292fc6b90939496e31483f4a49706bc0d6897ca477230491cc899016948ae3e087f299d723d417c4c718082011429149c180be15524dbc6b9102d26c61578768935f04b4014492b890212a449a892a935316ec95c49a78b7649b24d0c19724bd264642a8c709317166c675498989b24cda0d1c623034523960c788e487cf186c1f34983865a48ea4bac1e1245525a60f4923892cb064492d4961832249f24aac18d2495059e2df81668373063c0dc45cb8b76172a166c19305990b2e0c982ca859f064c16742c983260b220dec18f037907060c781c0846f064411b4233832208ca11ac191046908ee0c8823a87c70f4c1f143e587a60f920d0c18d034112ae2de84aa8a37140c28d45178a06145a2e4c5bb0b9105ae2df816a82c716fc0b141698b7e05a2254c5bd095112b62de84ac833f06340cf494b92c2252a493c961124d22a64d088a8911726844454875936221d248ac9b1122922ee4d888ba92632644498487b935221ea4a9c9a9134d24a64db8928925b26dc49649499382252247bc9c111ed2416482898a92a324144ba491d920a247222fc95508bd22864aa88a0911b255444648ab931222aa2f7c9af0bdd253e4d78982913b26bc44e45ef92ca17ba4a6c9690bdd16064a885809297254c2c04949929a1602494c94f0b0114fe4a5853e90f7252429f445f9252117a006c87b00194e5e31f81bf831e06fa2e1c5bb0b854cbe09481658b7e05922e2c5bb0b8914862b385af0a4147f62df91fca6132004997418983124c2295ac179256929562848a5487fb00f41fe49178322245a471c33b11c50fd61eb83f487f70f5c1fd477b8a1a1dea085c50f0215)))) (q (q (ReplayFast.packedGroup 6 0x2e4c9a48cd719d1332666481f503ba3b02664d0ef03b63bb2663c0410119330e17c8a8982120b6a372d0a7069242321bac1dd034100164298801108e0dd40028a8904ca1b94163880110a6211c00290af0d4e4b8c544826506ce1d0c98b87c70f861ecc905949f1996330c6628cc90de216843d5863110560bcc2d58325067a331c9ac8b928dcb09ac3724cf98ac21334a6246e5a1ee436c1a390d886eb214c4008005058e4c5c423931b06ea1b9441683bd262a1eac90f8715060e557c53bca7514ee4bca372d3170f8e214c400884724161b94890833d28c11b964298801108e1a9c1ba8307000a0b1c98b87c70f864c6c67c833d2ac20f24891826506ce1bc4aaf8a7514ee1b9267cd317000a214c400884706ea0c1c163920b2636423c132836719f2446c65c4cf9860e557c63d8a7514ee33e49bc865d19ed0dd61ba90c1215d448639e8994a183214c4008847000a204c1d58a8904ca532ca5186310c5e430489054cba62e214c40088470d4e0b1c1b380050f8e1f0c90587430de2527c88d82a51329527e52e8a5f0dc9487e0cc86b32ac60922857c8532023200490f437590a6200490f880110a6211c002908f0d4e4c5c15283751726079c0ee90af077e4042891c1af0f560bca572cae50cb62b2a528c655003e005c1eb8a4f14a2021c228865b1499441600e801f25e5437e0a88596a11f00144298a89875651741e643758c6255540da4005a62e1f1c3e187b30a9e15144298801108e482c98d8813075616e4416882b0d4e1b9c37586e10f5a55544be95652ad626540028199049a48141e683c9064a0dd45448307211e3b1c86ec1dd03c6425a763c01f149e294432d81831d8e2932847d14b217e46748e381d729952a265418a810b422a240c38a8686eb4c6c98b87c30f8e214c40085b9105a55acab6920b0dc2265441595650dce1bac3d688470d4e55544be881307560dd4881910521f6422401f86232ace527a1bac80110a616e4415882d000a09341e482ed262e1f1c3e1931b2ad655b4ab288130756422c1ba88bf12020de48805079807600fc01b8f4286eb185c0d281a1007600dc0f78f40800b4c6c98b87c30f8e214c40085b9105a55acab6920b0dc2265441595650dce1bac3d688470d4e55544be8813075600141ba90df21b6436483c956921b90dd61638367105a0dd489183072ade0d1c84781dd148e29249024375858e0d9c890911b2ae10016163836726364c5c3e187c710a620042dc882d2ad655b490586e1132a20acab286e70dd61eb442386a72aaa25f440983ab06ea55cc00290c1aaea42fa002c8132aee0d2c00290c12add55deab991a086eb55dc1ba50f786960d5487b5577a202422c002c61700090dd688290fb06ea4222abad19d238e0dd6311800586960dd400288ff11f6493441281a5000608eaab9c3552ae30c1cab7ca7514ee4812ab6c19703a6007c90240058bda178c1a5837511fe493447381a5000a0b3aab5c33d05620f22ab4c34706ea185c01f956791fe49340d2556584a20bac1e44a8b8696448a544ca4915124d645455563804a4bca9d2c5592749558642982bf067a0f22aafc355068e447a88dd55f06aa0d1c88d555fa33a0d2c89054ad8ab252b2aaec32b26b1556ea51868ea65b214c400932ca987530c3eb50c1a1820c1c845555983d241ea9acc5610cba4d642e35557870645e2aaac015002e4bcaaa9d4db23f155462d385650bb5553e58484cd16014ee60bc93b8aa9b05e41e6554b8a8a4a4aaa4c84710921f1c95955478b3a1712aa2c3950189550e2ce84cd0b8955063b784af0ecd54fe0cb8195045154f62d9929caa7705140ae5539a5e6183438c8842a73f1584267939f25ad0c2e0c7819306155336a668958aa4b167c2e252cd8e3a484a097c12b2a4a47fc09f8171023a04bc96655378b0e16241b655358e1e212442385450f8e161c29192a70c664acaa99c469005123162b388c4aa631aac235552f90ba0e541e6415f8b6604740af552d80f654ae06680f4818b04ac0625227a4464dea062c0c502e704ac0b98171025e489aa94d2f31091549e06380cd005154962d98156aa47050c0a0808100f600a20aac1550b12057aa90c7fd1035547e09f8154aa3b139c07f551ba5664bf642292fd108d526e26c949aaa331994a8bc951118554564589416aa27151c2a88450a90b5214997551184ee08a2a87c40f019e12caa86c61723f2542e43b81bca9b30214a6c550984fa05d2a83d37506b14f062cd93c0a8ab51541f1412b825647faa82c18307991b9635386e4aa0716d4375882caa03199403994ff911a25caa7ec4af09f953ee25f84ad88b212b2a7cc6e1105953de11e8366a9eb164442353b7825e4edaa79c0d102e153ae2d494eaa9e315742b18bf6a9df1be442152f58b7a4bd295ec785257953b63878766a96b16a4a5a45df8ad613c42ef54eb89d61772a74c6c10ffa207295ed2bd0a2d539e30186f0a9cb050423585969297252c4de54e387260f32a70c5a30f0a36dc28d54df8f7252daa6ec80b1095536e9268894a9b31a24279844ea9af1b8412e4105820a04d2a68c56129a15356024897ca9a704a45c754d18aba305a221c5a10a3510ce22184330aa9192632486470aa9533e2cd851aa99b24b424354a38c4e528aa65c623034222f645e8378a993166ca0354c787be) (ReplayFast.packedGroup 6 0x15649e252e78b6e4b9a22fc3d508bd51f62d6947c903f18cc40f51218c8a4482af4c05b02094f4e2dc930a85a316dc9e941a387360b420c6c18d03450f9e01c83e6a77715642cd93baa67f16b4af453018aca4cfa0c0c181260105b60bb816cabef201c97155f585b249c2a99c4b7096a103ca9955f38b86133c4ae898f0e7557c615f95ef90ba0f22383c7c70f864acc383884686cb14241b255ed8986100425455eb96ce16fc3fe8e8b027a14dc4a455e9830a48ba495c4591255579e1eb85b32bcb047c29150a588b2429294fc37129d1409694f83ad075e4092af1d19b0762460aa79c177027e53ca6c7c13f1b1d00161c98004abc3034c27b55df897213daaeec2ab078d576e2db815aabb30adc12e55d7830652aaaeac385078d29b65368a72aba70f5c1ed85b709da1262a70c55929c157462dc815a94db298c3608a6ca3c716dc8f155cf87ae0f6c2d484eb092d57361eb83d90bfe17dc2b584f108961134042868ea32346448ac81df220d572e2758498ab931e14a0251e387ae0f6c24f51e1a3c2456439291e2ab8f139c24c55c5842606d2ae1c59502b156e6513865b140d33e62ce8cf895cb2b94571497599ae56e44ba908903da3b22a55c2b707a12b4e2ca88ce86c30d842cb4ac58b720f6c2858145100e165a561c4bb294e52ac56184bf09922b12561cad309862b0aa55c3d707b652aaae0c80107b6142c2dc813f0b2d56fe2ce84bf08b2533492755bd89c20f6c1ec92b6ab7713cc04355b999ae3b8c84e81db21d1529e1eb83d9294d56de2b48522a95b52b40b255b5849a1bc2ad9c0c908d212caad8c855284556be84786ed0d52210aa3ec4df030a1772a02c5a3280a146a99fc5a70a45207e28f83fa8d0319d434046af8c8a1abc30648198ada215c3de947d267d15de40c8577103d4e9e2b093a695132a24179546d80f651b264acc9b192a1e1464e55ad822e00a2ad5c19b03320dba35bc6b70c1925a60c78968932f265c16755a980ba021aad3c9a90771561e01b9586ab4b222c469559d8c565672ad1c8c72b4321e4057559fab1e45c2acec21b008606d2abdc20f2af5566e460888d00dd56660399597911a2302acac5fb0de15596120823f2b0655940e955938c96562aac8c64d03a5563ea6d878aab1b00b4055558b8ea22652ac4c037012a561eab581a4ab0b00e43c555838bfe074401455818c96074aabfc05d00b20a2aa3cc23f28f1314662a83df18a1225e48b8897034955f641482ccaaf7192cabcc05d03a555de34f8236aaeb1a6c3635573a49a45c2ab8c41309ed55be43b9486aad7536c055556991321e2aab2c01f0c19558e44c80aaaac3014c9a6555f860249baaadc8bb11ba0a62aacc09d046d555e02981beaa9b108c3325525875e0a52a8cc6a1046d541630b87290c7654640d054cb8e5218ec33254b18e560a62a4fc00700e5521e02a934ca8e30174014546180aa06f2855c00721554de646481bca69b19040de53498e3e423a996c6d70c194c5e19a9470a62b015431f81bca15f015485752ed85d2057293bc2ef02b9493e2ac9486a43f222c46f517792a2233286dc09d21b60a528b8c037033d44ce44b8236a25f07bc0fa8ed8a24700e488dc3e324b202b288ac03123f1443e30e90ef249e1b1a87bc63b21ed43b604c90eca1ef185ca8c90ef806e47e2876c6a10532436ea588236a183015486050d985324a3405750c18c7e42be14c90aba4ee06f2854c5e10bd21b1a853c099046d363e1c88d8ea14b100426184aa95ab2b5c56a80289b1f05f4a794d8d9b1a362c2618d8e9b0f133426384cf1b0d363625f84c91b19423e35386eca11b0394280507d80b6331a838c5690b621e8494e470b8e16103425846db8b5e118426986db07e2125a835c4410c5201141fd50338c4a18b43f641078abe130c2e240a1820e02840144eed8abe5492763c55f0b953b06296853b0b8a1a5c0b24cc98ac6196ca244a59808a18a422083f8945b1ab4318824f0de11b9683890330e5e41aa002c853202216e452c880110a620ac372934d262e009c00287c70f86153c2a2920b2636525416d8a2d265a211c30285f7003e1bc4ab2956b03a6448414f83d7002e007c1e68183010e1144280871d16be43b4854917b03ba3b1a537c80110a64b8a52cc80110a61b949a693170bee211c3758a59292a487a52cc6eb14b129a64c7895c94b31b949a69317004e1f0c98d8a59292a0b6a52cc6e5269a0014429836714be445c8ba834922f128b60c392de8dcb214c40088470dca1c3c51646e5833206541298a59262e1f1c429920b05620ae4aad86e494b306640ca82b704a528b65168a69241629bc00293170f8e214caad8b930cba3b02523c2c32a0928be209868c945b066c002885322f206640cd836714ba4c6c52c8853070628bc152954c8dcb0014760819903360d9c400885326361b946648a4714964bb4aab8a2c999306540cb819b03de078c83e46e5800a06640cd8367032a3bb46649091214a1b9414f8a5c9ddb06640cd8367000a292c5c9908d1dda0a7c897508d8336001442991789ddb06640cd8349053e443a664c015032e066c00e808719913b060cc819b06ce06540cb90ab21de45c48bb91150692297452581d7053e44ca75fc62f0c660ef266bccd703de078c0fd8eae99af335c0fa81dd1d7d335eaac8eb09997)) (q (ReplayFast.packedGroup 6 0x1ff43c294e108e20d348bf4ceb857257ba33dd47f292251fc3848ceb260a19ecb3a968aa86f12fcaa3467b821a1ee4b3a811f160a4e9ca5b84bf2cd20cac4e289c91606592442e867aa60b33ac384947f286e308c58388fda60a0bb447e5437a92250daa8ad4d12626305aa1bc5bf17b604f43fe811f182e11cca8a4ceb8e1251fc67594372cc22be4b3b838590ba0e12b3bc5bf021a2ef409e87fd08e2047c5e344718ac216742385437a93251fa18dc31b0fa90326064943688e3140c9d393132b9211c44a08580ac930b0c15f8af499d751fca4c8bc893131d5c07d4709931259dc675898928fe5244384553589c212d2931c5b3148f498cb244385870a291a433c62d0f611c26a9a8a1b142e308c43387088cf71c3433d553597b60e4c09e885d0ffa285c50d85bf282e22c4a9a8473182d5a06400882cacef594458c549b8b66165aa44c183078d4fd61c79680a6c708f41444ceb931251fca4c9651168d036e06d8028931359dca3f9489293615845c1859d099217144c48b9110ce16e49fa49898f722e0c4ad895326c611b44c4877d0f0a2e242d98ceaa6c70c9419e9362ad0b103c06785930965526e42e949b0586060ca7156678b6614a2a4dc5610b3a5244b3485c512ae599ca4d8b670efa23f4a0b8be0acd3132457f549ba922255c5b3941710ba27fc4fe9689072654d2a44d67728fe5a34b4253f593d227ac387966893132dec15c895b12a61f54192885d0e1e52244c487fd16fd26264ad895312b23a6c3e888170caa4fd233dc98929361644233867b27b95a4e1c49212ad2316e4b20882aad1f16742e3568dacea5a34a48968bad161df447e8b0cad1b5a343be878524c62c12b46d4912d1715842ce85c72ccf1ee42b0895712b62d9c4a987d526ce0c94a0b9667172d4d8e9b18b78ad132f649ea8bd2a60b060c982568790ba2742383c70725155a16b288af2ad07526458755ef871e57ba18bc317044d5a0642e83ccacef59dca3f46d18da21832b3fc39310ba1c1cb3f410b8282042ab3fc85d2cfb0e4c945567b8efa4882a4bc58710ba525ab3bd4992ced0e2e1c583c6a63b0e3c98e567982220032a3cc28f28f20a3298bc1a7262d52661c7885d293159de57c96758586060cb39c85d29c559c62c28988acdf0cf41e3566d864a59ae1c983caacd320049bf8842accf0e4caf8566190ba27dc4fd8bcf0e1316e447e880110621e6c384882ca9132174a44547fa8fe2fb4b308c1eaccb047c2d9817902ad598e0bc8154acc35984b318179027e056408f8c18acc716cc60c5661acc216e49dc5661984e15842ce81792cbf171c4ac866b2c224c4ab2ecec1084d51fea3f8becacb71f144179205175959662a28090a9ab18bca6a44739d3619ac2d2855d0f0a145c239812ca44313241ef92210b8951fea3f8c1eacab12d425c84070a01537684794dd0dd91ac62cb86b12ca9595e14f83c8acab1c7423554b9834e52e2b25c3332bb948260e59208a54f592c953565392b23a6c4ab85bf0b4a04f43fe894908e711cc40b547fa8fe16942b085c712b219ac5849651021a047c9898c18aca3060c0aa564f8b66593608f953aac97159c675547fa8fe309ab24c8f50a51591e0ca82f0ac8b13245b055dd87165772b21d2232ba151fea3f8b8cac8316540ae547fa636307c2ce8c1f0ac22f2c2e3949512ae51fc5ee55dd83065772b1fc5b9023e1eb4675563d8d724f1ab1dd62f07ed2bae1498af4915f04f41bf88af15d54cc69988b92aa7316b44288801105a233c36a86e70f3654e2575c13d06fe2baab1cd1bf0baa46baaf2c5ad0aca5792b1bc47f22a14b9642892e486370c6c40b46718ce219f495956358e1e0e941475633873e203490c56319292263290cc145243158be08d8154ac5b050c0ad562b866a069c112562987b2142c2aa54e58042143ca72553f8bf21804346953ea497492c11753078aba4c1aacac9950c4a5652b0ec26b04ce212a8cbc40f09ed463e06681cd2c393dfe8c7919708fe3dfaa13c0cd0816509ab13c5872b8558961ef866123b1588e0a18469015158860cd8197063d587e2ca815aac3b102c035532388a61134314897ca2fb0e7c9918cda9bbf44ac8be834b23652dbe6ef85548fb313342608b6e825b140c2d0892880f3158c2d283df0f0a04b4213407780ee000403c47d38fa614bc3ec56198b421574b0c561b8f720ca477556198cb60f7c983d3070fb1514609e9450ab931574ae4561785f20bc43bb82da9277035c49d561585262e4a1cec39d248149fe96d854524fd584e9d39611821a0552b07c5b3028a047c0ac560d88ae116460780d327b3136c9ec560b8efa233a961c5b925865742a09c4c108b21b0432d9412ac13068c5e74eeb9dd652dab03c77d2c01504e2b185a50f0a0f7ca24892f0901247e20084590a0616841ef8427123e24d44a484a90ff2504ab00c5ad2c014dbe2d2878507be48949b78516ac0b137cb0185430bb1580e069871d096d58062b2811f254d57fe2d094c6abfb57441b4952d0236488aadac65d0cb62e6aa96c2a72a5954160f7950494ef1f2453b50c183c64302aaec7b92ab953a62d294e8a7ab157c9ea52d78abe4b5a49fc55b127d032e2ad80caab071ab4ada4d8d832e560a6c3cd871b1957ee0208086a25f07cc89753a58b364e921bac61706e957e6a688c1aa78b) (q (ReplayFast.packedGroup 6 0x559e3678a7726bd2ace4008d6f15622acc9bf4379aace0de2b64c6b910595b1e43c8888ad8b21949ca56c1830a0552b50d05f20820cd434a53558f924d52a5ec5ad030a581292dc7c9074a4a2a386c85b2515174682c925b20bd137642d870d09ba52f42e885d6ac6b070c1549634925f24bc4dc93fcac571c4c421560d8d82205a9bbc1852d4d11a63e485ad26ee101c26b8133135e175c91184690b2e20d425852eb90b64baa90ac0b724294c5e26f923ea31b0124a29434f8f920e94424413b869e58cc5da405780ae04e409d800d801a22ac0874c0f8f720ca43ea434f960e2ed48c68c230b7253e460f8c0f179204a40c48beb06521ee45ed813d29c616fc8fe89b5116222cc4a988ef25b20c245fc834f27ae58340968c16a31b06245f58c0f1b6f2f241948ea317b5303e5da818929c62f6c5f5816108da1f241d28db70b722004a7c884b183e1c7438c8c0f09825a8460f87cd05425b048c6832d1742069cb15931704ba0214346c6250d1946368c68ba12d870a4c32e88aea31b0a8419a962b01de4632b60c2a1142e286cafe902905262e826dbcbeb0f9a308c99085a506e21ff42c3859502ba043408f8c172a2a1e146db56bf865204a44da56bd8e1e0a2ab5dc45902595ae64b480530ca15ade4468072acc30dfcb3056b5a9b6067a9bfc5b926fd5ace41787c5240958ae0e1962aad630e943e493212c83161cb20537f909e4dfc9af56af8b260572067c0cf081e15549ec8570a6fb20042dc884f10624df446756ad8f565aae3cd9264ad531ebc9305321a6422112b53c11f02a95a96b198bacad471ea4373882ea42f136c90b54f99002213ca7c56a1831613f482a569f810a114a49cc939128559d622c8935129214cc95c5661870233d2a9ac70d2a69538e5f5837f17b5501e03d80fea68f17dc2ff868e869b17c41a653358bee17fc34646018bf2180434752df8bf218040cb81950d1a089a434c55d280d11ce2df813d0ffa11ca244c24d0de506260c484892cc2538c9a38869030e4b7c2b5871f0f9a59d4ada9334aceb0cf41529674a68f0624244966129c61c7c2d6818708da1f3460e885f29662ffc5dd963b05621a549a342b1867a0ac41e8541f8096507a9a3c65b268d5a1e1ef905aac4b54b491154e3830e11b43e694e32c4a2c3496f88690ad63afcb4f8c1917f60a94b43569f90d2061cb4f562588da1f34161933f057a30646138bfb17461a544348ebf2c495a7e2d685dd0eb65a02b4ec3df17b15a1e5d186952c49538e42f818729c5160643d85809d7f3afc1fa5675830e21a41e85661831200146115659828657421aec4470d29064e0c8819306b9539e0d382f89987330c179530383064c0a86bc5b302b93cbe2d9811f254d1226b24848899a3057c08f8565257e4eb49804c71887631c41fc436588160d9259ec5f529cd2c3e3568248951306540cc8252891306245378c22890b12142ba848891fb26b4a0b43cb834e094a0c4c8fd1e5e2c3cb3a81870b5a062442f83892cb2176a0c4c5ad030e1e140c486c10e3e1f3486b83cb1512217ca5986952cc22ca2544c3cb21ae1e140c486c10e3e1f3499f8695167a0ba4aec885f151247c259ec2ab2d0d2a2632d8cd08797435c2d681870f0a062438f881308da1f343798b3d07960ba442f94b30d2a023c594865d21a63ca40f6829f22d10f2e0c4871f08da204c98281870efa217c1e883cb2cee0e3c5444b3d83121c7c23688130de6061c42f8b3cad3704f43fe835caceb3cbc5879674ad330adc981539d88724e729c0c1cd06453cbe47e8b0f1e5e4e04b4bc85f2d2d559e3119566ad2f061c83b5381a1ae16b40c381890d821c7c409846d0f9a59a49c0885f296656d48f856838aba4c4a86bc33d030e217c15283d099970cf4665507382120c72797d68311fa062436090d720e623f40868189161e1b0479787fd17b61c7c409846d2d2b58cc379566b8ffa57228fac145101a0db286bc39311fa06243608b0f05ce043452a90d69a2f1ff4ae48d16a1af2f6c3fe8f2fab92305a665c2a5078d2c3e08f88fc8e131ab4376434d8bf61bb20c4c11f03125a5c384811f075605841a6966b03120cf42d6818708da1f34174885f2966435c34a963b23ea477c5878b3d011e3cbc0fa842119412cf615b94e2961f1a5466591f483130eac0b0834d030e21bc58783ab02c20d342d6811f03125a543c28b3cad2b0eac0b0834d10de061cb3590768e13047cb3583ab02c20d340c387092d2a217c83b96978f0a3062b4ac86f05720f42384c709176d59ae1d58161069a061c176966aad1b2e7c1958bc6a4130894904822e8e130eac0b0834d030e21bc384549180b2021a47ed491030e16b40ac859510be23f2b45c19505ed59ae42f966aad1317cc30187b0ad0f061c42f83d0ad07060c583567784a21bcab3ac785182d59a69828866acc319748f85649830e217caa84a478b660bac52355ef8f922122a70d417179124c63fe838512615246b288b06a8a3202c12453f597920cac5d053058bea180c376517f871e30f614f83c6961f0ae4a7148fd8bb61514a344709855a0f421c2c5bf28a10d36a3f87090cf62e2c1a68af311fa2e421a6c34d0f72043442e811f171252dc1928af32bae2dea1a6c34d070a5a1c587434dad06047c2dd810d0586060c42e93f507a230f462282ed05be) (ReplayFast.packedGroup 6 0xd6416392b0a4134dc427585a9241258149ef55e597ba30643c2938caa6f188c0d253fb828a16a40ad53df97ee131460652098f9a5a8482083352b693bae83293df20bd28762d6930c926f1f5450e885b126e068c664cbd506fe4f2a50ec7d5143a24de49b8329178524de2d68bc3126e1ee4b0781451dd6300a638c10d296d28763ea81a32a6e0c941968b9d180e2f541bf83710ffa4fec5f985630cb631c460185a30f0a2872638c5ad2bca580491f8565023e5aa463884bb0efa0f7460387cd17e623d4664920912160a441db553783461f5449bcbd5027a0dfc1b88937136a242c4a992eb0efa1e14b008c0292570f7c495943a916b22d40b2543b897a50eaa83d5071d1553be9329354a98b2bac57c94bd83861f241d28320a96b15849b7548d8b465a0a9c6c5a30a0648944d989bd070a251422b948ca60f1e142d187d3260e26941ee866b09325a0c2c9938ca89323249a654138b46489264fcc9f1b16198465353fba67e2c0264fc65d0cb6327a9f4c39f14a94f2e1d29056a6ef0ca47514a1d943a206a478c22320bd0c263dc8129061223c494d8b3526ed4e6e0a295daa703303c4d189ab16ce4a6c9bbd1fd0af2171a9b7c59f0b8d4d2e2b094c4a68b1c3c9aa531990b652d298bc7c927014bae29893e8a42b1c749aa4e7d905208da668c7b906520e04094830d0fae0ee486081688fab170405d46b58d6a1f5263fc7c907561f348be4bf5874a411a510c4cb08d1250e11e953692730ca45e7493786fe4c3a499c56106524c62498c32d065231fa495c939124d11a62d083df0cb611a2493c55d0b42145a492c80126fd247e32e947e910b21c473e439b8f920e6ca25487f8526197419688ae904f18bc1fa46bd8b7254ea234c56308d11ad63d9917c8a0f0a4c9a545058b4a4892235c7ab0f3618320c4c80113ee27ec9bf413b8ac616841ef85170f9e109a05dc189027602ec23585050a0e19664e489c52a722bda2e8c8c91129141e05d85ad267e0614b62880110a24b74aa885dd0a8a155c25d88430df2141c5028a071002233c416862d2d55141e283865b0ba2116420096c9110917462368c0d0a570f7cb1d905c8a0f304460c8459080216841ef84a9125624dc35c866b27f6209a282c0bb0a0a5b4458485ad100221449f28b050a56141c26b8afe8a5720044e489c506522be446787c9105a18b43cd962a8a0f582cb0c450581762144a3e446b831204ec05d846d15fa4cfc0c296c517c62fb432d84cb08d62f9c35e84df14422fa2235d33f17c65b145f684cb0cb606142d684590802200442892dd2d921514a778884817702ec2358b0c89bb043417c44d78ad6135c2eb44838f920e94386446bad9a02ec9a28185267e2ffc9c98c2708d61df4b008c1d09060ca45e784cb0cb6158c2df8be1027a1f2426e8c15074a247a26ed33f17fe30741ef8c270996061423684df0ba1120e26585632c22032a235c0bb267e2ffc2b19393184e196c2659377183a16841ef84698a2e250c3358925134a4e6a1f7c65d0fa50c6e35a846a8177120c99f93450b5a271c4e183ef160a15743c2831b160611a458480bb15f605140d1892715f10c6e241933f07de2c143c2855d0b4a4d142d684dd16121b042828afb03462be43dc832906361f542bf89a316ce47f2282c7850a06169409e837f08e624c44588457242a059a1f7c483267e4d141f78b032c0e4cfc2348b091386271c2d680bb2c9a2bea05dc4c10d8211642d285bf027a1ff49128931136626f44dc852b0a6614d42828507126a59d449989530fa212ac37e86fb0902121c32c80b90176253401c887e88d316b497543ef89060fbc284933f139227142b5934508d22be41948ea3125f2becb198af6924f1ee419493ca8d8758cc5d944838b4a4d142d684830d821b0c4978185297a249c5fb8bf50a061e1422c893117a60514b0d81a31781249e0c294f1124e5b345ec941317ad249e32d86c10b4a4a7c9b78927181924bea7885a5160a2bfc1ef87850cb6132ca24892e94430f7c2e846c389064d14361818508da334250ec9b912a626cc5b389bb8fa214f474546c38d82169457f84cb0d864a7cb678afa8d872bfc32d89b91376254c4c787350df25b2c57c87b906524b6235ec185262d120e241934516122fec0c296d3183248fc25d84df18221af4b678bdc8d7b581c22c8a21143a5b5435e86c30ffa0dc41bf813d080211642b185a50b7e48944d989b911ee24d41c2967512a60d6c25585350a0a245c3e888d30cae259ab6ac7fd06e2169440e89bd126612041ee95e4ada7158c9b796cd17b9120e2d296d12da653c49c98b0515fe2c0c1ef878508b2100425e84830a2e01e449e89430cc224d449284ab085202e405d802d01565b1c03756d3ada216949a2939316061164b6994c115f55b4eaf589b32c0e4892b68c5ad09b94d169a28afcad974d542ca96caad9f0514b65534597e216942d6933f030a2f8c2b1939317da1b0432d960517ce504c5f48927268a583c5e853458ffa581c40b49278802116426589b3137a26ec49a8927131e12ac9a2873b016e01b4a63c29101e9530642d948f873e523a95fc565257d203e1ec880e96532ca43c28b30a437201c1b6921b048e1bc29e5c5a127965302065c5a10cb6531c065866b0a72269496c56cb823e5b2ab66c5ad030a4c2ab65c5ad02b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e14a5b934b021a12ec98685850b0e525c1c48c0728960db4263827d096630026dbc00d2d4e033c65e87cd0ae2155c0b085a5017633f468c867b1a4b1334b094d198f0a16945df87b9296e4d2c67c810d097e51fc986967117cd33f605d800d02c22fa45e3867b0f7213342e2895b12a61f5c32e8b9f067a332615e95d4997b1f342b8855719fa34746648c17180a32f45e44c7198e20552664c59f1992140c3c28155021a53249d3948d0f7212ec49e8941177a2f0c1c289b90ffa16dc22b925f102d33266018a13142216dcaed9237244601f46644cfd8f9a15c42ab81610b4a02ec238867b099a1714b09895717b22f1c5b3813d02520e0c5d9816b056e02dc07d844501e932f63dc92b1296d033e0d187cd2d4e15c42ab800d19fa033c60b8c051a322f6a067c5470a8a155c3e685711a3a0ccc2a08cbd021a046c06787fd1a4a16dc27395db0b26127424c86b9087e5724664ccc92a3934965d8838f056e0f1a067d6210f9a2f644ff8bd5274e576c2c99223019e4c745eb84c717b934765e88be517d234663fe85b709ce1e14a16810d280a1ae4a1f95da99fb5a9c0068161017611c4199867b099a0e2cb098cc9856e2eca238c0bb0b7e2f445f4813d0ffa58442384cc199fa505c6924cbda85a592c5f24c7f823e50b25fad37506b5288619a94bc8197132c0654a1d8aba52a250cc785144128562d293fc928b158ca174939834e0972386c1552c5e056c08f8593093a126437483fa8c8758545db453f82522f3a18bc3b320a50036386853f06fe0c5c2e0800d127227445b3890707720a4432180bb18162c3445bd3710b5a4b1427595db0aca03fc2c98081115f50cc24c46438a7e1c34006893906fe27445b3890707720c5c1d587cd0686190c42d90448e1b1c34196853f06fe00345d388af06fe2512457c3b317e91c3629f837f062e003450a88af0f920e9481e870d066a22da50ac7c90a7e0dfc18b800d074a40f438683350c872e9c1498c268a7f003429f8643127124deb048be0916f309c32e8ba6910313ac91f453f862e190c29f8881073e40f450e82df14a9220600683812c663302321c1a30a7f00345f04317801a308c18b8561001a16fc49c893706fe27444598b67116e254c477890712ae0ee490085cb0b8e15cc50a87b902520c249c087d7061a14fc3ba86130e66078c32184170f1f1e3c4408664942b5a9c68e49d1827a47f45e74937926e003449c8be1101a0e7c0a28561001a0db41b5823d058e0c246604937801a0e045e7431798fe003449b8155062e0cb45d38be106fe2fd41d9894597760e9414e9028862f04342b0800d17c204f41bf8c1d022e046c2cd9201134e255c4ac895b07722d9c335895305223a2c0b3851b177614f405b877d0fae19544a28ba7066a069c81e831705e525161488a2914560a4c61383a50e1e51e249bc11f07561f342d981590eff165402b46c38b461ad63c29224859f13b424d4139861615849b78963121e256c4a9895711da2d9c3dc8329070204a4184938123fa0c343eb83b902d21dfc09c80550c7e078c167926b03790c2e9bb830a8caf195c9d140578f920e94990400d801a24dc4a286b51792015cb078c168d6b15849b7895b12a62564335859f128a00344e8960f0d862f1c35a93c52d0648f41ee810d261a16dc98c93d51782536457c46c380ae1b0a35ad60f126e0eac3e68bc70f0a1ad24a2c00d126e36dc4a2830b177925162b0936f12ae2d9c02b91fd241204dc9bd47af8f5e0fc4294400d85f6274449b8cbd001a15842cf936f061625644a2866b2d060434b139344861715849b789591d36255c47b8b670b3e04f41bf8371061525165ec85b3023e570c9a2400d87562f6c50c8a1529c604f466494d1182e168c3c29225136626f45b395eb128a3a2c0b395150a2e0494093809f007a0032664c0bb180a047c9a28595271132f64e8880d2689274649b83ab0f9a21c44e88cbd1dd61e1402b8bbd17920dc49b24cbd9992168c2ae89d10f9a0eac49b88712cbe32f2664c9d1257932f61d594e3279527469cd87cd075624dc4388d190a221e1483b966920ea274465e93070f0a15746f886c101764dbc9e293812ca633da65eccc901764f1423f8f4e93a334644e88cbd2633015c5e14cbd93a21f341d5893710e234643c2855d01764e04b198cbc93a31f341d5893710e22742983cbc326ee2f5268ccd19257b1f341d5893710e23baeb53905306e22f6273ec37120a5346668c960f180534663e683ab126e21c44e88d190d825a5483a4d198176583c2b0936f1a32255c4ad896316ce23b44a9890f19a132f63799075197a32ea185c7fd244a57ac745835b02ce0d6440e877f0d3a049404e8e7d0599015e3c285a30aba140c2df87b906520e040948c0f257a52dc4d183d3007a2d9c476894723fa05a41858056997b1b0465e49bb81762c0249bc937263224dc9fd8eeb2d4e2c149b894f10b461e14584937115f648944d989b915fe2d9c4a9865b13754ac6086942c9dd713ac9fd93712d4e53c42d495e51dd648243c2938d17a62ef432d8329260d48265e3937717b13bae2d496a726e253c49fd84eb2bca1f349048785271a2f4c32d8eeb098a58145eb52098b524dc4a7884eb2bca4b145ec813d06fe0dc43fe9209064a0cb45cf92b102ce02dc15380faa563151c2a288b111f2) (ReplayFast.packedGroup 6 0x598482b88410eda1d9c36786d92aaa0fe482e842125cb3ab410580e5203e43047db522f909e411438f81d520de088c10c8ead203600c4aad819ea0db26b496c413b899204ea82dd40b00c1410e2008ec712ae24d4a0c4ca58176329281fc95712b62d9c4a9934f02c9405e267922f1d8d3d2e1bd9464872f1114030839710ca214420987cd0d2a41b4837406990021f244d7855500d210446db82e705da0c7a6dbc7c51967481c4174397a5ca01846db8cb3072e48f2659c44508261f3434a939b2d4e58bc0d183f7068640fc821865b0cc2327c1ef8cb29b6f01844008f4b064a0cb491e89ed13de2e5c811837f026636da7a5c44525ca104c3e68695202e02ec5d086611e96410a80bd62f2d4e104c3e68695202e4c341fb905b17462e7c5ce95b52d0d416e20987cd0d2a416a986c4d52869416e330841307ee416c98396c318320f7c6035307ad3a2f5280bc4130f9a1a5480b906d8cb619845d15017a0864c1c2368f4b82aa3d2c17482ed202e41b401b862124760692983c4f71b0e417a972c0610f9a4b9497cc32d247a27b44f787c926f94b964278801208a4d141a152e1909e411295ec2a129754ac62cd955ca4d7066c0cb8322a4bf16e4ae886eb287d492e2b08c8b158e352467984c726aa172c37c922f92ba263c39c48658b5621949704445888a48bc030523781762fca917c5ab245e170405d8bf324132144a75503da5ba15149724a178362094a502c1e12ac111162228a0500c2285c50d80bb2046301403e80cd09ce03da222d03d08890eb61d683b1204d463e2638738a08f04cc98b503da7a60182814d4bd12ae048c5b38e8a888b11145025023ac5e590a6c4c1c30e2a0c6411682d528dd1ce632e82930e71111603096a7088a0c94194832d1b122d9c4ab920117b22f1c5cf837f074a0a9c775d025208d36261968329064a20046c4813d06fe3a2c0b38123016e36dc91e8085276136de3e483a526aa411c190826b204936264ff89fd02aa2ef45cb9659023626bca5e4d3590024d140c44445ad4e158452e84452402172c60c84bb098e303467ec4072c05111652e88010b72255c4ad896316ce254c4878cfd027a0dfc74583b902ce048c9758291016e1df4467882f298e021432195d101f6163c21a84450aaa1f1c3e488390f8620ecab6828e99fb255c5b389ff13fa59640aa8117023600a403e8cfd177a47f409b95d09a4b01f467ec133231d2e6e0cd819906cd2b1e67992151a8529de3d6932494bb16e42b0884f100253e4467904520a620c4416877d05c24be436793812072050c1249023069629dc52e8a5f26f928165028bf892070dec1bf884b0e3a240a502cac700c22fec9e98bd32d4e2fdc900895716ce3a2ca0b81230a7a2f045028325297a1c32502d6a717ee166c5028a0726b257f45cd4ac780c22b1c67e80bb1b124ba42c995da99fb48044ab8b6700c233f44038a05140e4dfa67ecbd3282e502c5e04a95952a2a4c4924ac780c25a9c5648ac712491c361968b9a80c301840068bf080c3003467e806109d64dc42d6870d17593476314868e9a33100425e842899fb00345f287d500c133261468cbd80c6074a64cc62f0c5a4a7263fc2a101e930062a785450d125a7a508c68d20dd26ae3e6869520de268e32d86611931240e48184cf09863512481cd35098e34e2238c5b70b264e4491143f38b264b9a195c59302b50b0e2db859324460fcc24c4061801a018419282c3273611c45f281a317860cac6648b9c88e30b0cb078061064a00340b080bb134602ec2d282c32c1e53449cd8061064a00345f4878524422f8c0d18983173211c4692947e88e3021434494d90582492a161c061001a11c463f82c317b61ff40aa810d023e305c5da95c9197a1ae4a5c93f485870034030847118fe0b0cb538155021a046c60087fd19fa16dcaed85931356284caed8a112c4a5a32032c065120533f63fe8bc318060cacae48b9d0d7252e45d84c0193fa2f644ff8bbd17aa4e9c19595db09762e5c91182bd280d0b0e006806108e20b0c63f49aba74e572425d925e8f3b1e743e2447180c20c940068161017611c433d84cd2c265a9cb4c8bb2934719ec0d184cd2baa584c15e968c85870c94aee40cf8ebe21c2030c0612736583c0678c03034636da067c0612c1e534400681610b4a02ec067867b03461334b098cfc819f1694b0794d117d21e149108be303463462030c00d180231fcb538061182e055408694b7176a1ee465e8bc880c300340678c0118fe5a9ca68859f1a3a3bac2db95db02aa164c08680610f0a4e9ca64948d09761ee44a0849d177a26e435c87fd102d0186aed81410286164c2c781370b6e48dc2cf8bd9142628445e392232a5a28442db87cd173e268c5fb84e7101e01f424e84532a3a03dc16180610c8e26524d1c383025225144d189ab16ce4a6c0b581070b8602dc606953518313bae6018db7978631c63dc8c709a3b0034600964b18fd32f615b838a98ff2fac5f285610b6e31fc5f48d1d02aa2eb4086870d09764e9a63fcc7f17c9300600681610b4a02ec2b084710cf613342e2961312ae256c5b389532d4e2f645d9813d056e0e2c5e387b902520e0c3eb92d702d619745fb80b7173e021407a438b86660e2a238d6a708e1033e00685430a8a5a9c0678cbd273605146db8bc3180a300c5f287b90b3e)) (q (ReplayFast.packedGroup 6 0x58c2b085c10b7e05840c58697021a047c5f692b117d2280450185030b3648044ab895916ce251c33594172626146c28c8bd117e21df41ee95f5241e4a943698be708022f8c273808528de113a34bc5b72a762fb434b8be928ee2f4234bc561118a2f445f194170d2e11122f7c9d10a4216dc0b18561175224c40868151023e2efc7468bcb19fa25643358bcf178e1bac2f7859b09764f6c28c49319752274429085b72a764aa409b8d091a2a24c467b894d19f9345695481370ac223143da8cf7129a4dbc2228d0c929b255c5b38bbd061625323dac7ad0f6934260b18bbe99fb158490085cb088a12ec2638d0919fa34529bac7fd26c3167c9b78c73103917be37585b70bde4e9453ac591278d24c62db85610dd61ed495486bf0efa1e6c09b859302820f5c1ee82db093a12ec2e5895712b2256c5b3866b12a629d40b292eb064a0bc40d3893119e7166c28b4a7586fe29d4679859b1a414d4e287850d05b53486400877d0f361eac28b926507ba1afc369882327b933de67b830b1a41483615780f88a433c6438f81630ac214845e78bf10a7e1ee4194838113520ee4148920d17c2505c4598bbb12a623bc371825d0fae0c340d381e3174d4836194856107020c2416393e88a4316dc2908e8d827215849b789590cd6167c1858bbd2a7659340869683178d14862b0936f12ae2d9c2db846d0b7e2efc09487b90a42505c5f48a6fac9a2f424e8c1610b82058c0c543f38dc60fca4e3c785264125368fe89d119f51a2627287688cf7159c225445f8d12112a0b1c0050b820eac0b081630e3e19ec2b0845f181621749b7895716ce52645e194170e1e5a4c5ea45218ac24dbc4ad895312b219ac4ab87850a41117e0c1845f02c514869b385210fa1117e2b08b0d26de255c4ad8b6712a6526457c941715f60e2422f9367129a2bd24e1ca99152e4dfa4a6c33d2be124a68d9881523d11ede0d3825481b7035c06d46bf8b6e1afa3dac5b70dd64d8495446bf8b26127a35dc595255117be37592a90b6e0434a2793ba8a6b153c03545338b6e0434a4585188a43167c2b0850326264f144a3803d0c2a18f420a866507c624544b7416382c60eac239d63328b9117e3c28b050b6e59321f8c9af0641058e0c1856115f62c245378b0d0b3e4dbc3fe895712b22d9c74d941715f2058c58084730d824d4c58241638ac229bc586936f12ae2d9ca0b8af90b3e256474d833312ba263c4ad892312a61ff409e8b091386271c2e085bf08da16dc1f888170d721aec35f8af729722bd432e87d10fa614f429a87b70f6a058c494894d0bde115c04f889908be25dc24e849f0162128c26384a7241a13fc0fb843b08723a321f8c5b70b3e27144e485610b7e1df43c28b050a42047c57f92ad0a520bd432d84cf0a860f741f882d5084e14ec299840102c624a458180b708ae1c4c25c4a6fa6362be4a0b8b6714de255c9b2d20116094d4e40b877d1e5d042e08b810a9e5f0ccc797534f8b6e1ba412e8637093d11c6238815ca56f1c74af744d388c2134c95b5325855e53b2990c5b70a2e146c1ee810d261b5abc24c52e3823e4b8c2ca90d6a20f4c345d44069899e01a278ecf1d2196076c883531d8cb657ca98cc80126a94c5ea328d56a61b19749a94cff8f6614f429c87b902ca33fc1bd884b0df21c74a0c8d00a5cb20045578aad26fd3c66400884f1e314b8638c8db69b13021419a82a7074a36249aa52df8d724b669ab8734957b574c55e4069898635ba030c06100d202845018a012bf94b2e0429513284d497e317897ca45f200455b8ab526fd3556a3f8d649357213c40092ca916f0514ad54069a45e0184b1796a70b721c7c05080690b824cfc05d88fd1aaa21444d5406980c25a9c0508069100222dc92f92b197322efc9588be8916f22dc5d6406981422fac03096a729a216e405087cd140628045f490230b3648044ac866b25b22f94aed81550b26043403485190ae20f74ae352d997d20da408694391a4a2f8a47ed33f11f948be050922f24ea1f341a1806125c202845f6527593062e6292fc0bb1ac522de45b84e724bd48be3e480a100c241b65018a0126fa2fb282dc03120af18748fc4317862e411269ac3291791297625d80fa91fb13acaed8593115d22de2dc95d106d21bac2c9882f093e207e024881e872f133c2b185b1273102861cb82a701411b3e4d383b6888b133c2e540a18d9e028403083250f9a1114209839725be0ca445b89fb2bf922de1d68325074a3baa034d5db0286163cb1785b900d2408a050c6cf072e111403080a127a6297469a87b911fa22dcaed813723fa41b460f48fd8f7202ec6038bd511fa4b6281ac851119d34d669a88b7179134d605d8bc2814311142b180a107020c2416393e9088a02843dc939f2d4e2f74a3b8c1881430184b178397088a104c3e68a5d206a54fc0aa810d1a6a576c07a89fb2a5a028281ac07b13ee27ec8114d35ad4e158c5e58bc701962f0a52ec33520760e9481246cf80c21b3c1948d34862f0c5c81a487392ae3b1a420c27d0ed11b6694192748d9f0e5c160871f088a104c03088131002213c82290351e321b3c1a295f71d7e414c82e86d920de106c21092e520cd1b660ea822304323ab480d80330c4621cc8fc46cf80c2213c822880120b63c641cb82c1206a219438f844508264d7c917865514ba) (q (ReplayFast.packedGroup 6 0x16742e3895d131e256c491880117d204ec3e48be30cb60f7c91084270efa3b04417837b0d7217bc425413b899a15842ce85c712b6248c4ac866b12ae24d45b38cff19824e7c09d8ec117a20e0c5df43978b3a2004427922f25ca59ec467430f8ac216742e38959125a255c5b3895b100216e42e092e3023e4c443d6963f109e151441792630a520c946aa86b905ee0f741cb84cd0902330422c830f262d0c2e0b1806917c904e60428145073e0a9c52a921b05be0b8c341822e825b1dfc299830b0272043403481630ac21f342e085bf02c2047c0c5870b12ae25640b48b670cd6302c5f08c1d179e04f41bf95ff02ce2ffc05b80570ff2164409693d908b230523bfc16306162fc2385c5c7240216746ca453382c60c2c5f881692c110c2e09c877f0e160c2c086811f0a651dfe09c81530e16068c746470b8b3e158409c810d26de2564335931302c6105e08f8be88273105c0b4813902c61f342e096b1179d04e60b184170e160c2c09c87cd0b825ac45de470b882e04e4b1981a3175117be37c85ee8d2f1e1440b441782c601a43e685c12d62158420b895716ce5a9431ecbbf282e2f42246c325063911960b196a4882f4dbc2e3859d1ad10c2623280a880d30c2403484170c7a1a5c24646db8dd6096a34bc8010f9215841d293550e2a1c7442287190e1648042e584bb0d2e047c60684c718311a5e2db815d0b26126424e83d710461a5c36d470b8b6e255c5b38e8b024649ac36d91e30dd627ca36dcdb70f3618343d58db6891b274431e8801082e0c240d180690b6e15849aa8719091a043408f8bd92402256433594cf0efa27f44ff8db6891b20049aa8719074a068c3e482fb0ac21b6c24692010b9635242638ac6891b1f2440083a526aa1c6436d85b702ba1be438e81a305f615844ac895d0cd6263c3bf887b0e160cd4925859b091a2a9c54d918f14951c2e0d1880126aa1c7437c895d131e2564335877f10f61f241d287190db616dc0ae85610f1e1c2a43dcaa923c62a7435c84c70e6d1c2e0d182fb24960a9c385477f8f9220041d293550e321b6c2db815d03460bec2b0877f10f60cd4925859b091a2a9c1498a4a90f7068c3bf82910f9220041d293550e321b6c2db815d0ac21c2c3c7c59b058612323bfd1e30dd6297a385d3550e32068c17d87cd15422a7c92595230386362491a46db8b6e4c443d685290a8e20bc3e283d724d6481a369c50b292518f63e68163082e170443883090f9201a40b0818b0c7a0c2c5148a2b17760e9402b82a110921644404934f24c918f60d182fb0db6043408f89370a6715842cf936f12b219ac9898bd8882f3c64034841706160c240b186db023e14cc9008c1c8a6705842e08163031613b418485610f9a25643358c1d0b3618f4299441786120bec0b185c102c2062c276841703461b4c36dc5b702ba1f342e0877e882f48044ac8417126d1b4e08f8bd88c7b164402b45ef8cb61cd22bcc49f0936118427f45738d7e0572246c8010b6e348497093548587066cb2340698612042c0b185610b8205840c580690586123490085cb088a2ad455b8d590976131c6b592a508c2101ca8795b307da00a2246c163061205842e0818b00d20b0c2db856112b22574335898f0ae6123432d84cf17d22fc42cd88010af2043428d877d0c7915e60b185ef061205842e0818b00d20b0c4ac866b12b6248c4ae898f0ae612345f8880117d2166c267865b027a16dc2b0815d0af23b0421383dd25be1afa2bcc8010f92280c50085b706f615e4425448d8ae625744c789590cd6058c18481610b82062c03482c3021616dc2b08a0114062f8c5f48bf11002139c2cd93210efa20bc35c86d3023614cc2328461091a00a45f3807d098e113c32a92d88da7139c5018a010b6e05742c9849907da1aee692925c8d2f066cb4545798e3234846db457392b219ac0b1830902c217040c58069058615842cf8573021a15e22b9c16306121f342b945ef82c60c240d18bd08af34c4c5f442c38ac2047c462857926de172c2228d610976131c5578aad27f20b0cb428d568af316dc4ae898f0af2196c26785ef17e220043d6863da5be20ba2f7c7cd023e15ca2bcc11f118a2f8a2b9c5c110261aec02b452181a61354269c461096901a60b085c102c6062c184856100d2134c9b792011aea48bc6bc44d382c60c240b085c1031601a45f684ed12b219ac2db856117d2166c20b8bf10dbe4ba453a9320882f166c3358561138d01a655e8561082e4dbc2e584bb09a6130c2908abb1b0601a49fc84612a1e0b0a290c5090ae62b046b992a508c21c2c36d950f25ce0b0c959837289a7047c4628d5d0ae6358220bc11f118a25644ad8e9b12462f8c20b8bed023e16dc2b0857317e214843be92ad0a52150c2a383dd09a62f9c20084c3084e19845108b988ae74ba42c993f88a4316dc2cf87fd102e1ae4b5792e6882f16dc537430d8dd620ba184c5ef0a4205a618483290ac204a41c089a9077224cc09c87b9052605a42e385cb0af21ccc9a191fc82d31ee4094895712b62d9c4768953282e05a418687d706ee015431f937911fd0c262b0938106520e041848775025226a41dc81390f7216fc34b85c72402172c2bc857323fa22cc4a988ef10f61f5c18684170c2618f40f1878e8d2f255c4ad8b6711da254c66845218bde1ee409485210b6e) (ReplayFast.packedGroup 6 0x1db42488766848f2b140a288072b5616dc1cf824706d61c6440396ad05b232ca123cac5028a201cad585b7073e0db442582470f861f1c9799207265114a61cf920a8a431b8c24f45078dc6139424e44738e3612e2232c39f2895117638795b088b71a1c3fa44298cbe57ca1cbc681045d09160e3822c838b1c74290406980d205842e084730756062c02685b7028a203436995ab034654ec08d81172c660e7c52a836d05be0b8c1228029038a2ee43de944b04ca2ea41c08bb72c2a44dc1938b92861f18ac10292d082730cdc09c406988e605842e083ab0316574c27681450b6e54ec08b811b101a56ac1cf82af0e1e01a4a93836d051e0914a38430ba5364dba034c2af00d10716153946c8327167c2cd8d9e831315a495641398f820bcc3f787f10c56151c2b7831f24fa4b42093c685089d01a6a9380f8809b04b42dc80690ac2013409c89d102d206240c9813d06fe0c2c09381c50b3a171c4d3895712b62d9c4a98e8b02460c3c1cb845b2d8627bc4f6842888b71f24192832d2c4227bc214cb93082f20049aa96ad0e325aca1cbd23d2d862e52187c8011796287c5118ba3065a0ee4975877d26aa1c64b598642838b301c22d96c31739049e1bf813d02d220042b0830f0b3a171c4ab895916ce24b43358e8b02ce048c29b853b024e04941cb8a2103890f5608d815c838b133405b89350b3a021409e93d70b7216fc5d489f913ea2f1c15981a701f2097426d86b9178a116495c80b92b7e07144a486fb0dfa00e41f087ff27450e5e5e58a1f14463622187c169178628245058d88861706240b488010b72158442794f9119e1df418592f9061e16742e3895712b62d9c4a992eb1d150c3ea058cba861713cc600935e832704b4034804d027227440c493d7100215840c9830b0b3a171c4b1890f072e0c3c5ee8507172d0c3e0b4830e872f04b4026813913a205a4034818927ae064c400830b177a1f242b0859d0b8e25744c7837b10961be41cb8bdd099a1ce45cb4397809a04b409c89d102d201a40c4830f90022ef44ff89fd1b110c2e1878a971532350469e920112ba263c9aa8d890df21c74643918f1a75064e0b488010b72213c41688312acd06260b488010b7215840c48397027a0dfc20b84290b3a171c4ab895912b62d9c47b892d0cd6248c74581230a7614f4093812508ba064c510830b17460f545cf445d8ac205a40c484290b3a171c4ab8b671d16048c1bf813d17f6117438695b5207d11760b48a21031110a61bf813d0ac22fcc2148c9f08b640fc2228c0688b70cb45ce442997e6158419a963f205248042228d92882f0e5c0b481890f9220042b087cd0b82213c4d592e3108615c437c84170b3a171c4ab8b67126a3a2c091853b2c525064506937e882f20045048a0b26fd0e5e0b481890f92158420b842917aa16742e38963121e2f4c1cb8325066a0ee45ee844385262e5a1cbc4c90ac216742e3895b12462564335892d100216e4b1f8bdd0cb62f641ef8397038910a6400884f13562a5497188cf10861df437c84290b3a132482192211a8510a640089c2882f05a40c487c9100215841bd884b108a1be44278417085216742e3895712ba24d44c78443099250ec22d87390e3a322222dcf4b1a89110e1bd884b0df2321469c89030e7110a66998c87202e350220bc16903121f24400837b108a213c42586f90b72158419a963f17aa16742e38957126a2f4ca1d8ac7244250e43be882f0d4e137431881a70de1062640085b90ac22ef409e837f178616742e3895712b2256c5b388f7125a19ac4918e8b0a7614f4093812503122f040c98bcb178e0f569cf83252c7d0c2e1968661207d064e264859d0ac20f7c91081c50f0215ec1ea845b08ba064c18543978afa5972187c16919e10c2e2cd856119e6146421484270f0e00bc32b41c5924e58f4240413980d204b4b278145100e56ac0b18ac5009a16e42b085c102c2062c0b481a326fe07140868bcb19fa25644ad866b12a62f1c5e19439299e2f043be920f034658cc09c91071729071635e812c8277047c86b404d825a200423281630b7201a42b085c102c2062c185859d0b8e2564335813b061e0134086815108861b4c3be882b105e213c6aa8a010d72071426685610b3a171c4ae898f1b124b6432e8b98838b15842ce85c712ae2d9c31e404d82760c3c2e081c50f920e5c6aa8a03140216e40ae81370ac216742e3895b12a62564335895716ce1aec041804d082e05945cc853d0cba1f449ac877d064a48cc5d644178f9220041bd884b10021c64b56965a809b0cd40d6804d05f20f743be8926872f1c7c83641c58b7205740a0813702760c3c2b0859d0b8e256c4a989590cd6255c49a8b671002170467f83971aaa105c042853306f60a9c29485ef038a2a34a0b8a788bdf2a44a0b8a7a8a5320040d6804d07ba249c3be882f05f20bdc19282db0fae1f0c59e86551096544412941c58ac216742e3895716ce16e40ae81370a66105c266814127ae25744c7895b12a64f2492e85292c7a0712299d32f177d0716042837b2a4e509c15381c52a260a3c32a936c8a5315843e886552595105e93a93591906505c63e43978b3a200438f884f135613cc9af88cf156630043be84bf24ea4d2a187d3d717d104ee09d810d082e50e45f1413b8b72057409b85c10ac20c3c1cb8d55099a)))) (q (q (ReplayFast.packedGroup 6 0x17a438246d18dba1b42380c69b0e011fde30984210fed4c4e125927ca6231a7c85352f18cba4bc2875c1eb21d54bc62638a78857b0af4b3752dd86522ee2432d21110c91e863d0882aa423061457b520990a24842432cbbb15ee482443285ab10a2200496e854525e24cda987c1d92271116e3e0833b08b54be60c28060a5d7139c07d52e9875253ca973c04d20cd4b9642a925a88b715b4435845a8f1f1e3cab052e38ad249824a5c94b29d14b865d7933f15ed21de43b89688f1f21dc88a417f82fe1e3a06fc01d0046037c7464b379672132459b52df9db23b0c0eb8eb2906300cc4184135803e009c09a9628a5b343cc0f790e0a597362476252b189ce1272841d4171751334e0f79082999b3334261935c999b334c25f8ccca55b1a9c3a186f0a54b10e4883529f9002165a931c02f00e9228e31d866524c625b2380c7230c82129405f8701120a228a94bc94f0e014a3e1a282da8fef00f43fb4a6f820629ba93fc0530c7e07a40df50e58c7e0154872420984124b4293ec0432b8949d60229452a4d700b423c8830a4c74a0c4b4524b823e498a83bd07720de1f3c822524988f22d72590c1851641051e06c8146825b204c096457b82da15ea0abc5ad02f6055a2e9c55d0f0a1ffc2e98c0ea48f0a7412951d19e4210848e85239a0c2417c3909062927b24f435d5235827a0dc445a522f8b7253e2913c7bd10aa35043f6522186521ffa6fdce231c420bfc6fd521f9c4a2054717439d82fa0e7290dc785278124f649e893528750daea7a836a879f1e9c0c442ab85560f3a637cc6f2849484e0268060a41f1e8c1de88cf1a66520c3f7406980d24e6a903c11f24c10e76068839ca31f14c49b743cd85560f328bbc3df099258449dd514f8b6e4ee28a6c5b50dd650aa89bc5b70656127a892c19b032e0c62418c61510612dc60a5880d07420db2560c6410d422b02472d283104a2dc42f488e48aa3150c2a885490c92088421b8690a20f087c34850e5837a45dc3314ff39fe63fa42108e9c9dab44942108ed49d1300cc74450dd809a02ea86bc6250dd941e66a08764a0db0ea406e884b0b22165425c855102e940fe19a838f057a5222052d2490d5a0294124503b8f460d0438b5035806e40a634f8099204b02cc624c3c5046d2ba6335948c88d331146208c4d18921e14234442789021c842134a4194820034574502394e200345185017a6622eb27ffd14b229e1c848a64f4b8842448a79fd0dd21c93c8e23f91229dd75a249e74e8d832e066414546b1906a1ac26dbc6470c9210c41fd85690d2936568c590bb03b244026c9d1c30f9e46e26c4c1f103ca4202456c03f28ae0f8a198c331115a2f126c1c041043a35d607194909ad718748774d6182ee05b48114d5d899a1722185c30b137935661ca885d2516154c95a4d5798e6551a246c95716ce04f41bf8e8b024612326aac341034e1a041134cdb8f7a215c66d4d438b5a05ec2ed4d4193222024ad84819874a206269ed4170ffa0dc45b392a09a770e94905412d825a0032431c863252d2abe1d18aae888b157c267873b13264a6c222470b82f61c2a69cd47b109534ce3d286250fdd249e25f9547124e255a1d6ceeb204a0eb481d435f86be2392692c7bd1091265e11982350006002c2f185ed132e069235bc50b0a1a162c2c686b699ff187c67f4d218c520fea68ac69f2ab1342623b841d07c533fe28a87f7251e1e4267ec5150fee4a3c3c643158a8e0c540334cf78bf61a42679c64b00cd3346371849a80cf06ec0e980670aa933063aa89949967110455b4c89aade47e2643c24f2b393216392957498031c8caba41118c3e069428a8111117d2f163ba82cc94f700cc53d8072973b004411f81b494df0bfc5374b3d83b247e2563c8cd11b22b060de8007046d2af609888ff157716540ba4ab78c521a4a55ac4f11e4523f627588812bb605542c980490931220644088fc956705dc21e4aaf8262037409f8174955b1d5434a410f8206043a550c1db03da43aa54fcf0f084246aa54ec56f0ada1402233c46709712a6e394872f23ed2a5e23f910e952b1164281894a952319746454a8da43e01da53dd597031929e62b094c294eb116425f86c1299a1722048c3a10296024490985532a1129be941887d2aae17ac16645c38ac2196c2e18aef0fa1297e52f91690e4e458252fc72b0e5247920b5c13d02520e0c0b54a559002213c4cf4a5180a2292e0168072941b18544b483e3122a231a4fcc21d010d27d60ef955e93db04fc36949d1a30e0bfc8b9448d92ae258c47b890f06b20ed4163848c938f15842e549c3a2c2464c0f590d093571b1c91c897e931b07bc877494d812a02ba49bc05d04060232499d07912663cfc01e8f54926700d401c8ffe9263424c85881e320fd05c609f81708aeb200481a44a9931a264c49a929b0b92172c2ba852d0951249e2de859d2885240e1d5806091ff1f2442548ef8b5a061c2ed48ed901a210a43dc02d0c2211fc418c42107c51ffe1be930e8f1f13d49e647878ada215c2ed4781827a0dfc0b3430d8b6e0c323bfd2b329dd1c6e33f867325651c362cf85c88e17214493f46fb8ab233ca35dc55b2bfd1a0e0cb95648caf158c9cc464387b2294231ec5b927d517be01c92468b7f05dca8f457b82be489a29bc5a5253d14ce3de88592cf90daea06884885b3) (q (ReplayFast.packedGroup 6 0x27541948ea30cf51ad64ef8e7915b119eeae689dd2412279a22fc3cd065a01e4083845f150e57344ea445f820e280c03c8401065a0f3433d845f147e57344e6445f88be242474d86b513be05ecae0937126ba279a35ad5cd1cf22b64ae0853715cd19ee4f095cd15c5117e910845f027e57340bb95d115cd117e4ef89e70e1627321e6c32d080201e45018a0f079a19ec27785610b96255c5b3845f282e27ea22fc56108be172a33dc4010ac2280c1968079141e484c73c845f138e50dc2638ada88bf117c9988a1288bf256474d859b0d6a117a1e6c3cd139113be26389e0879b0f34200921308bd0f362008a0300f204b41b887fd07ae31d43be8785079a28ec94a8b04865b283c501807908020cb4277867b07ae242c52a89e70ffa0dc463a877d0f0a0f34582490b940610042778a0f00f20cb433d890b025a279c91789d2921713bc5018401141e01e419689cd0cf7574c94a9213147215842ce943712b23a6ca058a450d6a4cc451d44ef865a100403c817109de574c56c9295017628fa277c07902e2277a196c079065a286c0b8d33f02e10cb620080791406283c19689fa88bf27acae08a2a879b159ca9e432d879a4cc419643cd86521ee42b083d7002e009c1ec8025003e574c27983cd121624344a9929b0fae4804a1b86550cf62b521e6d221145648bc4f9432d865a243494d9364865b2c1491080a1139a57044f3417187ae005c1ec801f0ad6117c277934281430df49b64079820e289c50180a102e20cb403c81712b820f3451f853d81762b62196ca0f1446158426385cb1446255c4ad8b6712a6281c49c81230a7a4b5c1928329065a27eca5e89ee92733a2cae089ea884f550ca0d943a879b05c403c83cd23c510060838a2686d3131c927895b12462564496859b0abe100422c83df084e410a0b8c1071406028403c88711446041c99a95b914560dc48dc40fd8ffa16f422c894a80f3281c08380a11406283c20089c9030a05c407e903d258a290426282a72b9e0da4030865b148a28ec03c8a3886d316f45788a4315c22b743fe85a50a6e04f454a42a78b5a0f5c1ed86050bee572c37640fd814227240c285ad0bee03f4153880110a24b6c2ee94eb0a8a03c499b827b105a5044961836905de094a153c01f002e03f40468a030142041c4e48171030a283c52084c5030a29042d6933507ae0f6c30285f7074a0a9c49c883b107a04d42e7923909321bb249cc1850c0a17dca7586ed1272408a07eca030142041c4e48171030a18142fb83a513da03f413c826d13b653ac37682592045276e0c2883b026a173c07f40fd93b606144f683a5146220ec09a85cf01fa0a848114a31830a16b494c85452c3e210a4edc18513b527b60c2885125b6151499b89db84de0a1407a41718b5a27b4068817b087a05c42a388371a85028605093931391213e42d92348143280c083884f159e2b2c0508a37020e2b3cae08ad106e21ff41eb8c750efa1e149bb8ac88143013405089da909f286c5408a0f1406041c4278a270abe50dc4ab8935214a02dc4ac8e9b0b3a28c455985472b82579c51587fd06e2206c3c28a129463157ca1b8957126a50ec37c90a5016e258c48789591d362a0c0508a3095074374518ca83148a48bc5184a838b3a1ff41b8881b27aa48843be8a82909f286c5408a0f08da280c08384f90abe50dc4ac8e9b0b3a213c4f387fd06e2206c4f2877d13ce0f5c3c2937716092a0e1eb8a83157a4ddc51d4a8387ae4ddc541484f93ca130cae0884f25ce2732540ca0f1436280c0838a8113ba283c0838a0314362a0429089d29503130cae98add15022b7c3fe83710b3e3bb44ac8e9b15ae206a540c9c712ae2d9cae09309281628e41bd941515012b5e3be83d715ba1e1456b9377823e599a668c4ed19a12b0e5618ad8a687021c226486b827e21aa998c5672bcd4c5e0bb96a6957b0e9c55e52c58aca579a290c5b707ae0f6c290445f87ae0f642b584ef08bd48d6aa58d42879b1bac5334107820e0cfc08383cd13a641c642c848c879b041c42c818307260f32083c107140539e61eb83db0b6e571a435c1772bb5218e4ab9436891b0e4cb2b445ba90a2c12083c1070ada116c2468a2b10c627ea246c107091a0bec2b6886a88b7041c2b6848d13d6283c22d886b8f7a04d222dc56d08b6282c96289c888b7204c30285f708da11642d2845b14461bb429b86c11366215c73c838488b727241bf813d262e048c1b88017003e21ac9bb845b09ea281c4f7808d097a48d44da81f71e490f1605783c52aed2b0eae989de820f041c50d448d820e4cc450d4107a686283c4f5813d15861ff41b8859f0f7a041c4ab848d16ce47f44fd4107820e4de42e4448d874a1232561d34313d604f41bf83d714562b0c8388a13295a482c09483a513f54d0e5079343276a28aa9a1c59f06e21ff43de852514264dec4ac8e9b103a1ae49be934314454df61eb83db0a6e517c505537b820e493c9bcca070976131ca538a229587283c2638a23141e130c25d8ac3294e2b429bbc4ef294d4b160c292c4a6db04f4a42535d93c214dc4ee449787ae0f6c2db8496a6b31ef49a1534fa52a277a9a1c85525254cc62b688571a851b4e40685ad028a1b4a98bc7c1262d4ca650e8785134a3a6ca09532182961b4a90dc56124354c5e2b696288e0b208c37647038e06) (ReplayFast.packedGroup 6 0x33fa18ac5530629044601d811082fb05f4aa24605806628321e6c03f079917fe30d8d088b3303b44fc44a98b5212a2012d3d72c7d008e01280228abb093c4cd453d830658ba297c06d1d11148e0218936801b204c006431b874a411a053c0a7063513beade8016897b3a34a3c44ad899e195a065c55d019512ae0bb80fa8953061444044978b424ef2011c023277d117e08f87b48807047c52343e1827a167c1b886ce87a316dc2d9897c879b188ca2a818c878f0f1ca6d8d6a878f00dc23d80ae873b187c67e439987320e7457681f903ee3b221cec3991d8643840fd90f287330e641ce81e103c63bda1cec3991db207a489c439983be079c0f28ee2870f0e641c3893103be079c84e439987324b640f581f321d10e6683f907b03f242221c3c1d703ba4c3a1b5c6e506d61c94394906886d740c4390902e865b47e42f09460854b02f414fc89d112105c662d8c550f0a31620b1c6a1069608d20a5d2030aa64aba05cc71d20d902461d4871d01ba0dac83688331a71005e00b809080f31e143e94017892e0f3424b80170172052c0b1960f0172005c0a580791456284c0b196112435052e0a580170a7a02e2048c091092e005c05c814b01760f3456c414b8da6125a048c079002e02e40488bad025a29ca048d633092d01e65628496804f151499b4017804e27fc36984a913d601e401380171b1e275a00bc179002d007e94e82ef0a45005e1c39241073a0e64048801f002e02242e080b90f9a283c2ff85f702960a941568269053e1a4c4f7845f09fe13bc0da8f1c8297005c00f80890f9a17fc2fb83c7067a074c34989ef12ea0b74a7b81b481234cc424b80b9141e05e45628a2b1426024450584bf2c2502461e889c880f327ac01389ff101a4c842d983cd2b82182405c87cd0bee1ec42e08a0f07ae0f6404885470aa64fb495788710e961d1422580788123283c05c95c1101a4c842cc85610b8e255c49a832d0742170450584bf08b218243e685f70f62256c4a9814b0c0a05d405b8b7102e245f404882750dea1ecc438871f214a53ec2558403080a2eec5328561143a4f143c2898307c21f44332896d2506253c9a686ff0d36442a196d5c1101a170405c87cd00ad02e605c832d004e12b442b856d2532275a256c0b919b60cb205cc0b9004e2a941cf80b9004e2a94406921914cd12a6b198a668173190c97480b8826b12fc2ce852f0a721714a0d92b8817312f405c80270cc22a6205cc02713fe0cb433d81350f7a283c4f58c790a52119437c886f14061b0425f84a90e6a11642ce85c912b224b4240861514ea00e44ab89352832100c25680b90e6e410c149866712de21e4055486fac662eea09aca0f004e2aa425f87bd08ca1be48218acd0ade068c09a467b804e0cb4387867b13fd218e0fc81f31d61214e2af943b126a218a33dc7bd10aa23b2330d63314c5190e01389d72c66274a25ec3cd092f009c4ff44018b5e56da1e8c17727350f3640683db0a160514a31432d804e2aacb198a70856314548034171901a4c841d08942820f140c2ac8926804f009c200407987ae282c5038a2b142612f43c283df23a5009e03c81070562009c43781870bee05c49ca85ff003e0f341e88155067a0ba4349833303a60cb21e6c86f272a0ae44e9432d802e007c0448975139d009e013832d056202ec5614027865a013415883cd068a009c30482db00f2217481c8497068e414a24bd2fb00f10f36158949900f10ac61588a2287171ff4b0642b18716283c1e684c7065a013415880790c0a17dc4e389571416214c22c859d14561bb41c286c11bdd0e2e50783cd098e0cb403c89c9138e255c5b3941712ba263c0268e7923c61ae424b873b05220e2c4fd44978cb6117c81f8a7e879b0f3450d42b1879a0cb403c8a0f0562288c3218a1a8563125c1e6832d00f2041c1588ae30cf6013448f42b1892e0cb45078661009a131c15889c712ae2d9ca0b890b13a90ac603c81070c0a17dc49c8e790dda41bc9a39075056229b249cc107123f4cd48374661879a125c1968079020e17fc05d8ad913be060c8f18e791421125e1e6832d092e19845078079065a0f3424b867b098e19744e3895716ce505c48f8a4913aa0cf4aeb8a5a923f0cb4026890b80f221161c787c9108a1ad62c3961e8cf70eaca3f8adb1cf22782330c0bb0d69190e26389c712ae2d9ca0b931b13f5125e511810700f20cb41e68ae5092e013450784c70cb6419c27f94ab14c1125e19e845f88be196c3308a4e88bf2b3432e8a4c879b01e41968107258a170430485f70176117c3d883cd10be4b1430485f70f62061c2d683d7002e007c82e94b3266a41dc837833d011a327c75694eb160a10843c28ad088bf001403c43cdad2e01e2196c3cd065a01e450789cd2726574c51f8a39097e00145229651021a047c9d38a3a879b0cb46ac8078865b01e4196818113d50cb619689ea872b047cb28432d80f205e41ca8ccb020e17dc2ff868f00f257041e68395256a0cb41a280270c120e3416d83ab07ae005c00f845f010e544c27f849716be190c8e4917b068e46b2321cc9f123e190a22fcd8f00f10f3630285f7229e1bb2196c07902f24bda03cc45f079a0cb42008079020e19ec485934f147d242eae692d5139919ee05d86b52b9a272222fc3cd065a100403c8a03020e117c05d86b52b9a))) (q (ReplayFast.packedGroup 6 0x230426196b68af306dc10682a11c1111366d3820d1c1209a46fc81db0062113203ac20d1c12369c018807504d237e40ed844c80eb369c6ec805104ae083470487610002383410f82070062162c2a485830c7218040cf88c1111a1d3403a84130a0213fc25c86450bae15e203ac03100e91d363b0858b0a9210e431492a509fe191425c4639841a22f470446019b4e076c6fc820d1102382212bc2571c2d11360cf88b92506242a12bcda70062083470481f5033e230444682571c2a22e494181b7033a11343a6825a889b01cc028890b1bb1095e211807300a2014c6ec82691bf108366d3803103da067c45d88dd041a385412b94b11c35095e6d3820d1c2a00c40f6819f11862544460888d04ae385c30b8733084619942f5863f1bb20a0c6fc42579b4e083470a803103da067c460888d0a12191412b88ed032e00546fc805300e6104c20e8d211c25095e14881b7033a095a106cda7006207b40cf88c1111a08346ec805100dd08366d38291041a1d6470b86010e8e104c10384af089a13fa300cda7052208343ac8e170826180470d420d9b4e00c40f6819f1182223414881b7000238340ce85eb1bb2095c03980531bf221bc70b86250ea6083432586390d1d21be7048dc30506386c39490f68eb306dc0ce874d04ad11360748de8840f081c2268da68d1b175470f444d9c121d6422646398fce387a300c03103da067c45d88dd11724a0c0008e0d140a37e4106864b0bae386439282988baf18943a98690889b00c40f6819f1182223444c88b925060004706858b0a12160c2a08e150bae113470b87e70c02104c20e8e130c520fd4236849d1b861d4434680af0c72192c00381bd1bf118060008e0d0fce00c40f6819f11762374460888d0bd601cc6ec80531bf2083432582832b16386c70c8723053111360f6842300ed081e6d3803100023834300844d03aa087c103819f1c2e37e44608053111a1d6470a84231496370a3acc86f1c3d1d3628484130842384c24888268c0300c438f87591c3218743008e1703ea067c46189511c3e1d343b18e1b1c2a18ecaa646018b0615043af87610bad11363008e1f10de369c018844d033e38542c5854911722304941888d121637642598051164e2cb42628072921709c41348e1b2ac237e243bc64511d921be2ea8de88c030a840db444d9b4e000470685490a8207d40ed8e171bf21f9c34a864b1a3a11320dbc0011c1a06dc48f82071bf2087c70b890b1b4e21bc31080310c0221dc8fc491f8c022e4a485c601036e0004706821d172518064378621036e180470b81dd1bf209a46ec95891b8518060ea8e1f121606dc0008e0d0b1e16342c5850b0a1e152c3f3875f0d2a1804162961d1bf2076c6d3807d01c6020c9d9491b8a16143c0cb805d0052163c2c5808701c602a2067c7e7019d18162108604921706dc000891b1c1921be48581b710de38740008e0d1216142470f87e310463baa3acc5830a821d64a4e491b877e37a2485ce191c3a000470682ed1bce00ec4aa88bf1156383470e82ed05c2382c0878de68dbf163c2c1815c836f382470780011c1a06dc70b81ef17260cf45d683af1c22387c36f883d1c351b7e0db8e1703de185c0008e0d17260cf45d681a11186254445f88ab0e5218eca8286630dbe0bb41708de71c1600ec08746df9c1e38342c7858d0a12160c70e86df17760dc43c28cc506de0b7c0ae46df9c3e16342c1882f176e104c28486df0eae209c70a841b1c2506de7078e1f000238340db8df903ae2e4c111833d1b4e2eb401883af1c2220f470d8a05118e22ec0cf41b79c1e0004706820d172607b46d3957b062638441d783331759000670780011c120ecc0f5891b036d23b6286850b0c4a51aa0dbc0011c1207ac0db48bd81e637a2000c0011bf222062c6854b2c3921be3ac8e1e90cf1ccc14c45eb80a201ca16dc421194500060ec85090bd6230444680010c46185c7098e1720d6370c6d3803700a601ba000c00110ce09b42f5886f05fe382c28682fb0a1e0b6c7078345117e240444048678bd621bc17f8e0b0a1a0bec28782db1c1e0d1445f890110ce22069438e0890cf07642f588671c2600fc6ec8c891c3609bc000486f8bd622e4941800103b249bc0dc864100aa386c1428dd890cf230c4a888c1111a22640ec819d0a12370c01b886f10ce369c029807308260fdc23680b490cf1434284906b1c2e18fc45e8e151102104c33286670e5a1f343e78e1f1c32387441188669103162c2848583110122f6707858d0a12160c21d83f7287a124470e8e1904b620bc457c815177521be0228da700a621ba440c8af07ed17ae0ec81b68003076400088c7117606de8b88dc28003384418081d90a1206dc43e88b900024e5c0df8e170bc22cf401f80311c2641ac6d3400183b214240008053167a4ea46d386231c2e41ac70941b79c1e3844180854b064a15340db832103b2163c2c6850d0a1e0db416d8e0b24de0d1c2f582ca90df076c018959b167920ce46588a1017d1f4e23f8e668fa311ec73547b58a12526a2adc55b25fd1b963728f9523aa11ec8ed4701883a4922372c6e523d211e47d046e588ee11fc7cd44a18826514a1b1c6a12ac2128411b436186c60d82369c055012a1c02367c5ad29651a4e21083e48cf722f40d2466190ca2d043608b388caf1d3ca7e4643807a) (q (ReplayFast.packedGroup 6 0x7e47a801e947713247634a399e1e42ec0fa91b8946f16241b74a318f7229e237bc1e30ded28ae029863f2a011bde37b9314944716142c480a8943710844b54a11840a192c65e45a194221684abd8a1b2276075c87a4a1b83b243aa508d0b3214607dc0ef8ebd2af6422a2d0c5a11dfe07ac77445a183e25162258c3d907b612c400b455b8b42156a507cccd19ca33642648cce8b7b16f4b5d4a0d83da45a20b9c0d902e5121626583df0909282e2b085c4940f1f041904a03827a2fd4a0b49ff8a9a152c18e49fb828a0db24fcc62b0d1d1f1e38c87c708c9271e57789c6804f009c96d45dd8b5a1772382c7570e0927be4f781f103ee42724f7d13903da42c24f6c59f0a6e1334a2349eb827a51ca293c3f90a4d279e400884d105927864ea923d064e2f324d3c13d06fe269c1da49df82620e8ca1849dd88d6201446749db8e4255d24ebc61b00720f8a4eacb99247a2e924e7c63104a249f424889ce93a7568444449cf84a21154928821508a5273630b81f523f102be21180af2d8e292a4cdc05303b601ca4b5c1e912d525be04c81db06c525b62da849c92d700b4b5c49558ad215524a5c62b042a1a424a1c62b042a1a3a49cc0172a3524deafc94d10ab23082405c80910164994a944165a31e05921aad1a106aa45d2498c19703320a221aac355223d247e2668d5729d11f4e3e98ec492371b046bd485d90ba53b2485c7b919f1241663988168fa71f4c87d48f385064402476c37f070233ea3e9c1f5210118e631c87d31ce123ae9468298917b22f473948d9a5ba2ea245ece770f9e391a457c7250d3611fc363475988fe02ba285c1990a1a142c3ac4881910207bc0f68db89103368c0fd8df690df205473a47d18b1614242c1941f08aa10e424e47598d5a4cea3a6c1e326291a3644c88ea8ba3078c2e893148ccf2394448463988f21f42300c621034915e601b959e89671ca487643bf8d425464394863b11b2241437f432faa3255a446b42db904a08ca106c64b041906b640a8db2810f2664a8c40758d42409201dc91d113602d2000c0011be6163c2c192ed000237cc0ca803b00ea0b6c706832f04b206b443b82db000237cc03a8043007606542c7858302b60674043828a835b383416d80011be606b401d8e090a96150470b81f90dbe0bbc1df8e1c865f00ec70480011be656745c981f91c2d0b6e03a81ad000237cc2c78583034e0cf4101821b02ba385c6fc8e0d000237cc2a5854d0a820bbc1718e1d0fe6382c18f87cf05fe32fa03ac1ad075600046f98075034e163c2c1945d02b501d66e18da7005a00ec70481ad075600046f9854b0a820b6c12c80751c1a07dc36f82ef05c63874705832f1c2e0efe3f987cf1bd2060c597432f800237cc0d9819510ee386c2598df90c9600046f98195007638240fb83bf0f9a1dd4286850b0da21a442098579110e23cc039832f009e0becac0457990fa2684039888d274112ce01d8e0909664a0c50244b380a600ec70481f7110e01ba1dfc03b1c1200046f9819522420efc70d8df912d62812226ca0503c225aa1dfc50d0a16192c368868e85b700ec70480011be62e4c0fd81e103ee385c6fc8e0d0c56192c199945b036906b601d8e091c1e00046f982db001e06c402181ad17262eb46d381fb03c20ecc1d78e171bf2383470883132b010b6e01d8e091c1e00046f981950b1e160c36f82e305d238340ad83b3175a069c16d80871b4e07dc5cc40878b1e162c285850f010d0b6e7068e0b007638242a5854d1bf20c7c0dfc1df05fe31f20cec0e12921021e02e8029010e0384054403b800237cc0ce81a700ea00046f9819d04a238647078dc30b1a162c2c181bf1c3a20bc40a803b166237a40798e15093a11ec655403b800237cc0ce82511c1a00ec6d3819503ca07f46fc8e170c9618ac106c26b0d6d06fe0008df30b1e160c93b419d800237cc2c7858324ee00ec0008df30b1a14242a485830a82387436f820d03aa07fc10882151bf2383470b86130f9e06fca0f845508a612440ce41bf9c2e18fc6d38053000237cc70984210cce25b494181bf05fe0b8c705420d800237cc0238e1d1b4e15242a5854124a20ba40da8e131c1a18ac70b87f308a21f3c0fe82da80771b7c0008df30076016410980e32bf500ee0008df30b1a160c36f82ef1c3a00ec93e8631033b383c41788af1c3100ee0008df30dbe0bbc70e8075008606542c7858d0b16142c284850f0b0609440548e0f105e3864014881500ba00ec6fc8e191b8638340008df30b16152c2a685831c26127c23f82e3063e382c17f8d1280eb00046f982e90dbd00eea0f845508761272000c0011c1a01d41068e170076379c020819d043a360c48d8dd91bf2077431f80552a160dd20dbc7570dd900ee6f4844d1bb200ec1068e17033a06dc6fc819f83ba18fc02a950b033d06de03a80ed0002383410e808f077e08342a4854112360114225858f0a9a099c0ba868d031506760db819d04a511360db819d04a616342a5826d04e2212a12bc04524bd087e30b81dd0c7e1992106c20d00ea14248358e130c4600fc0008e0d0446023c2098447034a3854460888307c611e46e1420d9bd206740db807501da094a103c0af24b20ff203ac6010af201d470a8da7089a376402885490b1612cc1068e090002383412b821f040e00c40cf8b271656) (ReplayFast.packedGroup 6 0x4402044c1c124b6005409f81c125264d6438783a926a202442a285530a9e46843368017256a03545f5808914ce0aa469a893123162b2433887670eda1b7431784f928a2114410582888a7f2a7c8dc4533a3562b547c641c1802a0704282c17b20a5120eb1795ac847308fc51141c1847207041308014847308e400a426182ee414a11cc13f012107065b984fd23661f645b440fd83b6440200ac0fd0a66005206fd23717f9005606f84830029037e00a939520a61c7cb68870f002e470411c856d1a4a50941bd826115fa070406f8d41244e50a4536877d064a1ae41da890712122d9c74d85770a7e3a2c5aa42618e1e34941bd856d2da22c4c58880170e1e272c58b94251a82489ca14877d064a0ed44848e9b0a0a2c7211cc015272a177c11c424597be02ec5ea4239a72a2bca044c3c10686462a00ad053164e2bbc11c925b09de1ef45c5935f24861c3c94587f906f600541da826112122a8c69f8d4d1d3635042d2881d0d724c9200ac2af0e1e13bc3de832501123c7c3438717002a4c943b6862d01de09149594261827a26d40948bc884732ae459384ef15de414c38782af1a821db43b38525237213cc077882715bd07061bd829104da098413383b71fc6447c880890700aa0274350864116ce1bfc4c38985119208e40e0941704751ede6528cb48a6703f42998b2f15dd16ae05d8b6881fb03f49c285aa8f2742ec8b88f8c8b5703f43c985ab20a606142ef479f97ca02ec5f745df93762c2a2d5c5ab030a2bca2d5c5ab2aa252cc75f85de8f271edc2dc8801241650944f3882b0d4e1e4c3cf86f114fe09bc54447b78f6e2bb460247b7947a28fc2dc8801105a20ac31696ad0cf230ea27dc26b220111be86e8b6881fb414c07e84fb030e060c58c40fd89f603f482943398de62b948df40fd830e060c5bb818316e6060c5a781831cc204f45b480bb0b4a1b04a7480fd237e26cc5b38385282e11bc6cd83391a3d11be3de95af206618bc54e91ab08de46ca27dc4fb20a5177e8d58b8517120f7c5c144fb8bbe13ec0c28b8a8bbf414c2ef84fb030a30145ed8c23183e0dfc29b91a113662d9c1d294e08bbf13ec3db85df18ad1ede27d87b70bbf06142ef47b79cc2358c6bd8d7f1a5602ec48d85a529d235f48df89b30f7a0e14ad7862f1f1a11d48d544fb964e13ec5798b0101762d5c61387b706fe0e045548aa71a9e20645e547b796a246846128a5b176e2cf43fe813d1d4622d45018327052208c43db8ba296af2c0458686c1237e296c5ab837f16a52d5e5a9813d0a6e26cc4df8b67121e47f474583b5076e048c19294c4967b0e945e544fb96262c9c5ab80bb16b216b459e8b5b06f6398436091bf17ea13ec6278d2f07062d7a627c56d189d2d7e95b8d0489f72d7c27d91b297eb0dec2b584d717ea34bc627c7bd206653725fac0170b4a0dec09e838301fa34046b88ab10a4e1f248194b3d96b6468436091bf167a34bc52dc7bd0ada296a59ed4e913662d9ca0b83a5177d2b860c290528bbf177caa8963b167a46ac0308ae0968346fc41391aa967b177caa892992c7615b48d58d5f1ace0f7c6bb4b318efa1412597c18720a52cb61358d9495cb2b945dd4b278316414a578c0d3118255a47f14087945a18c488f908f0132021c8e0491b9236358a577cc0517162bb605d8c2095cb339c3608cdc95c736140308c5a95c331446294adf953e356a56ec1e121152b6e06480fa95b31ee419487d68d131b8c34443658a120d948cb855495af200490a4ad588fe46fa567cbc107be2f0a1f0c37f07c1278642a8ace873b00f41ce49db896254ca4ebc61113b50f061d589e0819f0f0406746938c2a1a4a1e3c095078d195e0758656862b153418a402790a2009a4e6c0311399263623f89d68bff00cc2ff40238c2e263200cc01900452a1e2f88db6872f2a1c1cb48a383d2228a568c341241d2b3e2589078884f157c2134a6f83ca29ba566cb0d001a2bca565c32916f92b261d48526958b4acc425480b87b20f6c523452790164bf20c4c1890a4d2b0e2af85c6950308f45404abd874a4d548928a7e90c3218481d4abba4e229fa555c4bf155653ea559c7c1066e1fca555d41b0b911cde3608736954b005ca934669954a0bca1d1d52703624af2190c4c926790c763df87bb0da101de33494ff00ed051e1d1831d06420b4c0e6814687d72a0c24d849d07d64f9a552d33905e10f2e14e83ca9533069c11e9246952b4ebc39d45a98b52096c24f849d09c61152548c263223d2a1e0cb81950449072e0e5822690b7216c9644a838dd24cb2540ccc926c5299e68f837d1a9521268d083b12315211e4248a67109519e699b86d525e519b642488470aa62aea115ca39172502265408bc8803b0cdc42a87ef0cda19e44c892b30f89005600e8197002a0654115822705820222540c327174129fe38e801724c929d6959942294e7313c1be8c4c916b0e0409488b482df267c2ca816e8e6f133439b4819866e2062538c6e30ed129b63b485d50ecd299e400887094cb1cbc82f4a618f7a296e81995ae90b32a446a4438f8e4e450219cc7c929010aae0c1833910b20e3c1554a558b0e164424c45a18b420e1a527caef181d293631586350fe5292619383b4948f12e400b4a458dae090412c485d8f7a212a156c2ad10b9290e1d592f8948309741298c990e11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc27080b51fc6055444a889b012a043492a898122460f9c45786cd0d8e157c2cd924f23824e9c34e895712b21d1c49a866b2bda146c6c8877d05d21fba27cd1bf0c36451c01c80150b8213e42a88fe30f16226c4c088af0e2247022a8c04300b2550410d808a858308748d98f8d01fa070412e82c1067303bc82942c1a37e11fc59c42bf843a46cc7c691bf08fe186c07e91470072070400a85c10a02039405a8fe3112a224444d924d104a260468a88af223e470415f81c923721cbc86082772201072632281c8857f069485d421d9f1a46fc23f861b01fa451c01c81c1002a1704398820b016a470444a889124aa22744c684c3083646e4322821d057e010c10d808d009e01641608fe2857f09743888a0e843b337c12e81c984364daa0e0c0fd228e3e34787802d038207248d9821d235623d485d81ed0672209ca29815f01d23f8cac782be86733c3c07e9147043a46ac47a90bb03da0f5c0e491b303823e3401691bf20b6230444c878b01563f8c04c80e9223e0554b1d819900920464a93421d839246cc78780fd228e3e3419c91bf0aa21c7c3a98741237208748e045519f1a03f48a38f0f03920ce48df91b3038200b400a85c109ee128c2a88a2d223e02640558891104a2274a8c91c1095e3f8c02880be8aa33e34787802d228e42ec0f6862315e247e225acf8d005a451c85d81ed0c46554c05a4339a36600b400a85c10c3611fc05a88951122226c92a889d130220c445791b923821d1c27b84a3095e3f8c02882c1812a02fa0e4cf8d1e1e00b407e9147002a07248d588f5217607b415f88c11132223405a80ab0992001c52542bfa2e242ea0e4c41d08f22fca0e0c0fd228e3e3478780150b8207040e491b30a021d4c3a0871f237247040fd821d235623d485d82afaab6008a10ec1fb21da447c01684210c2a532c51589732202223452882751fc507268a38f8d0e0246ac47a90bb03da072438f82992ae6237a0e4c6f3099a59120e0cf8d1e1e03f48a38015237e1d6438f81c1236607248d588f5217607b4aad905a839300547878759005a0f7423f861b16ba02d454f889b237226043a388af238107067c691bf08f62cdc5ae825d083a0ce207ec0fd039249d48d580fd1f1a07040e4875b236619b43aa91b90aee00e420d8615223507260e0871f01fa3e3400a85c1237e0abc8d980f10e9e13e48e0869b096a42ec16091ab008a4eb404793ef27e60ad415f821d03922eb48c5871711b112d6109808e85833e3454b81d5011d0abe8df84bb0cda0b040718fe3012a0abc8dc876504d6440415491ab11ea42ec0ee83c68553106c15442c18cda023c15a8b38856709c47f142af8e9229648e091ab0072186c105c0b524ce30020e0c0fd1f1a00542e0820b2366361c33681c1237e1bcc2bb80ed01c6055413080412176514c8d586232246106c8dc82210c4a0bf42a884b6841703c428041c181fa3e3400a847b0ce21bca07ecf8d01fa07048df82af04150aa623c822b8c2a448a105cf0f0eb646cc3aa91b908462d7423c91ab11ea28e41548b2283831c7c78780150b8207048d987610e9e46e48e0820b094613e415d82c101d63f8c04a82b3235623d411542b38c2211fc7a5420b8d3646e431d8f0f041646ac47a90bb1472416c94b88b884171a6c31d887b252e244a0e0c47b03820abc5ae41c188f61c7c0168423083a46e48d5874911ea470485d869b0c3a26aa07ecf0f1f1a00542e080fd0bfe46e40e091b30a0203cc07581551fc60144105918d2355082e1308f0f0842082a130c1552cee0bbc961420b9e1e42ec1308a7a83833e3407e85770bfe46e478780150976361c21181c1099a11e41058b61235616cc47a862f28a649b40ae826102be164c65080e7096a0acca0841c1805a02b444a924d24aa49ac8d588f5038115de04c80950aed17fe787802d002a170431295830412447c880809900a617fc8d9850109ee03ac2518fe3017e224c44f45ff802a17fc26684c908f22d848d588f504c232841598cd48bff3c3c31282092202014cac1911f013200b400a80ad112a224444586f30bfe46ac47a882728a609840af88e501ce3f8a2ffcf0f083a01c207ecf0f1f1a00548df875901fa19848d940fda37e11ec07e91b90e5a108c6c540fda37e11ec01680b5112a493492a85ff235623d431490bb0412187407e90ee8eb3170428091b308f61bce5b584cf16b919c607690528cdb11ec23c91bf24ea46aa330c0f320a515de5488fe28a0b11ec23f91b306eb10ec8d542c584d24402130cf0f217628e40ed862504124402044c27d1fc500560448ae10112005413094c106ea2cbc1629017228d0dd62d6823d06ea14142bb8145257649dc1294577828a398c93d863104a5141611e8258881f192c9b54375847a447c0a2834506ea09447c690bb013200dc4cc823286eb447c8df896111a6235c926925511320dd4209825b0b5a3e340ae898d05de46acb00941e86eb023c78783752176187401881a486eb23d47c691ab013200b43ac426181120054a608260867323d48d54261811200547318a990c7a1bcc33091be83930bec0ea804f02660724207910100d6088410991b921764e5c46388bb06e9037e06f8b82841711ec23c8b4081130054a4780152c6602220e0c9cd21750226731863d0671005600a8505002a098404440d5a182) (ReplayFast.packedGroup 6 0xc54a0f804b1f1a3c3c016807f0c5e09440da924b03fe084408a43159f1a3c3c016803b235601fc07e841321760f1c8a381ed062a1e4a043c02d010d10c601683e78f165b1c2f543c79e1e18bc2098f8d0aee42ec01680ab112a2244926888b104a27348dc83c71fc609a44cd9100878f1d54ac1911f21763e34528891703b60f9a03fc03b23560f5c07e84131f1a46fc03f843b008a296428291b323721cb430883c7032a18dca0f83d108621dbc5b5807d086910c631b9313223e047c01ac0990d3e4024363803524d10f1e8dc91bf23661cb47c690bb086244041e3825d0ede337a1e3c3c7038110c60ee821f2a2e35aa1e3c0370c220f1c10581dd07cf13ec8e0407fa37e00ec8d583d701fa104c7c68f0f005a01fc0ca804b0c6e507c1e88431228e10cc7f183e7236610e48dc81fb0e5e184451584d887cf3c3c7c680fd007646ac8df807f07ce507a08ac11f022a44048c582e5201222945379174886300ec8d58f8d01fa01fc31b804b07a2507c0ca8f0f07ae104c00a85c1086246cc21c91b90c2210cc7f1865723821c8445184d9a202018c21ac11f24b910ce01d91ab283e3e3401683570f1510c601d91ab1f1a03f403f941f1e1e0f9e016847b016a0d5e44a88a9022b144408f8115201101fe787802d082642ec03f914703da416c18ac8c1010f2264446949f015501fe85d8f0f005a104c00a85c100fe46cc21c91b91472273446088990f163f8c32b91c10e4243da03fd0bb0c3a3c3c0168e6308f6082c05a91c1112a49348fc81d51472076c59686290e924a443229101062a1f74218403b81fa021c209803b08663e348a384f9237e18f422391b9097600542e0807f223e02641ab8fe301ca0f9c1df91c086af185404c912308ea167401c8e611cca1e2c44a889111924954412874d07ca08dca8c94bf2202493c35191c112ae0a044a48357234101fe22384350c62010c0ca86ad145a093c37a84d90e8206d42dc8861002e01fc10b89dd2446462c3e5815b11b2517231ecf8d2366146e23c8039058a02d42f18615112246e44128c8709fb429c88f44f988260982219c03b010e10cc8df84898c6211ae128927c8867021c07e84131f1a141421991b3088e46e44c6888312fe186c00a85c12246275c04a91c10cae3f8a154c095055110ce4c6888312fe186c8918c0101320254087d1c10112447a01dc0871f1a00e407e8413002a170485d8623007646fc0879147058a46cc22391b9004607bc46088c3113225443c594cb1fc6470407283e78e8253f2162c039058311e4a3380b4821f3e3407e8087007646fc2bb90bb0c46104c00a85c11cc6448c23c91b301e21d6c21a844709fa46e4087911f058247041f3843303ba0b12219c6a1226606321f3d1c10c463e3401c83cd912e3f8a160c65704d63f8c88081dd11ca22e40c6410f849a122431e826512762c3a01dc0390826141401d40879f1a03f4209810f228e3c3c01c8087237207ec30a82bf112a1e2c0558fe3000e0264039911f111e09f44a894cb23810afe0fd86c51116532c03985eb2382087602988f31fc5021e7c680fd021e104c787821d057e12ec13091bf007200547318e611cca1d4c5168087223e16e404c80ab112a224492a8825214e178c35186a507c60f942ce8559249e255c4ac89490cd604dc0ae810d0a361df44158591253d0afe2098261237e18c40ca803907ba46cc2278479016a22544489255104a0f8c2f1861f2386429c88f86ad145a093c37a866f14c611aa130c03908fe00ee01d898c843b3e348a38039217607b40c68a7b1182001cab1410f9e1e3e3401c80fd002a1704731821d0582094431892ad057e1d6cb3b86f104c216e435486ab01e649e441584fd02a20bac1729655201209a48c59175220229bc452810e857f09442bb83dd082646cc22782bf0eaa085430f96772b2a1e8c8e142c19f1a00e407e8413237e11fc4c6891d11361e2c0598fe301322a4210ecf0f1f1a00e407e84132176188c10e91bf0aee0afc8d98577002a170416091b9139a22e4460882511321e2c7f1865704c64704a8c911e858315dc73180ab112a493488a81d503b607c4880918b1232192c18a87dd08650afe23c9122843b42ec787803908fe26341e6891d03b6226c880878b038309a47f140fd9f1a03f48a381c1043a46ac47a804514b242ec8dc80370046230444c878b05823f8c8d980e527dd08760e080fd228e3e3410e82bf09f20f9a2a8c0950e9a015441944f980861c7c27c91b30ea61d048dc91c10aa2224444c882511c219847f180590cda19c6072808a8cdb075414c46618c62245c88f8299049e07540da45ff85ca45d22a8c63b008600e43c58fe300b2039404581d50406440405590ab053113e601c866d058222544489255104a13e48dc861508360f8a27cc73d190e4704270d11f013254621f3c2bf0e3e08747c68039038203f48a390bb0672230445d889911ba0b048d98753237207bc14c4339a176188c01c81a4857f08747c681c101fa00542e082bf145a447c1f391b3067214021f3c09900720b041548891237220940e4951923810afe7c68039228e00542e090bb057e230444c878b1fc60b0484691b2858319b405a42bf831a008c0ea81d72372440431292d0843b3e3401c81c101fa451c00a91bf0c3611fc10e91b3057e1c7c16084f901ca)) (q (ReplayFast.packedGroup 6 0xbf4141846a814b01d48a3801508da3e3401b80b5112a4934464827d1fc609dc88081d7065901d68e0801508da0c4c04591c100ea0c543b6810f0c62022402181952366451c39584b1002a398c127855d036a16d4568821719d2462c6c9882105de1af40524315821e022400a846d190e0c4e88f86a11f1a429c04c8249879e235a10ec3151f1901d685d80752382451c7f1808b23661294395801508da3e3404a80b11122253c3814075811646cc8a391c10e56005423680752202075c7c6803711d602d203ad1c1002a11b413a911f1f1a00dc03a420bab46521a045c10f041618c40448195002a3e3424891ab0072451c236821d238203f48dc86150492447c04c80b32246225420988c9011644043a68fe3095e005c14285268117010c0ca805d04061934045828109aa24e2124c089041608748e080fd2372043c3188043002a3e3424891ab0072451c127827d036a3f8c101878b0ba2440210ec10f041618c40448043002a3e3424891ab0072124c245914708da398c03a911f0d5a321c12791b9036a1ca40ea821706ae0d84124809321b101d604c80748417043c00a8f8d092246ac1058895249a0ce2105c20b2382043c00a8f8d092246ac01c846d0f1602cc7f180990791082e087801521763e3424891ab0072451c23683391172230494188990f1602cc7f180070132447c13a910103ae4d32087d147002a11b48df83c723721cbc308810f23663e3410591c1043a0c4a105c61113ae082c4bf8003079f226405843c984fa447a10ec21d237d043e8df83c7237218448a3872f021e022400a846d1f1a0f3c1e491c10a460c4e88081e30c7e0c4c88f827d21823f8a1e4d1bf002a0f1c8a391b90e5e11b434d863b07910f3e04484f906e90f264eb940f12ed0f1e087819501120054315959d043609641e3864501fa1acc24d83d720d632cc3068795079e15a496082e90fe10f1e0878089043618ac02180151cc647041e3876b093641ac22086910d2a2a1c83e83ce878f46fc8a387251f1a0224087821b0c56010c00a846d088e0f1c880864107923f8c04a90af0162077c44d918b13020bac642861923850f2602c8670878f111c02e864b011613b434840fd888e03f218ac0372476008a189c69f295e2b1a10ec28304ee3f8c88f869f248a3452087d1bf228e42ec00a846d1f1a09740879101043a46e439781ef221e1a6c34f91c104ee447a087c037228e187400a846d03ae415c45c88c11186209444c89812622043a10ec089217600dc8a3861d002a11b4abd820f172607ac8c58313062246848ba81a5117223044618825113226044b8810f8f16321408741bd805a02544e98a508113022418a8f0f228e005423683c723663e3401680b5112a2244464888b104a0f240de91b903f6108c5258431043906f600a83150112451c78783c71f1a00b423680b5112a23244488825079210d488f90a70bd212d4880805303c206f225ac6450c620654141820505fa11ae90e8281127110d60448015062a451c78783c71f1a00b423691b3016a22544648891104a0f2439e889d049e09f42ae8fe301f209dc4098051012a440443281e1167e10c426180be87933e3478791472382281488084e1238246cc12782751fc603e426984a516750f1e00a846d092246ac7c68033016a225444888c924aa222c412883123720f1c880805303c228148e083c9223e10ce85385e903790f1e3a98f8d092246ac0ca846d0c9608142eb8995082613441f180170bc6187c85391c3223e1ab49294089862a3c3c8a3801508da46fc7c6802d016a2254448889b11ce2324445882513024c4488f83c7093618dc2198f8d005a005423680b51136260444888951192222c4129311223e0f1c8d98731215209dc88081e128c20222219d1b3237e451c8e0876b180228144eb85e50c3244048dc91c30c96081417582ef05ca1a448c5900922ea104c0fb89a124c50f1e23683c723820f26016827d1fc6014413b910103c201ba1e3cc85140a275c30d8619220246e48d591c30c9608140258439156e1e9ca1e4357a28e21241e48bac862b3c3c8a3801508da42ec01881ed062a3e3425a91ab016a124444a8891113246cc92688c9104a238488a85e10bc652c48e084fd04fa09dc7f1946122010c567879147217607b4018801508da46fc82b88c1113202d47c642bf902608544a58943036a494420987cd0f46011c8d591c30c864022108c0312ad627320f9c61b1e45045621c88f481fb1d1c0e44087911601c203fc0330c2a17aca7f94ca8077042c01440159f1a03f4209803b235601fc317801504ae10ec52c91b3237204541ab911f013211ac8a38733010e0a6446f88db0d8a209411b85e30bd21992043c1f9010d045685d803b2356005452c91b91f1a03f421d91b300fe095c2d9804507ae04548a381ef0e660aba08ac6171f1a00dc2bb80ab112a49348fc81f303ba462c880819700ba488c2cc815a802b3e3407e807f007646ac31783150096507c1ab911f01323c3c08a914704220f440ca802d07ae104c00a91b3087246e4055889511160afc0398613009e470c0a7925c86af1ab412793d70de900567878315007646aca0f8115228e0054108c1f7010f100c8c540159e1e3e3408a9147007646ac18a941f005a03f42098015010e23841ab80b5099a0a6208ac03b2356) (q (ReplayFast.packedGroup 6 0x275221ac79f17010ff62ef8af287b700c40fa84232b3227321ebc24f24a1092612483d683a717ec0e943d980661a4a10ac71d002e066410a42c38586494a1ebd1ad1e0a10848d143cf8b6e4c321e6c5690f2a1fb21e4c5b708e10dd61ba8154878f04fcae843c58dce19e21bac15d027e062a044c089228244d40fe8eda80ff01fc84a8edb03ea45021b0c6c90bc61b321afc5530a690d5e400950281cf039c827433980b62702196c05314950c562b4856f08a90c4e2c388a68623161c9fb42fd8b1250fa15fc2ef0fdd01d630483db14fe01d2159c2b3259643c2159c2b303b6362485642b39d6a07647774249849246942118f0284c70264891424988361074783422b8fa608ac0ee81e91d6908ae85a8f0703b643ea110c50912a9087640194a30d5d085613d8526803f159400f420f85ba1dea105c79514d508263159290815f18dc05741ff8a4a507a0e6d3b7087905d69db8174836b10842f5410f808656a205ac9af063d02c604a81b4800702c400180b481ab0614a7540b38a96163442140af809614941fd40ad8806507a045c825158100ee0e6803a8113022478381f7230902260fd81f91ddd01fe03f8eb503f642d203fc1ef03da3c1a03ac3d9148d00d620983f8802b108403f401180ea004401a87430d4e022424482510c623c3c377808b237200540f484fa802b01d400880350e86022412886310d4e1bbc04591b909123c3c00a846d1f1a15dc016826b2202014c0568491015e46ca056c01508da01d40088035011209442448f0f0e8618c435386ef011646e4135820f2201022e32282be8113004403a8035002a11b485d808903aa022c787826b220207748dc82fd082611048d581ff007e188c1f1911f123a226c087408ba176076c27d4089a17600d40088075002a11b40448f0f03fe447c7c68037014a225492691f9031a185c8d591b90442110417e4089a176004403a80350e86005423680892202014c0ff911f1f1a02940598895112246e4464888b11ca18943228a4b1fc6104c0459107231500d60088075002a11b48df80d5237218447c68209041602b4787826b2202079c8c582152366126c396863726260ba401a911e842b004403a80ad1e1e082c0ea8015237e3e3423680f104e209947f1911f012a55dc46b889924ae00e41ba808e841701d400891bf01aa082c8dc40ad81aa46e40449101002a3e34016846d042a3f8c04a80ad112a23244b4421580ea09c4008420f8c0a46aa105c26b220218fc132911f0d3e0d7c15940d5a37e004403a80150e9219147c682091296035403a801104ca447c04c801508da00b41e24209802a3e348df846d217607fc81a911e83ff01d4132801081ab3c3c07e84410935022e029826d23420c040dc4089802209ac03a401180ea005423691c10112022c2448f0f002246e406a910103d23e342bb802d2b4655820dac02d0415035600891b900ea0224045848904a2005423681ff24a23e348d58a9f0aee08aa008c0750112022c2448f0f0c6209448e0801508da08547c681b524a215dc0168047235640241e98011223e0644350820922021904029820f118e55840f2918b05d60b748e191750c3e0352107c19107a6245443a83fd020617fc8e142098116022403a863109123c3c7c6802d0aee1d5400a846d04d208247f1841300a202b40dec08711290046045808900ea09443188215036a00447c6875509123c3c00a846d04c6097c2ae8b0f1fc644042da8807266620ac55682eb0826462c0f281bc83830294a6d90ee8167005423689cd03822302045d0bb238201d400a846d0166022a0e0c899021f02947c640b380ea022485d91c1002a11b41318fe304be440402a8f8d0aee00dc05988951122227408791ab092246cc25280be821f4934a9b408b9f1a447c2bb86a118920292044d1c1237e01d400a846d011646e44eb897712f6209492a8089021e3c3c109804303824404107911f122e35d47f1420f84264c4c12586350c6e2e4c8e191ab03ce0ff48c582e92011070612f911f122e0702087d1c1002a11b44eb897f113225dc941810f12d24402087c075002a11b412f911f1f1a026401680b28113470400a846d13ae25dc412928300ea42ec044911f122e3f8c134910103ba2b02052c03724ad022600a846d13ae25ec92690bb011244040ee8d6b1f19022e8df91c100ea0054236808b0c563e340528f0f2626447c04c82492a31029603a8f8d23820054236802d014a0854315869b04be092c88081b5172649440c78641008e07948d5900923160f4c30d82eb05ba470c8ba80d587fa1dd4a50408ba37e005423690bb1f1a00dc04580a5a052447a045c075238246fc0458f0f1f1a088412f910104c63f8c36991b301e2111c047408ba17618748e08075014a447c04580310c3a09a41e640a58c3a0224045d10103b61e3a044c25f00eb451c04591b3041e46e439980a500ea043c044801508da3e3406a911f013202c44488899104a23844b2829903aa078c0fc910123160174ac8828106220d5206ac6310086093c13e81b51fc6080c06a420f814a01d404591b3021e022410d82fd1f1a104c220851b2355029685d9147014a46e400a846d0439029685d9147002a02240878075041e44040eb846d014a447c7c68037016a2254448924d104a47e42f190a6841f19143128197041e) (ReplayFast.packedGroup 6 0xe2c58841c5875605e41c68333072a0ab4026859f0ac24dbc4ac8e9b2c66071458b8b11160a1b043fe869686672c1c0bc80790666047c2b196410f3a2af2199c17903460e4c3fe833316090e5603c8cea866715849b789591d3619ac2cf85b70f0a0ccca464393855a01340bc838d16210cce28b8817021a0f7435c8572855b0ab40bc42b9ac221aea0bcc33302f105ce2ad8173287105e619e817883270ae49544179961605e41c98b4703260e4c03c8b8b15de047cb2792a9118a2f6c0a08bf9282e585c45981a712a625145d042a7809a31320c9c19316ea05e40c9893718462f245c58c170b461e14b198bdb027a1ff41c19417054e22c45d08e9b136e52e215cc6e305f9064e0c9817982f20ae20c9c39316360e4c49b81930b8e255c5b38bcd282e58cc5ef439385720134579436d8d822414aa1433f8e5a4502199c07906650cf603c90708667217c24642b980f20e4c61e42ad80f245fa153d367135a4cba0a6c80d029a0db20b5c59d0b36300a095d47f18c103262d58b1880f30014064817900f20ae4a9740c98192594403c82e92bb21b7415c8a8909de59fa064c33f00f20324585812b030e2bcc026846e82570eec1e182b90a421b8c544825d0e0e18ac15640c980f20ae4b394079867e01e40bc962f0192363c4f189e50255032603c818102d601e40bc80c9067a58bc5298a57025503260b58079229e0eac0648079229e05ac6c7865d2cca0e341928b4b160a2ddc5b687b90b36133453c416b80f2060403c8d8f00f20cf4b32914f02d60e3419283ab0bee2c7c5958b251652242a0b5c079030201e46c78079229e0eac0b581c5a8fe2daa0b5c0792cca0c94582878507de2694335948d021a598a03cc33300f10326a3f8d9880f301e41ca8b0b00f20e5403c96490191032e02696a681932bcc03c811f02aa01345834079867a032403c80cb056e060cb28853d021a0ba45d28c251836308499f84a90d2a2ff4604963b0cbe132c1ef893f22a607b486240cb961601e60b580792ca204340648325038a11b405d847118d631a499f80cb18b907160b580790a7a03240e284a908d507160b580792ca20ba4aec82b704a6045c17681830bfe2a2429e80c9067a2b9c6cb86e924e21a0ca938a7f07260a3a0b5c0792ca20ba4aec82b70d72045c0868a890a7a060c0649633064a05ac0e2933f09520a9c216952701762974234442d980659ac67841c59a2e19e20b5c0792ca2043429e80c9064a537c5c48c17017612a46014079838a03245e5833d064a2f3c5e3816b00f205544d2810d15d10716064832502d605540868b0529be2c320b5c187160d032619e963308b614c415b81832ca214f417495d904a61ae45e68bdf0a62534c5c781171512064c2e08937027a2e946148c2518361ff428185c51246071429c80c9249e255c4ae8b67070a263c0b58457016e03d4036842d0cbe2ff497593d91812249c609442d816e1cd421686f9094e2ff490b8c128193289c2638a5d0192304a0e2ca27022e2a2411f95270906297407a924f00fa07145fe45c59166256c0b585c5016e2972298c1930b8224dc2e3895716ce2d4c5a494171635116e19e9633064a116c15b81832ca214f4544810d05d2045caec86b90a622ef45e787fd2b922f1a298c7b90d1a2e9c6138c1d0cba166c51892f10c121334298468d8f72167ca6f8c19173e284c32e92f11462303425d8ada88b7170449b845b17962d2c9b7895b12a601e4582445b8f721a3422d8693009a4dbc4ad8953143a1f5c633865d1865116e58e813d0706116a349cc7116091a365aa936f12b6254c50e88590fad19e66a68d4b19ea31c46a343a3951645e200bc0d3002e0e8a338c6790ce22a8456e46798ce23af40eb8eca8ce33ba455090a28cdf124412e466d8f6e30d22fbd47f194d01d600b80d300e90b364a6868d059916ee12e82590366267203ac5f700e901e65ca8bcf0cba01e20e2c9570a0615642dd894707fe256449684cf25ea304c0e2871d0972302422b86c125a50a7e14f80be8cc31e9417c46578fce25d231ec19b032a0bca1c8c7db26e504ae1c8812a8c3b411481c82ff203d1866390915c8c13133c32d8a7889bb071c13b8ac482e71df426e414b829605cc5b845a79a6a2faa00fc5a7003d1816016878a802b07ec00a43cd8f760f32087c203021d082e3dd820a8bff0b7c0aa4147ac42051a25ec80b097917960f48a2a8bc3167455545df939e507a06ec1e321c9036606e801701b1175e1bf813d0ffa167c2ac9201290a0c2c4ab89590f062d9c47b8e9b1d161e041ad8359103a0494abe8d148a632ffc60592c718290cc61ac8531024a0cc41854165a5362cd40b245af8706280a185c59f0615007642a83370f92007499596208b3315bc5598337074a449433f871b066e2af42bbc7970f890c2e18595208ac716bc3d7455d8e3a0d3a0b7c17b02dd13f67bd84fd22d914d61cf92cc8a3739bc73d847f1bad141678d8e9108fe3cb227ec47f22ad09161228b7e89f75884a3880b488d711ac61444938926309a27cc23f2c45138602d805f245913662b1932689a7326c0308c2c89a32e040308bee82e709f4920412b825605ca261c3812d7d12d65ef800d16fd12c65668b0a895f2ee40068b7a89272e340068c248913034463f447198da02ec6cc446b981602ec5c8443d9306)))) (q (q (ReplayFast.packedGroup 6 0x3549098c1e81ab4e1461285b910a215d49f28ab528fa03543be8c1917f630444958c068dc700149c28c250b722fb44008a1f0dc6214460f85610dd220bc53b877d183248044ad8953181e1b9a374d385184a1b8c4288c1f009a200450f86c32d4e13bc60c884b06f61ba41cf8bdc8dd3214460f85b9143e4db4373c41717951b8e50f83c5202113e66b2947f1b01027e27c809e82f305e404f4395872a027a1f5c3eb013d08e611c809e8a0f141c04f41938326027a337c66f013d0fce1f9809e8913122404f435786ae027a344c689013d1b86540809e87970f2c04f45a98b52027a18ec31d013d1986330809e802f005c04f43c5878a027a36ed503013d1b6e522809e8daf285c04f46d5a9ce027a306c60d013d1b4e668809e8da3453404f45d38ba6027a22fc45f013d105e20b809e8d9f4af404f44bd897a027a2c4c589013d1a0e341809e8d9b535c04f46c9a466027a238c471013d1b1e36b809e8d871b5404f425184a2027a0d4c1a9013d06c60d8809e849f093c04f424b8496027a126c24d013d0906120809e847f08fc04f41a7834e027a15dc2bb013d0ad615a809e85470a8c04f46bd8dc6027a12ec25d013d1abe374809e8d571b9c04f41ab8356027a0d9c1b3013d094e129809e8487090c04f430d861a027a351c6eb013d1a7e520809e8b7716ec04f469d8db6027a34bc6570fe51a4e32589f88d2316e4417408ba506022a2bdc6b308dd01d603a857a87d701d41f5412b80ea04aa2ddc0750b75036e03a80da8d1b01d43bf401d80ea007226ec07509b9166603a859889f701d427d421d80ea0872161c07505850f2603a83c8807701d401d468180ea552205ac0750169073603a81cc82eb01d40ba467980ea29d218ec0750639198603a8a82828f01d40a343c580ea0f1232ec0751031195e03a92c08c3301d44ef452780ea149a306c0750da1182e03a93b68c1301d46a045f780ea35822e9c0751aa9171603a94ee872f01d41cb45b180ea5ab220bc075082d16ae03a89248b1301d4a9c458580ea26ba2b9c0750d01031603a80c4825f01d4097456380ea51ba29ec07518dd14c603a87128a5701d4402452180ea494a090c0750241145e03a899089df01d497944af80ea4aca254c07524b9129e03a9222891b01d4408448380ea48a2238c075240911be03a860c805301d401442b98cd60ae20a6c075029908f611e809e88c7104c348445b84ea03d21d3c6e1013d0c8e3e4819703360e9c09883228713203445b436d9512027a12ac255013d0d6690c809e814701d40cc80a2857b04a41c0855908b50a7614e809e855704fc0bd9402854348bc04f425b8542027a03ac9c90c1601d212cc41b1e29068e13e814a80f301e404f417dac66027a0a5c259013d05262c9858909c61262092c25b013d032e06480f4813f052c04f8bbb0b72032c57b949523f64e0c5bd806924262ee4426942513ce4bbc95d40cb95ee11c404f8bbb0b72052c0928bb306da032a092c09f17762eac238814b2402255c5b3941717524c6c9098d3b1771027e04f8bb302962bdc98b8b7b024a032e0658bb8824b118c04fc9f113e62bdc0a5920112b6254c4ab8b670ab2027c5dc921b0f0a04340928ba926ce11ac5c98bad28ba0af429e817d0712120a092c9f113e6052c0a48b7b009a055204fc9f113e62bdc0a5920112b23a6c4ab88f716ce167c23782fb02920aac0d18b7b175a2eac09e8e8b06fe1ff41b892252bd61e041ad8359024a207404f957710522f12237c9f113e62bdc0a5920112ae2d9c5d4846f175a14f40be8c7909072deca0b8baa88df2ea457b814b2402255c5b3846f1756420c238d2e916f511be3de8af7029648044ab8b670b3e20349c18b7b070247f4034857d0afe2ec422e8bb70d8211bc3be815888df052c9008963121e25644969341099a2e4c240834111a20f7c5d7446b8ac2293ca5a43a18f4a293417c436d900221343d0418792be4dba093c4f3024d06060d7866082df13249c741598ab2166c1b6414b976a48445da8181175a05bc42b814b095e21920a5c5ad029604fc0bd92cf02b223640868bb910ca0e84a4694df128232e44dc86c282df2ed40c08bad02de48442d688650f0e12ba0b7c5ad10ca052c0b7817b17562ea4aa8878717662ee446c85d283032ed442f81872cda2ed40c3885f0d9e59245d992e110da0604235852b19c111aea758b4283032ed442f8187108a06042358c39017632eca758b3288d72ed443296491766217c4778545030e16b4a6f810d02b21654a34414982ee58bc0b6813102160522234c6570ce1118e2928bb288b726a49a0442d8b3e0dc44d343f18efa205454a43ef82f65a9a1d0cbb324225a9a0a5c17b0742052a1e1c5ad11f90eee3dc92d686670a44199833c872b16c4b51439394be45bc8f9873323d50e360e7831e87170e2c8ac91630e4645921c5c38b0e5a1c9c8b5438b8c32456a19ed1e10e561cc48f743338e521ccc8f3432b98a601346b342b788c61272156d153200a14548b3423989da29c20e2c585065505e611c962c8193034c552407981920adc03c93028193001403c80c902f2061c8bf412ba24a00ec1f840c9867a2c2c0648b77019205e41c682ad009a2c72064c33302f20e340648179072a0ccc156838d075615842cf804d26de256474d963302560714797877d162e) (ReplayFast.packedGroup 6 0xba4171804f063e0bec0f281b3034e0bbc023849f0826065411881b7037e38fc7258e471c661dd41a58191059621dc4748e4911aa058a0dbce2f1c4e38947108e2b0eea187c1a582c90596371448988e9013200e41f188d508f208ec7188e290d3206da0dfc6df05c608c42a5854d05d2013c18f81a705de011c20981950a9215040df8e59021e08c42a5854d063e27fc2c7858b0a1e21dc13f80a909f608d20dfc54b05f601e402381950a1215041d981bf1c7a38e410987f31c6e07e464a42138462152c2a6831f13fe163c2c5850f10ee38ec13f86a1015213ec1b141bf87660d2c1649272809f06fc0278000837f07940d981a700f21b7c17182e9008e093c72c8e2b1c8e38e41d98213037e3812109c50d0a1e1a0a027c1e5034e1b7c17182ef05d2011c0ca85490a9615342a082310296084c0278dc91c82026401c819110ee2844724832f16dd06462a4854108a2112c272805d2bf5013e0ca86df008e0ba417782e3034e07941098231029606cc20985490a820bfc087858d0b1e08c41b78079032a143443b864b14225604abd860d08de013c34c823507660d8c1a58191190607dc6df43639b5637740fb90da846b39446e58db31cba378401c809903ee5464ad285ea8323162c2a484b9032208d446988d5111624041b18dcb1b6607dc525436380f214241d983771a4e34a46418d2d151e1e243c181f712ce1bf46de42ff832a1b7c02382e905de0b8c0d381e5042608c40a584131c4e38947108dc500720d2c17f887714225604abd8e2d1bb6013c6d48749010f021c46942ff83ca1b7c17182ef032a011c17481a7042608c42a48541021f114422584e5021d084e03c854b0a82084c3f983c104c7152c2a087f30b1a163c118836f0a1238fc7118e4b1c8a38cc6ff834b03c6322c64787851919084e118814b10ee079c118858f0b060a2c106c19d02b5079e10981e71c4a372c7008db3041a3972109cdc91c4637fc6d78e49041b02640f0836283cf01e40f3858d0b1e08c41b7834b041a0ecc6fd8bbc841b320c6768dfb05fe07dc6d241e79c4236ac6fe8e3b076611320f2c1b3034e1b7c17182ef05d2127c20981950b1e16342a5854d0b06092c128800106de20bc0f3820d063e084c72c8e471c72374c702834b05fe33c463d863903ca111c6dd4213842639441318dca8427152c2a6831f04261e9c40a87dd04c6371c3e78dc08fbb38d470187cf86960bfc67d47a79cda098c6ea42139b92098c72041e78dbe0bbc2c6858304a220bc2c782e304960dbc00081a705d2127c20987a703ce084a3d3c5490a82114436f858f0496011c0ca858b0a1e017401482690151079e2a585410fe6079c3d382631baa371c6e48dd10f960d2c3e78d528f4f152c2a6831f0a821fcc7368e411c6a380c734881505fe1f3c69141e78a9615043f98e511cbe38fc72a8dcb1c0211fc3e781e71951084e36f82e91c8e0b8c71c8e0505fe152c2a6831f05de15242a084510fe622f473982130f4e32023ecc75314591f5e32986b68fa71f2c23f8e6d102a39423e5cdcb102a3752131c61b08fe098a272c58f0b16143c03e80e5015200a224fc7cb09c6139427381950b1e162c28685490a9615342c1854100f2127c35186612552069c17482ef05c61f5c22887f3021e1f4a3ebc54b0a9a192c33987d3863e21c41e08e4c8f97162c2c184988f8b305c5c4804d18351eee02e875886eb047c1ba41d183a2194a0fec1fd10c51ede03e857106711ebe08480288f4f391c0f38e048ecb011c0aa45478a9a1524287876480d7150c2a3806a8f430554aed8041094d1d863b0875304b91e7e25f93868f3b029ca9882548a7b16e4400884d0a7a20aa3c9c84d06ad1e3e2ce8d5c8643157c190469791da29ca2b4c63d0d2d06262b48188839719d40e546e980661ba203ac17700e908e615d82388af700fca9b4181833215ea06bc3410301027e06b809e8eef066c3bb846e828f129c2cb403b832e00ea098c131028d14ae295882c8f0f183415185ba8eff161c51b443d834e09721e0c43d07822fba3b2c06b005113a6274885b0ad615943b284550ef71af424d43c3830a0f0a3b2c6bd054609723adce051c0e2054700471b8b1a162c38d886f1ca9028e02c80a2835306a412e47598236045c014475582160d0a3a7c1170236028a33ec60d08de19f43b446ef8c621bba2f6c6a309350b26412887d05920b2c00585ed04751d26350809d04751d0e029865114091c6e73985968af719142bd471784fa03ea19dc33b0e561cc48fb433ba3d21c948f541cb8676072a389c1e319a51c1e209808c8e07431c2108eba8e0312bc42546fb998e41f44e046f583d63b8a379d56b23f10e2e4f7838b03ea424a103c039040d17be41285ee8de30104add8cc68b9703a40c54501abc214021c5c1fb13dd0cf639d8a690b950cce1c583330e5e0cf2110c65704411bbe31587688dd7194c23746e98c2a10842f246e7847e02a227fcce30df5124e27f919a800b00145c692e9161100160028c2700f22fb424983710dcd124e24986e782fa2f72249c07917da124c60f8005184e1b9c2eb8c188dcf124c60f8005184e01e45f6812d0a4a3092249c07917da2c240028161030a16b43c384928dc7079487140d582460b1ca834005900216e400287ab0d5620ba002c005270a309437186f91612)) (q (ReplayFast.packedGroup 6 0x14c328927e86771ca48e74335866a1cb439390d4866b433439090ce817b025405e432fa4ce000a195caef181201345c24207812a081a017c02f00663d0a18fc2050d250c660fe838a86171f8c43842ff842a210a16dc33b22da45bc39191608597001c53d42c98c42188c8eb42a784b6032a152c1950332095213fc2032af1098e85c911d21fe3c344b78f8a846b0d0436a421390a25a02106c337140d079e0268c5a83cb042c0f240db81b6276a0f2c13f0c3106fe1958d62835b0a9c691419189de210a0b1c7f505da1fb2098cedb0dc644d2097c7a30ae9035642b856d2532024205cc10d255102460488b0d00f22bf405c8b0b02c60014097817d15f61ff41b88131160e05ec579837f027a21fc2618af515f2070c19a83a51442035418c412f80f22bf40488b0d01722c2c4e284b1259e0ea457c812f23fe0ca43dc8b050aa6168c3c288692652043457d815722f9058e05c8b0b02c61704387807915fa024458694b50262256c57d895322fa0e6c2a287b315f20ca42358a1d0efa481c582416381722c1c27482ab07f904c603c8afd01222c341b887fd01722c2c2e08c750f0a2c142d98374817301e457e8091161a058c05c936926b2215457d818b1cf902e60988af9000a0244586807915fa058c583859f0f7a05f457d87fd06e20df49508b6725462bcc1d480b91606131c386895912c63a6c487881b076e1ffc3be8aeb064a23442494131925e01e457e816301222c3458387bd06e2149419b8b050ab20c2c2eb877d15e61b24098416399b62bec03c8afd10ae15b46a18af3027a0dfc0488b0d06e21ff44e285250cba2c1457c91fd0b5e22c45b38231120e058c00296d109d22c0c2de8b0082c701e457e934107962bd2087c11f2551024603c8afd0542001432c8b07138a14f45858561021e1df40c88af3027e058c04887c916062be426389c7181d058e0c88af300f2043c1508659138a14f40b1419180f22bf44e2853d1616196458385b902d2105c57c4163938a0ea42d88846821f01e457e82a1000a196458389c50a7a2c2c2b0817d15f620042dc882f061a1ae436186ab1602553c277859d2a86255c4ac8b67126a24b408786f90e3a2c0c22c94fb0f3e4ae42438095007214ec20280ab1d160a92087c84b26aa0ea457c92a315e5013e2c78339094d00060c8810f1026013c0258509283e06542a5854d0a82069c03c81ad037e0f5c00081e50882058c17782e30fe6079c131831f0781079e2c7850f0b060174014820d061107960d3804f037e0f5c0008509283e06542868661092206b42c785490a82114c43b864b2552152c2a682e3063e079a0dfc04f00f2043c4098509283e18dc2c5854b0b0615043e8849d0a0e138c0b182ef0fe621c40f281bf0021058e027850902c506b6027804b0a12507c31b81950b1e143c2a485410bbe06b412587d10876084c13582690d6e0c246c642138b1e084c13883090a8d084e2a4854b0fad079628685090f6222120dfc8151cf506de2c1815a821f043c027850905de058a087c191021d06b6284941f0b1615242c185410bbe12720c8c04f0a12507c2c782e92551043e027810f0a120b8c0b1d41f0b1e4aa2087c509009e507c2c7858d021e0a4418681910922093c35e800106de06b40db81631c8a38fc7198e4306961ccc6a841638322043c14881ad036e01e40d38162836f093c0008509009e507c0ca850d0cc21b1c83588770ac6192c0f341ad8a12013ca0f8191032a1434330854b0a9a0e320c8c1ad0a12013ca0f858d061a01e4284804f283e162c2a585830a821f4424e85070fe6138c0c841ad8a12013ca0f858d061a01e4087858b0a96160c2a087d12562127428387f309c621c400883b316b5043e027810f0a12507c2c7858d00f20c340d68e231c4a3884715824f00020dbc1a58d3106ee069c47d8c8f064e0b220d6c509283e1634186858f0a92152c2a085df0496396471c87d100020dbc3f988bd0696354a087c509009e507c2c6858b0a96160c2a086b9105e043c711807904961f4428385a90fe606464388e4c821f069c03c85830d72013c0258509283e163c2c5854b0a82043c12587d1256216a43f995db078204c40c5410f80f216342c1882f0a12013ca0f858b0a96150471887d1093a141c3f984e310e1013e24f86df05de0794087804f0322389c90f8c0b08fe37120c8c4130dbe0ba417782e3021e013c0c886b9036606542c7850d0b0606dc0df81f903ee077c38d875b0c9611bc0d6821304821ada0d6c1ad1b7d084eabd828113fd06fe0db810f009e069c03c86df05de127c0df87d3192106fe0db84130dbe0ba417781e5021e013c0c886b907660ec47288e4f0c36052c3e987cb2246025413c8de0836f104c24f86df05d2069c087804f032201e420981b7076639441308dca836f1ae46b48c9d03f207dc0db8dcd1cd236d42238638836f11dc23f8dcf1ba2111c6d041919c8209846e4410f8dbe0b8c17782e90b1a160c409882f049e00040878e3f1c6637241a5809906ee0b6c47d410f8b1a1b7c17182ef0b0620bc0ca850d08e2069c174810f0a96153418f8079032219cc1e0419180f2058e2a585410fe60f02087c58d0dbe0bbc2c1882f049e06542868471008e15242a0864b021d013e36f82e305d2152c2a6804f13fe0c7c0b182730001058e2a5854d0dbe) (q (ReplayFast.packedGroup 6 0x18468241a380f2068c0c78b95270a06e40c28575004e21441a1903d2d82096c17782810b4106e69c28cf51a3e02ec687887f1e322f2a0d1c18f2d9a14a468f80bb048e343a0c7d38500f2484c5e640c582ee03120c4d14b1dba10848a4418389ee164c28084b882f301e45f841038be633da073c7ef0fea1efc29040dd82860c2205fc61703ba20fa05ec6bf255101de2d6821280df05e40e64055806e5ad40014015802a024201ec91711ae2264302401584b609740738fe1228602f400a90fd031e015403781d503c2077c0f18f09230e46d402182eb05d218ac7c38095007a469c220906b03121a52037c0e71fc201548a1806f2376521c46388cb10f2223445080770e5646bc0818f09235e039c7f080bd1f0e03d404a802d14a258e405f841309464a0427b407781ce3f8403791bb0c8242bc8a1401581ce3f848a180bd1f0e02540c1820901ba0054650840f236a068c0168421234e23d423690d8802b060c104814b04e6467c0738fe1228601bc8dd80bd1cae396c10082050406070c8c391b51e1203e45e5801509760c141818077234e109420c804b0c6e11644a38873183d03760c182090372081406e41b981ce01bc90b84131f0e3f848dd80bd195e12948d78103037108267c380e71fc2450c03791bb017a1cac20291af040a103c2098447037310c4784418380de46ec8a180bd03aa060c3958405235e46fc18f840f0fce111c8c381f71e11060e0ea9143017a060c20791b503f6068e2918f088307052c139919f00de450c07380bd242e060c8df81031e1207ec0fb91b5230e1f9c18f4183829601bc8dd80e71fc202f48d780fb094a060c6b7823d095635141bf8c6481bb104c0378405236a450c05e80850402070c7849187179601de03b8329151a0a6a037c06f01ba43f2037d04f01ce3f848a18055034603bc12e814b1e1207840378887250606e413d919f060e0c048b982dd230d01be0d18f8701de3c24016914303c2039c7f0805500dd068e0d18645054a039c05e8e5901f209740a580430392086c31586b3082601f421b8449088208240c087cd0cae14843b88555071608fc305858502090a663138776843f0bbc1718aba8347413c8da81a31e12450c0738fe10e9a4a0c46d81e301de219c8d741a3a286039c7f0874d11962234463887903c63e1c12e802d012a294450d8413234e4a0447a40e78562413c0708f091f0e00b4073814b235e450c0d191a7083a0b4a0d1d04f01c23c247c3802d01ce052c8a1821f0826068c8dd82cd09f5068e07381a2843f039c0a5821f01ce413c0a5825d11ea11b47c380e11e1246bc8a184fb0e5600b40f0829885a709d413e90fd23760b360f08742843f09f48dd4101903e055205ec39d0522087c08082cd0179087e10f91a702023c2429d91bf236a1d8c3a59143237600547f082b181d2413a10fc101017a0ac410f91b50a820b361c6814a85630fcc27991bf11ea154a10fc655017a087c7f082831361087e08080b7241904061518101020703bc8274101820602f40cb83f3235e1da43258a592af6469c17d8f8704ba052c23c803900861bbc1398275048211bc25e82d31fc21dc408082cd22e5040e05e80dd84ee052a05ec3f321fa087c78480bd234e296415191b52286078c31f871f215e145205ed0fd043e3c2408184e5236a087c7849143017a3f8407080e50762052a05ec1e30c2a18fc10f8f090e3e01543a686f701ba232c46683ab11422544332841b235e03bc7c380610179040e2a5853b21fa0fcc15d91430a0e3e1a01ec3d305ba0ba41589173200e040c01e96788a0f46bc1ee871f08f200e48df874523760a640ef918705d60ac49bb8c028533436414c80072892237a158c2eb05d20ac48de421f843e07840f491430a8246d210fc3f30a0e087c2098547234e23d42a691b5084646bc8df85538ec609722a6c3f311ea152e8df875f04b9151e38f86e9083a46d429d91ae8a0f00b47c3421f80a61c7c039888f12a2141c8da821f0bca0d8c85b8613237a0bac17289d08a0f141c2a0c75f237d141e8a187430a0d14ee3ae91be8a2b3f84070904e8a0f46ec3a291be89cb03b482743f38da60fcc28384e5236a043c83544e58576450c0a584ed0e3e19543b4827d1fc2430427245078576450c0a584ed237e3c24a5288410a0e1c7c3a28275237643f436c8a048a0f078427dc27521f9139613b90fc898f359c0308c5286eb152c1ba439d8546450a1c5d007237a0e748d3436187160d82261c2b5045d12fe77c8ef308fe3a12219c053086512c604c958c826b12fc09a934a893f13bc17f449d812a124a243c48723e647c43929168892700dc3794487953645b4390872f22dd11de19b852105aa0bca1c7d13f071e4512238c5f90c0e1bb4152445bac5a04840aa445989e213ac1fc4259a3b61cbc8ec41d783ae42fa062d62f0189030e0618f13238a10848e440c381863c4421191c68187107412c40c18182001c061444d8f321ea4237433f889a1cc419f444da35a1cbc89f4405a28646d439491ba87fb019c23443d7a83e4dc422a43cb9fae3f3c28a8fa6876f3f2c7e685151f490ec638b876887531e5497141e783ce35fa19dcfff06761cbc39291cc86770cec8e5438d84ea03e20ebd10303ae452a1bac5490a1a1baa1b0cef7225e3aca197c32f06c1097e12f845a86c7) (ReplayFast.packedGroup 6 0xdb400781b889f30a9c66144f389e60554a0182ef03660db43b284a70b2a016427c85450ad6023c1e180fb09ea173c56982ff0296423cabf44f9a80606cc1b68765094e163c2d685db067213e441c957e89f3090488244f38eca500c1b68141037306e404844e58c7e0774a8641f7873620043484009a27e00240fb918283d713940f58edb03e242520f5c1f703d63ad2272ceef215a07b489a430b884244f20c3c82306150316062818689a73c2c8d48421236d0926227824900e913462798074898f46a423c8f88898744247cd8ff12326475486880950c46076424943d7a47e0f5a255c42100e9101e351825c87d70974384825285eb0dc49ba42d5866e18f43648ab3080e0f7469085190ce604341f582d505e9101e52a849b05a212642bb86610b0a162c32442cfac5e04aa11cc40700e9068e2b58074831f068c0c7418b84fa09c412940d98c46124a057c4e906da09740c58685015e02f489b82cf01b1062e0a5825d06da13a411c827d0d1202bc05e913701b3011c08b80d9031508e613e823880f301e426341e780f2079a0dfc079037d0c2e03c830a878301e41e0448980f21d52241c0790b9511ae03c84f888b701e4269445980f2134221ac0790869112603c85a6888301e4571417180f205c221bc079108d10c603c89a280af01e402b442580f22ac220cc079192d104603c8a32881f01e455f418b80f2062a202c07914010fce03c8d0687df01e46b143e180f22f9a1e9c07919250ec603c8d6c875701e45f4439d80f235da1cdc07910e10e4603c8d72871b01e46bc438b80f236121abc0791ad10d0e03c8c2c866301e464d432980f23272191c07917c90c1e03c8bee860b01e45f5430380f22e62180c07917a10b4e03c8c58859b01e462b42bb80f230fa15ac07918b50ac603c8b80854f01e41a1429b80f235f2123c0791a05090e49491ec844f14240008454842716cc22d420991c601d2100c44f00e907968379067083641720bfc70f0f8e08f40bf87c7073e0e6c37041df931209720c3c53f0eae09220bfc2b5034e183412a417b8296094c06fc6310dd901d606f818700ea4d649748b6280eb077c0bd817f00e9077e06f818726b6061c9748b64830f2e0c0bfc17f01bf037c002417f8542077c0bf8bf902f60794096818683cb07945b241df83be07960be8bd300f205fc1508bf924262ffc0c3c17b02fe2fe41b88bfd0a4a175c5fb417fa726024206fcaff01be4ba45c140df82fe05ec06f8b45030e2fe406a8a431a15061e03c817f01be2d140bd92131a160794686818f030d07960bf8a7d0a79037e0bd80df02d22ff40be938501be05ec5ff81a317a5077e0be8b4c83470e0469e40df97f203540b08bf901be2bfa0c3c17d19dd05fe0bd818702fe068c096800d17f2061457f41d18d8200520d1c18702f601d40bfc1a302fe2e0a0d1c1a301aa2ff20d1c18705f605ec5fc818f02fa2f4a0c7c3e106fe04f41b887fd085a0a4c9508b6711ee0cc47454187830e2ffc2dc89d9082d061e5ff83a524162ff403c8bff27c62fe4909817f146a04020bfd29515fd037e1e180de82f701e45f1417790a20d5a0bac6a312d904fe3438341034e130a080c5b9082d01d65c1810100ea04fc5e0415780f221c4008413f864604fc3e6881302ae161c0ba415780f2267c98f93f080eb2fe4a5a846b12c61e14487922102fa34dc54980751699040608094f117ee2e0c3c2815702f60434a46866b259e26946078bc082030fbc08f9301257e04040c28b1482eb0f540f240c58ea21d4c062416d8a421fba093c41103a1034611f8252818b46ac787841d236502a609f817480c3089c13b8252803f0514241401780f2018400b83430152007c06a8bc8803f01e45e78bbf064a10b400f8bbc815301e45be886b1786005c4fb80c506f605dc1a18525178e2efc1928b9501522f2c14983b91212243415c929b1782480499f8bc8815301e400b8b7d13ee03141bd83430a4a2f1c0308bcf177e0c940688559030e02a45de40d180f2005c1a1817702fe58bc542816d01a20a8c9c584ab019613cc6638154815305dcb17816d0b7e0aec98585ff022e0db43bf82430051007e367823d05d20b743bf953a802f063c5be8079177e007c5e48061179e005c5e3806902fa2ef2034c3710bad005e00b801f01522f2402680688153063c5be40698a4a2f3200bd6a700f22efc00b806d13ee0554b178117054d005e5e38061179e063c00f8b7d1792068c0aa810d022e15642d1936f12b219ac28c962f001a2f344fb81c501523aa42eb8bbd028a01a4567801700fa1d62054c1170ab2168c9b789590cd614641ee898b12ba263c4fb8371076620545de814500d22b3c2b780170eb2203c03e932308a2049c25d86550e762f2a00bc9f70486005c05441a3803e2f242ac936f12b219ac0068bcd0b46063c753842d1bd641145de815500d20434af4851913162b3c3be856f07224ffa00fc18f00c216b499f83c3030a068c00f963b039a4e4c5e580d503be31346218c451882286462541df920601e41e08d0b1a36511468841cd80f22efa00fd23f0aca007c27a80f10d3d068e0d1801b001e27dc0dcc185054d068e0c289f7034658bc25341a3830a500a0c7c9f702ee16fc0c7804101a201ba0c7c1770911018603089f70bee2df2030c079031e068c6818b21030a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee03d8090818f031c04840e181c20242071c0e301210d0e9748090815f1af405740018b16000209ac59d02690afe016807083d70afc1a14009801207aa1c5c38b060905fe151817e86c7078421941e983d20d8a18cc65506310d762ac835c896b16743cf414d97360532017c02d005d0b2630b82c889670a8c1294413882615c21fac41307e90fee20983fa87ef104c1fb445388261a5203ac45300e9112e2258074887310e403a443b887601d21f4c3e900e90fb61f680748957139c03a447389b601d2041c08300e9111e3428074810b021403a443f8cee01d2206c67300e9102e33f80748813111c03a43bf887e01d203ec07d00e90c3e2b3807485af102c03a42b3881201d2157c56f00e90a9615285ba84c712d418041df832e077a12dc40d08e5078e1e29680819f3c1c74380cf049a093c76d8eb500fe1ca415740cf9e0e00440678ed11d0e096c1288ec51db6078c259425b9da23a1c04c80111b66096c1288edb04c60efc7834263834e0c3c32595930ade1f7c3ed859900cd096e0a5822b84b60242067ced10d423a1c04c8253024a3ad401b80cf2266069416b86211e0e3c343ef8918819f3a1c75a8037024a094c76880992a32234c9269171034a08ac1598621019e208c13144778e3e0e6a235c68b00e9113e03a84f1012103262da86a30191108e2718074867f0cfc00a43f984ea03e607c8090872b011421183f927a20e5408f9640884716e4211804527ae25f43d580c88847095c9eb9274883b3b5420d84231da505b68949127083a3b5a056c44f00ea02b4235816d1dc111ae20d84231dbd02b6227807522b23b8c20e9152804b507c056802486bf47c4796842123b5072e22784aa80d701ac1af87f28387070c14e81a708b6174c0e5847688b7090412944599eb23ccc3a68f5088ab19b4617804d19510e2e611837117b5079e0f3838a88a30a8cb5e44418e7a18220ebc1d70e263cfa1b0cf29141a434a0fec36103fa27bc37a8eb88003152400095de86df05141b740c3818608021aec59b27850c764ab896316ce243c00293410602505c158431b973e2e840508b96862f0df41c1834286170a4c18242ff836200ea15fcc3706e230aa0efc27309b907262108f16830b3a7c7f584211fe9060e3ac84a882db45442109158829346cc8808fe3228e46e439990c0828f114403a41399c4a394c43b872b1cb9045e2dc8146820746cc39591c081f7135c03a40c9900220ba051cea9209a1084824408d9db60c2c8a040798db24d32037c1850121005e12e862d07d5003e0aa831b00820db408b800f01925242007c09100de028c0aa831b008203d4007836d038a03ec04684a70206005c1cd83170272135403c846a82730234037800f01ea040c00b839b01460c6c0aa804106da129c02e80fb06ba05240d9811f00fa11542c787b709ee44dc3639104802f040c18d815500820db404684a700ba028c0b6818305de0b8c09c861d002d060e051836d0d6a097412986ad1a66195c17f416d86360554020836d011a129c03e805d026e03ec25d806f01461ef402787e502da0e1c03a800f03060e94181801716f247f45b389571d8e2e820c1c0a3075a0c0a0b6c36d02aa0c6c020808d0206003c3de804f0fc21f94253807d00be017407d811f0d6a07141718455036651040b684f7226e5024330416d8a6212e2081c10310aa055405180fb02060afc046831b00820db4253818304ba1d843a086ad063a049c0b6410380de028c081831708b1040e0078155011a163c18d804106da129c08f87b700de028c41d83ad08b1023607d806f02aa047c051831b001e056c2c1808d0de2040c3db8459075a20ec18b41038636055407d808d0de2017c02e80a306da0afc081818304ba1d843a086ad063a194c0b6418382aa028c35a836d05de0b8c3f794410a2d040e42a808dabb603ec0aa80a30636010407a800f038a11040ef808d0f7a1fcc2a1856f030502362238103011a13dc86b805f0972072412e444181f6055418d95db00de028c07a800f06da07141cd831708d601e4373875880f30e6c18b844100f21b0422d835d00ba017c03e814900ea13dc0d9865f0972423c8f8406f82aa0c6c020836d00dd077e3d282ef07d506de07d80908147055417482530636010408b80a309e60bb408f84f5012213cc18d81550082045c1748253014603d4007836d00fa077c1cd87bd0fd21bec02781b689eb3edc7a7809100fa406cac4860f0c42188c1fd91de89e70554174825306da08fc3ac40cd819a0242234c46912ea19c43a9839a859f045c08d82ce87871dfc98543a784f2094a07fc0ff01210afe0a582530eae1d4c15f431b84be0db4048808f02aa031c3ac42cf8192024212fd52b012103d6ae8814101ea1d940658091001e055407a95d106da1d94253859505de1a441d3805f00b20c340e280fb00fa060ea1084f681eb003cae8814102860db40aa86cd080e58bc3ac80cb00b2017c04880fb00fa060c38e84f681970db40658090811f03d4048400f89f6500c279825d001e16b41b681550082129c02c825f011e13d41f593050c5a500c0a2814301aa13e418d83a50f9217fc1674149870e0c5c22d408f892205241e1808e89eb500427a808e89f70db42c4425f81f617642b5808e801f500c0a1836d02aa003c3ac41b984be0242007d4030282) (ReplayFast.packedGroup 6 0xf0c80a819b117220941a5902120960b841908997206d066e1e1901500ea15ec82c4125829a0c040ea80a50786405403a9059007e3aac0e581db03e24074820864b0fce33044bc906120ca0494300414d869640848258423029a40b482a819b04de418a0cdc3c3202a01d482c834b031a22e4810808b04ce40720b9d6310e6905361e1834b0522094a052c3c3202a01d482c834b20421c7c151830104aa063445c894f014a417c833873f20c61a8431d86fe814b0f0c1a582a304aa1d44833407587860d2c129814d11ae226403a846d078640541a59021014a3d220a6c34b2042412c7a48099046e08cc350834907e2418a092c8b9104a0d2c810904b2aee258404e83491f6209b482a407580ea2964755834b0786405481081251e920d9c7d88269203a25bc1389062824b0d2c1e1825280eb0d2c1e182530786405482f86170696408482582a3024a3d243178099006e01d40d288b9117e2094480814d06924154b53825706ce09b47d8414d84760ddc34c88130dd901d61e1834b024a417c1518005038237b434e849507da05cc833839b055e1ef403a814d106e0dcc1cf834b2096027c190819b094d05361a59021209641540a684278692027a03ac2d7067201d2211c37b069247d404f41c18786405430b865f06960f0c80a9021024a3d2431790ef11822264211846d0381108e1a59021013200d402486cb1ff50fc6137905487870d2c825815505c60c841e1809e8397417c75581cb20b10e9e0d3800e86970a5c1a58005054606dc07f800f04fa0d7214bc22b202a3d248258301205a06dc07f83a7001e062c13a905522e2418c80e83af117222ec320928311ba27d414b90410e5223c21b3c0b701210d2e125824f205a03fc830800f04360d2a1aec24f04360b521a5c73114c9068e2d681a30bb10cce1a5809e864340841a59036862b0ce4383430183aa003a17cc371013d0b56199876900090aae1b3809e84c7027c19b8b8516fa28eca1c837d021a590422e831c832713540c9412d8b5a01bc0964245888e001211cc40d08950826037815480af1ad402b41df80de17720e1c6bd0ed505ce0d184230bb1059e02283f6825b068c26b411b81a608e207bc4ef03bd02be38e81e2813f02bc5f0809f054102be07b811b17b60c040968bdf0602046c0578bbd013e137a08dc09f000a170442784e902ce2dfa04fc09f02360aac5bf411b813e170408d816797aa02ec06a8bde813f046c5ea89fd17b6027c5eb834316fe059c37c84270bc202dc115817317c214f45ef90dd02ef003c042808e82e70c0408d8bd517b60d0c3c7895d131e059c37c8b7f015e2ef44fe8737025a0a4c5ef81c3172d059e5ed809f17ae0c041a18b7f015e2ef408d8bd5074a1f2438f9319086e4d545f087f90412041c2928bd8813f0c040578bbd013e2abc5bf409f8e3a0c0408d8bd517b609145f0812d17be14945ec82090f1e256c49189590cd6255c5b380af177a0cdc3e0816706f621742c38595013e0f54095416782362f54266859d1d82059c05b823902e60c840d38176847308e423984b684132f6c180812d17be14945ec855902362f543c7895d131e256449680af177a0cdc3e086c1099a16742be857f090205649b093070efa0abc104844307e1091618080af15ae2ef20bbc65f172d046e1a18b7f02ee2f8408d80d500de098a08dc34316fe05dc5f083010b6e2f6c057812d177a2f7c3e48525066e2f6408d82450d7e0f541d284f0848b0f741ae84ff021a1df495482f90d920bf431b83fb0955046e1a1830117b62dfc0bb8be1025a2f7c2928bd9240225643358559015e2ef419b859f0b6e1ae408d83dd09220d7427f810d0efa0be418a82d482370c040578bbd0f920d0c5bf817717c22f6c0968bdf0b3e27f40e183a509e22e5c08d8293085212ac1e741778d4605dc5ed879301922f7c0268155226e043428f84e717b105de2e080d50e1605dc12244f1866e04ac11f80c701b913b6014858520e50b3e04782cf02a913ae0668758827f04fc002438189a20802193c4d100090bee11c84b70e22001215ec63307f5097e115825e815f02bc5f080f7270a2f6c0b48bde82c70a4407a40af97b602bc07b812d17bd03de1a18b7e815f0d0c5bf852517b204a41c0852501ee2e5c19387bd17b6156415e95a7000a0a4422e885506da2024b2080af0a2e04345ea816306ba0f7c15740f7853a069c12e86b904a60db41a080f70a4a2f6c1a1859f05f61ef45bf8bd907021564900948512b215fc3358e9b0cd2205c9a9877d0d920be466181530bea1de491881df030601ec11240f78a4a2f6c1a181550d6a04345bf8bd907024804a42898b12b204dc3be866b2bb61ef422e8bd5000a0af45cb834101ed0a86150800489cf262c1ae877d07ba1b42271c2a30009137e97280048613042c09584bd028608fc38a830902f5112e159844a815f0a8c35e84d5015e1dec3b7906b01f11376115800e89b7010403d802889af113c2ec40d7834e035c1f540b98172262a07bc1a702e60abc23587f2812303dc04844ab89560242239c4730121020e041809089a313440484085810a024203ec07d012113562768090897313ac048443389be0242074c0e9012103ce079809081d703ac04840ed81da0242072c0e5012103be077809081e303c4048408181020242069c0d30121)) (q (ReplayFast.packedGroup 6 0x18dc02583d1032a12a420181a70c6e012c01a82d7283e0c3c0128227029e00ac3e481330aa900ae31b804b006a01f41e080cd005644ec07c81fb022a46520a7c07d073613440a2c0cd01f1043e08784b900de0f5a087c1f3032a012c0d381d50c6e0f44127810f029e12441288144829f067403e80dd030505160ca80f9018e05ca087c1f30d7a1244351824f04a205140258637032a0fec0878525094e069c229839b000a027c06680f900ba05240a782dd041e377a0a7c453073600140fb820f22c2053c8f283b308620cc2107c4cf071507de11d919283e718dc02581a7032a08ac0a581f309aa12ac00283fb08be14941cd8453090e09ec29341f3829618dc02583d1044e065418982fd2462043c0c183fb019a01f407c41d5834e012c31b800f2d4e576c12883fb09560bf20c9c42b0a5a10ba0bac2eb041d051640692ab028a0b8c4884173819a060a0b6c3fb00fa060a0a7c07d00ba197c8c840eb8d3208da03cc80110a203540fb402b80563b3c7428079000a053c76c80eb1df2093c759816d1dee08bc0fe87330c2e003c2498ef501d2025474c416d9d0a00ac76780eb1df2093c759814f1db201e400281731df61cac77a8eff02da3bf431095891d3203a4753416d8c4a208c3ef83eb09720e6a075c14f1db201e40758004829f053c77a80f31d4d053e0158ecf049a3be403c80050e461cb477d81d51ded03ae392872f1df605cc77b40799d0a00ac7678eef0e3e0a8c03c824f1df203ac1978003102a225444d8efd0d8a2604854814f02da3bdc1cc822d0c22198c17787cd0686003c037819308a905b638f80eb00563b3c03c824f1df23a14001889b130242a4448894f054605cc77d869b0dfd053e0158ecf1dfe0a8c0a7875d07f1053e74280eb0006226c4c0802b1d9e01e41278ef91dfe0a8c76c8ef70c22321477d874b07f103ae0158ecf00f2093c77c8e8508da11ec25f8ef50c6e012c01a84d080f30a8c742802b1d9e0664759825d006e1af403c816d05e20bcc075814f11823bcc44c958501563a6404980630eb101e6151825d1d663b6438f8e851d864b7c77f87510e7e3bdc77d861700f2001c249416d80563b3c151825d0d5a3a1475980371db205b446088990f1609d474c416d9d0a00dc01186011dee3bf4325829881d73acc179857b029e3bca015c231045600ac1298195029618c4075864d02da027c246828113f505b61808eee81d708c4115814b1d0a00ac0b982531dee3b641cc822d1d86003c77f873f000a1ccc77a817501d23bcc74c86672b0900ae77d802b1dea03ac15180050e461c9c77c8ef704a207ca075c02b1dea3bec1188ed90e560014742814b01321af4a8c88d7113202ac36580391d423bcc08f94d480573bec0758ed904623a14129814b013218c4a8c88d7113202ac001802b007211b47798115006a3bdc268826881d73bec11882a301d6001474c816d1d0a027446b88990156000c01b803908da3acc7798251022a3be43908ef683e708ac1188ed904aa1cac00287511dfd075613281739db23a140b98ef9029609740ea82e11de907563158eef0c8a1d1c13e8e99012a09ec77883af06420d2c08a88991de623840f9829503aa118a190c46d0956000c231889903aa4e820b9ce85064205cc1a88e9904fa0d54767825309220a1404c8ef30bde0cca1a8c17306421cf43128ed91dde3a143228003113223841a884ab08c6075477f8295107a0ebc77843519d0a05cc0018891104a225492a88c9249a0254190873d0c4a19141a88ecf04a6045411b8ef30bc617a401c83e308c6075410294611d850d46312873d06a2423a0b9c3210e7a001431286b91d0a1be4236908f06aa3a641a58895249a05cc1a8c7d91d6600dc3008efd10463bfa0b9ce8508da0d2c4488825012a12ec77786551b5a36c4767825312ca045411b835106a63bcc352847d02e50d561908e8504fa094c142833311ae2264742834b1d3209f476782530132045405580391de50d2eac2878b1de600ac9ce4321864203e2199cef11dde093c767834912c90c861428ef11dde09f42118ece85c31cc4170800486030d241408ef085c31d1477f416d9d323b3c48b8efa818708040b68249018627ec213416d883a05b200fd111227e44c400f833285573c04210919884cf099c1aa4271874e094a133c267055509be1c791ad0e5246c2136c85d0735099e13383a284d31ca4002426786920d1c88b42578ae610fc20986488477133c8ca865f0e66196c65a829d227508ce13e80f883ef31dc51741f18c8a28ba0f2c39f013d076e2f885f50d5e0a920ecc17d013d072e2f885f50f0d070611e809e836f143c2c5858f0dce00a20d2c7530c96118a08dc71d0235066e795872d1e4d05d63a08631092200948474167890e1d9c00240db8e22036a02cc22b001e055435a81c506da03fc0db804100b202143d084a70f6a059c0f2821b0e9e094a0a6c64508c5049604280fe814b05d42c886dc80eb419c1a583c3204205341808125033622e441281c1208201d4a0e826b20c6055448b8d831f6101d60e0904103362304441814d06020a440ea80a5000a0f0c80a807520b2188c01f86550fce114c0d281a307c60f94832839b03ee11b428986b9067a0f1c57741c1833622e4412814d06020d2c1e190152042076480e826b20c609a448b8fb0834b) (q (ReplayFast.packedGroup 6 0x1145bc40c9813e0014149813107160dc4763831d179d02a61d5850302f2168c18180a91dda0c12054c09f12ae0c741c282ba814b0184115836d0caa006426a8005097212ac25d825d04a61ae4312823d013e02a4052800f034a118c07780e90bfa0a3c05c87fd0192157c776859f05ea256474d88170efa0c0c2348671198620dc55e40c988c617f42298305013e0dc400887e70fbe20dc2e28cc28173308c22280b3974e0a4c0bc40a5815208ac00c8253047a027c12e8625068601840a784d5097212ac06480a5073628bc325822518ee0d3c35a964105da4ddc05981e7184606b45c880a10f8902ce115836d003212ac12e862509aa029451784b900c20e6c05486b904a608f406481570c9602cc36d8c770bfa08940a7964105da4ddc12b8123021a1a041bd85950ff2027c1a184bb06e202e41d581712b9204f4a56829a819308ac1b6801901de030e03d87a0814b08ac12e801904a619d428586db0c4a0db432b80a90cf203dc05240a984560974312801904a61b6c1b684d50956191443b821504ee053451784ef014b1f9c3f2822501de0ce43d04061845600640a784d509561b4435187a304ba069c229405ba28e46e439991b2803308ac00c404586360c0a00cc045079e029400c80470082062c07c40198b6e011424c858b01fe0f3c00c806f014a065c06686af0d461a9c1b6805b00c213bc0548215043e094a054c36d07361f7c3f28abb045a1eba030c36d0402017e03e875880b70334357836d0192149c1b680a501fe065c03780cd0d4e1abc00c8045079e16dc24c846108da1a8c52a805f0b1603241ac809f018609f407c814904ee093c32b80050686016c55d81870fc2018418a405b81f20db4084802900f6016c16f820d01520e1c5ca8317217a01547c741498c8a085423187df00f61ebc55d40c386da094c0a480c305c62aec3ef826682930384143820300ba1c1a064c0a50e32029407f819700de0334357827b04a60a1407c8145008a0f3c174828108da1a8c52a85b70932118402f8151000a0db4330883d02fa0f343f781490192027c3be84c5099e02e46ce41458c8a086c231405f800a01bc1b6839b00be0a0413d828504a60ba40f881f70192131426793e10892366a064d1e522123e6c8958ff10cbe199c001405f80de0e6c293404581fe01bc0528197019a1abc353836d004a094c0b6827d01f20f24022805f00fa016c1fd822101920852054c4c5099e02a40eb8cac80330b440b68018819b075424d40a582ba083c0e180a502da0b42052c15d000a0b6c052824f046e55fc0a240a584a608f407f806f02ba001416d86af009e02942db809f022a12642c58461046e033407c807d00f6016c02e845308c619243f584c3098a133c6568d9d07620dc46ca423786da1d64107422f8cae191c347420f806a0f3a0aec36d02ba094c01283cf05a2083c27580f8841f0db4abf875882bb057407f806f06da16dc1188115047e08f41e78499093617b452a877b049e162c357839b09de09b4002935506f6083c139809f06da0d0c3ac822d00f61f843f287e902660e1c1798b9503d60b1ca0b88b111f25a6c5d3422d8672019407c4227855e08e207fc36d001e03fc02587a082db04540ea80250c5e0db42db818b01a203e4024811f02d9065e26a82a30ef61af40ea40b986e20eac05c830482bb16dc36382b681530ec4054837f18c504660be82f8822b08ac01a410f8eda0012027c76d022900d60cb8035051224c4147823f019a1d64012845b029e057401a893109de59044254035832e00d4012845b044e00941298199029e0574022906b07f625f41ba83bf05aa01140ae811909de013c41b8372806b089c02285b3004a03440a7815d08b60db40878029045a00d403e422d86da053c0ae822d09de1382116c02504ba1af41f4805b008a053c03d822d02321494064422d87d214240a7815d150e118a113c14f004a094c107c27901f1065e012814f032e01141fc8252832f065c0a7815d004a0f441298275041e12a402e80f8841f00941298275029e03440cb87bb01f107fe277870082bb18bc31482d4829f0574227814e83e709340dcc1b902e507461b881d08323027c1b8869681ef066407b414f829e057421d80250322137414e81b904a50646012815d087610e40a7822b02e708a4007414f804a03cc12e815d09a212ac0a781730c5e1ae423982530d860db421c843b07ba001442684ef03e60d0c0c841f384ee09cc21b419192ea08a422a866d0f1e256449684b5186201346584173804a03cc12e862f02ba1344255814f0d860db41298801093d03261cd817301910576115815c82bf123c2d983f682bb057c012866f04ba094c1b6862f0d5a00d41fa80490b6605540ae80e90b2606441f5957104b61134930854328410646b20836d004a097412986ad0c5e1d043ab819082bf07cc317849107ea00d4037815e83e708ac0eac02504b905ce3d682bc829f03cc12e862f07d504ce137838f0e661cac8db411985b204561c98004821f006c08c84a8809701ec07f4025821e07fc012402b80fa00a2012c10f283e18dc0258035061e00940d3819507ba0f441a19207023e1df4a9d8155095201bc03e822b0056115433681450b3a01bc1a184bb09a21724002815712b207ac4968e9b21ba285465b402b821e507c08f815500de) (ReplayFast.packedGroup 6 0x2d4002806f0686007400483710ffa01a45c780a518ea04543be878526ee1f12034c019065604f41bf8069085a05943e28325137a047c2d98b31254d002600c83710ffa138c1b681cb068604fc292802107ea157c062936f0296255c11888f7001204f41bf835a8013006406284e3170a2de45c484c90a6607dc00480b10111007605a80050686041429280210abe4dbc4ab895916ce19ac00c82b106460eaca0b855b039a1df400e40b589c60db40cb80d9000a0d0c05a80f79722013461440b580320d0c292816b0042157c2e3895716ce2e44a0b84df179d00862718327016a008407c40d980de0a8461140cf81760a6a05ac24503ad02862dc852a804300940c58114803702940bf87c301fd0016271836d01de02d407084e3014a00140f281c10519001605282a109c603840778343032a06ec00d80cf000a042c02683c1085a30a200dc1bb032a0d0c05282a109c60db407080ef010a01ec04080d90abe129c00d802103860d7412e86b905ea06b45c880a102d204ec6cf402184e6080c0c3401b814a138c146828f0482071c07b85f50305001605281150542138c1b680cf000a006c01084890e0e0bec0919355074a1f242769640800b029408a82a109c60db4002810f0247006415383c117220dc47be91831fba46048c48479094a317a067c01300860104b2080cf054e048a0ddc019035701bc1a18aee832b00640378343037e041416690dd053504161a181050561042e085810f874a12f2082c04d060d02d627180b5014a04140e7810e828f03bc00740e7804a039c2f881ab0c6a48ac0fe40e7804a039c0a3854f05661fcc0d3819503760b0c301868c81cf00640128195040601740e981ff0bf6089c32680e7064e03bc382836a83ff080c02e81d30f2e0654346827e83a715a491581d283fb06ecabc8146829b1c7c0a641458e3e051203cc71f00f107de1a2826283e31c7c23141ed8e3e55c206dc71f0611001606d800481af1c7c06b41eb8e3e09b20e5c1cb0009076e38f8a2e83af0e04002409f86de027a0e7c4410009005e38f801683930d140f541c388a200120d2c71f07d505ee38f817a80031c7c00040c5818a00120cbc5ab0009055e38f815682ff027c0bf800481bf1c7c06f41918e3e0c7a0c4c71f08e1061e2598004830719f4002417d8712027a00ec01d000905d629a809e82db1c7c53041678e3e0d920aec71f086d0526985809e82631c7c93d4127868a330a091c3452c2d04164f0800481ff119404f40dd8e3e435a06cd6350009033e9a28004819b1c7c1a640c98e3e4c12061c71f2b5d02f69e9809e8173203404f40b590aa0012058c75d00090296387800480d71d4c0024061982a0dc41f040479d2e3f3c2108fd2808b102c32b4019803208ac007836d018608ac1b68019059d00ee82690270e52414200cc01901e600ec05284068077018400c814f01e603a4077804509aa001425584b908da00ec1298047047a027c03580b5238e09cc05840b58cbe02d43948f9300aa431a05acf6f00aa4262035c25d0d72001405a865f084201ac139822901720c0c1b880cf09a501ae0358188816b02c413980a9031102c612e86b9045225d405c830306e2134c7838f8521f602c47ef40a99e2a3e447f290bf012a07b406c406b8e520722023c01901e600ec12e86b904a601840a780ef008a135400284ab097209dc1148975047a09ec04f80a901720dc4181403b80c200640a785b701e603a4077804509aa12e401d80bd289a011c0a5836d000a02d4139827b02ce0e6c0c182ef05d201aa05ac33b0e320a9417782e324e100ee0be809f0c620064079836d0d8e13bc07484d5049e037435c8061029e0d0c2db80ef008a001425c84ab09761b5c0d38183016a59040648a7f02ea03fc05c837106060e64140803b019a062205cc0b90cbe2e9a07fc53f107a02a2064c6df2c82069c0be809f06da13bc002828b024e4d54421846f00ce0e6c1d487970aae0324066829301660bd45d040cd800a0c0c1858ec7063a0732064c005011a03241d582ad0cbe0c0a064c09f06e20e2c05c8ec70cbe255c5ca89eb186d02d631886c709de0b8c1778abb24e2049c33040a985564672052c019029e1b4435182ef0179018600c80f301de011426a84ab09721b6c030840704ba094c35780a501ee08a2052c23d01e60dec1a1836d01d203bc00280a504ee02a432f836103fa0e6c277826d0fd207fc093858d2c82073c082864e8153027c1bd831703fe073c5ca40a5813e0dec1a1836d12ea0a3c18b852714fe2e5441a8577073501861bd8019029e03cc1b680e900c20a3c143824f017a0bbc1718abb003203cc0ed406186f6006407980a5029618c403040a58032053c079804509aa12e4127827702ce02f418882ef061a09b2030c1a7003203cc36d837b029e0d0c2db836d01d203bc02284d5000a12ac25c846d02960a3435c86a3091605f427785270e3229fc04f839b106a14342cb8151080214842bb81750fe6155c030819106920eac1db80a50cbe0c5c5ca40a59ed244b4893820720010186044806106524dd420c406186fe30dc17a8c34808b02940d380a50c560d0c030822b0db60db400c814f09aa12e425584bb08a6003c231822f029a03bc074864b05160a3c11f823d049e0dec05e945f05c6011c17484570a4a02d405480c9172a)))) (q (q (ReplayFast.packedGroup 6 0x7bc30b81bb0042000c0148023006e2304446800b0292020c790400b808e06ec1268021001608cc8e8400b808e02b40dd8029004622fc455861703de124c0058037004218bc0528255009214440418113201500a601080831f31000e02380ad049e1ab41268021033208f402e807b010a020406080c503de185c35c8f3b1fe23f9c011849300fa22fc46080930016026c7f79289113200a408880031f52125c084878d0eea3f6a02ec6ad047a011c05681ef0c2e093c12686b90042003c07083431bca3cec7f88de31fce008c249807d117222fc4608093000e002c04d80971fde4a0c94488990222000c7d4847d0082017c0628707082a107c24b805d0f1a1e447e387fb0ee64e5c2c0812916f1017e0cc805e815b1ab4056823d008e06ec12780210172433c7ab90c304ee421c087810b1f7d043e010824f017202b4060c0e1052d02e605680470376093c0779019015a03bc356823d049e404c13b80ad01de011c12780b9201a042c7a240b9849e02b407780e51f5502b602381bb049e093432a80ad0172053c38180c104ee043a0b9c051053d043e047806f0032128c08784211d263a042a88eae821f42147aa85511f790306074828302e502e602381bb049e008405c40ad808e06ec1278021015a02e604190ce815b011c127824d0caa053c06080ad04ee335c05c8e931d6e3a04757810b807217443c540b98caa14bc05c8f331f72286c7de40b98bd6221c444928310f21e2c22c40ad8376431c75d8fc11eba00e40fd83e6808f093c12680210caa011c84d814f213202b4758842108e6029c05c80c181d2093c126827502e502e60a790991d621084851807d21423d4c6fa8fbb011e181444a925511161fdc5288ffd063202e405fc15321bd02e68519095017220dc16f9097068e4242056c24d008e093c010909b01de403a023c047049a00847b880ad1d0603bc7a340ad849a011c0108f71029e3dbc21081f514f6014479b80e91e8d011e1268655017e011c05680830229011e060824d017e053c04a810b008e3f3c074902a8217093c126865503ea25d413a8e96808f02540038655049a02fc0a7810b0842011c0748ea48217093c1268a7b1d2e041607481b8811b01fc76d808d227a0b2c24940bf849a00dc01080c1000e0254272810501ca02fa082cfd104ea439a060c6172b0d02fe0778fac80fb208c00b4021821e008403e824d0d5a093c05f823d1ede426430b95891f9e038481540bf80fa093c126810f020a12ec0418f77213e3b9c108800707b5020e126823280fb043c010810b00fa07548aa407d84960994082810b097619547cf823b0c2e5624ac38ff7000e038c1ed819a8043008432a83dd0976106c1008615020a042c0cc82c50182092c7d08f9f1ba63d6c1358f6503ba0634461895101da01f404180bf0d6a07140d187cd022e02d2060c0210216043c30a841b058a3dd2010c41b0c2a043c082824d058a3ddc087824f049a185420d82c51ea600fc7b5817d0042204c41e8f6d0af622b433d88b9117e0494480889d06ee09f41bf80c11e6d05f67bd90a3006e0b02010c24f049a066413e823f04ee1c7412b80170caa0f7425d841b0402043c113802100fa020c0db84a7106a07fc3da8153126605f47af8f53033e3cda0bec3dd021e11e415483cb02f9095e0878f7b05523f6211ec23d0c5e060a0a4d49f092500ee2d6806f0291001601d8004816702cc002405b80b600120a6c14d000905160a2800483a3074400241f185b6001203cc079000907b60f880048033001400c81ec81b7036c00241338266001206bc01901ae001212ac01907e907ae0f580048337066c0024245867e00120edc1db000908f600c8394827304e40024017800a006400b4103820600120d2c005003206920bdc01902f60012000c019000200120c7c18f0009055e0ab800481bf001400c80de84770cd4002423984b200120c8c191000908de1c7800484630064195422f877600120c4c00500320622116c78f0009089e00c879c844b0cf4002415982b20012110c4d90009087e00c8aee842b006421a416d803205b40024167800a00640b3415d82ba0012107c485000908364f68004840f247c0024131800a0064098420386d2001206ec01901ba00120ffc0190d61029e00c80a683fb170c00241f7a63a00120f2c7390009033600280190199032600c80c90009075e00c92a683a70064a7240c3800a006406141cf8a6e00120e5c01914b1071e1b580048387001400c9348837f12b400241bb8e5200120d6c293000906ae3908004832f1cbc00241958e4a00120c3c6c10009060e00c85e7000905fe00c8c0482fb0064601416b803230220b2c019141104fe00c8bc282771cac002412589820012091c4cb0009043e399800482171cb400241058e4e001207fc4cd0009036639a8004819f197c00240c58cb6001205ac477000902c600c835680d7006419140698032302a031c0191709012e39d8005800a138c1b6815500d2012c06887588097138c12e8005001e012c03d806b02e6018c04740a580321282034c00509c60e9a010c125001d007600482cc80370b24ac44005800a05f400d40098032033c1f7400580de00241828019001202d43fe84e306da072c002806f06860dc400e852500420fd4062814b171608c42d784df1791007600c81ab0013) (q (ReplayFast.packedGroup 6 0x55435a882f00ca1df40fe87b30a721ee4110806d080a0eac0e6851d024204742c281670089009e006830700c6009c86e8154804f003435c806b00d20c1c0318009004e01cc2ce804d03ee071435a95d10522163c1b6804101a6023a020c07b0082045a039c06900c60584355801d10a215d40138009053a16e41b681e30f3614c2013c0690d7201ac183806302c20024039801d00de1c740134073801a1674026816303ed01ae034806b1002002490a805480d716e403181610012007442880fa80d3003418380630176003403480630b82002c02c83f280d3003418380630faa002405a855c80cb0ae4006406386860ac2004c0090b82017e1a1821480bb0fcc15a805903b100260ec8343003a002402ac1cd06860164158400980aa0034004800b00ba0d0c0f3405d80120d0c02f804d00b9017e207810080af0a740d3800d024a097412986b900060362004c00d0f92018c02f8009074a057437c885300ae1c542dc88010456074c07a8085011e032c3b2818a80c700340058391084a040202fc00d00164b3c15a805d8822040202cc00d070651d4116400d80d60d0c02c817f001a01a402e812f02d50176006806900ee1aac428806f025a031403c906e80b3016409f805d02ca040202ec00d00d10166006806302d201a49c2816a801b0764006834300c500360b0800d00b201bc118405980d61f340c7800d00de05fa006c00d00ba08240bf400d80ba05fc00693ab0b5a58b40b280590eb101760358343001a1f34031818f03b100361a1806b00c600340b5405984be014e03780f12806055400781430282136a005c00b0686087a005c1d9041a0c1c0ec800b01fe204c05a85a51416255c86e85a500b237c40a7838520ba11d47a7400b8686169407f80531416256474d800b030e204c0ec87fd039e205c3be81710b66047c0eb40538686014c169400b83b2204c027801700ba002c3c283068017204c00b80b5009e002c1d585a5064a481c2d9811f061e048c02a8a0b037e256a005c29b073a03fc9bb814f0456002a02ec7fd0b4a061c40b89b3137a4a6c02e80ff2d1e493c5058557240e0e72003c343009e03fc29283ab249e256449687fd02b21e241a081870456001c011800f0016053c24187bd02da030c15787eb0366083c1ef81852b12432202ecb6700ba091c1a194170599017619b805586860072027c04f00a708340ec404f864a07641b881cf137e243c027837f0769013e1a18157066e0d046238c3506fa2922024c00320990116284821300ca024201fc25d03e6094a01bc07f034a094c12e860f00063e147ef849d216900d625d824901c203b412281330d4e070c0bd80df0c1e00847c28fdf216a45040d6849c806305440a98130805b18bc0e18114802f0bac1158016805318b40c1402386da052c12e802509fa1b9401182391f2a476c315819523ba09f407e80291fd61414251809502e61812011c25d004a14cc37284fd02960db40118fa1032e06540c38f9d1f4618ac3228181014200a423983df029a076c10c8f7f04160ecc1c640298c8a09ec49c402384ba009428d86e509fa052c1b6803908fe10f400780e901de3fe4282860500a22254464888b004647c41af81fb00e5008e3158023221a192c0c88b9d03da0904157804505fe33ca011c1e1269a0cb40a691f68017001c07c8f9b1e4a4584016800b0046434412980030d5a479406e881300524754129827d006900a61bc91b280473c94127912b013212c444a8891119220941b1951922120a0c8f5400b800e03e40a5827d03e1001e00580230052001c12e82eb004a090c1de86e5016100a607680748047002c7cd8023049a094407680e3225643440aa8ff1013200dc0558895112249344128601122e47b48f5862d038602f41738dde8047008c0058f9b000e003c0708ff1005247940e591d50072561444a8891249a2094018824f2a6e4342018cf9b04a644ac4b282dd1bbd00a632a8003009e094c35382e905d65a4406f402380160a7400382170446094c00191e4801703c4077836d001e0214040807b094e056c0af85b320ba0eac1ef806a800f45847cd800704ba07c48f48025032e47548f282610c560512003c36d000e3fc40708074800f464c7cd800721a2270c2bc40079f3602548b08025049e18c48ea912b2b0a224444c882511c254644b2829523d6377c0fc81c305ca479410e88ce800702b430b804703de000c24e81bb0042001c7c48f83029e3e040c688b925061d3413b8f60800f000c02380ad03de185c0109589034222e445d928311ba1d34003952504f609dc7b1400783de185c0d088c1111a56240dd8f99029e3e4c01f800701de06d4747400783763d32001c0470376000c00580e501de3ecc0e0800b049a000c02380ad03de051c04280c501de039430b800700463eda003c0030016039402380ad03de185c79c80370926001c13b84e51f89008e1268147010a03bc072824d049e01f47da814f1f5e3cc40d088bb11ba22fc944805507be1e441b882948017000c014824d0016023c0a780470caa06142ea8019037602b40f7871d004500a602381bb015a07bc001814f0016008c30b8277005239fc74a80370926001c27240298c2e273401888c1111a052403980531e69008e32a8e9d1fd23fcc79e82cb0421002e127824d0caa0412001c047015a) (ReplayFast.packedGroup 6 0x116c06e803e800300440008009094600641a1802b00d601d4002801c8013005c0008009003a01540868343002a59040ec9477242a004a004c0d300920d0c00480058a4a0012004c5b32c5a08ac0aa8121001e01ec0474003800200ac037807500a603c41b64001825a08ac0008009000609c2004c00102ed000e0008003049e003c00680b508d609f40e340038002097435680dd001e021401f40018236008400483430002006c356824f000603740c1860f0c5e007c24180e10401007e03180ef006e010c03c822904e602a48e3401b84a600b4000c0090d72046c01080010caa012c4c9929b008a0042000c009003e053c07480ef0036094c0bd86a7000218c40118f371d063d9c018809d005e014404380ea8047007c07480ef0012053c00d817b0d4e008c12980010c6200947ec8fcf1d2e3f2405a8031007225ac04c82af01563f0c44a80e724aa1f8c1e583d8804b002400f814f01d203bc00d825302f61a9c0008631012a009444a8891111620940758ecd006200bc0288070804b025430280ab00723b7a011d1131fa63dcc771803d22c9006e356824f008e03740148fd31ee6006c84e401f8012046c0109161016a007c356804701ba456200fc7cd1c5203340c48253004a18c48a88031003e400c172806522bd0026011818902360084006825d016a00b43e6814b014e0974012800901d203bc0278dc51ede00cc3ef862b081a3de42578065017e3d02019cf6f1d0600cc7b981ab1eee20f413b8f6d1ebe076401a81e8809f013c76f8fcf00a2181444a888b057d008e12e8023005b069c03c402384ba009408d802122b63dd48aa80e901de00e47ea8ee500a206f43024021804e00b4010400d80460032002c00501ed01e600280b280e704d4006400795b2001a036cacb000d01ae101800c80d343740064067927a0032032c0050c8501863c0800680bf0794003405da832003202dc0bb00190156a1c800c809f11fc006404d8b3a0032024c0051451010e1d7800680770dfc003403586fa001a016c125001900ae091800c804f03fc0064021800a367200ec0051839005e0028c14802b00145c84013800a2f3a008c0051845002e1dc8006801300747b84005801a0014004812302590026004800d000e07440054009801200440028015025a004c11580071026033489f8133035a189406e81ed034a1ab41028020802b004440981c30d4e18948d6822b000605ea009c81300590046002844f001a001c0028813045606240058371039e1ff44d9801100a60b3a008c00d029e00142d288130baa03bc2e68e611cca46ac7c68e630a7e11d43128949026e04c2005c03b000b001c00680051026061c0048015019a002c0088291035a0624009862501ba04e40e186a90d5a116c08a810303d61f6c3f283a5002e2844010813b098d00868d8911923463e0c87c80990072022c9424013801a001c00882911026013c002818700120054099805b107a070c1d695e30c5e00d2008c00d002200140c38009002a204c115913f046e4504353802102f500460068813030e002400a862503860454002822b227e44f423c8f6a800b00340088005030e002400a88130026060c35680cd001608ac013808f01a60064235800e804f1024129821b03d900460068005030e002400a88130026060c35686a90386033400580f301d2094c00880010f7a1f9400bd355051608140334005800e00340c38009002a204c00981830d5a070c005800501e603bc07482530002013c0448031002e4ffc2a182af08ce006200bc00d000e002c0c38009002a204c00981830d5a094c35482e501ae027c1068ba0800b003440981870012005400981c304560012009c00d0016061c00480150c5a204c312801327fe0abc318860f0be6032400b829d072e05ec0778048802f204c00b8291028e003c0748036802f053c00b800f01e2028a00bc14f01e603bc7b5808d2129004e00680071026013a004c119000f08ac00480d5060a001c00493850f7a06940d88013066e0e9406d80c70255004e02a81d8800f003400b8343002603fc026855900124e143de80d503b217c42f981b3004e0cdc12e82530d72037400182250056081c00387e90086072444083fc808707640d98009004e0cdc02c81cc805706cc0048027066e0d0c9c2805c804f00243d285f50f7a076406881270d920e940954017802600241a080170be617d40d78396802f00249c281a70349004e0068013034e010c07f804d249e255c2ac85030b3a00249c281d90686003c0ce80ef002e1ff410382b1027a0e1408384571242018200bc009270a05e2009c00d00da03fc026924f12b6248c4ac866b0ab2002400986bb07be156c0b7810d032634643be83ff019e08d41e9871d01a612dc07780268027034400493850312004c2c1850f0b1e0f540154013801a002415787bd0672116c07f938503120764068875900be005c1a0833705ee003c0d2817b04ba17d4307840b251e004c0ce80ef0006018e7f68f972b12432a02fc009270a06243de833901a21d641d081a4809b002429283aa808b08b40064027a2ee003200ec00d2c6e456a004c05f0b8200740048027016a05d2013c30700be018c02680bd003b018c0b08069004e011403b801c808b0034013806b024601a42dc830700c617042ce804d158659644ac895b1246))) (q (ReplayFast.packedGroup 3 0x40018343170e27a400685891715003600085b9100220ac3be8003068627a40f186f9000a2e3c03993e100d900260008003068627a42dc80ae800b4e14000400380024e140008009000a01a4001804512ae24d40268027182620040ec803b027a01647608bcd26ae0172004c001000a01a40018801270a48540ec8059179900160008003008a255c5b380bd00c202dc11580010b72056c2c781c50d6a05541b680f50082023a001c001000605849c2821e800700042e0805b10a2035403b8a25078a1be4096806f0412077caa8810d0866306c0338c12800300042d6806f02b6000c1158189001e097c25387650352) (q (ReplayFast.packedGroup 2 0x240018343171e21445c58027009a1584505895b12c6254c487800d00222df40368007045e046c5c3800f0376002a008c3a500020d0c001880111fe1be4007871d170d003e0008343000600244288b8b004e00145c7804d141625744c7805f00ae2de2006c0010686000c4f485b9006a105c5be40098012) (ReplayFast.packedGroup 0 0xec8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36524 : (runProg 6 (evenMask 217) (s36524,get4 s36524 0) p36524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h64 h70 h76 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u109 Z3134 109) 127),Z7222,(R u1 Z3 1)⟩,⟨Z1017,(R (R Z4082 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u43 Z1789 43),(R (R Z5029 u12 12) u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6366 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3326,(R Z7402 u94 94),Z179⟩,⟨(R u87 Z1192 87),Z4484,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,Z5360,Z1964,Z1964⟩,⟨Z2669,(R Z6716 u70 70),Z2669,Z2669⟩⟩,⟨⟨Z406,Z3602,(R (R Z7538 u64 64) u94 94),Z406⟩,⟨Z1365,(R (R (R Z4743 u8 8) u12 12) u76 76),Z1365,Z1365⟩,⟨Z2101,Z5665,Z2101,Z2101⟩,⟨(R Z2810 u23 23),(R Z6848 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z813,Z3817,(R Z7734 u94 94),Z813⟩,⟨Z1578,(R (R Z4927 u12 12) u76 76),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z5783,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2949,(R (R Z7002 u70 70) u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3189,(R Z7326 u16 16),(R u65 Z28 65)⟩,⟨Z1034,(R (R Z4107 u12 12) u76 76),Z1034,Z1034⟩,⟨Z1853,(R (R Z5048 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6450,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3388,Z7432,(R u65 Z231 65)⟩,⟨(R u87 Z1230 87),Z4532,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z1995 u70 70),Z5386,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2694 49),Z6754,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3653,Z7607,(R u90 Z505 90)⟩,⟨Z1411,(R Z4789 u8 8),Z1411,Z1411⟩,⟨Z2202,Z5703,Z2202,Z2202⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3854,(R (R Z7775 u64 64) u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨(R u127 Z1614 127),(R (R Z4947 u12 12) u76 76),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2334 45),(R Z5954 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2984,(R (R Z7033 u64 64) u70 70),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3255 127),(R Z7356 u16 16),(R u65 Z63 65)⟩,⟨(R u87 Z1072 87),Z4240,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1879,Z5249,Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z6542,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3495,(R Z7467 u64 64),(R (R Z324 u8 8) u23 23)⟩,⟨Z1246,Z4582,Z1246,Z1246⟩,⟨Z2052,(R Z5452 u22 22),Z2052,Z2052⟩,⟨Z2748,Z6795,Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3710,(R Z7655 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1454 90),(R (R Z4809 u8 8) u22 22),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2226 107),Z5728,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2869,(R Z6905 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z962 u23 23),Z3881,(R (R Z7795 u64 64) u94 94),(R Z962 u23 23)⟩,⟨Z1669,(R (R Z4993 u12 12) u76 76),Z1669,Z1669⟩,⟨Z2435,(R Z6046 u70 70),Z2435,Z2435⟩,⟨(R u107 Z3035 107),Z7079,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3301,(R Z7384 u16 16),(R u65 Z125 65)⟩,⟨(R u87 Z1176 87),(R Z4336 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1918 109),Z5288,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R (R Z6597 u64 64) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z384,Z3550,Z7502,Z384⟩,⟨(R u90 Z1337 90),Z4684,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2085,(R Z5485 u22 22),Z2085,Z2085⟩,⟨Z2775,Z6823,Z2775,Z2775⟩⟩,⟨⟨Z724,Z3763,(R Z7677 u64 64),Z724⟩,⟨Z1506,(R Z4872 u8 8),Z1506,Z1506⟩,⟨(R u43 Z2248 43),Z5759,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2885,(R (R Z6950 u70 70) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z995,(R Z4036 u8 8),Z7833,Z995⟩,⟨Z1748,(R (R Z5010 u12 12) u76 76),Z1748,Z1748⟩,⟨(R u49 Z2490 49),(R Z6134 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3090,(R Z7141 u94 94),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u109 Z3143 109) 127),(R (R Z7264 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1022,(R (R Z4090 u12 12) u76 76),Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R (R Z5033 u12 12) u76 76),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6402,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3352,Z7406,(R Z189 u76 76)⟩,⟨(R u87 Z1196 87),Z4500,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1969,Z5366,Z1969,Z1969⟩,⟨Z2673,(R Z6724 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z440 65),Z3615,(R Z7556 u64 64),(R u65 Z440 65)⟩,⟨Z1383,(R (R (R Z4747 u8 8) u12 12) u76 76),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5674,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 Z2818 127),(R Z6852 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z823,Z3823,(R Z7738 u94 94),Z823⟩,⟨(R u127 Z1602 127),(R (R Z4931 u12 12) u76 76),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2317 109),Z5791,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2963,(R (R Z7006 u70 70) u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3206 u94 94),(R Z7335 u16 16),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4114 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1859,(R (R Z5054 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6470,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3415,Z7438,(R Z244 u70 70)⟩,⟨(R u87 Z1234 87),Z4540,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2017,Z5394,Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3668,Z7618,(R u43 Z531 43)⟩,⟨Z1420,(R Z4793 u8 8),Z1420,Z1420⟩,⟨Z2206,Z5711,Z2206,Z2206⟩,⟨Z2847,(R Z6877 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z921,Z3861,(R Z7779 u94 94),Z921⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u109 Z2357 109),Z5982,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2989,Z7047,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R Z3262 u111 111) 127),(R (R Z7363 u16 16) u94 94),(R u65 Z70 65)⟩,⟨Z1093,Z4268,Z1093,Z1093⟩,⟨Z1883,Z5254,Z1883,Z1883⟩,⟨(R u113 Z2604 113),Z6558,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3501,(R Z7473 u64 64),Z330⟩,⟨(R Z1275 u26 26),Z4600,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,(R Z5460 u22 22),Z2060,Z2060⟩,⟨(R Z2758 u22 22),Z6801,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u109 Z659 109),Z3719,Z7660,(R u109 Z659 109)⟩,⟨Z1468,(R Z4846 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z5739,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2873,(R (R Z6926 u16 16) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z970,(R (R (R Z3976 u8 8) u12 12) u76 76),Z7803,Z970⟩,⟨(R Z1673 u94 94),(R (R Z4997 u12 12) u76 76),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6062 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7095,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3306,(R Z7388 u16 16),(R u65 Z130 65)⟩,⟨(R u87 Z1180 87),(R Z4354 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),Z5301,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,Z6634,Z2653,Z2653⟩⟩,⟨⟨Z388,Z3559,Z7507,Z388⟩,⟨(R u90 Z1347 90),Z4712,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2089,(R Z5503 u22 22),Z2089,Z2089⟩,⟨Z2779,(R Z6828 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z749 u16 16),Z3773,(R Z7681 u64 64),(R Z749 u16 16)⟩,⟨(R Z1514 u94 94),(R Z4878 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),Z5766,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2889,(R Z6966 u70 70),Z2889,Z2889⟩⟩,⟨⟨Z999,(R (R Z4054 u12 12) u76 76),(R Z7839 u64 64),Z999⟩,⟨Z1768,(R (R Z5015 u12 12) u76 76),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R Z6242 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3097,Z7155,Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R Z7299 u16 16),(R u65 Z20 65)⟩,⟨Z1026,(R (R Z4098 u12 12) u76 76),Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R (R Z5038 u12 12) u76 76),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3372,Z7423,(R Z193 u76 76)⟩,⟨Z1201,Z4516,Z1201,Z1201⟩,⟨Z1981,Z5374,Z1981,Z1981⟩,⟨Z2677,(R (R Z6730 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3620,Z7572,(R (R Z483 u12 12) u26 26)⟩,⟨Z1388,(R Z4773 u8 8),Z1388,Z1388⟩,⟨Z2155,Z5684,Z2155,Z2155⟩,⟨(R u87 Z2823 87),Z6856,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3830,Z7754,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),(R (R Z4935 u12 12) u76 76),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2325 109),Z5820,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2972 u26 26),(R Z7011 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3210 u94 94),(R Z7339 u16 16),(R u1 Z38 1)⟩,⟨Z1042,(R Z4196 u22 22),Z1042,Z1042⟩,⟨Z1866,Z5201,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z6490 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3462,Z7448,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1238,Z4562,Z1238,Z1238⟩,⟨(R Z2043 u111 111),Z5400,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2719 113),Z6781,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3675,Z7637,(R u107 Z557 107)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z4797 u8 8),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2214 43),Z5715,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2856,(R (R Z6885 u16 16) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u90 Z926 90),Z3868,(R Z7784 u94 94),(R u90 Z926 90)⟩,⟨Z1630,(R (R (R Z4958 u12 12) u22 22) u76 76),Z1630,Z1630⟩,⟨(R u109 Z2361 109),Z5991,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2993,(R Z7062 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3293 127),(R (R Z7367 u16 16) u94 94),(R u1 Z89 1)⟩,⟨Z1134,Z4304,Z1134,Z1134⟩,⟨Z1887,Z5268,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z6574 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3519,(R Z7478 u64 64),(R u87 Z334 87)⟩,⟨(R u90 Z1281 90),Z4616,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2076,(R Z5475 u22 22),Z2076,Z2076⟩,⟨Z2764,(R Z6809 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z698 78),Z3737,Z7667,(R u78 Z698 78)⟩,⟨Z1474,(R Z4855 u8 8),Z1474,Z1474⟩,⟨(R u107 Z2239 107),Z5748,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2877,(R Z6932 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z3991 u8 8) u22 22),Z7820,(R u87 Z981 87)⟩,⟨(R Z1677 u94 94),(R (R Z5002 u12 12) u76 76),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2479,(R Z6082 u70 70),Z2479,Z2479⟩,⟨(R Z3073 u64 64),Z7112,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3316,(R Z7392 u16 16),(R (R Z163 u8 8) u12 12)⟩,⟨(R u87 Z1184 87),(R Z4360 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1946,(R Z5319 u22 22),Z1946,Z1946⟩,⟨Z2661,Z6658,Z2661,Z2661⟩⟩,⟨⟨Z398,Z3578,(R Z7522 u94 94),Z398⟩,⟨(R (R u90 Z1354 90) u94 94),Z4724,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2093,Z5655,Z2093,Z2093⟩,⟨Z2783,Z6840,Z2783,Z2783⟩⟩,⟨⟨(R Z774 u111 111),Z3795,(R Z7700 u94 94),(R Z774 u111 111)⟩,⟨Z1523,(R Z4885 u8 8),Z1523,Z1523⟩,⟨(R Z2294 u76 76),Z5771,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2893,(R Z6976 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z1003,(R (R (R Z4062 u12 12) u22 22) u76 76),(R Z7845 u64 64),Z1003⟩,⟨Z1774,(R (R Z5019 u12 12) u76 76),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3101,(R Z7162 u64 64),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),(R Z7304 u16 16),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z4103 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1847,(R (R Z5043 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3378,Z7427,(R u1 Z200 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4524,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R Z1991 u70 70),Z5378,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2681,Z6738,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z492 78),Z3637,(R Z7599 u94 94),(R u78 Z492 78)⟩,⟨Z1407,(R Z4779 u8 8),Z1407,Z1407⟩,⟨Z2177,Z5694,Z2177,Z2177⟩,⟨(R u127 (R u87 Z2831 87) 127),Z6863,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3845,(R Z7769 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R (R Z4942 u12 12) u76 76),Z1610,Z1610⟩,⟨Z2329,Z5833,Z2329,Z2329⟩,⟨Z2978,(R Z7024 u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3242 127),(R (R Z7352 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R Z1067 u22 22),Z4224,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1875,(R Z5210 u22 22),Z1875,Z1875⟩,⟨Z2575,Z6518,Z2575,Z2575⟩⟩,⟨⟨Z315,Z3488,(R Z7459 u94 94),Z315⟩,⟨Z1242,Z4570,Z1242,Z1242⟩,⟨(R Z2048 u111 111),(R Z5443 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2734,Z6788,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z631 45),Z3684,Z7647,(R u45 Z631 45)⟩,⟨Z1446,(R (R Z4805 u8 8) u22 22),Z1446,Z1446⟩,⟨(R u43 Z2222 43),Z5721,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2865 u64 64),(R (R Z6892 u70 70) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z3876,(R (R Z7790 u64 64) u94 94),(R Z957 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z4963 u12 12) u22 22) u76 76),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6010,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u43 Z3009 43),Z7068,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3297 127),(R Z7377 u16 16),(R u65 Z115 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4322 u22 22),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u45 Z1892 45),Z5274,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,(R Z6586 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u87 Z343 87),Z3525,(R Z7492 u94 94),(R u87 Z343 87)⟩,⟨(R u90 Z1287 90),Z4632,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2081,(R Z5481 u22 22),Z2081,Z2081⟩,⟨Z2771,Z6819,Z2771,Z2771⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3759,Z7673,(R (R u78 Z720 78) u94 94)⟩,⟨Z1489,(R Z4864 u8 8),Z1489,Z1489⟩,⟨(R u43 Z2243 43),Z5755,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2881,(R Z6941 u70 70),Z2881,Z2881⟩⟩,⟨⟨Z991,(R Z4014 u8 8),(R Z7826 u64 64),Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5006 u12 12) u76 76),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2483 u111 111),Z6118,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R Z3078 u64 64),(R Z7117 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3322,Z7398,(R (R Z167 u8 8) u12 12)⟩,⟨(R u87 Z1188 87),Z4474,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1956,(R Z5325 u22 22),Z1956,Z1956⟩,⟨Z2665,(R Z6697 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z402 u70 70),Z3591,(R Z7533 u94 94),(R Z402 u70 70)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z4739 u8 8) u12 12) u76 76),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2097,Z5660,Z2097,Z2097⟩,⟨Z2787,Z6844,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z806 78),Z3811,(R Z7711 u64 64),(R u78 Z806 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4921 u12 12) u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z5777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2937 113),(R Z6980 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1007,(R (R Z4075 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1780,(R (R Z5024 u12 12) u76 76),Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3105,(R Z7169 u64 64),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3137 109),Z7232,(R u1 Z4 1)⟩,⟨Z1018,(R (R Z4084 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u43 Z1801 43),(R (R Z5030 u12 12) u76 76),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3328,Z7403,Z180⟩,⟨(R u87 Z1193 87),Z4492,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1965,Z5363,Z1965,Z1965⟩,⟨Z2670,(R Z6719 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z3604,Z7541,(R u1 Z414 1)⟩,⟨Z1366,(R (R (R Z4744 u8 8) u12 12) u76 76),Z1366,Z1366⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5667,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6849 u94 94),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u78 Z817 78),Z3818,(R Z7735 u94 94),(R u78 Z817 78)⟩,⟨Z1584,(R (R Z4928 u12 12) u76 76),Z1584,Z1584⟩,⟨(R u109 Z2314 109),Z5784,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2952,(R (R Z7003 u70 70) u94 94),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3195,(R (R Z7331 u16 16) u64 64),(R u65 Z29 65)⟩,⟨Z1035,(R (R Z4108 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1856,(R (R Z5049 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6454,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3390,(R Z7433 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1231 87),Z4534,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1996,Z5387,Z1996,Z1996⟩,⟨(R u49 Z2699 49),Z6758,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z512,Z3654,(R Z7611 u64 64),Z512⟩,⟨Z1412,(R Z4790 u8 8),Z1412,Z1412⟩,⟨Z2203,Z5705,Z2203,Z2203⟩,⟨Z2843,Z6872,Z2843,Z2843⟩⟩,⟨⟨(R Z906 u22 22),Z3858,(R Z7776 u94 94),(R Z906 u22 22)⟩,⟨(R u87 Z1615 87),(R (R Z4948 u12 12) u76 76),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2335 45),Z5970,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2985 90),(R (R Z7035 u64 64) u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R Z3258 u111 111) 127),(R Z7357 u16 16),(R u65 Z64 65)⟩,⟨Z1076,Z4244,Z1076,Z1076⟩,⟨Z1880,Z5250,Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3496,Z7468,(R (R Z325 u8 8) u23 23)⟩,⟨Z1247,Z4592,Z1247,Z1247⟩,⟨Z2054,(R Z5456 u22 22),Z2054,Z2054⟩,⟨Z2751,Z6796,Z2751,Z2751⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3712,(R Z7656 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u76 76),(R (R Z4810 u8 8) u22 22),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2228 107),Z5732,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2870,(R Z6910 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z3973 u8 8) u12 12) u76 76),(R (R Z7796 u64 64) u94 94),(R u87 Z967 87)⟩,⟨Z1670,(R (R Z4994 u12 12) u76 76),Z1670,Z1670⟩,⟨(R Z2456 u64 64),(R Z6050 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7083,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3302,(R Z7385 u16 16),(R u65 Z126 65)⟩,⟨(R u87 Z1177 87),(R Z4340 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1924 109),Z5293,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,(R (R Z6598 u64 64) u94 94),Z2650,Z2650⟩⟩,⟨⟨Z385,Z3553,(R Z7503 u94 94),Z385⟩,⟨(R u90 Z1341 90),Z4696,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2086,(R Z5486 u22 22),Z2086,Z2086⟩,⟨Z2776,Z6824,Z2776,Z2776⟩⟩,⟨⟨(R Z746 u16 16),Z3764,Z7678,(R Z746 u16 16)⟩,⟨Z1507,(R Z4873 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z5763,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2886,(R Z6951 u70 70),Z2886,Z2886⟩⟩,⟨⟨Z996,(R Z4038 u8 8),Z7834,Z996⟩,⟨Z1754,(R (R Z5012 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6145,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3091,(R (R Z7144 u64 64) u94 94),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u109 Z3145 109) 127),Z7280,(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4092 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R (R Z5034 u12 12) u76 76),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),Z6406,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z190,Z3353,(R Z7410 u64 64),Z190⟩,⟨(R u87 Z1197 87),Z4504,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1972,Z5367,Z1972,Z1972⟩,⟨Z2674,(R Z6725 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z455,Z3616,Z7562,Z455⟩,⟨Z1384,(R (R (R Z4748 u8 8) u12 12) u76 76),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5677,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,(R Z6853 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z828 u76 76),Z3825,(R (R Z7740 u64 64) u94 94),(R Z828 u76 76)⟩,⟨(R u87 Z1603 87),(R (R Z4932 u12 12) u76 76),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2322 109),Z5792,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2968 u26 26),(R (R Z7007 u70 70) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨Z35,(R Z3207 u94 94),(R Z7336 u16 16),Z35⟩,⟨Z1039,(R (R Z4116 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1860,Z5197,Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6478,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3417,Z7439,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1235 87),Z4544,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2018,Z5395,Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R Z6773 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3671,(R Z7622 u64 64),(R u107 Z551 107)⟩,⟨Z1422,(R Z4794 u8 8),Z1422,Z1422⟩,⟨(R u43 Z2210 43),Z5712,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2850,Z6878,Z2850,Z2850⟩⟩,⟨⟨Z922,Z3863,(R (R Z7781 u64 64) u94 94),Z922⟩,⟨Z1625,(R (R (R Z4955 u12 12) u22 22) u76 76),Z1625,Z1625⟩,⟨(R u109 Z2358 109),Z5986,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u90 Z2990 90),(R Z7053 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R Z3263 u111 111) 127),(R (R Z7364 u16 16) u94 94),(R u65 Z71 65)⟩,⟨Z1122,Z4270,Z1122,Z1122⟩,⟨Z1884,Z5255,Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6562,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3505,Z7474,Z331⟩,⟨(R Z1276 u26 26),Z4604,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2061,(R Z5461 u22 22),Z2061,Z2061⟩,⟨(R Z2759 u22 22),(R Z6805 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u109 Z660 109),Z3724,Z7662,(R u109 Z660 109)⟩,⟨Z1471,(R Z4847 u8 8),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z5744,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2874,(R (R Z6927 u16 16) u70 70),Z2874,Z2874⟩⟩,⟨⟨Z971,(R Z3982 u8 8),Z7808,Z971⟩,⟨(R Z1674 u94 94),(R (R Z4998 u12 12) u76 76),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6066 u70 70) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u107 Z3045 107),Z7100,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z139,Z3307,(R Z7389 u16 16),Z139⟩,⟨(R u87 Z1181 87),(R Z4355 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1939,Z5305,Z1939,Z1939⟩,⟨Z2654,Z6638,Z2654,Z2654⟩⟩,⟨⟨Z389,Z3560,(R Z7511 u64 64),Z389⟩,⟨(R u90 Z1348 90),Z4713,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2090,(R Z5504 u22 22),Z2090,Z2090⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨Z750,Z3774,Z7682,Z750⟩,⟨(R Z1515 u94 94),(R Z4879 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),Z5768,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2890,(R (R Z6973 u70 70) u94 94),Z2890,Z2890⟩⟩,⟨⟨Z1000,(R (R Z4056 u12 12) u76 76),(R Z7841 u64 64),Z1000⟩,⟨Z1769,(R (R Z5016 u12 12) u76 76),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R Z6254 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3098,(R Z7157 u64 64),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7300 u16 16),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z4100 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1837,(R (R Z5039 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3373,Z7424,Z194⟩,⟨Z1219,Z4518,Z1219,Z1219⟩,⟨Z1983,Z5375,Z1983,Z1983⟩,⟨Z2678,Z6733,Z2678,Z2678⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3632,Z7573,(R (R Z484 u14 14) u26 26)⟩,⟨Z1391,(R Z4774 u8 8),Z1391,Z1391⟩,⟨Z2169,Z5685,Z2169,Z2169⟩,⟨(R u127 Z2827 127),Z6857,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3831,(R Z7758 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R (R Z4937 u12 12) u22 22) u76 76),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2326 109),Z5824,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2973,(R Z7019 u70 70),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3238 127),(R Z7340 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4214,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1869,Z5202,Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6494,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3463,(R Z7452 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨Z1239,Z4564,Z1239,Z1239⟩,⟨(R Z2044 u111 111),Z5404,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2720 113),Z6783,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3677,Z7638,(R u107 Z558 107)⟩,⟨(R u90 Z1440 90),(R (R Z4801 u8 8) u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2216 43),Z5717,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2859,(R Z6886 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z927 90),Z3873,(R (R Z7786 u64 64) u94 94),(R u90 Z927 90)⟩,⟨Z1636,(R (R (R Z4960 u12 12) u22 22) u76 76),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5994 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2999,(R Z7065 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3294 127),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z91 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4306,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1888,Z5269,Z1888,Z1888⟩,⟨Z2626,(R Z6578 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z336 87),Z3521,(R Z7482 u64 64),(R u87 Z336 87)⟩,⟨(R u90 Z1283 90),Z4624,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2078,(R Z5476 u22 22),Z2078,Z2078⟩,⟨Z2768,Z6811,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z710 78),Z3739,Z7668,(R u78 Z710 78)⟩,⟨Z1475,(R Z4856 u8 8),Z1475,Z1475⟩,⟨(R u107 Z2240 107),Z5750,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2878,(R Z6934 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z986,(R (R Z3992 u8 8) u22 22),Z7821,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5003 u12 12) u76 76),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,(R Z6086 u70 70),Z2480,Z2480⟩,⟨(R Z3074 u64 64),Z7113,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3318,(R Z7393 u16 16),(R Z164 u8 8)⟩,⟨(R u87 Z1185 87),(R Z4364 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1949,(R Z5321 u22 22),Z1949,Z1949⟩,⟨Z2662,Z6674,Z2662,Z2662⟩⟩,⟨⟨Z399,Z3581,Z7526,Z399⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4734 u8 8) u12 12) u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2094,Z5657,Z2094,Z2094⟩,⟨Z2784,Z6841,Z2784,Z2784⟩⟩,⟨⟨(R Z775 u111 111),Z3799,(R Z7701 u94 94),(R Z775 u111 111)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4894 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2298 45),Z5772,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u49 Z2895 49),(R Z6977 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1004,(R (R (R Z4064 u12 12) u22 22) u76 76),(R Z7847 u64 64),Z1004⟩,⟨Z1775,(R (R Z5021 u12 12) u76 76),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6298,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3102,Z7164,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3181 u64 64),(R (R Z7306 u16 16) u64 64),(R u65 Z25 65)⟩,⟨Z1031,(R (R Z4104 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1849,(R (R Z5044 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6438,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3380,Z7428,(R u1 Z201 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4526,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z1992 u70 70),Z5379,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2682 49),Z6742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3639,(R Z7600 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R Z4781 u8 8),Z1408,Z1408⟩,⟨Z2178,Z5695,Z2178,Z2178⟩,⟨(R u87 Z2832 87),(R Z6868 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3847,(R Z7770 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1611 127),(R (R Z4943 u12 12) u76 76),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2330 45),Z5844,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2979 90),(R (R Z7026 u64 64) u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3244 127),(R (R Z7353 u16 16) u94 94),(R u1 Z43 1)⟩,⟨(R Z1068 u23 23),Z4232,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1876,(R Z5217 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z6522,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z318,Z3489,(R (R Z7460 u64 64) u94 94),Z318⟩,⟨Z1243,Z4574,Z1243,Z1243⟩,⟨Z2049,(R Z5446 u22 22),Z2049,Z2049⟩,⟨Z2736,Z6790,Z2736,Z2736⟩⟩,⟨⟨(R u45 Z633 45),Z3686,(R Z7651 u64 64),(R u45 Z633 45)⟩,⟨Z1448,(R (R Z4806 u8 8) u22 22),Z1448,Z1448⟩,⟨(R u43 Z2223 43),Z5725,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2866 u64 64),(R Z6895 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z3877,(R Z7791 u94 94),(R Z958 u23 23)⟩,⟨Z1657,(R (R (R Z4964 u12 12) u22 22) u76 76),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6014,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3028 107),Z7070,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3298 127),(R Z7378 u16 16),(R u65 Z116 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4324 u22 22),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u45 Z1898 45),Z5275,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,(R Z6587 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u87 Z345 87),Z3545,Z7493,(R u87 Z345 87)⟩,⟨Z1306,Z4636,Z1306,Z1306⟩,⟨Z2082,(R Z5482 u22 22),Z2082,Z2082⟩,⟨Z2772,(R Z6820 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z3760,Z7674,(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1490,(R Z4866 u8 8),Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z5756,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2882,(R Z6942 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z992,(R Z4016 u8 8),(R Z7829 u64 64),Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5007 u12 12) u76 76),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u111 111),Z6122,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3083,Z7122,Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z173,Z3323,Z7399,Z173⟩,⟨(R u87 Z1189 87),Z4476,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1959,Z5352,Z1959,Z1959⟩,⟨Z2666,(R Z6698 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z403 u70 70),Z3598,(R Z7534 u94 94),(R Z403 u70 70)⟩,⟨Z1360,(R (R (R Z4740 u8 8) u12 12) u76 76),Z1360,Z1360⟩,⟨Z2098,Z5661,Z2098,Z2098⟩,⟨Z2790,Z6845,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z807 78),Z3813,Z7718,(R u78 Z807 78)⟩,⟨Z1572,(R (R (R Z4922 u12 12) u22 22) u76 76),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z5779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2942,(R (R Z6981 u64 64) u70 70),Z2942,Z2942⟩⟩,⟨⟨Z1008,(R (R Z4076 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1781,(R (R Z5025 u12 12) u76 76),Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6354,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3111 45),(R Z7182 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3139 109),Z7233,(R u1 Z5 1)⟩,⟨Z1019,(R (R Z4086 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u43 Z1802 43),(R (R Z5031 u12 12) u76 76),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3337,Z7404,Z186⟩,⟨(R u87 Z1194 87),Z4494,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1966,Z5364,Z1966,Z1966⟩,⟨Z2671,(R Z6721 u70 70),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7547,(R u65 Z434 65)⟩,⟨Z1367,(R (R (R Z4745 u8 8) u12 12) u76 76),Z1367,Z1367⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5669,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6850 u94 94),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u78 Z818 78),Z3820,(R Z7736 u94 94),(R u78 Z818 78)⟩,⟨(R u87 Z1600 87),(R (R Z4929 u12 12) u76 76),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2315 109),Z5786,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2958,(R (R Z7004 u70 70) u94 94),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3198,(R Z7333 u16 16),(R u65 Z30 65)⟩,⟨Z1036,(R (R Z4110 u12 12) u76 76),Z1036,Z1036⟩,⟨Z1857,(R (R Z5051 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2549 113),(R Z6458 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3412,(R Z7435 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1232 87),Z4536,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2006,Z5392,Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z6767 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3656,Z7612,(R u43 Z525 43)⟩,⟨Z1413,(R Z4791 u8 8),Z1413,Z1413⟩,⟨Z2204,Z5708,Z2204,Z2204⟩,⟨Z2844,(R Z6873 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3859,(R Z7777 u94 94),(R (R Z908 u22 22) u26 26)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R Z4949 u12 12) u76 76),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2987 90),Z7040,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R Z3260 u111 111) 127),(R (R Z7361 u16 16) u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),Z4248,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1881,Z5252,Z1881,Z1881⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3498,Z7469,Z328⟩,⟨Z1253,Z4596,Z1253,Z1253⟩,⟨Z2055,(R Z5458 u22 22),Z2055,Z2055⟩,⟨(R Z2756 u22 22),(R Z6797 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3713,(R Z7657 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,(R Z4840 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z5734,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2871,(R (R Z6917 u16 16) u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z3974 u8 8) u12 12) u76 76),Z7797,(R u87 Z968 87)⟩,⟨Z1671,(R (R Z4995 u12 12) u76 76),Z1671,Z1671⟩,⟨(R Z2457 u16 16),(R Z6054 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u107 Z3041 107),(R Z7086 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3304,(R Z7386 u16 16),(R u65 Z127 65)⟩,⟨(R u87 Z1178 87),(R Z4348 u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1925 109),Z5294,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R (R Z6599 u64 64) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z386,Z3555,Z7504,Z386⟩,⟨(R u90 Z1342 90),Z4700,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R Z5489 u22 22),Z2087,Z2087⟩,⟨Z2777,Z6825,Z2777,Z2777⟩⟩,⟨⟨(R Z747 u16 16),Z3765,Z7679,(R Z747 u16 16)⟩,⟨Z1509,(R Z4874 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z5764,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2887,(R Z6955 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z997,(R Z4040 u8 8),(R Z7836 u64 64),Z997⟩,⟨Z1755,(R (R Z5013 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6147,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3095,Z7147,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u109 Z3147 109) 127),(R Z7293 u16 16),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z4094 u12 12) u76 76),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R (R Z5036 u12 12) u76 76),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3357,Z7412,(R Z191 u76 76)⟩,⟨(R u87 Z1198 87),Z4514,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1975,Z5370,Z1975,Z1975⟩,⟨Z2675,(R Z6726 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z459,Z3618,(R Z7563 u64 64),Z459⟩,⟨Z1385,(R (R (R Z4749 u8 8) u12 12) u76 76),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5678,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 Z2821 127),(R Z6854 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3826,Z7742,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R Z4933 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u109 Z2323 109),Z5798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2970 u26 26),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3208 u94 94),(R Z7337 u16 16),(R u1 Z36 1)⟩,⟨Z1040,Z4190,Z1040,Z1040⟩,⟨Z1862,Z5198,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3418,(R Z7444 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1236 87),Z4554,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2020,Z5398,Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3672,Z7625,(R u107 Z554 107)⟩,⟨Z1431,(R Z4795 u8 8),Z1431,Z1431⟩,⟨(R u43 Z2212 43),Z5713,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,(R Z6880 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z923 90),Z3864,(R Z7782 u94 94),(R u90 Z923 90)⟩,⟨Z1626,(R (R (R Z4956 u12 12) u22 22) u76 76),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5989,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u90 Z2991 90),(R Z7056 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u127 Z3291 127),(R (R Z7365 u16 16) u94 94),(R Z87 u70 70)⟩,⟨Z1125,Z4280,Z1125,Z1125⟩,⟨Z1885,Z5256,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z6566 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3506,Z7475,(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),Z4608,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2063,(R Z5473 u22 22),Z2063,Z2063⟩,⟨(R Z2760 u22 22),Z6806,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u109 Z663 109),Z3733,Z7663,(R u109 Z663 109)⟩,⟨Z1472,(R Z4850 u8 8),Z1472,Z1472⟩,⟨(R u107 Z2234 107),Z5745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2875,(R (R Z6929 u16 16) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u87 Z979 87),(R Z3984 u8 8),Z7809,(R u87 Z979 87)⟩,⟨(R Z1675 u94 94),(R (R Z4999 u12 12) u76 76),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2476,(R Z6074 u70 70),Z2476,Z2476⟩,⟨Z3052,Z7105,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3309,(R Z7390 u16 16),Z141⟩,⟨(R u87 Z1182 87),(R Z4356 u22 22),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1943,Z5308,Z1943,Z1943⟩,⟨Z2659,Z6646,Z2659,Z2659⟩⟩,⟨⟨Z396,Z3572,Z7516,Z396⟩,⟨(R u90 Z1349 90),Z4715,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2091,Z5653,Z2091,Z2091⟩,⟨Z2781,Z6834,Z2781,Z2781⟩⟩,⟨⟨(R Z772 u111 111),Z3793,(R Z7684 u64 64),(R Z772 u111 111)⟩,⟨(R Z1516 u94 94),(R Z4881 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2274 107),Z5769,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2891,(R Z6974 u70 70),Z2891,Z2891⟩⟩,⟨⟨Z1001,(R (R Z4058 u12 12) u76 76),(R Z7842 u64 64),Z1001⟩,⟨Z1770,(R (R Z5017 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u49 Z2499 49),(R Z6270 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3099,Z7158,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3176,(R Z7301 u16 16),(R u65 Z22 65)⟩,⟨Z1028,(R (R Z4101 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1840,(R (R Z5040 u12 12) u76 76),Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3375,(R Z7425 u94 94),(R u1 Z195 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4520,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1986,Z5376,Z1986,Z1986⟩,⟨Z2679,Z6734,Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3633,Z7583,(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1394,(R Z4775 u8 8),Z1394,Z1394⟩,⟨Z2175,Z5687,Z2175,Z2175⟩,⟨(R u127 (R u87 Z2828 87) 127),Z6858,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3842,(R Z7762 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1608 127),(R (R Z4940 u12 12) u76 76),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2327 109),Z5826,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2975,(R (R Z7021 u64 64) u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3239 127),(R (R Z7342 u16 16) u64 64),(R u1 Z40 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4218,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1870,Z5203,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6506,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3465,(R Z7456 u94 94),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1240,Z4566,Z1240,Z1240⟩,⟨(R Z2046 u111 111),Z5409,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2726 113),(R Z6784 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3680,(R Z7643 u94 94),(R Z559 u76 76)⟩,⟨(R u90 Z1441 90),(R (R Z4803 u8 8) u22 22),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2217 43),Z5718,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2861 u64 64),(R Z6887 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z932,Z3874,(R Z7787 u94 94),Z932⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z4961 u12 12) u22 22) u76 76),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6002,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u43 Z3002 43),(R Z7066 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3295 127),(R Z7371 u16 16),(R u1 Z100 1)⟩,⟨(R Z1143 u94 94),Z4307,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1889,Z5271,Z1889,Z1889⟩,⟨Z2628,(R Z6582 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z340 87),Z3522,Z7483,(R u87 Z340 87)⟩,⟨(R u90 Z1284 90),Z4626,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2079,(R Z5477 u22 22),Z2079,Z2079⟩,⟨Z2769,Z6812,Z2769,Z2769⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z3756,Z7669,(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1477,(R Z4857 u8 8),Z1477,Z1477⟩,⟨(R (R u107 Z2241 107) u111 111),Z5753,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2879,(R Z6939 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z989,(R Z4004 u8 8),(R Z7822 u64 64),Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5004 u12 12) u76 76),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2481,(R Z6094 u70 70),Z2481,Z2481⟩,⟨(R Z3075 u64 64),Z7114,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3319,(R (R Z7394 u16 16) u64 64),(R Z165 u12 12)⟩,⟨(R u87 Z1186 87),Z4470,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1950,(R Z5323 u22 22),Z1950,Z1950⟩,⟨Z2663,Z6682,Z2663,Z2663⟩⟩,⟨⟨(R Z400 u70 70),Z3582,(R Z7530 u64 64),(R Z400 u70 70)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4735 u8 8) u12 12) u76 76),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2095,Z5658,Z2095,Z2095⟩,⟨Z2785,Z6842,Z2785,Z2785⟩⟩,⟨⟨(R Z776 u111 111),Z3800,(R (R Z7704 u64 64) u94 94),(R Z776 u111 111)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4895 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z5775,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2902 49),(R Z6978 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1005,(R (R Z4073 u12 12) u76 76),(R Z7848 u64 64),Z1005⟩,⟨Z1778,(R (R Z5022 u12 12) u76 76),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6302,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3103,(R Z7166 u64 64),Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3182 u64 64),(R Z7314 u16 16),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4105 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1850,(R (R Z5045 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3382,Z7429,(R u1 Z206 1)⟩,⟨(R u87 Z1228 87),Z4528,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z1993 u70 70),Z5380,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2687 49),Z6745,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3641,(R Z7603 u94 94),(R u78 Z503 78)⟩,⟨Z1409,(R Z4782 u8 8),Z1409,Z1409⟩,⟨Z2197,Z5696,Z2197,Z2197⟩,⟨(R u127 (R u87 Z2833 87) 127),Z6869,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨Z883,Z3848,(R Z7771 u94 94),Z883⟩,⟨(R u87 Z1612 87),(R (R Z4944 u12 12) u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),Z5845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2982 90),(R (R Z7030 u64 64) u70 70),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3246 127),(R Z7354 u16 16),(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),Z4234,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1877,Z5247,Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z6526,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3491,Z7462,(R (R Z321 u8 8) u23 23)⟩,⟨Z1244,Z4576,Z1244,Z1244⟩,⟨Z2050,(R Z5450 u22 22),Z2050,Z2050⟩,⟨Z2742,(R Z6792 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u45 Z634 45),Z3707,(R Z7653 u94 94),(R u45 Z634 45)⟩,⟨(R u90 Z1450 90),(R (R Z4807 u8 8) u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2224 43),Z5726,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2867,(R Z6898 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z959 u23 23),Z3878,(R Z7792 u94 94),(R Z959 u23 23)⟩,⟨Z1661,(R (R Z4991 u12 12) u76 76),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6018,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7075,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3299 127),(R (R Z7382 u16 16) u64 64),(R u65 Z117 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4326 u22 22),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u45 Z1899 45),Z5283,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2646,(R Z6590 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u87 Z346 87),Z3546,Z7494,(R u87 Z346 87)⟩,⟨(R u90 Z1335 90),Z4640,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2083,(R Z5483 u22 22),Z2083,Z2083⟩,⟨Z2773,Z6821,Z2773,Z2773⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3761,Z7675,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1492,(R Z4868 u8 8),Z1492,Z1492⟩,⟨(R u43 Z2245 43),Z5757,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2883,(R Z6943 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z993,(R Z4020 u8 8),(R Z7831 u64 64),Z993⟩,⟨Z1731,(R (R Z5008 u12 12) u76 76),Z1731,Z1731⟩,⟨(R Z2485 u111 111),Z6126,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3087,(R Z7128 u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z174,Z3324,Z7400,Z174⟩,⟨(R u87 Z1190 87),Z4478,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1961,Z5353,Z1961,Z1961⟩,⟨Z2667,(R Z6710 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z404,Z3599,(R Z7535 u94 94),Z404⟩,⟨Z1361,(R (R (R Z4741 u8 8) u12 12) u76 76),Z1361,Z1361⟩,⟨Z2099,Z5663,Z2099,Z2099⟩,⟨Z2793,Z6846,Z2793,Z2793⟩⟩,⟨⟨Z811,Z3814,(R Z7722 u64 64),Z811⟩,⟨Z1573,(R (R Z4925 u12 12) u76 76),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z5780,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2946,(R (R Z6992 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1009,(R (R Z4078 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1782,(R (R Z5026 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3115 45),Z7190,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),(R Z7261 u94 94),(R u1 Z8 1)⟩,⟨Z1020,(R (R Z4088 u12 12) u76 76),Z1020,Z1020⟩,⟨(R u107 Z1815 107),(R (R Z5032 u12 12) u76 76),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3351,Z7405,(R Z188 u76 76)⟩,⟨(R u87 Z1195 87),Z4496,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1967,Z5365,Z1967,Z1967⟩,⟨Z2672,(R (R Z6722 u70 70) u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z437 65),Z3614,Z7552,(R u65 Z437 65)⟩,⟨Z1371,(R (R (R Z4746 u8 8) u12 12) u76 76),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5670,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u127 Z2815 127),(R Z6851 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u78 Z819 78),Z3821,(R Z7737 u94 94),(R u78 Z819 78)⟩,⟨Z1601,(R (R Z4930 u12 12) u76 76),Z1601,Z1601⟩,⟨(R u109 Z2316 109),Z5789,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2960,(R (R Z7005 u70 70) u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3205,(R (R Z7334 u16 16) u94 94),(R u65 Z32 65)⟩,⟨Z1037,(R (R Z4112 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1858,(R (R Z5052 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6466,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3413,Z7436,(R u65 Z239 65)⟩,⟨(R u87 Z1233 87),Z4538,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2012,Z5393,Z2012,Z2012⟩,⟨(R u113 Z2708 113),(R Z6769 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3658,Z7613,(R u43 Z530 43)⟩,⟨Z1418,(R Z4792 u8 8),Z1418,Z1418⟩,⟨Z2205,Z5710,Z2205,Z2205⟩,⟨Z2846,Z6875,Z2846,Z2846⟩⟩,⟨⟨(R u90 Z920 90),Z3860,(R Z7778 u94 94),(R u90 Z920 90)⟩,⟨(R u127 Z1617 127),(R (R Z4950 u12 12) u76 76),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u90 Z2988 90),Z7041,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R Z3261 u111 111) 127),(R (R Z7362 u16 16) u94 94),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),Z4266,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,Z5253,Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z6554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3500,Z7471,(R u87 Z329 87)⟩,⟨Z1254,Z4598,Z1254,Z1254⟩,⟨Z2057,(R Z5459 u22 22),Z2057,Z2057⟩,⟨(R Z2757 u22 22),Z6800,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u109 Z657 109),Z3716,(R (R Z7659 u64 64) u94 94),(R u109 Z657 109)⟩,⟨Z1467,(R Z4844 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z5738,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2872,(R (R Z6920 u16 16) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z969 87),(R (R (R Z3975 u8 8) u12 12) u76 76),Z7798,(R u87 Z969 87)⟩,⟨(R Z1672 u94 94),(R (R Z4996 u12 12) u76 76),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6058 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7089,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3305,(R (R Z7387 u16 16) u64 64),(R u65 Z128 65)⟩,⟨(R u87 Z1179 87),(R Z4352 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),Z5299,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,Z6630,Z2652,Z2652⟩⟩,⟨⟨Z387,Z3557,Z7506,Z387⟩,⟨(R u90 Z1343 90),Z4704,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2088,(R Z5499 u22 22),Z2088,Z2088⟩,⟨Z2778,Z6826,Z2778,Z2778⟩⟩,⟨⟨(R Z748 u16 16),Z3769,Z7680,(R Z748 u16 16)⟩,⟨(R Z1513 u94 94),(R Z4876 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z5765,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2888,(R Z6959 u70 70),Z2888,Z2888⟩⟩,⟨⟨Z998,(R Z4044 u8 8),Z7837,Z998⟩,⟨Z1756,(R (R Z5014 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2494 49),Z6182,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3096,Z7152,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z4096 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R (R Z5037 u12 12) u76 76),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6414 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R Z192 u76 76),Z3359,(R Z7414 u94 94),(R Z192 u76 76)⟩,⟨(R u87 Z1199 87),Z4515,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1980,Z5371,Z1980,Z1980⟩,⟨Z2676,(R Z6728 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3619,Z7567,(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1387,(R Z4772 u8 8),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5682,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u87 Z2822 87) 127),(R (R Z6855 u64 64) u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3829,(R Z7753 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1605 127),(R (R Z4934 u12 12) u76 76),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2324 109),Z5819,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2971 u26 26),(R Z7010 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3209 u94 94),(R Z7338 u16 16),(R u1 Z37 1)⟩,⟨Z1041,(R Z4194 u22 22),Z1041,Z1041⟩,⟨Z1863,Z5200,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6486,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3460,Z7445,(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1237 87),Z4556,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2032,Z5399,Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3674,(R Z7634 u94 94),(R u107 Z556 107)⟩,⟨(R Z1435 u26 26),(R Z4796 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2213 43),Z5714,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2853,(R Z6883 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z924 90),Z3866,(R Z7783 u94 94),(R u90 Z924 90)⟩,⟨Z1627,(R (R (R Z4957 u12 12) u22 22) u76 76),Z1627,Z1627⟩,⟨(R u109 Z2360 109),Z5990,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u90 Z2992 90),(R Z7061 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3292 127),(R (R Z7366 u16 16) u94 94),Z88⟩,⟨Z1128,Z4300,Z1128,Z1128⟩,⟨Z1886,Z5266,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z6570 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3517,Z7476,Z333⟩,⟨(R Z1279 u26 26),Z4612,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,(R Z5474 u22 22),Z2066,Z2066⟩,⟨Z2762,Z6808,Z2762,Z2762⟩⟩,⟨⟨(R u109 Z664 109),Z3735,Z7664,(R u109 Z664 109)⟩,⟨Z1473,(R Z4854 u8 8),Z1473,Z1473⟩,⟨(R u107 Z2238 107),Z5747,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2876,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u87 Z980 87),(R Z3988 u8 8),Z7812,(R u87 Z980 87)⟩,⟨Z1676,(R (R Z5000 u12 12) u76 76),Z1676,Z1676⟩,⟨Z2478,(R Z6078 u70 70),Z2478,Z2478⟩,⟨Z3067,Z7111,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3310,(R (R Z7391 u16 16) u64 64),(R (R Z162 u8 8) u12 12)⟩,⟨(R u87 Z1183 87),(R Z4358 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1944,(R Z5317 u22 22),Z1944,Z1944⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z397,Z3575,Z7517,Z397⟩,⟨(R u90 Z1353 90),Z4716,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2092,Z5654,Z2092,Z2092⟩,⟨Z2782,(R Z6839 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R Z773 u111 111),Z3794,(R Z7686 u64 64),(R Z773 u111 111)⟩,⟨(R Z1517 u94 94),(R Z4884 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2276 107),Z5770,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2892,(R Z6975 u70 70),Z2892,Z2892⟩⟩,⟨⟨Z1002,(R (R Z4060 u12 12) u76 76),Z7843,Z1002⟩,⟨Z1772,(R (R Z5018 u12 12) u76 76),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z6277 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3100,Z7161,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),(R Z7302 u16 16),(R u65 Z23 65)⟩,⟨Z1029,(R (R Z4102 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1843,(R (R Z5042 u12 12) u76 76),Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z6430,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3376,Z7426,(R u1 Z199 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4522,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1990,Z5377,Z1990,Z1990⟩,⟨Z2680,Z6736,Z2680,Z2680⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3635,(R Z7587 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,(R Z4776 u8 8),Z1397,Z1397⟩,⟨Z2176,Z5693,Z2176,Z2176⟩,⟨(R u127 Z2830 127),Z6860,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3843,(R Z7765 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),(R (R Z4941 u12 12) u76 76),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5830,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u90 Z2976 90),(R Z7022 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3241 127),(R Z7347 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4220,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1873,Z5206,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6514,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3467,(R Z7457 u94 94),Z300⟩,⟨Z1241,Z4568,Z1241,Z1241⟩,⟨(R Z2047 u111 111),Z5415,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2731,Z6786,Z2731,Z2731⟩⟩,⟨⟨Z618,Z3682,Z7644,Z618⟩,⟨(R u90 Z1443 90),(R (R Z4804 u8 8) u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2218 43),Z5719,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2864 u64 64),(R Z6889 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z936,Z3875,(R Z7788 u94 94),Z936⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z4962 u12 12) u22 22) u76 76),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6006,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u43 Z3007 43),(R (R Z7067 u16 16) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3296 127),(R (R Z7376 u16 16) u64 64),(R u1 Z101 1)⟩,⟨(R Z1144 u70 70),Z4308,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1890,Z5272,Z1890,Z1890⟩,⟨Z2636,(R Z6585 u94 94),Z2636,Z2636⟩⟩,⟨⟨(R u87 Z342 87),Z3524,(R Z7488 u64 64),(R u87 Z342 87)⟩,⟨(R u90 Z1286 90),Z4628,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,(R Z5478 u22 22),Z2080,Z2080⟩,⟨Z2770,Z6813,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z3758,(R Z7672 u64 64),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1480,(R Z4860 u8 8),Z1480,Z1480⟩,⟨Z2242,Z5754,Z2242,Z2242⟩,⟨Z2880,(R Z6940 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z990,(R Z4008 u8 8),Z7825,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5005 u12 12) u76 76),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u111 111),(R (R Z6098 u64 64) u70 70),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3077 u64 64),Z7116,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3320,(R (R Z7397 u16 16) u64 64),(R (R Z166 u8 8) u12 12)⟩,⟨(R u87 Z1187 87),Z4472,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1955,(R Z5324 u22 22),Z1955,Z1955⟩,⟨Z2664,Z6694,Z2664,Z2664⟩⟩,⟨⟨(R Z401 u70 70),Z3589,(R Z7531 u94 94),(R Z401 u70 70)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R (R Z4736 u8 8) u12 12) u22 22) u76 76),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2096,Z5659,Z2096,Z2096⟩,⟨Z2786,Z6843,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z805 78),Z3810,Z7707,(R u78 Z805 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4896 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z5776,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2928 113),(R Z6979 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1006,(R (R Z4074 u12 12) u76 76),(R Z7850 u64 64),Z1006⟩,⟨Z1779,(R (R Z5023 u12 12) u76 76),Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z6330,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3104,Z7167,Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3184 u64 64),(R (R Z7319 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z1033,(R (R Z4106 u12 12) u76 76),Z1033,Z1033⟩,⟨Z1851,(R (R Z5047 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3384,Z7431,(R u1 Z207 1)⟩,⟨(R u87 Z1229 87),Z4530,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z1994 u70 70),Z5382,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6747 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3652,(R (R Z7604 u64 64) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1410,(R Z4787 u8 8),Z1410,Z1410⟩,⟨Z2201,Z5699,Z2201,Z2201⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3849,(R Z7772 u94 94),(R (R Z904 u22 22) u26 26)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (R Z4946 u12 12) u76 76),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u45 Z2332 45),Z5860,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,(R Z7031 u70 70),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3252 127),(R Z7355 u16 16),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),Z4236,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1878,Z5248,Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z6534 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3493,Z7463,(R (R Z323 u8 8) u23 23)⟩,⟨Z1245,Z4578,Z1245,Z1245⟩,⟨Z2051,(R Z5451 u22 22),Z2051,Z2051⟩,⟨Z2745,Z6794,Z2745,Z2745⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3708,(R Z7654 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),(R (R Z4808 u8 8) u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2225 43),Z5727,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2868,(R Z6902 u70 70),Z2868,Z2868⟩⟩,⟨⟨Z960,Z3879,(R (R Z7793 u64 64) u94 94),Z960⟩,⟨Z1668,(R (R Z4992 u12 12) u76 76),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6022,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u107 Z3033 107),Z7076,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3300 127),(R Z7383 u16 16),(R u65 Z118 65)⟩,⟨(R u87 Z1175 87),(R Z4328 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1913,Z5285,Z1913,Z1913⟩,⟨Z2647,(R Z6594 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z348,Z3547,Z7496,Z348⟩,⟨(R u90 Z1336 90),Z4644,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2084,(R Z5484 u22 22),Z2084,Z2084⟩,⟨Z2774,Z6822,Z2774,Z2774⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z3762,Z7676,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1503,(R Z4869 u8 8),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z5758,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2884,(R Z6947 u70 70),Z2884,Z2884⟩⟩,⟨⟨Z994,(R Z4032 u8 8),(R Z7832 u64 64),Z994⟩,⟨Z1742,(R (R Z5009 u12 12) u76 76),Z1742,Z1742⟩,⟨(R Z2486 u111 111),Z6130,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3089,(R Z7140 u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z177,Z3325,Z7401,Z177⟩,⟨(R u87 Z1191 87),Z4480,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1962,Z5357,Z1962,Z1962⟩,⟨Z2668,(R Z6713 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R Z405 u70 70),Z3601,(R Z7537 u94 94),(R Z405 u70 70)⟩,⟨Z1362,(R (R (R Z4742 u8 8) u12 12) u76 76),Z1362,Z1362⟩,⟨Z2100,Z5664,Z2100,Z2100⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z6847 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨Z812,Z3816,(R Z7732 u64 64),Z812⟩,⟨Z1575,(R (R Z4926 u12 12) u76 76),Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z5781,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2947,(R (R Z7000 u64 64) u70 70),Z2947,Z2947⟩⟩,⟨⟨Z1016,(R (R Z4080 u12 12) u76 76),Z1016,Z1016⟩,⟨Z1784,(R (R Z5027 u12 12) u76 76),Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 Z3124 45),Z7195,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36524 ok36524)
