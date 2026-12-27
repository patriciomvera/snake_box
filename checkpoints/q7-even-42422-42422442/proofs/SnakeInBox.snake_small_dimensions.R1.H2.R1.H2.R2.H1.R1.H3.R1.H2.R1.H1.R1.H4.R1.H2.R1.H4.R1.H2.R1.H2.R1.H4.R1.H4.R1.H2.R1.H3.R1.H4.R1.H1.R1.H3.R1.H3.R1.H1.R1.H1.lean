import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8707601867903835865096) (lf 90117) (lf 90117)) (lf 31339772698647) (lf 581655) (lf 3162383)) (node (node (lf 9887797121270128132100) (lf 936852081955274764) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 35738356211743) (lf 7315726437) (lf 3506545)) (node (node (lf 101715094462601) (lf 7674692301558441803812) (lf 101715094462601) (lf 101715094462601)) (lf 6912860231) (lf 1080994217999302828) (lf 105563719991326)) (node (node (lf 3825508361) (lf 8707709980683172020280) (lf 3825508361) (lf 3825508361)) (lf 1062970472298815690) (lf 17248985321) (lf 950352988990685192))) (node (node (node (lf 4630683653) (lf 9445561702846107680776) (lf 4630683653) (lf 4630683653)) (lf 9076653869361651925142) (lf 5973385289) (lf 3424567)) (node (node (lf 927828394321764490) (lf 6125057700878335901710) (lf 927828394321764490) (lf 927828394321764490)) (lf 106115691405471) (lf 16443547813) (lf 3506559)) (node (node (lf 1269899) (lf 6936741474914936373286) (lf 1269899) (lf 1269899)) (lf 114912455614661) (lf 1974385) (lf 1490998)) (node (node (lf 33538124898341) (lf 8781532987974186729532) (lf 33538124898341) (lf 33538124898341)) (lf 8191291231262545068174) (lf 17114816755) (lf 1004393987374891044))) (node (node (node (lf 13355835527) (lf 9445795890026731372552) (lf 13355835527) (lf 13355835527)) (lf 34638710399019) (lf 1810587) (lf 3342661)) (node (node (lf 14026940559) (lf 8560136005003482988558) (lf 14026940559) (lf 14026940559)) (lf 4362592317) (lf 15638241481) (lf 113259361976336)) (node (node (lf 86441664369572064459407374) (lf 8560145025396877279270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 7969930299079227113608) (lf 132507192074449) (lf 109963377180726)) (node (node (lf 15906349229) (lf 9445615775728450175038) (lf 15906349229) (lf 15906349229)) (lf 132505178595533) (lf 115457138711704186634747998) (lf 950373881993625642))) (node (node (node (lf 900799099506311300) (lf 936839987327189004) (lf 900799099506311300) (lf 900799099506311300)) (lf 1548349) (lf 1810637) (lf 3424597)) (node (node (lf 3691241495) (lf 7674593222366639472676) (lf 3691241495) (lf 3691241495)) (lf 11953940561512800755716) (lf 1941613) (lf 113259898847256)) (node (node (lf 125355869642884) (lf 8781496949281563050026) (lf 125355869642884) (lf 125355869642884)) (lf 44535388921925) (lf 2007157) (lf 131954281152576)) (node (lf 12953428113) (lf 1990867) (lf 8657969217) (lf 1153044112770859068)))) (node (node (node (node (lf 1204357) (lf 7010510420318724866056) (lf 1204357) (lf 1204357)) (lf 101717107957927) (lf 1777863) (lf 3490079)) (node (node (lf 5301739535) (lf 1153024867290284044) (lf 5301739535) (lf 5301739535)) (lf 69823350956063) (lf 7315693605) (lf 3219847)) (node (node (lf 828746454143238280) (lf 9002857874867945439268) (lf 828746454143238280) (lf 828746454143238280)) (lf 13490512007) (lf 7584211023) (lf 112160789856286)) (node (node (lf 1333122668064718856) (lf 9445588750832151019576) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 61028331806735) (lf 17248755897) (lf 1153037512211431432))) (node (node (node (lf 13221568645) (lf 8560136001704948105224) (lf 13221568645) (lf 13221568645)) (lf 1515577) (lf 14564368537) (lf 3391803)) (node (node (lf 9346855575561) (lf 8707601871202370748430) (lf 9346855575561) (lf 9346855575561)) (lf 140200686117023) (lf 15638257863) (lf 9371630615761105649680)) (node (node (lf 12550660251) (lf 7231952430489609371686) (lf 12550660251) (lf 12550660251)) (lf 114912455614601) (lf 70926084202601) (lf 116561118134336)) (node (node (lf 59927477723179) (lf 8781587031169715273788) (lf 59927477723179) (lf 59927477723179)) (lf 1712209) (lf 16846250171) (lf 1044957720103157796))) (node (node (node (lf 1122313) (lf 1153002877057400844) (lf 1122313) (lf 1122313)) (lf 94905178124558541550600218) (lf 1728715) (lf 3391821)) (node (node (lf 12013707411) (lf 9445588727742406836238) (lf 12013707411) (lf 12013707411)) (lf 8657575993) (lf 7315742795) (lf 94568200896536)) (node (node (lf 999903581552459926) (lf 8707800042780114944038) (lf 999903581552459926) (lf 999903581552459926)) (lf 8560262142083443753096) (lf 141303419347177) (lf 139650191573046)) (node (node (lf 2886000655) (lf 9445795919713545322558) (lf 2886000655) (lf 2886000655)) (lf 132505178595473) (lf 115457101795695841518534718) (lf 1098994318964588586))) (node (node (node (lf 1138699) (lf 846770192460890124) (lf 1138699) (lf 1138699)) (lf 4362575917) (lf 1827023) (lf 3359067)) (node (node (lf 12282175639) (lf 9445480653445977653284) (lf 12282175639) (lf 12282175639)) (lf 112713432342661) (lf 7584194605) (lf 94568603549726)) (node (node (lf 3691307015) (lf 8781505956480817807402) (lf 3691307015) (lf 3691307015)) (lf 59928820162573) (lf 16443547861) (lf 131954818023496)) (node (lf 12886311056) (lf 102762974726248130400632852) (lf 17248952513) (lf 765686706262343688)))) (node (node (node (node (lf 80273610948740) (lf 9445480638052814864392) (lf 80273610948740) (lf 80273610948740)) (lf 105015777091735) (lf 2023635) (lf 3162411)) (node (node (lf 113809185431691) (lf 1153029265336860684) (lf 113809185431691) (lf 113809185431691)) (lf 4228341791) (lf 15906709733) (lf 3441021)) (node (node (lf 972878684850667656) (lf 8781505953182282924068) (lf 972878684850667656) (lf 972878684850667656)) (lf 1646665) (lf 140203907735759) (lf 131951999451166)) (node (node (lf 102815948431499) (lf 8560145037491505184828) (lf 102815948431499) (lf 102815948431499)) (lf 100949364644900102929432590) (lf 1153056760913395896) (lf 122608163454988))) (node (node (node (lf 2617319431) (lf 9445579717244617195528) (lf 2617319431) (lf 2617319431)) (lf 4362543129) (lf 1007709) (lf 3408193)) (node (node (lf 44531361898505) (lf 9445480641351349747726) (lf 44531361898505) (lf 44531361898505)) (lf 140200551833759) (lf 16040911015) (lf 100065222246416)) (node (node (lf 12617728148) (lf 9445561719338782097446) (lf 12617728148) (lf 12617728148)) (lf 114912455598217) (lf 62129722695761) (lf 139651667968076)) (node (node (lf 59926403915789) (lf 8781695117560772362300) (lf 59926403915789) (lf 59926403915789)) (lf 62127843434569) (lf 7852630077) (lf 1153044111160246308))) (node (node (node (lf 79791760533807327459983364) (lf 846766893925957644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105015911211163) (lf 1663131) (lf 3440975)) (node (node (lf 10268876947) (lf 7010609506107596963860) (lf 10268876947) (lf 10268876947)) (lf 17248559295) (lf 15906726091) (lf 100065759117336)) (node (node (lf 2080579601) (lf 8707664936990316838954) (lf 2080579601) (lf 2080579601)) (lf 12175328513094859710474) (lf 17248952553) (lf 131953878499386)) (node (node (lf 7449436175) (lf 9445795923012080205892) (lf 7449436175) (lf 7449436175)) (lf 132505178546321) (lf 9445881521099734106334) (lf 1004417078730031164))) (node (node (node (lf 11476787339) (lf 1062942977795899404) (lf 11476787339) (lf 11476787339)) (lf 12953559213) (lf 1892581) (lf 3228003)) (node (node (lf 12282224791) (lf 7674611236765148987428) (lf 12282224791) (lf 12282224791)) (lf 1026937276964864197) (lf 130307900154029) (lf 113260301500446)) (node (node (lf 126456052375686) (lf 9445795908718429044778) (lf 126456052375686) (lf 126456052375686)) (lf 130306155323595) (lf 2089207) (lf 131955086458956)) (node (lf 16107700368) (lf 9003002018649834406084) (lf 3293443) (lf 6936615357632695353352)))) (node (node (node (node (lf 4630585349) (lf 7674647250169005228040) (lf 4630585349) (lf 4630585349)) (lf 105015642841255) (lf 2023623) (lf 3457327)) (node (node (lf 113810124955787) (lf 1153049056546455564) (lf 113810124955787) (lf 113810124955787)) (lf 8523341879) (lf 16443613413) (lf 3383707)) (node (node (lf 3959644179) (lf 9445777891021384646692) (lf 3959644179) (lf 3959644179)) (lf 57729796874249) (lf 1080995317913796814) (lf 100067101294636)) (node (node (lf 128654404575370) (lf 9445588753031174275132) (lf 128654404575370) (lf 128654404575370)) (lf 131405666967695) (lf 1040507) (lf 140752454680588))) (node (node (node (lf 11208302727) (lf 9445615746041636225032) (lf 11208302727) (lf 11208302727)) (lf 12953526425) (lf 1827037) (lf 3547567)) (node (node (lf 5435957261) (lf 9445561706144642564110) (lf 5435957261) (lf 5435957261)) (lf 1144019871287689374) (lf 7584161865) (lf 7527172381168909221904)) (node (node (lf 120958896783508) (lf 8560136018197622521894) (lf 120958896783508) (lf 120958896783508)) (lf 128107668971721) (lf 13577380161132323209296) (lf 2080894)) (node (node (lf 15906218155) (lf 9003074060844199149628) (lf 15906218155) (lf 15906218155)) (lf 62127843418129) (lf 14020102023849020457020) (lf 950360687853895722))) (node (node (node (lf 84122371432581) (lf 1062939679260966924) (lf 84122371432581) (lf 84122371432581)) (lf 9224227824150620029082) (lf 761941) (lf 3211601)) (node (node (lf 14295408773) (lf 6789149506826970382372) (lf 14295408773) (lf 14295408773)) (lf 1153027620231151800) (lf 16040943787) (lf 109961363914776)) (node (node (lf 1351717) (lf 7010609518202224869418) (lf 1351717) (lf 1351717)) (lf 15772278987) (lf 16443662515) (lf 112163071557696)) (node (lf 7449600015) (lf 1080978823360086160) (lf 9408965512754617893054) (lf 1062972120223285308))) (node (node (node (lf 909820593553129611) (lf 1062950674377408524) (lf 909820593553129611) (lf 909820593553129611)) (lf 4362592315) (lf 1990887) (lf 3375473)) (node (node (lf 3825410069) (lf 8560118002699601379364) (lf 3825410069) (lf 3825410069)) (lf 1026937276964839556) (lf 1080994218402152620) (lf 100066161770526)) (node (node (lf 7046750245) (lf 9445669812326908952626) (lf 7046750245) (lf 7046750245)) (lf 130306960629957) (lf 16577880247) (lf 139652204838996)) (node (lf 133053390700723) (lf 729159) (lf 3195149) (lf 6789140484234552836104))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9445471630853560107016) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 65424767508519) (lf 974871) (lf 3375377)) (node (node (lf 9887797121270329483268) (lf 1044938474622779404) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823350956087) (lf 7047258181) (lf 3252619)) (node (node (lf 101715094446217) (lf 8560136017098110894116) (lf 101715094446217) (lf 101715094446217)) (lf 5302181895) (lf 1957999) (lf 9371810767442782191646)) (node (node (lf 7046897701) (lf 8781496956978144444472) (lf 7046897701) (lf 7046897701)) (lf 1062970472097464516) (lf 16443580601) (lf 950362884595482632))) (node (node (node (lf 4630814725) (lf 7010609499510527197192) (lf 4630814725) (lf 4630814725)) (lf 9076626847213796245654) (lf 5973385241) (lf 3473719)) (node (node (lf 927828394321764486) (lf 6936714440123032567822) (lf 927828394321764486) (lf 927828394321764486)) (lf 140200686117051) (lf 15369543845) (lf 3539327)) (node (node (lf 1532059) (lf 7010528451209908797478) (lf 1532059) (lf 1532059)) (lf 128106595147973) (lf 62129856946281) (lf 113262180548666)) (node (node (lf 24741897609229) (lf 9445615774628938547260) (lf 24741897609229) (lf 24741897609229)) (lf 8781650092566125297806) (lf 17114816747) (lf 950352990869733412))) (node (node (node (lf 11208417415) (lf 738668406630367244) (lf 11208417415) (lf 11208417415)) (lf 33539064487979) (lf 1827019) (lf 3408201)) (node (node (lf 14026940553) (lf 8707709957593427836942) (lf 14026940553) (lf 14026940553)) (lf 70922862583869) (lf 16175145161) (lf 131951059927056)) (node (node (lf 105014032031887) (lf 8707718977986822127654) (lf 105014032031887) (lf 105014032031887)) (lf 8560226109437932765320) (lf 16175194345) (lf 112162400469046)) (node (node (lf 130304812884133) (lf 9445669818923978719294) (lf 130304812884133) (lf 130304812884133)) (lf 114912858316945) (lf 115457138711704186634616894) (lf 1044951123436044330))) (node (node (node (lf 900803497552822404) (lf 1044926379994693644) (lf 900803497552822404) (lf 900803497552822404)) (lf 35738222026797) (lf 778319) (lf 3473749)) (node (node (lf 10268893331) (lf 8560036937906308562980) (lf 10268893331) (lf 10268893331)) (lf 11953940565911115702276) (lf 7315742797) (lf 116558433779736)) (node (node (lf 15302172804) (lf 9445579735936314867754) (lf 15302172804) (lf 15302172804)) (lf 42336231399437) (lf 7852679253) (lf 139650862661696)) (node (lf 16174817453) (lf 1728659) (lf 17249067249) (lf 1153049062116687976)))) (node (node (node (node (lf 1138823) (lf 8560036922513145774088) (lf 1138823) (lf 1138823)) (lf 101717107957911) (lf 2023641) (lf 3227941)) (node (node (lf 5301854223) (lf 1062953972912341004) (lf 5301854223) (lf 5301854223)) (lf 4228341815) (lf 7852564549) (lf 3375485)) (node (node (lf 972861642219094152) (lf 9445579732637779984420) (lf 972861642219094152) (lf 972861642219094152)) (lf 15503843527) (lf 8523735119) (lf 113260301500446)) (node (node (lf 1400875) (lf 9445777902016500924472) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465414) (lf 15638143161) (lf 1153044109281198088))) (node (node (node (lf 11074183301) (lf 8707709954294892953608) (lf 11074183301) (lf 11074183301)) (lf 4362543159) (lf 1777865) (lf 3473723)) (node (node (lf 1140973581) (lf 9445471634152094990350) (lf 1140973581) (lf 1140973581)) (lf 105015911309471) (lf 15638257831) (lf 86871082516496)) (node (node (lf 12550627475) (lf 8560118003799113007142) (lf 12550627475) (lf 12550627475)) (lf 128106595147913) (lf 62129856913489) (lf 1572928)) (node (node (lf 59926403964941) (lf 9002947960054632546364) (lf 59926403964941) (lf 59926403964941)) (lf 44535523156041) (lf 8658002029) (lf 1062965521542905892))) (node (node (node (lf 1677860873) (lf 747687700647411724) (lf 1677860873) (lf 1677860873)) (lf 105016045559987) (lf 2056403) (lf 3457357)) (node (node (lf 12013723795) (lf 9445795893325266255886) (lf 12013723795) (lf 12013723795)) (lf 11806492703664705601592) (lf 7315742763) (lf 102264782405656)) (node (node (lf 999903581552459918) (lf 8707908129171172032550) (lf 999903581552459918) (lf 999903581552459918)) (lf 1663051) (lf 16175177961) (lf 105565599039546)) (node (node (lf 7449436199) (lf 9445804926912800079934) (lf 7449436199) (lf 7449436199)) (lf 132505178579145) (lf 141304358887615) (lf 1153037514493132842))) (node (node (node (lf 1006739467) (lf 855777391849848844) (lf 1006739467) (lf 1006739467)) (lf 106115557187757) (lf 2089183) (lf 3391835)) (node (node (lf 10671546515) (lf 6789167521225479897124) (lf 10671546515) (lf 10671546515)) (lf 117111478853765) (lf 7315497005) (lf 100066161770526)) (node (node (lf 12215181446) (lf 9445588743135569625130) (lf 12215181446) (lf 12215181446)) (lf 59928551661581) (lf 134706416615636) (lf 139651399532616)) (node (lf 16107700396) (lf 119311307415701) (lf 141304291786944) (lf 846751500762972168)))) (node (node (node (node (lf 1089541) (lf 6936741458422261956616) (lf 1089541) (lf 1089541)) (lf 135802505339063) (lf 1728663) (lf 3457325)) (node (node (lf 87420906365063) (lf 1062963868517138444) (lf 87420906365063) (lf 87420906365063)) (lf 8523341883) (lf 16443580645) (lf 3473789)) (node (node (lf 972878684850651272) (lf 9445588739837034741796) (lf 972878684850651272) (lf 972878684850651272)) (lf 57729796874309) (lf 140203773485263) (lf 139648580960286)) (node (node (lf 129205167022219) (lf 8707718990081450033212) (lf 129205167022219) (lf 129205167022219)) (lf 100949364644899552838074382) (lf 1108019664322756792) (lf 129756532932620))) (node (node (node (lf 2617368583) (lf 8560145008904202862600) (lf 2617368583) (lf 2617368583)) (lf 106115288719513) (lf 1007691) (lf 3440961)) (node (node (lf 5435957263) (lf 6936741461720796839950) (lf 5435957263) (lf 5435957263)) (lf 864796144299327646) (lf 16577781927) (lf 102264245534736)) (node (node (lf 14765211796) (lf 7010609516003201613862) (lf 14765211796) (lf 14765211796)) (lf 128107668906181) (lf 70926084186193) (lf 1687630)) (node (node (lf 59927477723149) (lf 9003056046445689634876) (lf 59927477723149) (lf 59927477723149)) (lf 44535523123217) (lf 14020102023849557459036) (lf 950352991003951142))) (node (node (node (lf 84122371432583) (lf 855774093314916364) (lf 84122371432583) (lf 84122371432583)) (lf 138001528610987) (lf 2056347) (lf 3457359)) (node (node (lf 10268876933) (lf 8707709960891962720276) (lf 10268876933) (lf 10268876933)) (lf 12953559225) (lf 15906726059) (lf 102264782405656)) (node (node (lf 4362330137) (lf 6936804527508742930474) (lf 4362330137) (lf 4362330137)) (lf 13893214411) (lf 16175145169) (lf 139650460008506)) (node (node (lf 4228177935) (lf 9445795929609149972560) (lf 4228177935) (lf 4228177935)) (lf 1080978823360118984) (lf 9445881521099733975230) (lf 1044951124644003900))) (node (node (node (lf 13624270987) (lf 1153014971685486604) (lf 13624270987) (lf 13624270987)) (lf 105565801365676) (lf 1925349) (lf 3309923)) (node (node (lf 12282159239) (lf 8707628904894762926116) (lf 12282159239) (lf 12282159239)) (lf 954875284611965060) (lf 132507057627309) (lf 1294366)) (node (node (lf 126456052375686) (lf 9445804915917683802154) (lf 126456052375686) (lf 126456052375686)) (lf 130305886871749) (lf 2023655) (lf 139651667968076)) (node (lf 63225878470707) (lf 8117540287063797563540) (lf 3514795) (lf 7674512142180183867400)))) (node (node (node (node (lf 1409392645) (lf 6936804508817045258248) (lf 1409392645) (lf 1409392645)) (lf 105015642742935) (lf 1630359) (lf 3506479)) (node (node (lf 113810124955783) (lf 1071986461069115404) (lf 113810124955783) (lf 113810124955783)) (lf 69823216672799) (lf 15906676933) (lf 3408255)) (node (node (lf 3959644171) (lf 8781713118765142343716) (lf 3959644171) (lf 3959644171)) (lf 99135754527527676485877828) (lf 1144046262788374734) (lf 105564659515436)) (node (node (lf 1053944578930204810) (lf 7674728343549600366652) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 131405532717199) (lf 1007723) (lf 950352989393338382))) (node (node (node (lf 13355786375) (lf 8707800026287440527368) (lf 13355786375) (lf 13355786375)) (lf 105565532897432) (lf 1810643) (lf 3195205)) (node (node (lf 10035389073414974177288) (lf 7010609502809062080526) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1144019871287656606) (lf 16175145191) (lf 109960827043856)) (node (node (lf 14765490324) (lf 8707709970787567370278) (lf 14765490324) (lf 14765490324)) (lf 119311039013001) (lf 13577380161132188991568) (lf 7084387493895012302902)) (node (node (lf 130303739125925) (lf 9445795918614033694780) (lf 130303739125925) (lf 130303739125925)) (lf 62127843385361) (lf 14020102020550485573692) (lf 950362886877184042))) (node (node (node (lf 110511187370117) (lf 1153011673150554124) (lf 110511187370117) (lf 110511187370117)) (lf 9224227824150619963546) (lf 761933) (lf 3244369)) (node (node (lf 954846693886673028) (lf 6936723459416915230756) (lf 954846693886673028) (lf 954846693886673028)) (lf 1613893) (lf 16846250155) (lf 112160387203096)) (node (node (lf 1315106069726666756) (lf 7674692304856976687146) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 13893197963) (lf 16577880243) (lf 8855355995265201438784)) (node (lf 1360121175145234446) (lf 1080978823225868432) (lf 2105473) (lf 1071979319478042684))) (node (node (node (lf 9887652990688889487364) (lf 1153022668266995724) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 35738356244511) (lf 1990891) (lf 3408241)) (node (node (lf 3825410057) (lf 8707691955289546227748) (lf 3825410057) (lf 3825410057)) (lf 1630279) (lf 8855504637150434525356) (lf 7084387480700872769566)) (node (node (lf 3825524745) (lf 7231970454783723536440) (lf 3825524745) (lf 3825524745)) (lf 8707854109071898132676) (lf 17114783975) (lf 139654083887216)) (node (lf 133053122240658) (lf 974937) (lf 3244301) (lf 6936714436824497684488))))) (node (node (node (node (node (lf 1106053) (lf 6789149491433807593480) (lf 1106053) (lf 1106053)) (lf 93696104730989123407757334) (lf 103367511432038938879508502) (lf 3359007)) (node (node (lf 1171471) (lf 1062952873400696844) (lf 1171471) (lf 1171471)) (lf 4362592287) (lf 7047258149) (lf 3449251)) (node (node (lf 119307280490633) (lf 8707709969688055742500) (lf 119307280490633) (lf 119307280490633)) (lf 13893181639) (lf 69826572574799) (lf 109961766567966)) (node (node (lf 7046733833) (lf 9445579743632896262200) (lf 7046733833) (lf 7046733833)) (lf 1062970472298815684) (lf 16443449529) (lf 1004406080123928584))) (node (node (node (lf 10000343173) (lf 7231970428395444469768) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651826838) (lf 14564368585) (lf 3522871)) (node (node (lf 927828394254614662) (lf 7010501416418004992014) (lf 927828394254614662) (lf 927828394254614662)) (lf 106115691372703) (lf 16040927463) (lf 6715299469142098378768)) (node (node (lf 10671579283) (lf 8560054953404329705510) (lf 10671579283) (lf 10671579283)) (lf 110514274869385) (lf 70926084202605) (lf 116560715481146)) (node (node (lf 59926403964965) (lf 8560226102284798001212) (lf 59926403964965) (lf 59926403964965)) (lf 8781650092566125265038) (lf 17114816699) (lf 950362886474530852))) (node (node (node (lf 13356032135) (lf 846754799297871884) (lf 13356032135) (lf 13356032135)) (lf 34638576115755) (lf 2056415) (lf 3424585)) (node (node (lf 114358941237384) (lf 8781496933888400261134) (lf 114358941237384) (lf 114358941237384)) (lf 4362575929) (lf 1080992019110461640) (lf 139647641436176)) (node (node (lf 105014031999119) (lf 9445588740936546369574) (lf 105014031999119) (lf 105014031999119)) (lf 8560262138234951729288) (lf 17248952559) (lf 116560447045686)) (node (node (lf 1062952877763674276) (lf 9445777905315035807806) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 132505178595529) (lf 115457138711704186097745982) (lf 1062965521945559082))) (node (node (node (lf 900803498022609030) (lf 1062940778772611084) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362575931) (lf 1040479) (lf 3490133)) (node (node (lf 10671562903) (lf 8707610890496253411364) (lf 10671562903) (lf 10671562903)) (lf 117111747322053) (lf 7584194661) (lf 131951596797976)) (node (node (lf 125355869642884) (lf 7674701312056231444522) (lf 125355869642884) (lf 125355869642884)) (lf 59928820162629) (lf 7852564565) (lf 112163608428616)) (node (lf 16174653585) (lf 64327135043605) (lf 17249067201) (lf 1153049062921994344)))) (node (node (node (node (lf 1204359) (lf 8707610875103090622472) (lf 1204359) (lf 1204359)) (lf 135802102669491) (lf 1777815) (lf 3309861)) (node (node (lf 81605370651179753903570950) (lf 1071961172301299724) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 34638576148511) (lf 7852564517) (lf 3391869)) (node (node (lf 972878684850667668) (lf 8560145024297365651492) (lf 972878684850667668) (lf 972878684850667668)) (lf 13893165191) (lf 140203907735787) (lf 8855364983772758523934)) (node (node (lf 3959791659) (lf 7231979464182001549372) (lf 3959791659) (lf 3959791659)) (lf 100948774286038799349235726) (lf 1153056760913527000) (lf 122606552645644))) (node (node (node (lf 13221666949) (lf 8781496930589865377800) (lf 13221666949) (lf 13221666949)) (lf 35737953558553) (lf 14564270233) (lf 3350935)) (node (node (lf 44531361898509) (lf 6936723447322287325198) (lf 44531361898509) (lf 44531361898509)) (lf 140200551866551) (lf 16577847527) (lf 113259361976336)) (node (node (lf 12550627467) (lf 8707691956389057855526) (lf 12550627467) (lf 12550627467)) (lf 119311039013061) (lf 70926084202577) (lf 1638472)) (node (node (lf 33538124849165) (lf 9445669817824467091516) (lf 33538124849165) (lf 33538124849165)) (lf 62127843434573) (lf 8658001981) (lf 1062972118612672548))) (node (node (node (lf 4899086345) (lf 765702099425329164) (lf 4899086345) (lf 4899086345)) (lf 105015911276715) (lf 1728667) (lf 3359055)) (node (node (lf 1220629) (lf 9445471637450629873684) (lf 1220629) (lf 1220629)) (lf 12953575613) (lf 16040960235) (lf 1245208)) (node (node (lf 999903581552427150) (lf 9445777892120896274470) (lf 999903581552427150) (lf 999903581552427150)) (lf 5302231115) (lf 17248952557) (lf 112162668904506)) (node (node (lf 4228210703) (lf 9445831948510564352062) (lf 4228210703) (lf 4228210703)) (lf 114912724066449) (lf 140204578889919) (lf 1153044111562899498))) (node (node (node (lf 2885787659) (lf 936842186350477324) (lf 2885787659) (lf 2885787659)) (lf 12953559227) (lf 1826975) (lf 3318163)) (node (node (lf 12282159251) (lf 6936741473815424745508) (lf 12282159251) (lf 12282159251)) (lf 125908377247941) (lf 110016382146554406048989228) (lf 102265185058846)) (node (node (lf 15436529831) (lf 9445669807928862441514) (lf 15436529831) (lf 15436529831)) (lf 100344827939109294114947140) (lf 8523800631) (lf 113263388508236)) (node (lf 16107536528) (lf 134704738771093) (lf 3187075) (lf 936823494652559368)))) (node (node (node (node (lf 872488965) (lf 7010528434717234380808) (lf 872488965) (lf 872488965)) (lf 101717107859607) (lf 1827015) (lf 3359023)) (node (node (lf 113809185431687) (lf 1153035862406725644) (lf 113809185431687) (lf 113809185431687)) (lf 69823216705567) (lf 15638241477) (lf 3506557)) (node (node (lf 1269787) (lf 8707800041680603316260) (lf 1269787) (lf 1269787)) (lf 44535120437257) (lf 140203773452495) (lf 112161729380396)) (node (node (lf 102266125508746) (lf 8781505966376422457404) (lf 102266125508746) (lf 102266125508746)) (lf 131405666967755) (lf 1153056760108089528) (lf 129757338238988))) (node (node (node (lf 9597689991) (lf 9445588724443871952904) (lf 9597689991) (lf 9597689991)) (lf 12953526455) (lf 614427) (lf 3473729)) (node (node (lf 1140957193) (lf 7010528438015769264142) (lf 1140957193) (lf 1140957193)) (lf 1144019871287689398) (lf 15503777959) (lf 7379562399781945344016)) (node (node (lf 120958896783508) (lf 7231970444888118886438) (lf 120958896783508) (lf 120958896783508)) (lf 119310502109321) (lf 70926084153425) (lf 1736788)) (node (node (lf 11068532865973856010252) (lf 9445777904215524180028) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 62127843434513) (lf 14020102023849557459004) (lf 950362886608748582))) (node (node (node (lf 110510650499207) (lf 936838887815544844) (lf 110510650499207) (lf 110510650499207)) (lf 7010609527555859234970) (lf 9224371956932425629850) (lf 3490127)) (node (node (lf 14295441557) (lf 9445579723841686962196) (lf 14295441557) (lf 14295441557)) (lf 17248559293) (lf 16846282987) (lf 105563317338136)) (node (node (lf 4362330129) (lf 7010591503803715354666) (lf 4362330129) (lf 4362330129)) (lf 15772262603) (lf 17248952529) (lf 7600959383852160712768)) (node (node (lf 7449600039) (lf 9445795942803289505896) (lf 7449600039) (lf 7449600039)) (lf 941365585509941392) (lf 9445881521099197104318) (lf 1044957721713770556))) (node (node (node (lf 11476885643) (lf 846777889042399244) (lf 11476885643) (lf 11476885643)) (lf 1564735) (lf 1990885) (lf 3244397)) (node (node (lf 6715326495144419672198) (lf 9445498667844487168036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1026932878649892996) (lf 130307497500845) (lf 6863008537417445982238)) (node (node (lf 3825524773) (lf 8707709977384637136946) (lf 3825524773) (lf 3825524773)) (lf 121510062301381) (lf 2023607) (lf 131955220676686)) (node (lf 133603213631667) (lf 9003002018649834406036) (lf 3211529) (lf 6125057697579801018376)))) (node (node (node (node (lf 2483134469) (lf 8560117987306438590472) (lf 2483134469) (lf 2483134469)) (lf 7010591510958326464662) (lf 2023575) (lf 3522863)) (node (node (lf 711647915559436422) (lf 1153051255569743884) (lf 711647915559436422) (lf 711647915559436422)) (lf 8523341855) (lf 15906676901) (lf 3441023)) (node (node (lf 1302683) (lf 9445795905419894161444) (lf 1302683) (lf 1302683)) (lf 99135754527527676485877768) (lf 1144046262788341966) (lf 131952938975276)) (node (node (lf 128655344099466) (lf 8560172059089269456956) (lf 128655344099466) (lf 128655344099466)) (lf 131405532684431) (lf 1007675) (lf 950362884998135822))) (node (node (node (lf 10134610055) (lf 9002947931467330224136) (lf 10134610055) (lf 10134610055)) (lf 1531963) (lf 1810635) (lf 3227973)) (node (node (lf 9731956873) (lf 7231970431693979353102) (lf 9731956873) (lf 9731956873)) (lf 1144019321196298398) (lf 15638257865) (lf 7600977371862391160848)) (node (node (lf 1302559) (lf 8781496947082539794470) (lf 1302559) (lf 1302559)) (lf 128107132035209) (lf 132507192107241) (lf 102266795671606)) (node (node (lf 12684992677) (lf 9445804925813288452156) (lf 12684992677) (lf 12684992677)) (lf 101553901283135817486237712) (lf 2089087) (lf 950363986388828202))) (node (node (node (lf 110511187435657) (lf 828753594659684364) (lf 110511187435657) (lf 110511187435657)) (lf 9224218816401005428890) (lf 14832804045) (lf 3375445)) (node (node (lf 1237015) (lf 7010510435711887654948) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 15772246187) (lf 8855355973274968883224)) (node (node (lf 11544076420) (lf 8560136020396645777450) (lf 11544076420) (lf 11544076420)) (lf 1053955576194228362) (lf 16846315699) (lf 113262583201856)) (node (lf 1360147564766511118) (lf 696403) (lf 8658083953) (lf 1153024867290472508))) (node (node (node (lf 9887797105876965343236) (lf 855787287454646284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 69823350956091) (lf 133056612319460) (lf 3457393)) (node (node (lf 84122774184073) (lf 9445561718239270469668) (lf 84122774184073) (lf 84122774184073)) (lf 5302198343) (lf 1080994218401956012) (lf 102265185058846)) (node (node (lf 7046897703) (lf 7674692312553558081592) (lf 7046897703) (lf 7046897703)) (lf 990906280989769924) (lf 17114783927) (lf 1004392885984198664)) (node (lf 133053390676114) (lf 729111) (lf 3293453) (lf 7010501413119470108680))))) (node (node (node (node (node (lf 1138821) (lf 6936723444023752441864) (lf 1138821) (lf 1138821)) (lf 105015777091763) (lf 1777875) (lf 3408159)) (node (node (lf 2080514063) (lf 1071960072789655564) (lf 2080514063) (lf 2080514063)) (lf 8523358271) (lf 7315693637) (lf 3187075)) (node (node (lf 119309428007061) (lf 8781496945983028166692) (lf 119309428007061) (lf 119309428007061)) (lf 15503794375) (lf 8523751535) (lf 9371846796239801221150)) (node (node (lf 7046897673) (lf 8707718987882426777656) (lf 7046897673) (lf 7046897673)) (lf 1695823) (lf 17248886969) (lf 1044957718224109576))) (node (node (node (lf 11074084997) (lf 7674692286165279014920) (lf 11074084997) (lf 11074084997)) (lf 9076653868811560468630) (lf 1777877) (lf 3359035)) (node (node (lf 1187857) (lf 8560027918612425900046) (lf 1187857) (lf 1187857)) (lf 140200686117047) (lf 16577798375) (lf 83572547584016)) (node (node (lf 10671579275) (lf 6936804525309719674918) (lf 10671579275) (lf 10671579275)) (lf 128107132035271) (lf 62129856946257) (lf 1523770)) (node (node (lf 33538124898317) (lf 8707800054874742849596) (lf 33538124898317) (lf 33538124898317)) (lf 8781650092016033906830) (lf 16846315707) (lf 1004406082002976804))) (node (node (node (lf 7305658333200028598407) (lf 1062927584632881164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 94905178124558541550665754) (lf 1826971) (lf 3244363)) (node (node (lf 10134659219) (lf 9445579720543152078862) (lf 10134659219) (lf 10134659219)) (lf 8657575997) (lf 7449976939) (lf 86871619387416)) (node (node (lf 999886538786652302) (lf 7674728331454972461094) (lf 999886538786652302) (lf 999886538786652302)) (lf 8560262142083443769480) (lf 16175194321) (lf 131953610063926)) (node (node (lf 4228210727) (lf 9003074061943710777406) (lf 4228210727) (lf 4228210727)) (lf 114912858284177) (lf 115457138711701987074490430) (lf 1071972721200316458))) (node (node (node (lf 900803498022609028) (lf 828755793682972684) (lf 900803498022609028) (lf 900803498022609028)) (lf 4094124077) (lf 778271) (lf 3424599)) (node (node (lf 10268893319) (lf 8781397866791225835556) (lf 10268893319) (lf 10268893319)) (lf 125907840344261) (lf 7584194637) (lf 139648178307096)) (node (node (lf 450599) (lf 8707718980185845383210) (lf 450599) (lf 450599)) (lf 44535388872717) (lf 16443662549) (lf 113263120072776)) (node (lf 16174817425) (lf 102762089264516544363790356) (lf 141304358904001) (lf 738665108095467528)))) (node (node (node (node (lf 1204363) (lf 8781397851398063046664) (lf 1204363) (lf 1204363)) (lf 105015777091751) (lf 1728711) (lf 3424553)) (node (node (lf 87420906365067) (lf 1153025966801928204) (lf 87420906365067) (lf 87420906365067)) (lf 69823216705591) (lf 6778560549) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 8707718976887310499876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1035941177416278150) (lf 132507192058063) (lf 116558836432926)) (node (node (lf 10994736881380184383498) (lf 7674701321951836094524) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 100949364644900102929465358) (lf 1153056760913526968) (lf 116009885581324))) (node (node (node (lf 13221798021) (lf 9002857859474782650376) (lf 13221798021) (lf 13221798021)) (lf 3825655833) (lf 1777817) (lf 3375425)) (node (node (lf 1140973577) (lf 8707610878401625505806) (lf 1140973577) (lf 1140973577)) (lf 140200551866527) (lf 16040911047) (lf 1179664)) (node (node (lf 12684845205) (lf 8781478932684030279718) (lf 12684845205) (lf 12684845205)) (lf 128107132035269) (lf 70926084186217) (lf 1671244)) (node (node (lf 59927477723173) (lf 8707908141265799938108) (lf 59927477723173) (lf 59927477723173)) (lf 44535523155985) (lf 8657936445) (lf 1153037514090479652))) (node (node (node (lf 4899151881) (lf 828752495148040204) (lf 4899151881) (lf 4899151881)) (lf 105015911276699) (lf 2056395) (lf 3408207)) (node (node (lf 46730922074117) (lf 9445498659048394145812) (lf 46730922074117) (lf 46730922074117)) (lf 12953575609) (lf 16846266603) (lf 7527091320773662916632)) (node (node (lf 8191210140077751713934) (lf 8781713119864653971494) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7181295691) (lf 16175177937) (lf 113262180548666)) (node (node (lf 7449600043) (lf 9445669822222513602628) (lf 7449600043) (lf 7449600043)) (lf 132505178579089) (lf 140204578824383) (lf 950373883201585212))) (node (node (node (lf 2885804043) (lf 1044928579017981964) (lf 2885804043) (lf 2885804043)) (lf 12685107373) (lf 1594336947366314084) (lf 3514795)) (node (node (lf 10671546503) (lf 7010528450110397169700) (lf 10671546503) (lf 10671546503)) (lf 117111747289221) (lf 132507057873101) (lf 112160789856286)) (node (node (lf 15436406918) (lf 9445777894319919530026) (lf 15436406918) (lf 15436406918)) (lf 114912724082885) (lf 2023667) (lf 116561923440716)) (node (lf 131954281644176) (lf 134704470204565) (lf 3252619) (lf 1152996279987568648)))) (node (node (node (node (lf 2483101701) (lf 7674611221371986198536) (lf 2483101701) (lf 2483101701)) (lf 135802102669479) (lf 2023647) (lf 3440943)) (node (node (lf 113810124972175) (lf 1062977062656868364) (lf 113810124972175) (lf 113810124972175)) (lf 4228309023) (lf 15638241445) (lf 3359103)) (node (node (lf 3959676955) (lf 8707908128071660404772) (lf 3959676955) (lf 3959676955)) (lf 57729259970569) (lf 1144046262788374758) (lf 1409068)) (node (node (lf 128655344107691) (lf 9002866895261339729980) (lf 128655344107691) (lf 128655344107691)) (lf 131405666967751) (lf 1153055660596461752) (lf 140751649374220))) (node (node (node (lf 10134560903) (lf 7674728314962298044424) (lf 10134560903) (lf 10134560903)) (lf 12416639129) (lf 104576584825608356753915930) (lf 3522881)) (node (node (lf 44531361882121) (lf 6936804512115580141582) (lf 44531361882121) (lf 44531361882121)) (lf 9371810785588751548574) (lf 1908841) (lf 105562780467216)) (node (node (lf 14765490330) (lf 7674692302657953431590) (lf 14765490330) (lf 14765490330)) (lf 128106595131529) (lf 13577380161132323242064) (lf 1966192)) (node (node (lf 11611234469) (lf 8781713131959281877052) (lf 11611234469) (lf 11611234469)) (lf 62127843418185) (lf 14020102023849557327932) (lf 1044957720237375526))) (node (node (node (lf 110511187370119) (lf 1044925280483049484) (lf 110511187370119) (lf 110511187370119)) (lf 9224227824150620029098) (lf 6241820749) (lf 3539279)) (node (node (lf 117108257235077) (lf 6272640672762163413028) (lf 117108257235077) (lf 117108257235077)) (lf 17248559289) (lf 16040943819) (lf 7822320290746845429784)) (node (node (lf 4362280977) (lf 9445561721537805353002) (lf 4362280977) (lf 4362280977)) (lf 13758980235) (lf 9445818464107210014928) (lf 109964048269376)) (node (node (lf 7449403407) (lf 9445804952201567518828) (lf 7449403407) (lf 7449403407)) (lf 1080978823360118928) (lf 9445881518900173848766) (lf 1062965523153518652))) (node (node (node (lf 13624500363) (lf 1044936275599491084) (lf 13624500363) (lf 13624500363)) (lf 35738356244535) (lf 1925351) (lf 3309933)) (node (node (lf 1677893641) (lf 6936804524210208047140) (lf 1677893641) (lf 1677893641)) (lf 1026937276696404100) (lf 1080994218402152652) (lf 7084369466302363254814)) (node (node (lf 2617548809) (lf 8707718984583891894322) (lf 2617548809) (lf 2617548809)) (lf 130306155323589) (lf 17114783987) (lf 139651802185806)) (node (lf 102266796662930) (lf 9003002017000365523092) (lf 3178765) (lf 6272631650169745866760)))) (node (node (node (node (lf 4630618117) (lf 8707691939896383438856) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651925158) (lf 9076798002143725928598) (lf 3359031)) (node (node (lf 927820697673220230) (lf 1153055653616320524) (lf 927820697673220230) (lf 927820697673220230)) (lf 106115691405495) (lf 16443547845) (lf 3473791)) (node (node (lf 1269907) (lf 6789167522324991524902) (lf 1269907) (lf 1269907)) (lf 99135754527527676485861384) (lf 1144045712696983758) (lf 102266795671606)) (node (node (lf 1417261) (lf 8707746011679214305340) (lf 1417261) (lf 1417261)) (lf 8781650092566125297862) (lf 8523833403) (lf 950352989795991572))) (node (node (node (lf 11208351879) (lf 9445777875628221857800) (lf 11208351879) (lf 11208351879)) (lf 34638710399027) (lf 2056413) (lf 3293509)) (node (node (lf 114908697059465) (lf 7674692289463813898254) (lf 114908697059465) (lf 114908697059465)) (lf 1581121) (lf 16175145189) (lf 112159850332176)) (node (node (lf 4228112399) (lf 9445579733737291612198) (lf 4228112399) (lf 4228112399)) (lf 8560262142083443769540) (lf 16175194349) (lf 105565330604086)) (node (node (lf 15906218149) (lf 9445831947411052724284) (lf 15906218149) (lf 15906218149)) (lf 114912858317001) (lf 70927023726655) (lf 950367284923760682))) (node (node (node (lf 684626317392527492) (lf 846767993437601804) (lf 684626317392527492) (lf 684626317392527492)) (lf 9224227823600260169882) (lf 1810645) (lf 3391829)) (node (node (lf 3691192343) (lf 7231871364596804927524) (lf 3691192343) (lf 3691192343)) (lf 46734412128261) (lf 9224444023324234301610) (lf 9371864807339775852568)) (node (node (lf 15302230181) (lf 8707709972986590625834) (lf 15302230181) (lf 15302230181)) (lf 1679437) (lf 9224480056519836713138) (lf 116561118134336)) (node (lf 1360147564766478350) (lf 1745107) (lf 8658083905) (lf 1153037515701092412))) (node (node (node (lf 9887797121270329483274) (lf 882808885621522444) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4362592311) (lf 1876069) (lf 3482023)) (node (node (lf 101715094462613) (lf 7010609514903689986084) (lf 101715094462613) (lf 101715094462613)) (lf 6912811079) (lf 1067481769849749676) (lf 9371783745845017919518)) (node (node (lf 7046750217) (lf 8560136028093227171896) (lf 7046750217) (lf 7046750217)) (lf 1062963875027697860) (lf 16577781943) (lf 1004393985495842824)) (node (lf 1089973376620322962) (lf 974919) (lf 3326221) (lf 8560027915313891016712))))))
set_option maxRecDepth 524288 in
private def p18971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x582575c0110cbe038c085414f88da053a4eec46d13b92ba6183841e95cf11840994ae5801a036a571c35307012b86261858c829711b40a54adf88d603c415889dc95bb1074086462988d20c1420f46078c52181a543c46d150d2b6e332869495b3125c2624ad782ce24fa049c4e71375023e047809300211916342864495ab039402e810a95a7167c232828f0ada170a568c575046e165254ac46d060a0f1c54a4a6188da0ac453043e787ba0f9a18ec2fd0639186633f861903bd19b62ca84a9083d17c62b885908007000c33685f094c711ac5314aa1830e200a337c3051541199633786648c9b1a643264acf85322b1a566ca830cf10ff62c68a9914ed0fee1fe83fb0409299e1ef8a668cfb19fc33e4acb881a10742c84ac98ae612ec2c64a6d855e11ac53649e188da278231cc93b06d2217a30ec6390c392b1e0b38204958b0f144f24ac383be2b0634f8abf8cfe186210fc6430c61087610e841d043d2af606a80e90852043255dc43f08820962155c46d0555298e1568a6295730e640504ab780ba27aa55ac05900a60042559c46d023a051c500808f017e197c08546298d1e18a214dc5990535187e34c861e94ff117c53f4a8b951604222bdc5770af611f21fac3df07e918de31c863695631a7c329c67f0ca52abe23682af13c12a36232829d15190a9608e82a4955b12ac2624aab80a62aa64f68136954f0f241d24aa58aea1642551c46d05422782310c6850c4129ce2b9856f08f91a5e5398696954314441cf4a9f88d60aa42e9845302912a7623582a913b92a6e2d185a108f92a661f085a10abd2a5e23585a5055e176254ac09707412a4e23083c306a60df21f8c49109f1019e1ef83f080cb0194002806694ef12fc53b4689894a12443444a918b3a09942db4a8f885e0432546c5070b890a9623682a501e20522545c05300b227b253ac42f14e92a2608e8136940303bc5004a87824e023c0a346258c721892542c42b09861652541c6990d2d0a0e232856d0506170a540c12908da278412c80eb01e207ea53fc0d502690a6e232856d0536170a537c23b0b291a362b6828314dd197e06980d10021190e347868c863f0c7c32f868f0c8529e6217823914f11986342866085570aac07889e094df11942cc85df14de170c53ec68d0d1e1a6a53dc5a50ae211ac2f282a30ba529e6072810c94ef15c423584bb08fa168c28685d094eb03a408646098cde1822539c6990c5d29c6074857d044129be2ef85990b6d29b607289e094d7109c2c84a69884a117c1f94a6788ba0b941f94a6589b2145a531c5a514c315f42e94171896a05c252fca5f042e290620f84b51481297e0b685978ae6165a52ec47714b700e40b74a5980ea115252bc42b083d2956269819694a711ec27c463b81d218ea528c2d504e5293e21785710b252936005816e949712ac0b64a49899a0712523c4ab142529162588a12849f00f420f41f7819207da0a1c24f02860aca521c4a50a2d2906022816e947f036c51ec45f026d28ee0388198947315640fd4a378aba07ea31fc66d0c7d28d626981989467124427b4485890a056a518c079145f10f409b4a2d859e07c2515c309002128a60368080944f00340fd41ff88ee11ec0b9800d03fd2896005800f02e611e40ff4a238a4213da510c425083d27ce24984c48d1314f42624171808a05c22cbc4b5083d163e01689f2825b163c2058596825704b409580108bf31a242fc4a1f88f6145a50ec49d09f105160a2809c85c7122c1f282e294370de41b984549433113c1c04a17892e058a50ac4a50989284e01f816e942305ac0b6800b08ee0672507c4a102bd28360648a0a8fdb00bc3f6439d80820e74257830e9413133c268845482c320f40b0838588e211cc1c2483d800a001c0b7883b88ee066241bc00702c9206601784a305e9205e01784a305ed1fce24b815e8027004c504438582de002c0cc437f870a10f41bf47ed8946058a341c2f9002211841ab83808c7b003418480db085a0d1a308c9ed027117f604086770bdf19b42fe43f588be0fd22f6c5fb031f1a0c31e40138fda06fc41d81bd104e06dc40b801302c612842d8883c802701b4265819f0012004c017802b106e1fcc243836b010217dc2fd85ed0bde184431e818f05c608f412183e5103220f4505c55903f928264f8883702ba057c01587f30fda004c003847308fe1274250883b107a0dac1f282e30c7a17bc2fd8199102e281e03681ab010127c601789f08c171a0c305419b89ba01dc0cd46718bde19c4237450180e213640cc44fd89fa11cc28046058d321812051c45106f90286050800b0145281608f812303f9280e03b84549403024c4fe49ff8aaa07c24fec11d028d279623489e486470ccc191841e93f7136428c49f989b606624fbc25d13eb16a42d3847c8693049c0084343869210241a149f387de127c17c49f1894605924f7c4d709aa11524f6c11f024200424f5c42d022127a6347865e8cab139c3a345cd88d6107c2e684548be717cc32a49e788d20c141a983bf0741279618283a493c716942ea46598b4a15740fe451d89b2067228dc51d08ee146a31dc237085e0442089c1950332048c26d84dd08a90426089840d0211095e31d86890cb1095612b845304a92786094814893bf14ac29389ae93bb04740a449db805605924ecc0c903f5) (ReplayFast.packedGroup 6 0xd6c1d047918bc62cb22ddcba709ee133c2e845b388b216cc1f445b587722bda1f7c3ef05ed0a0e2ef8282886316d421885ba8f1b00140b747878f5a1e443c681af0f29157e2af847c8eff137c23e477d8efe1e843d4817f0ef91dfe3db877f02f21e1a3dbc177030a1eda3e6c03900bd1116223844508d611b45ee82588f331f340d1879897bf054c3644bdd841e0aea5edc20f14952f6624b8bd7804e05923d6c7ad036206b43ec4bd588ee13ea3d6c7a703661eb25e9cb7302b52f46258816c979f00fc0b544c7898e13b25e6c02500c12f2e255847c979300e40b54bc780722f16255816e97870c441e94b7396e601ea5e0c4b102dd2efe1f78ba2977b14845d34bbb89e211f25dcc0710a392ede234846d00e200fc0524bb5885e16525d9c42b085e018a07ac0fd01e917b600f82e10bda01f25d8c045007e0e825d7c4d3037228ea5d6c50b0b892eae20e85d10ba612c410d817297530eb41d88764974f133427b4ba5806e03f45cd450f8a1e0c2c1cf4ba3866e125401482f69743124424c858c969b167c5a640d78852016406b810a95e703545794b9f8052125419b82f4925706ec5ca481d83c6145a405c0d507e51ffe40588f911c605ec3ff480b903a05d40c0880a903b20740bb892a9737009403148f387421462478c8f11202068c44048f1834e068442a486d92b621b40d688f090e321c44798869034a2142479c1ab173521c644289050346257a42cc859034e06b4479485990e2068442c49259272238c0d08924973b22240d18962973706c44764b99831a1c9a5cbc4d9032d2e5624e815e8b5304a412c82550b52052a5c9c4730a312e4622f8066971f13a438ac4e70e292e3622f8b769717048c09b41f983f215742ad85d2971310fc220825a970f0d6c0084a67884a299a09dc45f01b204ea047c149011d2c6e12d8b1b04a928f64f68a3c811f023c1a4c149029a052c0778348826304c4220813a970b05443574b838252052a0a4c12501d605225c0c0eb154504d608e813496ff0e641eb4b7d869a0e3a57dc0ef15f52a7e205840d153d2c66220843f05522c645bdc2a90ba52de62ce84e70b712dde091826d02692dd6145818d12d5168e2d185d896e7182c2fd4b7189d616e207ac0c701e92b960028ae496df12840b24b6d8a0e272a5b5c29705160a6437f4b698dce1c4c0a886c496cf001c00780da895300b417c433986720c9c20f44a78952129c20f431f876e0c7a5b0c6e516c21c425b2c6d10df205443584b638dfa1b4c0a886b296c305443614b5f8d5e2d7637981510d992d6e16e83e696b3156c4ec4b578ab227625aac25913f20952351c00703311896230813685d7189435142e385d603641714aa5846a15d45aa4671846a2a92324c4210c910d463388350943b134c50e4b558bd22a125a9c4a515352d46252849308f92d361498b0e8c7f133423e45f18bca17c2237c46f0c7e0b8228ac57d0a2a2d32308c0070c212d3e2d282588c2311843084b4d854e2a6c2e94b4b8a2a144c23e44378b3a10da5a4c0e700c12d1e2d285d8968b0c141cf4b4381d204425a0c0e702152cfe1e78380967b15bc2af4b3b88a20e0259cc49f05ed2cde17e838a966b02540084b3388c22a4c1a98b3185ee126c1c044c9899210da597c5e30ae21652543c0e5150e280432f4b2d8ae21742595c1f50abd2ca62b68af8964f128c17c4b2581ca27f2591c41d02212c86261834695d7039c5754ab381ca2aca58fc2b102912c76329869f0b8d0c7e16e8457063e0f9a58dc55d13b116ce56d85b293df27bc34f409b813627f258cc41d02912c5e07889fc962b113c1c14b13855e2c462d285d28d3b1a7406f8404961f141c2e24b0d88321652585c02906fd2c2621985c08b5316a451d49ef8ca60e3a272c129029d0e6e27285b286bb27bc1cd835c960f0c141d04b0586ae0df2581c02905e52c0624c84f895ff0d5422a467f81e619fa324c2dd07ce0db4324866295fb0e4455885c48d0317cc3404afb81d6004257cc5990b852bde273853695eb127c17a4af388be04ca578c4b102e5000e001846e95df15f42e94acf892a0bd21c5c34d07152a9e01682f4951b0d4c1d04a778a0e0a642e34a518b322a3234cc5750b251a3e182833e8d0f03cc342c03b083d0bb617680668d07126424d858d08320cfa33fc0ed002119ce01686828c7b001431e466f8ada2b3a335c5e314ed19a61e2866e8ccf11a4553464b838229421c6c46307190fa61ee83e88b8711942e1414188ce05022e2c4650b89170623285c08b9311942e4439388c60e4a1c8c46307210e2e231838a871f118c1c746498cfe192a309c67f0c25101634284048c1f1a1430746478d1e191a320c68f0c9110de34c84368c4f1a6431346158d321852316c62d0c811806343860088df19cc23744378cd210da323c66b086d1016333840486a3191c1a840cb8ab2032c10581fa95db047456ac0e50291171e23285c695a310bc5684a75885a2b52534c23714e90b8e1ef8a68804300841714a0188da28024fec46d13f9278e23589e28abf0f842af43f787be0fda1f9c3df07e50e8623483a0874711a41d1439f88d20e7a1d2c46907490e9e23483a68bb311ac2ec45d188d617422eac46b0ba90536236814c828f11b40a3414988da05222e9c46b0ba5175e23585d6953315dc54c4161836e)) (q (ReplayFast.packedGroup 6 0xe431d49758b3a099c4ba4ccf859a0b541698988999b16645874aff94c2114c58f439387fe0e4a569caff08f927ae33585a10f21015e073805713d51a5e34b8ad2999712440964cc98ae2175a663c5cb0a351dfe1f0844908961dfa662c7610bba1d8a661c49505ed33061b2831505c132fe293838907792ba6074842d15d132f60de815e9977002c003806090e3040c09848598016001c02f41a990e221640d981a91099053e229814e997310b4515801100ae0d025a4c5dd0b6910a61388a88848b139c122410d821a2d2408440d788522fbc17780d6971b03545c64cb797ea1caa5f5cbeb0da932d6418831713450c1e1838344996710ac1ed435986b20e9a658c071033932be15781291622278c20e8501029d32b616989989957009c50b4ca99732329c1458922994f059c390491f924e247c0d3885c8c331a7c0b386188d03045c070828d02810f06230835307821a02652c0d302612c263268a831611328e1198abc9943059c0ef4c9f89a6133c12d4c9d885e164264dc03900c5326608e814a992f136c0cb4c9587be0f842b54c93823a09b409b4c918afa1762584c391071e0ffc5844c8f94c615f40ce84db0ba1323620d8146991716942e84c89841e05aa612c123147d0936126851c984300f4020841f020e109c5724be384722ed25adc239085e03a431d8a690aea2b443388a0d16572f1c11144dd89ba06622b4ca5b022113060798220897b130425e8a9a85db15a421382ec944b17845f1407388a201ca341c42b0d0515e62bc8b2a86e70dcc610412588422d6a075c12501d5086626e8c2483ff08641268a2503fe067251ec13b14792f8e22d8be2990f0d5426f45598ab215aa586c409161932162588a6499070bec1c94c81974600a417b849f0b2531fe27983cb070131f624c856a98f716642dc4c798bc6298a63bc22f0cdd31d61a9830c98e70a745d6435b878e0d6a638c0a910691cee148873a98df11c41874c6d87060dfc1a983d898d70d4c1e0838098d3140c29b4c6786a60efc5a24c658afa0a9c2eb4c6381aa0422591c40b1645077655f81dc98c3126c17c4c5f940601d40cc4c5d85ba1b8a1f7c02d07dd316e015815c96670f0c5994ac78056304a29cc0e1052e2b1a033c49b0932019a1d8c3b105fa022c284853898b3126c27c4c578566174a546c3c31519315623b84f898a7048c6294a8b95162b9a629c26d0c4931462288136989f0f34172837c849f01041274b3196620df2626c3cf06fd2d061a983c307012cde1d58b3685df2bcc21480d50f5a048408f82ef00222ad45a0468189e60e0229cc5390d020e421b6c45b0b7210cc1b6439d873a107a3a2c2dd0e892ba62bf8ae8968f15f41568b46988f126c1784bef885a03541718bef188d087e10f82ca989709bc0984c49860a0f1c5fb4c4793da2bca5b8c45b04d22dc2560cac103b918d64cd836b1101184e30986348417082c20f4c458afa1742501ca030225310e1d686e09813116c6044c4182a61caa61fcc3f05131d2c1448752987f09ec14a8762987b1d2c0a986d29877054c3664c3982e60c2c25883a6983f11c460f4c3782421134343865e986b0a5c3a44c33837213f2618c03501392c9e0178b26985f0bcc0168130985b134c0ce4c2b8056058a59ac02b166930a606481fc984f05ac0b680430b2d309603b819c86bb0c241ae469384e213f229dc53b0d252b3e1978ace9847048c2d2825a9843126c26884f6983f11dc27b4c1d806a017a60dc2cf0ba530660df84fc81db087411280ed03f92dde5c48b7687ef126424d83f6982f11d423d84f6886f119c21b4b35893a0592048c091166930560c8825a982712840b14c11853a0a443a9430d861a0e9a607c45f08a9303615189e2981706344b14c098b3a099c5b84c0785462c42602ca8714e9300e04b89fc98030aa404b814a97ff126c254435b860a0d6a5fec03900c12df61d183a7060a0f6a4bbcba70b4613da1fac42907e925d60c6824892a3048c137813688630b2c10f8430848b142412286810a6d09162848b7c84870014003809c8483048409b423f847e259c4bb8243132508fe120895f047e2542120c245048225d257ac7ad08522bd41fa4aeb881a2baa5fdc30d07a52b762058adc97f310fc2298132932f20d44e2818512252346468898d07ca265a5fbc3470682125417c497992da25e412189ac97eb1abc0aa86f297e70ee41d686c097e30f7422b86469563171c5588b7c886f045c21b40d78f5a0fd406b8af497df039c02b810a87eb03541fa4bed878e2c1a282c505075a14da5adc45716b52fae36381550d4d2de622d8b7897d301c40ca431f88420c7a039c43d00e51a0e24886828f43134c3d04a778ada29da075c0eb028d29462ee8a50967f118459f43ef893e0fba141c59905052eae0218baa81eb00dc07a4be7804e0572582c46116092c7e0788b1e8cd311ac3344be5837229522adc55b08f611e428c855d0bb12e1e0728aa294430e941d1830d170d14ee33e853a86bb0f7c510407380e60d725f1c26516f125ee4c0887506d625ea5f0c12f10e12e462138b9095ef09b409182a3169d1eb622f87ac91e308e42b885e5176921b611c842f0be1202e478886c82b3056443881af10b11ede12884548f5b10a440543f3884e0fca3d4c239151d1e860dc84fa8f2b15d42eb435b8122) (ReplayFast.packedGroup 6 0x126c549851885ff06fc3f942fd85fa0bfc1a8465198261632327c3f9026518f608e86248c6f2d540cc847b03f5188634f8653166d187e1198b428c3b0ac43ca461b8816174230bc575083d183e0748223053e28322b4c0e90ad1180e2b984bb0b29037e06f8c768be7033409845cd80d633da0fec1fd0441172614f82d88b830aa416c45bd884e165224fc571085612f42ca446f99b6201a231c461086b0f341c044058ae233245a985d2872715c44f58bb4840b112c59641df83be186c30b86090be618840a08205086a0e4a200c453087e04da1fec20f17a10fee01280da87f300b417943e9959e1632083c10701fe107a1d9c14d029610742298b7a8723124429e84f8871f133429f84fa871b0cbc262434f81361caa080c0370202017a194cba3066e0fd4032432586ce02dc35c42fb8b1a15d42b781fa85cf2bd4179420187721cba0fbcceb179906260ab80bb80321b3204cc575085e2b444f9859080b708cc2be822480332bb407289fd04ea021402d873300321cac1528b87153a1c8439387390ada167c28586190b91006604c8a870d5e03944fe80d50e6a016c39980cd010a2bb413a811d08da00642ed80bb14da2b7c0fb872108b2178439b842f0ae20c94653856104560624100872d05fa0ecc1c6839106960d34281872f0f2227ac230844b0b422cbc2e68c2118de15aa100caed04ea026406680d50e6a02ec56f872108b203944fe80d10032178439b8ca714da07dc2ed842f064a158411581890ae20afc54386af00b61ccc042846d09862a1408181e904020b9c1d483af0c7a0d0c397849f09e619ca173c571071a0e3c17d8503083e112c3c8420186960d34397846118fd0626327865113d218841fd83e88177006404dc5df0e71006604c8a870d5e03944fe80d101a6035439a805b0e662bb413a811d03121cb400c83a9076a0ebc39b872f08c20ca4173809b0e72142c05d800b0ce604dc270826108b216642dc8a7d0b8902ee216809f145600d4590409b813206243968019150e1abc02d8733076a1cdc06a8aed14da2b7c39381f70e4202ec3188643085a1cd413a845901362a442e58561064902ee56f8721045629b43938aed04ea0994165401980b61ccc100830107fe0fe40c48099150e1abc07289fd01aa1cd4066808508b20ff439c850b0b322c242e086030cba0d341a783e707d2122c2b1846f003e006405d43fd87fe1004576827514da2b7c393872104ca08ac165862f0c3e329c102420181ca27f402d8733010a2bb413a83fd0e4e08041c886570c3a077c2ce85b70e722b7c653420195da09d407289fd010a016c399809907fa1c9c06a85030a16142439c873715be1c8404dc73508b20994202864301362a420c4c099150e1abc07289fd057e035439a83dd00b61ccc066808515da09d417e842107660ff439382650b3a16dc39c8adf0e42080428185090e6e0624202c631040708ac16541898e4e167439a845913d2190c04d81888403118c1c886510cae18dc30e82cb03be080410184048b6f142c57e43fd94da0aac39c87210a1615b458e8390873b10cc1c9432981a2034c5828cb8864b15c41fe409b8ac2026a0c4c3e90b6e1ca41328724813710bc2b885e313d6163204cc0e50f52016c07289fd023a11b42178a69021600d404d87390e66026453685710d5e027c5e78ca7026604c465d843b08c209cc20f872f06520c941d78861128e0dac0e0894881370394534805b13fa2bb4399860f010a1c842b68275194e142c5618af88133016c39980e5085e042c53489fd023a2b9c53a8ab315e61cbc3968b03179e329c39a82dd0756251a02dcaed04ea03944fe809b0132016c2de81890e42197c2b685990c1e2be434d8643151e0ad4395839d0e5e2dc46258716951f03944fe80990136197c3d4460f8bbe1ea4395439d823a2b9a0c4c0e513fa026404d865f14d1016e0c4842d01ca27f404c809b0e72197c085805b0ae200441f18628831303944fe809901362bb432f873905522fe42178a8f073a042c11485e3026209843958adf00922bb413a82cb0c66183c3968ca70e6e12e40c44bf981ca27f404c809b0cbe176c1cec0e513fa0474236842f0ae22fe40998b2d08760e72588c571162134262b88b129a0f10ac3144d0585a2258a214c4610851340e0718a8e95d72bac0884bef85de2fbc57a4d0188560d1a67fc3990a3533f6230895099f71184628838299f3107c195811099ef02d403d4415882a102420d840f094e0cac2624cf592ba24e40e488c08ab326f44b181cb127d124e2ba8237085e2b442c884930ab1026e073809a99e70994376421f843e2892678c0e5028d33be06981328deb0a1413f82790de933b618b85ec99d7039c3424bd380d602ac244c1b109122f4a62ac47118a933a607480e5056507be2aa81ee9407048c1298a0299cf298c672cc97172e1742671c42705ed295e262857514ad277e67189df134a148c4d34ce3935226c429889b699c326144858175127d16ce21085b299bf150c4f54cdd81aa04c266dc18102f6236a60ac93702ea2402095c12b18291966153857d14e219642e94a5f97c6124c43649ef8206009405e8c1c8cf3309c10a8a5e8b83142c04489ef0b810e2e33c864d15060e2c1ff85c099b308d42ba822099af0a8416c4cd588e212ac2b5859299a7059c4994cd182de))) (q (q (ReplayFast.packedGroup 6 0x125c1fd47e38fc6201448181b310ad20160d781b111051f8e44b8917035a26ba3e5c17910091f260bc89268f8f20c4485818513690f2601280c481cb079c04b83c90a8615144fe840d083a03c40728a6e8793025c1e483a30cce114464647c5888209723e0c7c118220a4c38947c3885e19c40748a69141a33623e0cc110df91efe0ca8be900ea051a3dec02717b22dbc096453d899a14f4521461b95963362260c4ab19a1087630d8c26824f087425884c0813f00d4050809f024e2b5442c47bb8b2e296a3dcc2d116b51ece23c8a1e8f47095451b825a898305b40b7857d098103b60768aee8f3f15c42e9479b8a0e29dc56685b48f1f2c645444789889e173c1d3473b9516034c599459b812e3262264c59b099216e2383cbeb0e0e1cec0a887008e772fac0ab87068def107420580c302211bd637a86f705160a5c37d46f78e761bda0d2c789034a23bc0d58852834b06c40d2886a8f13222c48781a312cd1e0621585710bc62b82383cbeb0d6e054c3554523855e2b9a05fc035073202fc37544c78a46131a243c487003e0b82375c071013d17d614382850e0d01f603e85f48daf11c45ea46b98bbe1dca32cc7af0f1206143f145f983ca1c5a2c6c46b08d2146a191c4950646338c20f455f849a157a29dc427083d129e56381308683084420f4145807a05120fec42b0681070e24e81c313b503ce14582910dd503b62d085a50afa03b463284b102de003407981fc87cb0f94403447f89ce1d8202dc2a718ca08cc02d865914e2032447c81088013002403043e587ca24e2225c02b142d10460e481d11279101e225846b01d208dc2178ad1093e0e4c253809887cb061446d43e189ce14ec512438d82de002c28e41bd87c22d42085c3df081e101c6308c4700520d1a00bc0170f46042c0df87c5037a1eec1c685b10f910e3600b87a3021606f40e0c44d08762b1c09c410b802e1e8c50787c90216005c62d87a28217005c3d1844d0876042c3e18497197a04e2085c79f002e1e8c4f887bf07ca070420984070216103c20381c1096e0d143c087bf062e0f7c07b86d68383005c3d18be7002e1e8c0e08ac70f9206f40df87bb0b621f120e0c0170f46113421d838d0382005c3d18411080e2f5c5ec83fb8942164a0e0c0170f462f9c00b87a30382113421d838d837a04e20e0c02707be0f8c08180da802f07043dc801707f615221bdc31100c9005e224840f0876101c3c08ac3071a1f043c7879b0162005c23f8491092a1f141bd87bf06820d9418a86b888ff2b0c3c081770f6612ac00b81c10f72101c23f81f10f96160c26fc671149511fe2a585430efd005e5618407081e0e3400b8341092a16340f284490f1e0e840e087b90f02112c1f083df082205dc3e587b309562f6c5e5816f0ba6001428d82f909e2137a00bc58d03ca0e343e087810f1e1e6c2078449074207043dc8ac3002e112c208858708fe1efc0bb87b317b62ab42e984910a361f142fc87c688ff2b0c3c08495155a11fa3c7cac30f1e1e021c6cac30f020e343c7ca4708ff05dc3d9438d8f0216340e087b9089a104c3cd838d059e07840a387bd015e04fc355438d9586154c0f887810f362b0c2a980170b1a067c053878f02ee1ecc2558b0302b611fc247838d0f7d2c0e0358b7295871f0c0c287808c7f129431f47cb8f0207043dc81850b0e1f0a1fdc3df07c6040c1fd458d8b1a2b0c2a68b208b1b2c0c5908561080e10443e5858d0a9616ac3e24b2183d62c0c0e087b905ae0b4c3e585ad0f752c0e3e48b0315871c5c3e281b10f1d18fe1f084910c7d192e29f84cd0a3107060e08b1c8a93113421d813283832c8456187c503822cdc2a4826d0c952cde1148411080e16422a4c2290822101c2c885930a9207aa561c78f15861e6c59081750f6608a42088407148e164a590c78f02ea1ecc58187c515861e6c64a847114252c76226843b026d0ef622483df08762cc4179425785c2095c1de465b88c20e022fcc0b10cb501f62fc807c8cb70d9432d4b098a0e16d2581c49919292bf623884730a2d2be61ef8c0e939f1d941dc86ba912b225444889cf06d22742192c3150649225644a89d306ce227244ac36506d6225257ac2b3188a0ae2007c00d001e0272524c51714ca292252fc5750ae20aea3dbc2530f6d196e52f8315031e196c65f4aed910e241c0d889b695cf04a45a74acf8a8e2dfa244c01d09112b0e00e8bd287670aa41d9405b81d2016a559c57d19cd2abe1368cd694bf121c6604a1d8ae2297a0ddc1bb14390e46266839089bb009c64d4073889201ca03bc07709b90bb622e82ec953b284c23b8a3a8c93111c61b45158a2a319222bc4570c912a5e22e8c4e8b7b15cc2558bb48b4f16f42b545798b4e15e2548c46108be0be247cc0391781236647c817f11b12a3e23d84730ad50d26003807106912a1e5f48195024e052a300c27117d20b3464c45f78c0217da53ac5e1050e3332536c4191a01171e28582870b8d298654b841d155d28ae2b885e3191525c6215834487e711741f949498ae2178c5894659846619624a3c91d113a068c4b8414f85622984078814e83530a943a3415982b206a2430c56b0259183e2f28cc88ad317a411c842f0aea29a42b4860f0ce11ca602588308e4b048c15b467384f21d4a32eca0907e1195e0db8bd686a313f426684f908e2) (ReplayFast.packedGroup 6 0x2ac444414789b632c2019c099028e00cc1dd86d9135a04741da85f70dfa1dc43ba83ab0ed23014372871d0e0d1bf61da89ad023a17dc38a8707180a1bf438ec0bd106203ec38dc23b13091c1e4fe840d0e0d1c565d48767076e1db2383c9ad111203145218bc9137624fc1b48b508dfb310c36d43bb8132047401985f707761cda2fbcb1f0db10eee01986d900660ed40608099023a27f42068137087e290c5d589bb127e139c5a840338132051c08e813d0dfa300c04b814b083603c451783a100660ad21cacc2f0c9e268a019c3c7118e107420d80a7070e1f843c48bab0ba224fc1ca803315f230bc21b89a3033e222400f806b011b01ec2fb808c86c30eec1db89ce856b0ad44cc8bd506c11c1635b82790d651bf60f88147828e1e3c36cc6d90a3626f4364c5070a121dda0a3c6c914020a9408e80971802326437e83c70e0a051c39b47058ee628f4617877913451bf604b8c0308360e8421e8a888d931b241dac3d7135a0ed43b886c3075e1dd236cc7750ef6146c28589bc876b0f5c4d68bf307691b2636489ad0dfa1b6437486be8dfb1b244d686c30dd302e444446d987721aba364c7370f1e04741528739028e2f544cc41478a0e26f41cc88c7028e03bc578893f0392258c5cb81b7059e30421b0c75305161d2204cc0990e3a0d8235ac0650d6a20c2327c6db18ba1b620c6c18d0d910d861b08bfa87d31f7c3f0870703ef10bc2ba8ad114d218ec26181f686c30d843ef87e107d2193c3838c3d03ca2acc4b18669031a2f7a334c18d0e35193e2b8842f100a03a411b8a69141a2cca1b0c6fd07d2193c0f283610dd1193e38387090dfa1c0413c89990e2a144457a843f089e114c3348a7f0c9e1ca438247b986d214fc4dd471d8e3a02643ee87c113321ee415e47798ef20b743b547b9954a15a40f387b88fbb1f044cc82bd154a15a40f38a370d8d1c7604c871d03ce285c2b88b630fba2d9414689990f720b3c54247b980ca20c40268151009f013c35d404d8d4e013436c471d81321ee450b86c703ce1c743554729969e1c3a38ec71d0e5128de1678065130a03ec41847dd854e0a444cc47b998ca14440f387158e16028438a86aa8e3b1be45e48ad68e2b0224463468b8346222232ac23505b116ee47c893e87d31bd4159899886c32acc605409981320d841f482b711e226ec02d8a4b127e2d440b3865487d302641b0823905b21ee415e409986c202645fd8c0f056e26ea04cc09906c2222409880d30e5e15c421782b713760da41b589ad1346163c1f442b7885e290a04cc361187e266415b80e90fbe1f84217857515a208dc336895301310d8e35f81550eb10d8638e836306c216ec60789bb0e121c4435583b908fe26b21b0c3630e3a10dc0f083608b77078421bc4fd0e2a26ea1b0cb6316c216ec3ee845b09ce2de44dd868b06c210da2ddc6bf02a21b6a23fc571196628da1b0c5710b762e8424d8cb313460d844d643b58d7e0f5c3b683b513590eee35f83db0eca0eec4d643638e3a11fc4448131019a303c4dd87090ae216ec24c849b1742268c5c8842b06ce0d8c38784570e0911fe23f871d0fba054c36d86d30dca15c451284e708b61a2c61089ba88ff1c0438e87dd0eb21d843a5847f08b62de44dd868b0ae2308621b85bb093622241b189a29573116c63d471d97f61c7455c81e109f92ae65b48b61183e13f460c8a490a0e26f238ecbfb13761c540f0871d16d22d8428389bd111202e405589ad1572231a608c985121633840c088f91061303e38884e70e111c7635f84e70d8511fe23f87588e2b2fe438a871c97f70ae43e0899894a711d4529487590ea23dc0d8898097f313a4275877097d7019c5044b2b97ce0574015810894fb29f45944ab5920e221c0d1896086af0e0406283571569187e11c80e90aea187c2498b2b15a11ad6025804f0d692f5614982990e792f4e0f082d70d620a64656462185261882558c50b075e02245584bcb850a0a1c3894bbb831a059c39e435d87be0d745fd841e957f001c5dd4623957e188a5ddc357166109161d68244898f12042634acf81822b3a581cb03198904a62d28128890f0dac2434bb5837e2e5250ec5e514392df601f8c888c23002c3084073888601ca5bdc0c11571254e2168cf88c9311e466a42458bc209121c9c5e30725041608286488ce70a1c33948b79306254c0e888b695cf08c45734b738bbe1de2569c547135927d6288879085db0f7c176845d13ea2b4a110c575084e0f7c5b982208c43142c3108bac96e719e41134b5b8bc21dc25aac1590e2d2d4e0b3874696a3059c3a14a09941213e25a7c2dd134508ae115872096870dac49a4b3782ce1d222e3c9a5120205e449b439d850e142c2e3839d17592cce520822281cf039c02981108d2f1a5c10149f38b2227cc2ca4b038bc22c0a590c57501d208dc24982209607177c3bd4aef8a222b1241bc4f51775097e41b819882530abc094825e95cf08ac3684ac388f22b0a203c40716592b8654d8b2c95ab24e4297893a9597030c1bf4ac388f61462545c097151929c62f0871094df10b402e8c48948715c451bcba10b75287e5be83d684b3113c22882588adf04b42b7856a942f337c4784967992e2cb244bc2350bca03b615380ec8ad317a42b44805846e15d464e47c380ba13122b4c239085e180c2b487c287f7)) (q (ReplayFast.packedGroup 6 0x12244da84c70cea063c2bb85c5106210b449f80210396258a010c657036e128425189bf1346008462d88d4885b009c3ef87e102c200e44b181d1118e02f45098c1d00c22f24074842d0b2d17162bb89bd00660d7c26386770bde17140bf893e8b8b00cc1af816112c622240368015010115de2bb89bc8b6f0074514457780660d7c26386750c1615da2d4c179127d15de4858889003a1212244c489137a15dc0db87f2891326f4244857792c607444638a470ab1122601989bd137612244188bc7127e15dc0eb88c68aef02f401a807118621bac6338bcd00c20194585855314f207c2244c90b111205dc49f890b148e231c03580a9091115060cf839089db1fb44d144cb833e057221bc33d086d124e0818b9a886f150418743e9841e266210bc217083d0eee2a9833d03ed006e03684cb11aa13b400d85fc876b067c4f84395893a06fc5eb436380d602b40b4436182ca00ac09840b7816e0d9c2f6430f894a2b6217dc43d18a1086e438806482d30c4c0b441f781860f6a0b4c367090617b20a7c48106d633b204cc19f09f9024e036806b07d2258a046c83112161f1c0bb8491155a24fa039c495154e04e2019c03300e602340498a01055605ac49f809903ce051e0b3873e81330aac500816b127e2d44091809914fe2c94060888902620d844d64099857e0aac0fb409380e600cc155808d00e600cc04982a1155e2e1c4f0814903c6053c20685a90196130c17d4093811a01cc04986b70e7e1bf44638b2502ce02240a7893f0eba2f44562409380e600643ef87e1029e10ac613893f02ce0262046c07300660aac0198437033e01cc09e8093014e2804684895111121b6421e845f070e025c54a8c2f118e30e44d1806b127e0d8c00f81690119024e04981f081331ac40ab86d0812710dc09182a5054205245c18bcf127e2d4c5a880930f4501ce0198073076a051c04c86f30776297c39587df0fc207942498a85061e0e5422f8427140616542a18559043629021cac15307290c3e542842f01d22b44534863b0cda107c3438b330aa6150c06480d3017a28841874493846e30ea1ffcc5b02610eee04c82bb14562f4449f83bb16a10fa65d788c6876b00cc03981e7028d0d8e3a187450e81051e1da83e9076a026415d814706c628ac1ddc5470a7e26b43b689ba876b0ed414f8654876b1bcc1da88c7179e329c49f43b58fbe1f8409f808713321ac41678167130a24fc1178c27085e1a9a151c39913f501ce0398033086e222409187df0fc2078415180c1017a04dc62589ad08be0d843ac870902a61b6c217863b184e2d4449f436186ce0da44d18bff13750a8e0198073086e078404c81230de60a8c53186d906c204dc21e845f17da30bc4d1864f02a61d641d7c75f05ba1d5a1b0c7df0fc203a453f8a5f046e10bc15ac49316650a8e21b81e10132231c15d85a503c20aec5968bd1127e2d4c5a881c912c6024e0dc8092831b0b2c3178a8314e9051e3ef87e105761be40b3893f17a2309c2058c8a80e701cc019409993320264142829d16221d8a04cc701179609fc53186f880e707c41da809916c21f840a78305028e266416c818d118e090c60e807316d208d4119c29916c901ce0918c07181a16942058b7b00e62be45fb418d827e0eec355414785460a7c5b48b650a0e059c4de8bd1127d026621b8b8d0132051c4638233053e06345e783db127e26b41b08b528467003c09182d904662f3c3d1893f03222cdc618888917a602d4418418d853e0b3c5e78985127e33845a8817b02fa2c9c0df8831136a0cf444a4147831a051c1ed89ad06c202cc361418d93320b6409f82330df20a643894147853e0b3c02b872902d6021c49f81670df102666038a6315ee15dc4ec8130806702640a38033056a0ebc07889fd13ba079405e8be9106204c44b183ff130a03ec0c686d287ff083c62d893f02ee242a1d7c0f113fa02f431d42b5813200cc0a383af057e047415a83ff01822f3c4d68889026e15c449f843f0ba21ee45a843ff964a0afc0fb43af875e03c41528aff180627f43b1874b0eba142c4de8bb912c6079433443af875e079c15a43af875e079c37e43af94020ecc38e873e83ef2b9c38d414f8d820194418804b009d051e04c8033029e0ebc08e87e10bee16dc33983ff0d7e1acc36281f70d4e17144b1821917ca32c40a38889026226ec2398af906d612a44d145c58b3e266411889850596083c317893f1506072c2e243ff8b6e19cc1d7815703ee1b6c36986e70b3e0ffc35d86c087ff021437483ff0dc116de1d782a50ec61d643a586b70526167c0fb86d50b6e1c1435a45b7810a1d7437483ff95620ffc2db47058d6e1aee1e2870683ef1f7c3f081f68bef0264019814f162e0ebe15a81e3075e2fa45e78963127e2eec0b38718875f231c4fe80ef07761ca20a7c033013217dc15282b1029e18744cc85110e0a1aec1d78acf13590ebe13c874d075e1d3a35dc7590eba0ebc56945f7813200cc3c785f70d761d9c2a3853f0e9226b44dd86bf0edb0da44444767979e15640a387908e93151c383c6e913591b06032804d10611aee4638b2513fa326420d841d01de1d243b383d50e0e26b435f86c107561aea3b3c5110f1217423a4c8c715de1c1c394c6b10e3b05ac56b470782ae022437045f78d6e17dc37ec73f179e2b5a2fbc8c70777) (q (ReplayFast.packedGroup 6 0xb262ff83e483630e7c0bc89b103ae2302047c0730c6a155c03b808f03ce06c454e86ab046a2a9458683a707a906c638b8aed053a1a1c38b829d0f0e18d403b8a3b17d211cc23d84db02462be40ea809d059e218207dc8c3108a06c4451409d91fe264c0d8887c811f01cc334807f0e2e1e1c31a855703d2030c06083d102621a1c14e883d0d562b442ba86ad07f2023c107897b05920ebc36a80fb1049023e1fc807f011e027424485f50ead1ab61ef84270cf2165204ec07f07f2027424488bd03b22682355c16b02da002c41d468780820e7c0d886868cd319a431a4687936e19de0eb88c28ceb17446458c968cdb278c64b85d48cd328ac4b3429d853a24ea32bc4790cab15ac56445ff8bfe05e40bf87fa83eb177c3b5404f87aa11a40268ad1085e0b9c0b88c27089207d2026c04d009e1a9a026c04b0099193e409882d03a21fc22ffc903105205dc49c40338b5600cc4848185136514ee1ef853a8baf2674412817f12690bd62eb82f5127a071c4b045d792b226540e589328817081423587950bae102c61345fd9272236c0c1892685eb07540e7892083eb0e9c4b883d4813b0ebc16e8b7280e7154c03981e503ce1c5c31a8787013a1f5c4d38885097e130c4f5807f06ce267c17882f508be001c089413586ce267a04ec63500e6079438b81e70aa617fc04e813480e718d42a9807303c61c5c03b8787007a0e8c0fa88c3136e269c44280ad07121ab20fac1e30aa600f438b85fd1496319425f84c303e917f614e804103620e7e48381d711450a7642f81b111b507d603b8a4b107a2f1415282f500160d944fc819503ea048c14f8af90ad61dbc5908ae511a21cc414e86ee8083221c0eb8844807b01dc5f480710bfa00f4020839f1546028231ac1c516a9090e4d38135920206c444040738aa601cc4d38885026a230c05686ae826b154c4d389eb110a01fc25f84c306ce267c17882f5154e117c09a824280e7154c2ff8073013b02744f5807e8c5b217c05688ac813b0d941b48b9f10a21fac0bb885e80e7154c2ff8901126e1714039803502ee209a039c071013a130c08e89eb00fe12fc1b2807308be0bc22ffca4b178a00140058c8f00fe12fc26182f506cb18d41b4836510fd17f6375809d073e106c5514411882224f449081d1115917de4d4895b03a2072c45f8a47126d10462fb8411039623122fbc96103ae22ca2e2c9a903ae22fa2ddcb5b0eb5053e5ad8758815301ac054814e8b6f13644fd835b033916a62528a648b4f002c00380628b2f0dac42f457795f20bda2acc43f048113b60cf8196898f2bf405b44a193e233ea247cc130f0100be2158487005e10ac1838027090d12264c6899306d621f20fac29f0cfe07d466c448798262b22240cafb13f910de0508b1317710fa626c84b10a3d020e01387cc80ff1ae43ac400180fe0004041439988a618921bcc7ed19f50bfe5728bb285c32c0c151c401165906ae42f8b431275063e2258130816f30ac098409f948e292c0b7829f008a08641d340938fd620ac1b58824811b047c06d4069825a2cb42b885a10b4d00ce41585ab105d008e32f805e80430c4417a401b8042006c0118395037e127441887f3136a05fc0b2893f000a2f02011c021003600cc1af890b011a20c447c893f02f226d43448311067a0cdc4d689a300d2008c24782e112c618b42ff8889034616da046c90b099a14fc02481770f8e023449f84a5148e279c28c40698036008401987df0fc206e45d78a350126231c444806906f202b41c889a302d226d2049c4cd0a7e06e452a8c5f0b4a2bf427c40818622131200dc03306be26ec04089b509022224049818f1062027c4d6837f0a62128c4f886571856067c00d8962813f00840c7883111f224fc04980c30a8e027c05b88c70392258a0c7c093004202044da817f030e24fc4c28a4502c20ff44638963039a266205bc1b703d9027e2a380c307322dec67f81f10552027a049c081136a008448587c702f216ea040c9bb004200cc2a184a51112020456c82ff0042125c0d58963094a150c56c831100660d7c00a8a070bf6063c24384ec81030084049893f0a86242c0bb88310102258c0e281c9118e02f40f64081812624fc4858177106200cc0108889003a26ec0d884a50a860d7c4fd82a3118e279c03584c5010212542fd80b713450a8e4fd835314ca02f401a82a300e207c404e8b1907010bfe418843704bf0cdc1bf41ab836e136412f40b780461222049c021094a150c01987df0fc22f440b7800b008a010c52b8473092e2bf428c8a6306a62ec428e83c3038a07b2010c2ff136a00840d58395106206fc019835f13e222244d18cb50126120c2f680b7014e26b42a781ec85ff008417f81ab92160fa45ce890b035600840198075946a01d431243e9921612844da84c712c616a44de8183130a074446381cf07d22f3a263c90b094206ac010890b136a00cc1af8a35111201a400e80810bf6182c24244a18942258c2ac89bd148e074446344a18042152c48581ab09a60fc2244c60b091e056a0d5c021137a00cc0dc84f312c607442ac81cf118e266452389b5030a20c40c180bd145a2612010c0210356067c5f38488835700840cf89bb0942131c4b181ab1111131e4188161127e1fcc0bf89b489430084244c9bb121610b60d88888804326f44dd803306be) (ReplayFast.packedGroup 6 0xcec164844517c608d442c813113b2067455d8b8a811f18d401180130356023a12ccb8b172d06ae10d81ea811f006c00985bb0466023c0618135173e0da42e3408f8026006c31a8023160615c40478b110ba6156428e408f811e006c009863500460b242c1858b094a07ac2dd8233160615c426c85cf04b20644531855f16a612540d54259826218d426c82c9094a14642c68bb90a3a03140058241072e28f421d841f19d22d9a047c01b0026023c2dd4233802607c210dc46119fa0756120851c811f0cec1b783bb173e023c1e2409d87760cac1d0402385460b8404e81e10026008c21480330986075411a8cfd0e8e2dac66941d586760dbc032833d04bd00ce0f082cf088a0dbc0988cfb177e0ca2011c01b00260b8404e8635006601c401182d9046a04c43a389ef02ce1dec10d85bf1265008e0f082cf06de008c098403380260b8404e81e10d8600cc0ea84c305b208d464c874702ce1dec119893283ab0b3c222836f0776096204ec2e100261c5c14e8aed0d0e07540f680bd090e0272170c01b00260b8212cc0b904b114be2978ad48aaf177437345438a86155a292c7d90a4a1f6a2abc9af0a4a26c2297ccf50a5e257c0e488c28a8714a429789b6843b319410e44d7822607fc52384d709ab12c45228bd102de0a9c2be80450ba6113c26a88f28a67328c30f451f81520b3c1d74511878a14cc482893b02ea26021e2cc1512f9094e1e2853304a5135e252851b0a2e2bf426b8b071429130e11c82d8878b0f144134487859e0dba237c4af07411116167833a87d324dc4ad81cb13510dbe1b7846f124d0dbe1b7817719b623da1b7c7fb02ea206a176c21b0a4a094e482893b02ee20aa10dc93d120e05dc41641ff83fe269c29789a483ff14cc29a89ae8227044c4d48525134d044e2968533136d004e243821b0026118431a81ff03c61aac38b80770f0e0e041c181130aa60f2c1f78235025904e610783ae8227118409c8611089a044a0ffc01308c231ac10d863505da0fa41e784c30796151c1518cfb06de07fc0148bfc83ff0ebc054820f03fe2f74508816b02da111408e8253000a11c42bb44c3807e1baa1f4cc6b0702155c10c84b107d2298c0b6421b8436121e1bc80128437004c23086350436078c38b8077053a0e042a384c28437004c230821b0796121a10dc0130c6a0bb425d83cf0435130e3438b8b17d112ee230848685db11842a9838106fe110c2288355043204e4261802d092a0fbc66184bb14e60bb41fa8a6b091f15e411d421b8592086c19d448798a20e0221bc353176107d60fa8756867717f419d897f02ea240a1e2c90102ee24da1b2c9a1126a075c45e4307800a11c40b742598b8a24da054c3c5136223040ec8990802709641838012805f1444243401384b200bc2a1854706ca23e452287ed086e269400989a7110222fc054899a886f0d0c04784370eca121e4ce8319104910de1a1808f0a221d921b2c259003600bc2a185470a3e06dc0f2843706ca269c2d584a713550d96013848706ca1fb40474365891e01fa047c365133e0d940474487804e01940308035164a10bc3288a5f07f3121c1fc44378fda10dc2eb451f87fe096221bc34300e61d942888437134914461898315105110de009817f126d0966017825903c618d426c819900162f040f187170c6a13640cc85430fc6079c164833b10e2216212cc02f0c6a10dc25888f909b2150c2a383af17a205bc1fe82090016147463c82591762147a21bc01b005e18d42a185470b8e0da403f85110ae210dc0f2871715662d4414e443780fe10dc2cb86be86d317d431c84dd02f20da448245f5935e0da444145978c5a13740568585918205e445144dd90a205e444144db934a24040c288268913005c3ce81c90f69121e24388ad038e22ca243c1d3039a2482063c41f018e03fc06d43f9917624cc0e4895887cb23b446d81c911450cee19d85fc87ab07640e68960875f0ebc48187fb030e23da1d7c3af0302060c41443af92fe061440d439f936225740e888c08127024c66d897a867705f40bc88f6808302ac05a87f08067010442f402f806600bc183c1e307fd0b9e443886903a22112171c16d02d611c40028164809f221c42f81cb10d100be019801b05ce06dc0f282a300fe1fb4017855306ca0b8c4cf402f8fda01fc2ab833b073e00bc0138a5b00722ecc243402f8c9e00bc5688575009a10ac183878d0ca100be0b5816d000a00bc027439f80fe2f3c5098ad1005e137440c839e867710440988ac7025a30ac4f784a300e7175c0398597127504d61b289a7026a2212173c3ff00650b8e2ab83650bee023e1b3888480e7175c049817f135e0dac4414033803601cc2ab8635011e07940f182a305ce0ebc0198bc914b600e4568847108f2019402f833b05c61952019c01b00fe00cc4d887d50fa6240c41488c1030207644bf8991041e309c217823a80670f14019818503061e143c180931036083c0b5816d02e2309c00280430ae614ec21582f280671e9c3d289050ff6061c47b820f184e161401943c5878a061441687f103b2208a1e2c9071146076447f43af80fe2f3c01f8a13176e2b442ba86eb08e21ab41e2806505e20e7e026809285cf01fc1cf81b1127224ec42f88db06d6061449a8807066200a41738064873f18d403881310592008e01a80250045))))) (q (q (q (ReplayFast.packedGroup 6 0x84450d8143153109363b4877107561dd209ac013049a07b40df80bf006a1334129825f04b20a7409a4259859e096214ec03500261a24252864b017e06fc16c89e70552121c61883371609097e0df84f7056e28cc34180650591094e009824d03da06fc05f803508fe094c22282598ae20e642e94253894a1a241df864a849b004c01a81e106a108ce1fb84f8836326944138317133502fe00980bf036208cc05e8bb5059108ce01a807f002613340d88517095a146c1858cff017e07c45da8be30592019460e81bb885600a419f41b180fe004c01a84cd036206ec0f0851b0a2e0c2c54686d68377004c05f807f176a06ea0fbc81303461fea0ddc1c101fe02ac10c41b180fe2c0a05fc0130a7a00d203fc0130a7e00d203ac11d0e4900d6151807503ee00d40098baf03762c0c19d80bf03620b3c45681d9126501d600980351256004c01a807f09e601d201dc02509262e94572800d007614ec2238a3e80ff004c01a84d3037213fc24d8baf0a9e07dc341823303ce01fc2e380ff06ce0d92119c013006a06e41198cbb146908ce0fb82c883ff177439c41f78026124401a84d30a9606e427c41d5972a004a01ac013006a06fc24e8360828b02cc11941138932332a07ac9031106068c4ae404f91fe25640d1887c806b075401a841105ea02f4243403583fe075401a82c9067603fc167860f026208644f780ab115a22cc0e388ba806b07540fb824d06de07fc0ea801305b200d41e2804f0a5a02e4361403582260cf407a803500ca2f340a287a8849b24f44838175130508ce05c884484331b142ee86c283ff004c0ea854b067607de16782f483ab10440ea81f1017a004c164849116062b845968399183d0756009854b08220b2419d89ef026107062c288ac8227124420a83bb067a0dc408940bf927a26c40bc89068153125c041ca4b09562f1402280be80c30ebc10780a8804f009c01c808315d201820d5cbd708e2296a020c049008105ce56885bd02e5065e2e88c870af500de01b86848083010442280af0fd505762b88a7b03c233920a7c17b130104d622282d882270e9c1ec40ff89ba217a049c0770a362994280846e811f057c0ae84730d4501ce21f8a18806710fc58a402388822cea009c0330046004c00d80730c6a023c07f84b117a2135c0b7858d046a15d400280450086044c2158ad9012604b40f08b6e822709640e0841e81ff006c03986350066008c00985430226149424b84ab15b21dfc1938bc5149602fe0218a56811f006c019801305c101ce0198013011e01cc642801b002600cc011808f09ae150c2928a47178a292c0058043046a15d405f81e10b92065205fc0bf065e0ce421d84490706287a05fc3d918ea0f6a047c03300260a72019c033011e004c05f81f70066004c26380bf8036008c2a1818f0065024e0d583da806718d40478023002600cc0498a7b0ae214745cb81e1017e23c442c825e817f29ec5cb81e10a3a2ee410c8571003612944fd80bf04be03d619e8cba817f0e841828cbb04a5024e019801b0c6a023c01180130a3629942b984a517c60cec16481ff059e08d406180bf0262326407a8b1d1a0e0192019c01b0046044c2a1808f00260bb41dd833d018607b401984c300c9023e04980230026006c0f881eb036e023c0c780938036008c00981f101260b2406181fe8127006c31a801303e22c0c151857108d612944fd809d029e04d40618397078e04c450a84950126162c0cb843b083e03fc21f85d3042208ea0cbcb8b03a904d600d80130c6a07c458182a3094a27ec04e814f032e04d42c184a509b2125423e84c506b610141268a98832f006c2888022813b11845a0407380e608ca047c1ff018214ba011c09d032e023c00d801300460b86581846b0ae210045d58b2d096223e45e8816f000a0034022853b026218ec06d4197813a008c0098635053a0784355823505b20a7c0cb819508ee293214ec01b16060a8c039c4b117a201cc0b7409d813a0de4009809d004607c43f68771026a0f5c6598469053a08d458e8c26853b129c12cc4df025908ce23582050802087204ec023002618d40f8809d14f6284463284b107190276011801303e208cc11a8575013a09641d78ad1013d09662ba8bc5000a0114021862519f611342238322813b004c01181f1046608d404e877084672f245e88a4b179e147a04ec09d075e296c25985bd013f16542158064813b18d400981ed09562924098801303e20b645e2800b149612ac00981f1013e0a7c1eb819d026a11cc2c78aa7066619c2039c00b14c61472011c02300e6023c0118379013906ae23087ed18d902760398023002602740d581f78ae204c456381f7059e086e20085d283ef17c4096842b061d06ae0118013098e02760098073004607b40db87ed0ee20bd409a82cf196625ec0988ac7025a164433883bb16461d1c11786e4811f07841ff407380460de400d80130466008c2dd87ed026a030c098844b00e5008e011808f013a11840fb81e1035507de12c86348357027431a80230026086c0f6409d811e18d40118013013a078403b8b970a0229ec28d8a6506162fb425282c903ee0e8204ec08f0c6a008c00984d9035629ec10c8bb90a3a02744788859059102762528519053a027465d429d8ae2097e120836f087e306a0d5c1ed09b21ecc40e8573094a) (ReplayFast.packedGroup 6 0x78c055805703fe02bc35780bf0b321c4438485dd161e141c10e40bf8352021c0fc8736815f02ac357805703fe09c431281a9022a2ca435086090de60384043814081571ce402bc2710bca012c2e08b5f009609c42f2857108d6037421788f110da28740f18c9502c6020c086856b08f2131402b895313da038c312801114860be409881c501fa01c400986af015e1c840b385af03b602ac43240af847e04445a880af017d04363d680d518c60cdc086423f926220440c088e8846b15bc2ca421d959a2d22108c1751005082648c898b030220fa100c5570dc907fe14c8c350e2507e614c85070421076e45785af1159044645c88b102ea22aa077c4090836044206ec2711949012e0f181e101ba10a411a82710096076c07785db000a16bc0d482a9153e0ecc0fc860f14862ee411f40ef8e6e08d407787210d5e07fc06f873883ff08040ff41db81ba10a411c823500961b4c39e820903b606a2104c6b30ea21d341dc84e70412037c3a942098552179454f83b30c1e290c5bf89d283ff0aa42f283b303f2183c5dc8acf12f1076e138811d0bca2c6409b41a983fe1cda077c2390d9903760f0823916bd032e00289b4816b0e841d1830b14c9012e0ed82a117062e0455182a508522e1c091826b01de29ec16b87a303c208740f18c3313de2a246128013157600b406580b5054a037410481a90d621d0c2ee804a8413037c2d685af0532271a025c04b017d03763628b370ee61dec02584e7101902d60ed82d703c629ec150826b054a2e0409187a3151210fc54087b315462aec065821d170e30940168b8313de004c2148c3303c2037411486e50aae02d20edc1e1059e082413582291712062c53d82350472076c5c286f283b71b4435386c70dce15b40b382970a72021c31181da843705b40b58479144d08261358b8a816b086c12680b5017e082436f424d913a16c444f42098d9e082436e421b8d4a1aa414c821b0cdd0876135813081bf037c14c821b85d62ca2095c00b000e04aa087ccfd0db500265068a0b021e0034004421785be0f9a109c5650735084630c8a7684130a645b642058c6e1e8a0b2ccaf02c905762f2815c83fb1c5412641f7802a17320fac4c1149507962f083e083bb15cc32441d5846a186a077cbcf02d603bc27240058bb600120e0c29914f906ee54389548363142c5608bac83570bf418d4139822e04e20b9cc0308362a2a0b4c3dd08b2191a0b2cb970f7e107433a40ff851a045c04380ff12e9050e2f3805a82730a444ba41358a12077431540ff8c0e1a0207acb970cd902fe41c87ef06d6210204fc179102101fe2cf824880d3116c09284570cc210cc34885b880c3167c310405f87be2faa026c6410c860db2020c08b048900d61098340805f11942b6869d0505006e26981b9070a13e2009c01b000b004c01a8041007e291c00280bd14b62f2425a805f006a010400280bd00c1001601a8041142612d4009809f179e02fc2a7853f00d22ebc5238ad11a0200bc00287910c3a0794227850f014100be2a781f5075e136c03f820f04120854017871703ca13cc0268c470f0a088203fc07f035603d205fc09f00d200d40208a47160629145e781390815027e03480350082291c0b48bce80d32ed40094065805e06c2020c035002602fc020803914b62f245e284b500d2017e0f8854f15a201940dd805e80d3010401a80bf00c3296c2598039178a2f2411a8173013d010601a8013008203fc05f854b00c207a40dc81bf0c9e0e7c0c2813480c3152c0f1871700d224ac03086aa80d3050c0b2823505c5010607f80bf006a004c0f681b9037e01042058b2d145a01a41d740418432010432740ff806a12c45e88013099a02fc29f864b03e2145c07f851483570c644054171842a085a0b4c235075d03fe11a811280d312ac24884bd09890016205820508d62cb421f844f099e0014107811300d100160b8816d179205ac61384711a0200142138b3109fd02fe07f80bf03ca075438b80130a9600d40b284d3070a1aac41e8a3500ee13fc56880610016169c54b8a5b1766195a0b2c0f505ce04d40a181a3030a22cc32783d51792083c02740bf81fe00d400980bf02ca33240f581b9037e04d40b4820f17b62f241cf81850c9d05a659688b7093e044c0c18aad073d0596102846b03c2319410e816d087e114c2388a08817f2c0c05f80ff006a004c0f082cf0e2e08d45ca8a4b0d562ad402780f50a5216fc3bd40bf817e2c0a09ac135120d050e1cf88b7030e060c32781ab156a04d645181d111d902fe0f080ff006a004c08980bf026a13e445b847714ba05bc3278005008a010c0c0818702ca1e943d38a57120504d60f0803514962f2417183ae81ff004c29f80350962004c266864b0a2e05bc07f8143026a0f0c21b414397a215f41fe821a826b004c01a81eb037e23e42668a33075d03fe25884cd0a2e192c0f084d5078613f205fc4d3022613e203fc1f70fd501ae4b883d2806b01fc01a813503e100d60a180a7026a02fc2358035002607ac0dc81bf059203fc19d80c3017a171c1fc83e5091233d40e085cf02f214d403581310ec205a40128103126a1b941b9849b1522054c22a811d14e1050e05f81350ae211ac0098035099a12442528a330d120e4431f83cd085606fc3258b4b060a279c31485a1017a10141b781fd0b06)) (q (ReplayFast.packedGroup 6 0x7060cf81e88333067c0f64195833e06520c8c4f30e2d05ee0cf84fe8237067c0cc411989ea1c5a067c19f04e500be0c8871680070d3421183dd08b609942cc846505061a34017869b0aca158c180830313d2190c5f88ab90232046c2718003019e085a0acc00503822ae202fcac300bd04ce00289628213067c0f540fd809607b205ac005137502be26c847c80e704c459a84a080670a244b18873035a23d200dc04b0e2e079c0198073085e08e431d80e7164604240b580fd06de0434057804b0e2e0dbc0d681a102b2006c1f884d30fd2060443340af80961c5c0398239085e039c084863b02d62c8c07e803306de04340f380b5034e04cc2698b0107e202ba099c7f711ae05ec475410d821a06bc099881f02ea2032099c18102ee24b2086c133021a05ec08a88fa821b04344724133900204360d980b481fb0fec4ed40b58fce212c0bd884e8147012c1ff4073806621c40f3804b014613f40f38033018602f403980a301fa02d41ca804b18aa296c099810d02b2213c0be884a82b3060c0bc885c826704cc0c187c88267236c0be88f6821b012c38b81a7035a043447088a111ae0d8c2698c5911bd0436025817d11d6314c52a40b585a202d207ec0a303ce012c07e40b5872a012c38b801b021a02d40d6890d11c6074c453410d8096315452d401b9106215c43b81a102ea043400d8862816b25fc0f189028147030c01984bb00961c5c01980c30146038c0ac8077017a01740f381fd02ba02d2071c1330485028e0258be680e7030c05e805900ba00cc0f3804b0e2e1ef40398113014613ec1c787a109a20e8c0fe880a8147079c019805d00b201cc02580fd03ce00cc02e8059018601cc217804b025a165456e83ef01c61174051829c81c710bc089823480e7012c3de80bd01861c5c1438159000a01dc0ae80b5026607f4565838101c61174039413384e206bc0d9885481c7030c565838108ba2e8a019c1e7009603d416982d5165600cc0ea80c300ba016405e842f03ea04cc56583bd1746125422e84150f860e041ab85730886038c20f41f583ce0b4c16a804b165600cc0ea842f00ba03d4096859515ba0fbc00b8aca83ab08440fa81c38412070c0c181851041070e55088fc8067079c07a8461006501ce59c812c8067052416a82d303ce03d40e1844f00e600cc21a80c30dee04241f78c9c8387079c16a82cd0f3e06a20a4c1e702670b4c00b41298b962bf208ac1af0366213a07cc29305221c0a057c42f0b25019e13687270e720a5414786f3054a1c8202fc149055607ec09440178096294c16a805f18fa09ac02f804b14a631f400b84d307e20b54096401780961c5c11f82d514a6017c63e8017015e045416680f90266019c489413381f2012c38b823f05aa294c02f8c7d002e02bc08a82cd0346223c033c12d01ea11840258a5300be31f416a865d025e019a07cc0f508c2012c38b823f05aa294c02f8c7d002e02bc08a80f9025a04bc32e40f98266068c47e80f9119904ce43d80f9109102be3cb81a30f5d005e0258717047e0b5408a88f5015e255c00b80f5025e118432e8183053d02be11f804b14a6017c63e82d5059a25ac4ab80f5119e03e4033c06715ba3272033c2cd05aa11841368133023a281436581d501e5017e11f804b18aa03d422e805f07ee02bc1f984f906ee27c426980f514ce131416a873700961c5c14f806712da14ac4b9406780961c5c1368b9880bf03d422e82d5047e012c38b81c3025e109c033805f09f2134c08a429f913224640d1896e853b0f7c62a849907da282420b89f2847f012c2ed8113053206a2108c23f053a05ec108429d904205dc47e429998aa13e42668ae085170b44166804b0e2e0014143828917ca3412144c28903421a2a144c90b034e216a143c2871216216c0d9891c850f0a1c21689ba850f06bc0d6889c84e324540d6889281eb012c13882d305aa09ac07a427181ea012c507426b8fe604b20d2c26d0c0103d602587170d261cdc5c782d501ea251c13581a9059a0694393889704df0a2c390426b94f606a207ac04b0e6e2e3c34980f504da0b5416689c900962fa45cb88cb03b2275a07ac2d5059a012c0d48a7b01e9098e67e8716831b0a1c0c641ff8a9e18d20cdc19b192e07fc0ca425f88e22e4a12dc80f125e0604473425984c61a5a129c00513310936137871684670a845c4421d858e001210cc2890dfe0a1c37d420182762fba0ffcaf916cd07e6168801283c705d449c41e1940228f20edc83f02ee25320e2c7b10fca06143c541638afe11e41128223049630a20a8c17f109504563cc87b08223043c42181b31151043e0d781ad108d04364268867030621ba082c355070103f662a84910f8503764f88c4c815f1334119404b83c2012a02bc4730339012e02b82a50de6078c06e804b015e054410c40dd83c6015c02585db015e080405fc42f0a6502ae091825a80971abc0a880ab00961abc06e872703c61cdc5a6869f0cfa02fa06ec0570d9a15d41388a690c760414312404b8156015c35781e300961b9452885070d3e19f42da810e8157015c13880ab0e71012e14f804b0aea10bc0748ca30c7608940ee8a5a815f015c13880ab80960a9c2f282d880af1c840f180af00ae02ac0d480de817f1cbc5848736815f02bc0f1842900ae02ac00c86e50d4e08043cd86da815f) (q (ReplayFast.packedGroup 6 0x178c076800918f2005c08b87270562099407c40ed825e00642f18571057e005c65b821d026a322c5e88ca701d904d600b821d00320afc65b842f0bc615c462b8727087e114c2d0826519de016433586510f8d04be2f182bf002e1b3410e81530de6252439382650e35045e36680ff82a61bca07cc27904a503b6076893e801331e400440f584ee096202cc059155500ee081803a807b00f402540ed84d217e2073c43f0f89038615d8b1a81af04746788b670901011e0bc88088023011c00840cf83220dfa057c0bd03e1027625280ae811728e45ab8d0280c70c44031401f8626007c241836704ad01fe54d85d880f310bc06d406f81f2086202fc5831389014e069865f19d62baa00dc57d044d005e00b872b00362fd402f86cd085e014c11480e700de05bc03780170e56017c3668053045629a4217822901d22adc2ba801b044608941258a0d18521a6423a84c500120ae2037c05f0d9a014c00b872b045629a41148abd01d210bc0ee816280a7014c39b80170e56006c04580ce80a7005c395801b04c21bcc045872704f6045c04e80530e422fd402f86cd0b3a119c101862f0c6218cc30286270c861914340824704922de403781f30e5e1184177873507ba11640b48213099216e41a584e1070210d41c183a90e5a0b6c25c84210355014e00d86f3002e1cac02981550d5d014e03c873700be1b3411b857501d2006c37980170e56022c393827b013a10bc13080d7156e18ec53487350e5a012464080cd084212e418f82cb0e5e18cc0298a930c8a0ea418e873280f3022c02f86cd001201e439c40098bc6002203cc09d04c2005c395801b0de6022c393827b059618bc54186270c0a18c402f86cd046e045c21784670b3e170c03f8bf50806062c5348abd01ce050432f812f0e6a021403c834b02d1022e04e805f0d9a006c37980170e5609841268123011603a411b8285059618bc3188a830c86038439b8c790e7205542cc86af16e231cc5798ab70e5e1cec39940e180361bcc00b872b050a022c02f86cd046e093404e842f04c213a40c684310e7215841568b470d3215044c3408b80361bcc39080170e560a04126809d04c20b2c317861515060a6c39c81090b4a006c37980170e560a0451589f50a061ccc0458ca0813b006c37980170e56027439b834f01da31e42d28a2b0e4227d4281828501c21ccc653808b03bd03b600d80170e56027439b80cf819e17e45fa40098ae211ac217840701d208dc56888050012143406b81bd0569027600b80678bc21caa02fc01b0de6005c620401b802e1cac00c86cd0036055c357401b802e006c1a780170036176c68481eb002e016e39585e10e6d006e02d801b13fa326400b872b003203c40cf872104ea0984165862f1506033c00b872b055e0a0c39c401b80b6005c395801b01ca1ccc00c8261010a017c390819f04fe0b2c317864d15060e7439c806712921c9a033c23d019d017e00b872b010a006c072873305562b7c3938b990ce61ce42cf81b080b717e400dc0170e56280400c811d04c21cdc00d824d0e4e09e402d8b1f033e0b2c3188643144a1cbc0b987330a12017c64c823b02d6329c49885cb125d017e00b872b003609343938019023a016c58f872104c209e40cf82cb0e6e18c43218a250e5e05cc39985090c5e18540428ca080b7005c395873700321b3413087390462063200dc737002e1cac00c8261019e0aac0cf818d00be1ce200bc2d504da1c9c02d86f30522005c025801b0e6e13a4166809d0292272202dc26d0e4e0b3404e805b0095005e025826d0e4e0b3400b809d16be016e15281a516ea1c8200dc2d3003609b4393806701da09ba00dc26d059a005c04e804b03ce2e645af81a512d5005e04e804b00361cdc27482d500b6333c1148017059a272202dc2d500321bcc1368727051a019c02d8720803717a407a806700321bcc136801b0d5e027402580ff1732021c4b58209119103fe07a801904da15a415e40f580321bcc136872700361abc025814301fe1c8204ec09d0de602ec07a8067013a1bcc152872104da012c5cc822f05a60b340dd40f5813a1bcc152826d0bb6012c1548cc9034a2f443908ca90e4d0276136809d0352079c04e804b03521c9c09e86af01fe2d7c2b48720813b176c44b872700961c8404e80ff0d5d02760258721054e1cdc07a8727051a02743998b990272022c09a42a78e4e1c8402580ff0533079c357405f80be29820f5c0cf0bf1017e1578b8303d6017a004c57d08d603a421782370726178c597850d100a2a140de80091665027604e8a9309360a6202fc09700bd067e573872a80a70bbc23080e90c7608dc5348ab700a62afc32f419b833e066a14cc19f053101ce0cf807281bb067c06e412b82561c5a151c19f1655012e02587168377067c0dd4205833e08120b2c19f02c9024e0cf8092811f067c047429f833e0e1214ec19f0d550a560cf83fe807b067c01e4293906e1c5a147c19f14690a260cf8c5e84e7292438b4271833e2a72135c19f06a1090e0cf8c5a847f067c5eb4235833e1fca0f7c19f03dd085e0cf8c9684230f0438b4209833e2fa203bc19f00ed07f60cf8b3483f7067c52a41f5833e2f620f6c19f172d07ae0cf850083d3067c51d41e3833e20f20eac4f10e2d06fe0df8716836f06dc38b41b983721c5a0afc19f02bd) (ReplayFast.packedGroup 6 0x5c01c882b00ee267c4d38315024a00fc46180450a42029c0f385f901ba176c2a88545135e0d0c4db86670712007c3aa8185030e076407a4077802e01dc08a412f802e047a03bc017007220ac2fc83b5030a241201cc017024a01dc29080a7007217e405e88f9178a030c0b78885118626dc4d789a708e20e2411f863503c6007c4cf8a3d05f1049600b807712760494415812f133e2e7c4d785f9076a05e4482412f802e24ec092882b023626bc05e80c3110a230c1b189a6824b005c0bf8115822a26ba08fc5550169046e00b81158aa202d206ec017016901de00b80dd0bf218d403b8b3e8227005c31e40dd81ba17e2074c53f0a9a1742037c01701d201ba087c017050d021e220844d0246021a05bc0170439024e00b813080f70094087405f81261ffc02f87cb0ff1017e0c288d8807b2174494836b125900760fd803c800303b42f081130012029c00b8999058a26244478131022a046c489801d016e00042fd860b090a017a000c00100f60d7c036858f12d627040dc836b139102de089888f002e266409881150012046c489801d057e273405b848d018603040ad8835119218342f781f682372b1c0df89cd0b62272208ac1ad0486244a089c2c10223005c00940b7802e004c00b8b03022203b4160811508c2044c08d89c90a6202dc4e2411b9832307c04c8272822b005c5c582650e4d02de2528afd021202dc139411388c2110421e80ed002e272c2958527138a27245198491183e327c2628b450a120162088c9c3058226b2046c131011a04da087c42705fd03f607e81f0821b281409b40ff833a14742d140fb887210ec33c40938ffe060c04940f989ce31a207ac1b50c260b2a079c11d14621202076c0030e6d006e33f801a81c709d464886f4809f01140218617184d00f601e804e808f011c07140e985860012023c047128205dc4194047830a011a072c18502f22032071c90d11ba05fc3fe40b982be18d204dc91911d205fc401409382fa061c3fa409191ca245c0bf88008113057c18384ca807b022447781ad0079023e02580030131022602781a7007b013c43581a110a5003e16a80b9001e18d416a82d1017203942f2800f007a079c025809901120bec098826b0c4a047c39b87c101d21b241e183a3152600b40484089809603940f380ec807b079c02586350c7a0262007c0e503ce012c07985e501ca079c05c82d105ae0b5402580df17f2023c071800f0f0e00f2007c0bd0186003c04981d9013500f6044803d053e020a079c1fb01db314c04c40e992d222340d1891081cb012c2f4819881c7243c44581ad1325022604487e30306061c3f383af0366200206fc4610c4a2e2c0908194817f26040be893a81730b5405140118826103c1f18010816726bc4158187130102c60988625004a27b2055c4611551022604488748137226c4db81ad1235023e3eb8793035a1eaa045c0770f6e021a044c11510f206b447d408780ee085c52c8194807b04341b7400f822203ea001c087007a005c0078255000615740554003802e021c01e800f04aa02fc4ec8b770005003e001809b0096039405382cf001e0a8c5af400f801e000c16882cf010e00f404d80bf01ca029c00b8b5f1646048c2178be3193a180c25f808b13ed003e00180bf17920b3c007803d0096005c04780b10112247a058c03d002e152c31a408f817e329a044c9250306235c0d3884a801f021c01e809b017e000c07280a7002e07e412a821b07f2003c09187a2810f026c05f8087057a000c025803d0bce03d2043c0870006012c00b80ed010e005c04780890a9a094a047c09b017e01c2044c087007a02fc001804b01ca153c29f8089034225940478ca71245023e5e48bcf102a02c445a408991de24440e881cb114a2f3c46e4087807a000c0258017052a18d2038c0f30dda0a5c38f403d8006037c11c80710006012c04780e5014e005c16c854d0a8a1554071803d016602e4074814480e3000c025808f013602fc07282d100e213b410481ed03f6085c15e828b0ba2044420c808701120d64378407184a2000c168804b011e037c00b8cdd0c4a03e40c9807101fe044c0bd40ff8136000c02580e5002e0a1c0028111010e1bca07cc00305a2012c04780bf053a026c07280a7002e0a3c08d828708e611ec002856b021a04b41dd8c3101c602cc05c80e9821e210a06fc0e90137000c025801708da006408e809b01be005c001809b009617a407ac01717321c9c133813281e3099c39340ed83fa04c205fc003054a000c2f480bf01d32d74072c2990007000c395409b9702026a06fc19b0261026e152811d0096324c15082330692081202cc2650e45000e00180098d5e0afc0c48cb68007000c61d80090e7216642ef801700b2048c312872f04021cd42fc826909d62dc40ac86950e421994074823714d22adc030c0cd024a1cb202cc72700c2026c00480170d9a1ce410087350bf203d439080e9046e18ec5348ab700b2033439684610e5e302456d81248007000c379409b800603fa030c01704ca0012001c0090e72026c06f801700322c74072863d03c211b439386cd0e6a1cbc399827d0b3e0d3400187210aea03c44fe808500c2142c5d6872d0d3e10ac3298c83083d026e004809a81bf002404d80190556002439c86cd01be1c82004c0ed045608c400486cc81db)))) (q (q (ReplayFast.packedGroup 6 0x7e2a7854b0a9a011400280cb0156014401f83190e5a29b4212801f068d03c61a2872c81d30f2c3964045800a032c01f817f008903966308007051d005e1a180170e59038e1e8872c81c30c1439640bf89d2052205cc3a9076e0402007c00f01c5024600781468117003c57a4075801e08ea039c00f0eb901be007875e80c3003c36a405d801e17aa025c00f057100ce00782b2803b118400e84510061007600c81910701006600e8031088e008c1d483b5010e006200ec04b006213bc2a68073001e111c226845308820a24019811d024601bc15c801c809700c4229804b093613bc2bd80e88097003c0188453088e11342208023079e07bc2a385d5011602d425181968083045409c8041035e0392020c139022a02440d981510fcd007e20d8a40803304f4078400980ba1cb2000c001028a1cbc23081030e4e09940884001828a0024000801f0262045a000c00f00321ccc1af81450012000c02580ed0e6a010437981530d9a04fc2178a6f0e5a03d427382dd13a202e40498c171486099463e80010e4e201403a8c3301c1010639a80190e6605140048003009603b40308c03012e198c20d867d025e0e841d383a901f100660768145017e006402086f2817f03b41d68387028a0024001804b0d9a054c37984e70222099439380bf0e721b242828599071505261348014828b003c3954061825e024c54a806082870d4c080cb450e5902e600280b8817f169415781010b36156c05f4141801e14842f58110827f034c049410984ca087a047c005006501ae00781c080cf003c084405b887e114c054404b801e016a01cc45f0205004e007806701d9003e0098a7b0072004c629808f001e012c0498243021d01961d3806a802f005c032413d802e07fa00ec0170039043600b810c811b005c04640f3802e03ca09dc0170275032e00b80ca8273005c16440b1802e02c209bc01710e100ce00b803281bf005c06f40e1802e0382073c01701cd01ce00b8072826b005c1204133802e0eba098c01703c104be00b82fa8257005c1b74129802e308a092c01707d1047e00b812a800b005c002411b802e0e7a08ac0170fc5040e00b8b8a8203005c29140f7802e33ea07ac017185d03c600b880a81bb005c51e40bf802e2a0205ec017147d02e600b89a2816b005c31a40b3802e1f42057c0170f9d02b600b898e8157005c3f040a9802e04da051c0171349027600b893680fb005c480407b802e097203bc01712b5014600b89ac808b005c49f403f802e20c201cc0030351004e00b800f009603c40094031802e1892013c545198d007e00b8cdc802b005c05a800f002e02d400b801f136e00542a281f0803f005c00f8031004e06dc4af4027802e009c0e888c28063005401881c0804f007c03680268063005c0514027802e009c415801f135e02cc0bf893b02c22df44af81cf1325009e00b801f002a1f5c3ec80311426009c5e74031802e007c00a8039038206dc4af81cb1275007e00b80311056007c0018039015d00c600b89050062005c0284031802e007c01889048077005c055401f802e241400f8017002a00e44ff80b48073005c01c402986220fba00fc0171186221428189a7015a0e2401d882b007e26bc4ef801f133e00a40c189808053005c01480150fae1f64080817912761eec19a8bfc807f005c01d882b178e24ec0ba803e8077005c46189a70712140c0c289af0076005c4618885134e02b400a899f06fe0c941b389e50d7900ee00b87d70fb212540bb893b0236020a01cc00f0169005600b8045135e00ec4828015118600e40c1818502f22604415893b018623e452d8bc9134e277c4db84b5041e08541c483a51326053409f870c808b005c01d89050fae1f6403d847100fa20ac03b893b02da05bc02281811302162c0b84077802e01f403b882a807f00fc4c0407d802e027403e89b6813b005c00a88c3178e24ec03d803903a6264c09480b480fb005c5e3893b002a19da03dc017002a230c3ec87d70072020c49d803b0c6a241403d882b02ea260403e81d7136d01f62d484a5142a02743e185b702ba160c247407b802e1f643eb8039010624ec03bc03b02ee2412024c0170be500ee00b8131002e01244158cab002e01dc025807d12be012441580c3002a230c01c89af03a226dc47c80bf1856040c251825f15fa08ec2be807b0d1e00ea03bc017009220ac06189a7110a005403b88c280fb005c024882b0186269c4428015118606dc03bc1f5076a26bc1b1899e8093005c02489af00db005c0c74049802e012400a88c3096e05fc059893b02c2257c00b81d1039207344db893b07fa264a01fc5870169005600b8015120a02f4415803f00a306144d7403f802e005448280bd105600c652381771275005600a81b703d211cc0af4015802e18d406089a7017a20ac01c87d70fb2005418c89af0152037449d8587029d005600b888512be01b431a80bd1056005406089a70072029c3eb87d9007e02e44cf834306ce02a424b893b00ee00c403e80508173005c3f6863480ef005c07b8c2b11a500fe00b8635014e00fc4cf84bb103100fe00b888512be01b431a89a706ce17b4098848b158e26e201cc017024a00e42fc816f08e200fc13880b8807f005c0928039178226dc03b812f178a26bc4cf89a70a42029c4618389003e221201cc017023e) (ReplayFast.packedGroup 6 0x14840414023819e1cda010c5210131007e08f87268037040c39340198a4228ca009c521183d00462908976801f14841b9400d8a42305a005c52100b9001600180fd000a001c0c880f6800b000c07c8013003203a42a985550a9e00ac002803d036622643f783171121000e008800308c2040c012800b002603d4061800f001a0174010400d801e000c061800701ee118408181d50232138404980cd0e4e009400580f30122006c3258293001a00cc31d801f0b3a008c10381328047004c54c803f0ac216cc030401b8006001c07b811903aa15ec00780c3018200c40908461020630b42708093088e1134012800b01ea1cdc0798091075211e4086801b003e12e408d401b8026140c25885370cf6190c011801b004e01ca00dc4b1095e1c9c00981270036041c06c859d00c2116400f85b8804701c40198046803f015c393400b8022002c007c003000e06fc07b400b804a000c0088007096e03d439b801301e6024406182630062016c07b844d088e12440418109001e002c2c38145008204aa005c08b0015004600180f500cd000e00f800300ce1184049812f00220df200fc461003e00c4097802306fa133424d809700f200a40628055016100a622680030b1a04544f6401f88c2007c1a98ae306fa133424d80310052024a00fc01f0006097c018809300461334014401f88c2007a016c02f0e4d0046003865b093600940088461026a00c422684470052050c01680c5014a01e408a402d813611840168009011900a6223844d005a00a406f83f507d627b408a80c514e600da008c46103aa0412006c57b00fd002e41a894502ee244a003c00b01fa004400980070156021c04f80850fda155400640118016004c00380ab013e1fb4039855501f900360e181c50cb200d2005c0070122038c0558087013e0214049802d0b1e004401c8699012605ac0b6800b001a010c2598aeb01b602f4223835c807303ec054844d088e00d60b88c268023001c00980ab013e1fb403987ed000e027c0558093005a0244043808500be1df4008849b17fe2a4401c80d5026a01d4032867f006a0882008c007013e1fb4055877d00be0304049802d004a038c0438085016a01742b880110876117c0634011826a040c00880ff006a00ca01cc3df09521522010c04b0f82265a003c7ed012600b401c80b5004204d4081819d08e6001a010c37508be035a003c7ed000e024c0168039016a000c06180211522037c018803b026a0f7c1f58447033a11dc0408727009e04e402bc265028900e624d810a800f01bc07e854f0072015c3f680070169015e01c80fd0a9e01bc3f680b500ae117c072403980de00e404780d680df03f41ba85530a8e155403780a90117114c091811d011501be3f68211002602a42298123023a01bc00780a7026e262448981831389039623981350339015e010813b01c9001e06b80e5000e015a08aca73049d039e0968a4f00b90286073872680df02840374113855a1c9a087c0e1004901be007808b00dd042e1bb8020821312940404063968e1c9a01bc03700c5038600180fc8193038406440a7814e0dea07ec0a701f903e605381988143029c050406b814e01aa062c0c50d5d024604886ae8113022435740e381c61aba02ac0550d5d002600486ae81eb0f3c35740f387861aba060c0c10d5d030e06186ae812b02543574025804a1aba075c2790211039618882f081bf0c4417b40d786220bca065c3470e59032619f872c81570cbc396409f86621cb204dc2e50e59025e174872c81230f343964089878e1cb2043c3210e590216196872c80ab0154396407b86121cb203cc42b0e5901160948045055a2762039c09b03b6061404f406f911e31c44644065841a082a030c70f0dc6054c037403d93aa210418b89d08057030c035400f801e1f02012c0030226009404b808501da1ccc0a282450e5d00960338093004a00ac0db80f2804b018408e807913fa021c0a582af083602a422f8093025e044c01280b517fe03cc1e483a9007a12dc076872f0e4e07940a24061823a016c03c89fd083a021c2e8841b081a33c4049812f1402044c2c0858f007a031419f8b9a807b030c032402580f606e408e807913fa10740438adf0e4228040b5814b055e103467880eb0152117c049811301ae009403a83c9005a164c1d484b70e6e018401e80730122142412d403d845a02243a6816700790226132812a80c3018436d81e50da5021e03d8079023a052c1578cf10152117c04981130b96097c0438ba7016a2d9c28e407b80f204740a589fd083604bc1d385cb00f6021e03c8093005603cc0b281b680f7047403c814b025e27f420d83a70b9602a422f81130a26024c157840d19e2290c05a8b67033901e6001805d0001016606480590b261a645ac4059884e01e2022c12300f5009608e8093004a02f2020ccf30762016201fc47d1536159c59e401f825e0df2002c067007e010400f85550009007e01f8041003e005c2a88005800a043a020c01f0a9e152c00b403f80ce007c11a80170aaa0224022401f80d6001404383b50032007c05a810f0aa200fc02081e3053e0be2043c087011f00b40494087807e007c043881705e6037c05a4087803e0054097846317f100fe22f801f012602a41da8447010e2f8200fc0670a9e153400c854b0216007c0728b27011d)) (q (ReplayFast.packedGroup 4 0x3401d84d1007e0ea405b810f000601a401480dd00c22a3c010802e80530254186400d828a00741d4803d0002005405b810f09321244010802f004a01e42138061009201a2000c145000a0994000800b004200340878116803f1b840a9870a802315c4008401b8196001c078400d8ae211ac04980d301a210bc02d801b0876014c00f802d022602840158a3900b2003403680b4804b164c0968571001500860a2802102aa055c05d86f28043007411480010bb605140058587000a009408b82370126016c0978589007a010c00d80fb0de60a14653804d1286252c2e580290062253c0108732809b00340dc802a809700f4026403380aa00ca018c0890201003e24d800f007e0402011c02301d900be01880ec800703b4001802e808f02e40764045828203b2021c0eb01d9009e01380ec80830794076401980060064076401381da000c009401181da000c008400f801e03b2006c003001a03b201fc0ed00062ef201ec4e701d900ee0018a2301d900e61d680ec806f0edc0764035877203b2014c4b901d9008628480ec803b000c397400b801603b2002c00301da008405f4003803a001401480028047172c005401d80d6000a002c005003a008a019c07b01e100c629080e6805f14845e1402b808a1c9a014c52101f9007600e8736804f) (q (ReplayFast.packedGroup 3 0xc01e8001002a004c05b8005000e01440dc8009002e296c03b8125013a008c0e380ac801300740a280010006001c051803d002a00140df807d016e014400582db0936012c008863104ea060c1654007803a0514001803d000200540878005006a00dc01c80790012003c38581530dc200840034009803a051401b8079007200d40018001021e005c0648009003d000e0708145003a00f40008015001a00fc1d48013000a000c25b81bf01860104022811100c6161c0b6812a800f0024077801a8007000c0a2801d007a000400a800d00760014010800700f2009401980dd151d000e0a2801d0126033401e8001002a) (ReplayFast.packedGroup 1 0xe803d00020054002801909a2134c248803f0006001c01c80470e65001e05780b3004e0492002c145003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18971 : (runProg 6 (evenMask 217) (s18971,get4 s18971 0) p18971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h48 h70 h78 h84 h87 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4449 u26 26) u48 48) u90 90) u112 112)
  have u81 := (R (R (R (R Z4450 u26 26) u48 48) u90 90) u112 112)
  have u33 := (R (R (R (R Z4451 u26 26) u48 48) u90 90) u112 112)
  have u97 := (R (R (R (R Z4452 u26 26) u48 48) u90 90) u112 112)
  have u20 := (R (R (R (R (R Z5347 u26 26) u48 48) u84 84) u90 90) u112 112)
  have u23 := (R (R (R (R (R Z5516 u26 26) u48 48) u87 87) u90 90) u112 112)
  have u62 := (R (R (R (R (R Z5645 u26 26) u48 48) u90 90) u112 112) u126 126)
  have good : Claims4 f s18971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6789,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1368,(R u43 Z2223 43),Z3382⟩,⟨⟨(R Z272 u14 14),(R Z7003 u70 70),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1578,(R u49 Z2523 49),Z3831⟩,⟨⟨Z599,Z7455,Z599,Z599⟩,(R u43 Z1801 43),(R Z2786 u126 126),(R (R Z5272 u48 48) u112 112)⟩,⟨⟨(R u20 Z1003 20),Z7737,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z1993 u70 70),(R u124 Z3089 124),Z5978⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6847,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1409,(R u43 Z2244 43),Z3575⟩,⟨⟨(R Z350 u87 87),Z7068,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1601,(R u113 Z2557 113),Z3885⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z7492,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1864,Z2840,(R (R (R (R Z5593 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1100,Z7779,Z1100,Z1100⟩,Z2044,(R u109 Z3143 109),Z6296⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6880,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1468,(R u109 Z2317 109),Z3641⟩,⟨⟨(R u88 Z389 88),Z7140,(R u88 Z389 88),(R u88 Z389 88)⟩,(R u16 Z1628 16),(R u124 Z2668 124),(R (R Z4884 u48 48) u112 112)⟩,⟨⟨Z750,Z7541,Z750,Z750⟩,Z1885,Z2872,(R (R Z5675 u48 48) u112 112)⟩,⟨⟨(R u88 Z1136 88),Z7802,(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2078,Z3232,Z6426⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6953 u70 70),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1519,(R u109 (R u78 Z2364 78) 109),Z3710⟩,⟨⟨(R u43 Z531 43),Z7405,(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1754 u33 33),Z2734,(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z7602,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1944,Z2946,(R (R Z5779 u48 48) u112 112)⟩,⟨(R u88 Z1241 88),(R u109 (R u107 Z2140 107) 109),(R u62 Z3279 62),Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6798,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1388,(R u107 Z2228 107),Z3465⟩,⟨⟨(R u23 Z310 23),(R Z7008 u70 70),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1582,(R u49 Z2529 49),Z3868⟩,⟨⟨(R Z612 u80 80),Z7459,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u107 Z1819 107),(R u23 Z2797 23),(R (R Z5287 u48 48) u112 112)⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z7747,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,Z2006,(R u124 Z3097 124),Z6026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6851,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1413,(R u107 Z2272 107),Z3591⟩,⟨⟨Z354,Z7078,Z354,Z354⟩,Z1608,(R u113 Z2604 113),Z4750⟩,⟨⟨(R u109 Z660 109),Z7524,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1870,Z2845,(R (R Z5611 u26 26) u90 90)⟩,⟨⟨Z1104,Z7784,Z1104,Z1104⟩,Z2049,(R u109 Z3151 109),Z6332⟩⟩,⟨⟨⟨Z141,(R Z6916 u70 70),Z141,Z141⟩,Z1490,(R u109 Z2322 109),Z3672⟩,⟨⟨(R u65 Z440 65),Z7151,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u16 Z1644 16),(R u49 Z2687 49),(R (R Z4961 u48 48) u112 112)⟩,⟨⟨(R Z773 u80 80),Z7553,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1889,Z2877,(R (R Z5701 u48 48) u112 112)⟩,⟨⟨(R u23 Z1160 23),Z7814,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2085,Z3237,Z6442⟩⟩,⟨⟨⟨Z194,(R Z6962 u70 70),Z194,Z194⟩,(R u62 Z1534 62),(R u109 (R u107 Z2419 107) 109),Z3733⟩,⟨⟨(R u107 Z548 107),Z7410,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1770,(R u62 Z2749 62),(R (R Z5217 u48 48) u112 112)⟩,⟨⟨(R u23 Z953 23),Z7609,(R u23 Z953 23),(R u23 Z953 23)⟩,Z1959,(R u124 Z2986 124),(R (R Z5807 u48 48) u112 112)⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),Z2178,(R u124 Z3308 124),(R Z6718 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6805,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1392,(R u107 Z2233 107),Z3517⟩,⟨⟨Z330,(R Z7021 u70 70),Z330,Z330⟩,(R u23 Z1586 23),(R u113 Z2549 113),Z3876⟩,⟨⟨(R Z616 u80 80),Z7465,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1837,Z2821,(R (R Z5303 u48 48) u112 112)⟩,⟨⟨Z1076,Z7771,Z1076,Z1076⟩,Z2021,(R u124 Z3101 124),(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6855,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u20 Z1430 20),(R u45 Z2300 45),Z3615⟩,⟨⟨Z360,Z7094,Z360,Z360⟩,Z1617,(R u113 Z2614 113),(R (R Z4844 u48 48) u112 112)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z7530,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,Z1876,Z2852,(R (R Z5631 u26 26) u90 90)⟩,⟨⟨Z1114,Z7788,Z1114,Z1114⟩,Z2055,(R u62 Z3176 62),Z6348⟩⟩,⟨⟨⟨Z163,(R Z6937 u70 70),Z163,Z163⟩,Z1506,(R u109 Z2326 109),Z3683⟩,⟨⟨(R u78 Z486 78),Z7257,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u88 Z1660 88),(R u113 Z2713 113),(R (R Z4997 u48 48) u112 112)⟩,⟨⟨(R u16 Z782 16),Z7584,(R u16 Z782 16),(R u16 Z782 16)⟩,(R Z1913 u33 33),(R u88 Z2884 88),(R (R Z5743 u48 48) u112 112)⟩,⟨⟨(R u23 Z1164 23),Z7829,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2094,Z3258,Z6580⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6967 u70 70),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u78 Z1559 78),(R u113 Z2506 113),Z3769⟩,⟨⟨(R u107 Z557 107),Z7417,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1778 u97 97),Z2770,(R (R Z5240 u26 26) u90 90)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z7629,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1972,(R u124 (R u107 Z3031 107) 124),(R (R Z5828 u48 48) u112 112)⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),Z2202,Z3325,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1397,(R u107 Z2238 107),Z3540⟩,⟨⟨Z341,(R Z7030 u70 70),Z341,Z341⟩,(R u23 Z1590 23),(R u113 Z2553 113),Z3881⟩,⟨⟨(R u45 Z637 45),Z7482,(R u45 Z637 45),(R u45 Z637 45)⟩,Z1856,(R Z2836 u87 87),(R (R Z5449 u48 48) u112 112)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z7775,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2032,(R u62 (R u45 Z3108 45) 62),(R Z6100 u70 70)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6868,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u124 Z1458 124),(R u109 Z2313 109),Z3620⟩,⟨⟨(R u16 Z368 16),Z7136,(R u16 Z368 16),(R u16 Z368 16)⟩,(R Z1622 u87 87),(R u20 Z2647 20),Z4868⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z7534,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,Z1880,(R Z2865 u24 24),(R (R (R (R Z5646 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 Z1125 88),Z7792,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2065,(R u62 Z3182 62),Z6410⟩⟩,⟨⟨⟨Z178,(R Z6942 u70 70),Z178,Z178⟩,Z1515,(R u62 (R u45 Z2335 45) 62),Z3690⟩,⟨⟨(R u78 Z503 78),Z7401,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1674 u80 80),(R u113 Z2720 113),(R (R Z5024 u48 48) u112 112)⟩,⟨⟨Z883,Z7597,Z883,Z883⟩,(R u109 Z1930 109),(R u113 Z2928 113),(R (R Z5763 u48 48) u112 112)⟩,⟨(R u23 Z1168 23),(R Z2100 u112 112),Z3263,Z6588⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6997 u70 70),(R Z244 u70 70),(R Z244 u70 70)⟩,(R u23 Z1574 23),(R u113 Z2512 113),Z3826⟩,⟨⟨(R u16 Z577 16),Z7448,(R u16 Z577 16),(R u16 Z577 16)⟩,(R Z1782 u97 97),(R Z2782 u126 126),(R (R Z5253 u48 48) u112 112)⟩,⟨⟨(R u20 Z993 20),Z7722,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1986,(R u107 Z3041 107),(R (R Z5856 u48 48) u112 112)⟩,⟨(R (R Z1302 u81 81) u90 90),(R u43 Z2212 43),Z3373,Z6783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6792,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1369,(R u43 Z2224 43),Z3392⟩,⟨⟨(R Z273 u14 14),(R Z7004 u70 70),(R Z273 u14 14),(R Z273 u14 14)⟩,Z1579,(R u49 Z2525 49),Z3854⟩,⟨⟨Z605,Z7456,Z605,Z605⟩,(R u43 Z1802 43),Z2787,Z5276⟩,⟨⟨(R u20 Z1004 20),Z7738,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R Z1994 u70 70),(R u124 Z3093 124),Z5994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6848,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1410,(R u43 Z2246 43),Z3577⟩,⟨⟨(R Z351 u87 87),Z7073,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1602,(R u113 Z2558 113),Z3886⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z7493,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1866,Z2841,(R (R Z5601 u26 26) u90 90)⟩,⟨⟨Z1101,Z7781,Z1101,Z1101⟩,Z2046,(R u109 Z3145 109),Z6298⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6886 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1471,(R u109 Z2319 109),Z3653⟩,⟨⟨(R u88 Z398 88),Z7141,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1629,(R u124 Z2671 124),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨Z764,Z7542,Z764,Z764⟩,Z1886,(R u88 Z2873 88),(R (R Z5682 u48 48) u112 112)⟩,⟨⟨Z1139,Z7807,Z1139,Z1139⟩,Z2079,Z3234,Z6430⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z6954 u70 70),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1521,(R u45 (R u43 Z2393 43) 45),Z3712⟩,⟨⟨(R u107 Z542 107),Z7406,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1756 u33 33),(R u62 Z2742 62),(R (R Z5042 u48 48) u112 112)⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u90 90),Z7604,(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,Z1950,(R u62 Z2952 62),(R (R Z5782 u48 48) u112 112)⟩,⟨(R u88 Z1242 88),(R u109 (R u107 Z2141 107) 109),(R u124 Z3295 124),Z6686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6801,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1389,(R u107 Z2229 107),Z3491⟩,⟨⟨(R u23 Z320 23),(R Z7012 u70 70),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1583 23),(R u49 Z2530 49),Z3873⟩,⟨⟨(R Z613 u80 80),Z7460,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u107 Z1827 107),(R u23 Z2807 23),(R (R Z5293 u48 48) u112 112)⟩,⟨⟨Z1042,Z7762,Z1042,Z1042⟩,Z2017,(R u124 Z3098 124),Z6028⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6852,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1418 20),(R u124 (R u107 Z2276 107) 124),Z3594⟩,⟨⟨(R u16 Z355 16),Z7081,(R u16 Z355 16),(R u16 Z355 16)⟩,Z1610,(R u113 Z2605 113),(R (R Z4779 u48 48) u112 112)⟩,⟨⟨(R u109 Z663 109),Z7526,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1873,Z2846,(R (R (R (R Z5612 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1105,Z7785,Z1105,Z1105⟩,Z2050,(R u62 Z3169 62),Z6334⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6932 u70 70),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1493,(R u109 Z2323 109),Z3675⟩,⟨⟨(R u65 Z446 65),Z7169,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1647 u24 24),(R u49 Z2688 49),(R (R Z4980 u26 26) u90 90)⟩,⟨⟨(R Z774 u80 80),Z7557,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1890,(R u88 Z2879 88),(R (R Z5712 u48 48) u112 112)⟩,⟨⟨(R u23 Z1161 23),Z7816,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2087,Z3246,Z6446⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6963 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1547,(R u109 (R u107 Z2420 107) 109),Z3735⟩,⟨⟨(R u107 Z551 107),Z7413,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1772,(R u62 Z2754 62),(R (R Z5235 u26 26) u90 90)⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z7611,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,Z1962,(R (R Z2997 u90 90) u126 126),(R (R Z5810 u48 48) u112 112)⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),Z2196,(R (R Z3314 u112 112) u126 126),(R Z6722 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6809,Z35,Z35⟩,Z1393,(R u107 Z2234 107),Z3531⟩,⟨⟨Z331,(R Z7023 u70 70),Z331,Z331⟩,(R u23 Z1587 23),(R u113 Z2550 113),Z3877⟩,⟨⟨(R Z617 u80 80),Z7467,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1849,Z2827,(R (R Z5306 u48 48) u112 112)⟩,⟨⟨Z1088,Z7772,Z1088,Z1088⟩,Z2022,(R u124 Z3102 124),(R Z6086 u70 70)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6858,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1445,(R u45 Z2309 45),Z3616⟩,⟨⟨(R u16 Z362 16),Z7098,(R u16 Z362 16),(R u16 Z362 16)⟩,(R Z1619 u87 87),(R u113 Z2616 113),(R (R Z4854 u48 48) u112 112)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z7531,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,Z1877,Z2854,(R (R (R (R Z5633 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1115,Z7789,Z1115,Z1115⟩,Z2056,(R u62 Z3179 62),Z6350⟩⟩,⟨⟨⟨Z172,(R Z6938 u70 70),Z172,Z172⟩,Z1507,(R u109 Z2327 109),Z3684⟩,⟨⟨(R u78 Z496 78),Z7261,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u88 Z1662 88),(R u113 Z2714 113),(R (R Z5007 u48 48) u112 112)⟩,⟨⟨(R u16 Z783 16),Z7588,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u109 Z1918 109),(R u88 Z2885 88),(R (R Z5746 u48 48) u112 112)⟩,⟨⟨(R u23 Z1165 23),Z7839,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R Z2096 u112 112),Z3260,Z6582⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6970 u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1567 u90 90) u126 126),(R u113 Z2507 113),Z3773⟩,⟨⟨(R u107 Z558 107),Z7419,(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1779 u97 97),Z2776,(R (R (R (R Z5242 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z7631,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z1975,(R u124 (R u107 Z3033 107) 124),(R (R Z5831 u48 48) u112 112)⟩,⟨Z1267,Z2203,Z3337,Z6758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6839,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1403,(R u107 Z2239 107),Z3542⟩,⟨⟨Z344,(R Z7031 u70 70),Z344,Z344⟩,Z1591,(R u113 Z2554 113),Z3882⟩,⟨⟨(R u45 Z638 45),Z7483,(R u45 Z638 45),(R u45 Z638 45)⟩,Z1858,(R Z2837 u87 87),(R (R Z5468 u48 48) u112 112)⟩,⟨⟨(R Z1093 u81 81),Z7776,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2038,(R u62 (R u45 Z3113 45) 62),Z6118⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6870,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1460 u84 84) u90 90),(R u109 Z2314 109),Z3633⟩,⟨⟨(R Z376 u24 24),Z7137,(R Z376 u24 24),(R Z376 u24 24)⟩,(R Z1623 u87 87),(R u124 Z2659 124),(R (R Z4871 u48 48) u112 112)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z7535,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,Z1881,(R Z2866 u24 24),Z5653⟩,⟨⟨Z1128,Z7793,Z1128,Z1128⟩,Z2068,(R u62 Z3184 62),Z6414⟩⟩,⟨⟨⟨Z182,(R Z6945 u70 70),Z182,Z182⟩,Z1516,(R u62 (R u45 Z2337 45) 62),Z3691⟩,⟨⟨(R Z509 u90 90),Z7402,(R Z509 u90 90),(R Z509 u90 90)⟩,Z1731,(R u113 Z2725 113),(R (R Z5031 u48 48) u112 112)⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z7599,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,(R u109 Z1931 109),(R u113 Z2934 113),Z5764⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z2101 u112 112),Z3264,Z6592⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z7000 u70 70),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1575,(R u113 Z2515 113),Z3827⟩,⟨⟨(R u16 Z582 16),Z7449,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1784,Z2783,Z5258⟩,⟨⟨(R u20 Z997 20),Z7734,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1990,(R u107 Z3042 107),(R (R Z5865 u48 48) u112 112)⟩,⟨(R (R Z1304 u81 81) u90 90),(R u43 Z2213 43),Z3375,Z6784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6796,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1385,(R u43 Z2225 43),Z3460⟩,⟨⟨Z300,(R Z7005 u70 70),Z300,Z300⟩,(R u23 Z1580 23),(R u49 Z2526 49),Z3861⟩,⟨⟨Z606,Z7457,Z606,Z606⟩,(R u107 Z1815 107),Z2795,(R (R Z5280 u48 48) u112 112)⟩,⟨⟨(R u20 Z1005 20),Z7740,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z1995 u70 70),(R u124 Z3094 124),Z5996⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6849,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1411,(R u107 Z2270 107),Z3579⟩,⟨⟨(R Z352 u87 87),Z7074,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1604,(R u113 Z2602 113),Z4739⟩,⟨⟨(R u109 Z657 109),Z7496,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1867,Z2842,(R (R Z5602 u26 26) u90 90)⟩,⟨⟨Z1102,Z7782,Z1102,Z1102⟩,Z2047,(R u109 Z3147 109),Z6314⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6892 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1477,(R u109 Z2320 109),Z3654⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z7142,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,(R u16 Z1637 16),(R Z2677 u84 84),(R (R Z4897 u48 48) u112 112)⟩,⟨⟨Z767,Z7545,Z767,Z767⟩,Z1887,(R u88 Z2875 88),(R (R Z5693 u48 48) u112 112)⟩,⟨⟨(R Z1146 u70 70),Z7811,(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2081,Z3235,Z6434⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z6955 u70 70),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u62 Z1523 62),(R u45 (R u43 Z2394 43) 45),Z3713⟩,⟨⟨(R u107 Z545 107),Z7407,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1768,(R u62 Z2745 62),(R (R Z5047 u48 48) u112 112)⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z7606,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1955,(R u62 Z2963 62),(R (R Z5791 u48 48) u112 112)⟩,⟨(R u88 Z1243 88),Z2175,(R u124 Z3297 124),Z6688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6802,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1390,(R u107 Z2230 107),Z3495⟩,⟨⟨Z322,(R Z7013 u70 70),Z322,Z322⟩,Z1584,(R u49 Z2531 49),Z3874⟩,⟨⟨(R Z614 u80 80),Z7463,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u107 Z1828 107),Z2815,Z5294⟩,⟨⟨(R u23 Z1044 23),Z7769,(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z2018,(R u124 Z3099 124),(R Z6044 u70 70)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6853,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1419,(R u107 Z2277 107),Z3613⟩,⟨⟨Z357,Z7086,Z357,Z357⟩,Z1611,(R u113 Z2612 113),(R (R Z4831 u26 26) u90 90)⟩,⟨⟨(R u109 Z664 109),Z7527,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1874,Z2848,(R (R (R (R Z5620 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1112,Z7786,Z1112,Z1112⟩,Z2052,(R u62 Z3171 62),Z6336⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6933 u70 70),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1503,(R u109 Z2324 109),Z3680⟩,⟨⟨Z459,Z7201,Z459,Z459⟩,(R u88 Z1653 88),(R u113 Z2708 113),(R (R (R (R Z4986 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R Z775 u80 80),Z7560,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u45 Z1892 45),(R u88 Z2881 88),(R (R Z5727 u48 48) u112 112)⟩,⟨⟨(R u23 Z1162 23),Z7817,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2088,Z3250,Z6448⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6965 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u78 Z1548 78),(R u109 (R u107 Z2421 107) 109),Z3756⟩,⟨⟨(R u107 Z554 107),Z7414,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1774,Z2757,(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z7622,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,Z1964,(R u43 Z3018 43),(R (R Z5818 u48 48) u112 112)⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),Z2197,Z3318,(R Z6725 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6810,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1394,(R u107 Z2235 107),Z3536⟩,⟨⟨Z333,(R Z7026 u70 70),Z333,Z333⟩,Z1588,(R u113 Z2551 113),Z3878⟩,⟨⟨Z618,Z7475,Z618,Z618⟩,Z1850,Z2830,(R (R Z5435 u26 26) u90 90)⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z7773,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z2025,(R u124 Z3103 124),(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6862,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u124 Z1446 124),(R u45 Z2310 45),Z3617⟩,⟨⟨(R u16 Z364 16),Z7099,(R u16 Z364 16),(R u16 Z364 16)⟩,(R Z1620 u87 87),(R u113 Z2617 113),Z4859⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z7532,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1878,Z2857,(R (R (R (R Z5638 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1121 u24 24),Z7790,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2059,(R u62 Z3180 62),Z6366⟩⟩,⟨⟨⟨Z174,(R Z6940 u70 70),Z174,Z174⟩,Z1513,(R u109 Z2328 109),Z3686⟩,⟨⟨(R u78 Z498 78),Z7264,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u88 Z1666 88),(R u113 Z2718 113),(R (R Z5016 u48 48) u112 112)⟩,⟨⟨(R u16 Z785 16),Z7589,(R u16 Z785 16),(R u16 Z785 16)⟩,(R u109 Z1924 109),(R u88 Z2886 88),Z5754⟩,⟨⟨(R u23 Z1166 23),Z7845,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R Z2097 u112 112),Z3261,Z6584⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6992 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1572,(R u113 Z2508 113),Z3813⟩,⟨⟨Z559,Z7422,Z559,Z559⟩,(R Z1780 u97 97),Z2779,Z5247⟩,⟨⟨(R u20 Z991 20),Z7701,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1980,(R u124 (R u107 Z3035 107) 124),(R (R Z5843 u48 48) u112 112)⟩,⟨Z1293,Z2204,Z3352,Z6779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6843,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1407,(R u107 Z2240 107),Z3543⟩,⟨⟨(R Z347 u87 87),(R Z7033 u70 70),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1592 23),(R u113 Z2555 113),Z3883⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z7485,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1862,(R Z2838 u87 87),(R (R Z5499 u48 48) u112 112)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z7777,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z2041,(R u62 (R u45 Z3115 45) 62),Z6134⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6872,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1466,(R u109 Z2315 109),Z3635⟩,⟨⟨(R u88 Z385 88),Z7138,(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1624 u87 87),(R u124 Z2662 124),Z4876⟩,⟨⟨Z724,Z7536,Z724,Z724⟩,Z1882,Z2867,(R (R Z5658 u48 48) u112 112)⟩,⟨⟨(R u88 Z1132 88),Z7795,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2072,Z3211,Z6418⟩⟩,⟨⟨⟨Z185,(R Z6949 u70 70),Z185,Z185⟩,Z1517,(R u109 Z2360 109),Z3707⟩,⟨⟨Z512,Z7403,Z512,Z512⟩,Z1742,(R u113 Z2726 113),Z5032⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z7600,(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,(R Z1939 u97 97),(R u113 Z2937 113),(R (R Z5769 u48 48) u112 112)⟩,⟨(R (R u23 Z1172 23) u24 24),(R u45 (R u43 Z2103 43) 45),(R u62 Z3266 62),Z6597⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z7001 u70 70),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1576,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3829⟩,⟨⟨Z593,Z7452,Z593,Z593⟩,(R u43 Z1789 43),(R Z2784 u126 126),(R (R Z5263 u48 48) u112 112)⟩,⟨⟨(R u20 Z998 20),Z7735,(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z1991 u70 70),(R u107 Z3044 107),Z5972⟩,⟨(R (R Z1305 u81 81) u90 90),(R u43 Z2214 43),Z3378,Z6785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6797,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1387,(R u107 Z2226 107),Z3462⟩,⟨⟨(R u23 Z308 23),(R Z7006 u70 70),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1581 23),(R u49 Z2528 49),Z3866⟩,⟨⟨Z607,Z7458,Z607,Z607⟩,(R u107 Z1818 107),(R u23 Z2796 23),Z5284⟩,⟨⟨(R u20 Z1009 20),Z7744,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1996,(R u124 Z3096 124),Z6012⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6850,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1412,(R u124 (R u107 Z2271 107) 124),Z3589⟩,⟨⟨Z353,Z7077,Z353,Z353⟩,Z1605,(R u113 Z2603 113),(R (R Z4746 u48 48) u112 112)⟩,⟨⟨(R u109 Z659 109),Z7522,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1869,Z2843,(R (R (R (R Z5603 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1103,Z7783,Z1103,Z1103⟩,Z2048,(R u109 Z3150 109),Z6316⟩⟩,⟨⟨⟨Z139,(R Z6897 u70 70),Z139,Z139⟩,Z1489,(R u109 Z2321 109),Z3665⟩,⟨⟨(R u65 Z434 65),Z7144,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u16 Z1641 16),(R u49 Z2682 49),(R (R Z4932 u48 48) u112 112)⟩,⟨⟨(R Z772 u80 80),Z7546,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1888,(R u88 Z2876 88),(R (R Z5698 u48 48) u112 112)⟩,⟨⟨(R u23 Z1159 23),Z7813,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2082,Z3236,Z6438⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z6961 u70 70),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u62 Z1528 62),(R u45 (R u43 Z2395 43) 45),Z3719⟩,⟨⟨(R u107 Z547 107),Z7408,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1769,(R u62 Z2748 62),(R (R Z5050 u48 48) u112 112)⟩,⟨⟨(R u23 (R u20 Z941 20) 23),Z7608,(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,Z1956,(R u124 Z2975 124),(R (R Z5797 u48 48) u112 112)⟩,⟨(R u88 Z1247 88),Z2177,Z3299,(R Z6716 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6803,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1391,(R u107 Z2232 107),Z3510⟩,⟨⟨Z328,(R Z7015 u70 70),Z328,Z328⟩,Z1585,(R u49 Z2532 49),Z3875⟩,⟨⟨Z615,Z7464,Z615,Z615⟩,(R Z1833 u97 97),Z2819,(R (R Z5298 u48 48) u112 112)⟩,⟨⟨(R Z1067 u17 17),Z7770,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z2020,(R u124 Z3100 124),(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1421 20),(R u124 (R u107 Z2278 107) 124),Z3614⟩,⟨⟨(R u16 Z358 16),Z7091,(R u16 Z358 16),(R u16 Z358 16)⟩,Z1614,(R u113 Z2613 113),(R (R (R (R Z4833 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u78 Z703 78),Z7528,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1875,Z2851,(R (R (R (R Z5627 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1113,Z7787,Z1113,Z1113⟩,Z2053,(R u62 Z3173 62),Z6346⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6936 u70 70),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1504,(R u109 Z2325 109),Z3682⟩,⟨⟨Z474,Z7226,Z474,Z474⟩,(R u88 Z1656 88),(R u113 Z2712 113),Z4994⟩,⟨⟨Z776,Z7561,Z776,Z776⟩,(R u45 Z1904 45),(R u88 Z2882 88),(R (R Z5733 u48 48) u112 112)⟩,⟨⟨(R u23 Z1163 23),Z7822,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2091,Z3252,Z6578⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6966 u70 70),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u78 Z1553 78),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3763⟩,⟨⟨(R u107 Z556 107),Z7415,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1775,Z2763,(R (R Z5239 u26 26) u90 90)⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z7626,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,Z1970,(R u124 (R u107 Z3028 107) 124),(R (R Z5823 u48 48) u112 112)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z2201,Z3322,(R Z6730 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6812,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1395,(R u107 Z2236 107),Z3539⟩,⟨⟨Z335,(R Z7027 u70 70),Z335,Z335⟩,(R u23 Z1589 23),(R u113 Z2552 113),Z3880⟩,⟨⟨(R u45 Z634 45),Z7479,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1853,(R Z2835 u87 87),(R (R (R (R Z5438 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z7774,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2028,(R u124 Z3104 124),(R Z6098 u70 70)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6863,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u124 Z1449 124),(R u45 Z2312 45),Z3619⟩,⟨⟨Z366,Z7128,Z366,Z366⟩,Z1621,Z2628,(R (R Z4863 u48 48) u112 112)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z7533,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,Z1879,(R Z2864 u24 24),(R (R (R (R Z5643 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 Z1122 88),Z7791,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2061,(R u62 Z3181 62),Z6384⟩⟩,⟨⟨⟨Z176,(R Z6941 u70 70),Z176,Z176⟩,Z1514,(R u45 Z2334 45),Z3688⟩,⟨⟨Z500,Z7398,Z500,Z500⟩,(R u88 Z1669 88),(R u113 Z2719 113),Z5023⟩,⟨⟨(R u16 Z794 16),Z7596,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u109 Z1925 109),Z2887,(R (R Z5756 u48 48) u112 112)⟩,⟨⟨(R u23 Z1167 23),Z7850,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2099 u112 112),Z3262,Z6586⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6996 u70 70),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1573,(R u113 Z2511 113),Z3816⟩,⟨⟨(R u16 Z576 16),Z7444,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1781 u97 97),(R Z2781 u126 126),Z5248⟩,⟨⟨(R u20 Z992 20),Z7708,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1981,(R u107 Z3037 107),(R (R Z5846 u48 48) u112 112)⟩,⟨(R (R Z1301 u81 81) u90 90),Z2206,Z3372,Z6780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6844,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1408,(R u107 Z2241 107),Z3572⟩,⟨⟨(R Z349 u87 87),(R Z7036 u70 70),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1599,(R u113 Z2556 113),Z3884⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z7491,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1863,(R Z2839 u87 87),(R (R Z5587 u26 26) u90 90)⟩,⟨⟨Z1095,Z7778,Z1095,Z1095⟩,Z2043,(R u45 Z3121 45),Z6182⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6877,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1467,(R u109 Z2316 109),Z3639⟩,⟨⟨Z386,Z7139,Z386,Z386⟩,Z1625,(R u124 Z2665 124),(R (R Z4878 u48 48) u112 112)⟩,⟨⟨(R u16 Z732 16),Z7538,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1884,(R u88 Z2870 88),(R (R Z5667 u48 48) u112 112)⟩,⟨⟨(R u88 Z1134 88),Z7796,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2076,Z3220,Z6422⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6950 u70 70),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1518,(R u109 (R u78 Z2362 78) 109),Z3708⟩,⟨⟨(R u43 Z522 43),Z7404,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1749,Z2731,Z5035⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u90 90),Z7601,(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,Z1943,Z2942,(R (R Z5774 u48 48) u112 112)⟩,⟨(R (R u23 Z1173 23) u24 24),(R u109 (R u107 Z2129 107) 109),(R u62 Z3268 62),Z6598⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z7002 u70 70),(R Z271 u14 14),(R Z271 u14 14)⟩,(R u23 Z1577 23),Z2522,Z3830⟩,⟨⟨Z594,Z7453,Z594,Z594⟩,(R u43 Z1792 43),(R Z2785 u126 126),Z5267⟩,⟨⟨(R u20 Z999 20),Z7736,(R u20 Z999 20),(R u20 Z999 20)⟩,(R Z1992 u70 70),(R u107 Z3045 107),Z5976⟩,⟨(R Z1306 u81 81),(R u43 Z2222 43),Z3380,Z6788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18971 ok18971)
