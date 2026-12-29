import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33003 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 9024756338244798) (lf 16789594468388) (lf 3589)) (node (lf 5299825683971458054) (lf 51167290) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 100933) (lf 17478939338780) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 15971283161130) (lf 27576901) (lf 27576901))) (node (node (lf 27022135941) (lf 216367) (lf 17623906048042) (lf 27022135941)) (node (lf 20630351139876) (lf 12526297312272) (lf 20630351139876) (lf 20630351139876)) (node (lf 14651005509) (lf 17488066179100) (lf 14651005509) (lf 14651005509)) (node (lf 62773995) (lf 6696456399899656) (lf 62773995) (lf 62773995))) (node (node (lf 10876099081) (lf 218455) (lf 17623922301032) (lf 10876099081)) (node (lf 32662972051) (lf 16516057685016) (lf 32662972051) (lf 32662972051)) (node (lf 32401366673) (lf 8740316997789748) (lf 32401366673) (lf 32401366673)) (node (lf 15195230769) (lf 11701114131468) (lf 15195230769) (lf 15195230769))) (node (node (lf 8141339) (lf 16518884679696) (lf 8141339) (lf 8141339)) (node (lf 16257413673) (lf 17070110579736) (lf 16257413673) (lf 16257413673)) (node (lf 65385161) (lf 17350626701408) (lf 65385161) (lf 65385161)) (node (lf 33353271) (lf 8596688995374100) (lf 33353271) (lf 33353271)))) (node (node (node (lf 68101) (lf 17695061958848) (lf 22294847526) (lf 68101)) (node (lf 14103629349) (lf 19334705168) (lf 14103629349) (lf 14103629349)) (node (lf 8036632797480068) (lf 28476208156) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 32804497456) (lf 60132005) (lf 60132005))) (node (node (lf 44906123) (lf 220471) (lf 31972683824) (lf 44906123)) (node (lf 14910510631) (lf 8742236311314448) (lf 14910510631) (lf 14910510631)) (node (lf 31867640461) (lf 16513910207518) (lf 31867640461) (lf 31867640461)) (node (lf 6561611630829422668) (lf 15961199501320) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 27955370120) (lf 209251) (lf 27955370120) (lf 27955370120)) (node (lf 15717386773) (lf 24442858520) (lf 15717386773) (lf 15717386773)) (node (lf 6128983214411523140) (lf 17341768319030) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557252305) (lf 16786373238796) (lf 34557252305) (lf 34557252305))) (node (node (lf 25677344399) (lf 28505319448) (lf 25677344399) (lf 25677344399)) (node (lf 129216) (lf 17488066179096) (lf 129216) (lf 129216)) (node (lf 113307) (lf 28356669452) (lf 113307) (lf 113307)) (node (lf 13237654827085880) (lf 16787446984724) (lf 13237654827085880) (lf 13237654827085880)))) (node (node (node (lf 51714693) (lf 208137) (lf 17623904999462) (lf 51714693)) (node (lf 14107824649) (lf 17474107486224) (lf 14107824649) (lf 14107824649)) (node (lf 10890807817) (lf 14183076237340) (lf 10890807817) (lf 10890807817)) (node (lf 16270021221) (lf 67223096) (lf 16270021221) (lf 16270021221))) (node (node (lf 27417449604) (lf 219457) (lf 34423760944) (lf 27417449604)) (node (lf 25681546895) (lf 34124347416) (lf 25681546895) (lf 25681546895)) (node (lf 32132404879) (lf 11979762719784) (lf 32132404879) (lf 32132404879)) (node (lf 17075330607) (lf 17618528405512) (lf 17075330607) (lf 17075330607))) (node (node (lf 4973805503337735172) (lf 205173) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8470687283) (lf 25195544) (lf 8470687283) (lf 8470687283)) (node (lf 60999) (lf 7261750335934528) (lf 60999) (lf 60999)) (node (lf 16271067733) (lf 8601223407130636) (lf 16271067733) (lf 16271067733))) (node (node (lf 7614993) (lf 25787400220) (lf 7614993) (lf 7614993)) (node (lf 17062196767) (lf 17475986537500) (lf 17062196767) (lf 17062196767)) (node (lf 32815701) (lf 29969379348) (lf 32815701) (lf 32815701)) (node (lf 32298555) (lf 7329778860313636) (lf 32298555) (lf 32298555)))) (node (node (node (lf 70153) (lf 218399) (lf 13491852308522) (lf 70153)) (node (lf 45700746) (lf 17474107488272) (lf 45700746) (lf 45700746)) (node (lf 7614145052117128) (lf 16520352668700) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32407669417) (lf 5850794512885768) (lf 32407669417) (lf 32407669417))) (node (node (lf 23529856651) (lf 216397) (lf 16243326221368) (lf 23529856651)) (node (lf 17064489) (lf 11979749609496) (lf 17064489) (lf 17064489)) (node (lf 13040393745) (lf 13217518616622) (lf 13040393745) (lf 13040393745)) (node (lf 34288291503) (lf 8595176093132812) (lf 34288291503) (lf 34288291503))) (node (node (lf 14433815) (lf 219517) (lf 14433815) (lf 14433815)) (node (lf 8668436843023510) (lf 14595394670616) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 102039) (lf 17482160586828) (lf 102039) (lf 102039)) (node (lf 33484557013) (lf 16374323245070) (lf 33484557013) (lf 33484557013))) (node (node (lf 5263726380768838660) (lf 13424767036446) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 13219822918814) (lf 14042147085340) (lf 13219822918814) (lf 13219822918814)) (node (lf 52837) (lf 16247770109988) (lf 52837) (lf 52837)) (node (lf 67500789) (lf 13491046998052) (lf 67500789) (lf 67500789))))) (node (node (node (node (lf 4650039322884967428) (lf 34560932593) (lf 8390120394250276) (lf 4650039322884967428)) (node (lf 31052354215) (lf 26894712904) (lf 31052354215) (lf 31052354215)) (node (lf 5840189336935760900) (lf 14043220831260) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722629) (lf 16795916888106) (lf 30722629) (lf 30722629))) (node (node (lf 13766479907972) (lf 203057) (lf 23905461296) (lf 13766479907972)) (node (lf 89647) (lf 14038120559632) (lf 89647) (lf 89647)) (node (lf 5984022775292528652) (lf 11978420542494) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65920747) (lf 8596412506852360) (lf 65920747) (lf 65920747))) (node (node (lf 12853769) (lf 218459) (lf 12853769) (lf 12853769)) (node (lf 32527967890) (lf 12531118139416) (lf 32527967890) (lf 32527967890)) (node (lf 32401363601) (lf 17478939361332) (lf 32401363601) (lf 32401363601)) (node (lf 12955629021876272) (lf 6907838048785420) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 15480331) (lf 21215591448) (lf 15480331) (lf 15480331)) (node (lf 5624718865320142872) (lf 16521157978136) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 63069) (lf 14522662278152) (lf 63069) (lf 63069)) (node (lf 65400503) (lf 14313536380948) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18092549) (lf 199939) (lf 16240104988710) (lf 18092549)) (node (lf 7661178377) (lf 12388846809104) (lf 7661178377) (lf 7661178377)) (node (lf 19172871) (lf 33855403036) (lf 19172871) (lf 19172871)) (node (lf 29150759) (lf 28366630962) (lf 29150759) (lf 29150759))) (node (node (lf 20191755) (lf 205113) (lf 16380765699120) (lf 20191755)) (node (lf 14910508559) (lf 24172836888) (lf 14910508559) (lf 14910508559)) (node (lf 8318658068976780) (lf 13765126950942) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 34020383461) (lf 34395414536) (lf 34020383461) (lf 34020383461))) (node (node (lf 47000211) (lf 209257) (lf 47000211) (lf 47000211)) (node (lf 47539877) (lf 14180660309016) (lf 47539877) (lf 47539877)) (node (lf 32939281045) (lf 14183076237370) (lf 32939281045) (lf 32939281045)) (node (lf 17624595026128) (lf 8597237677450252) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 15281266961550) (lf 32263430168) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740697655) (lf 12390725860380) (lf 8740697655) (lf 8740697655)) (node (lf 128723) (lf 34396481036) (lf 128723) (lf 128723)) (node (lf 33484559065) (lf 7331838297147412) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 6907426824589445) (lf 202005) (lf 13079533871146) (lf 6907426824589445)) (node (lf 31317118601) (lf 12388846811152) (lf 31317118601) (lf 31317118601)) (node (lf 5911824443228325896) (lf 17069305270300) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 15194165801) (lf 16799283079276) (lf 15194165801) (lf 15194165801))) (node (node (lf 10615528971) (lf 204101) (lf 16791473516594) (lf 10615528971)) (node (lf 13080233331854) (lf 12528165338136) (lf 13080233331854) (lf 13080233331854)) (node (lf 8389164252632206) (lf 22573773864) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074802223) (lf 8599298724896776) (lf 17074802223) (lf 17074802223))) (node (node (lf 28635900563) (lf 213369) (lf 28635900563) (lf 28635900563)) (node (lf 5586648824694721558) (lf 34124362776) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111315) (lf 14594324080704) (lf 111315) (lf 111315)) (node (lf 16807930421) (lf 5851894829828110) (lf 16807930421) (lf 16807930421))) (node (node (lf 25442833) (lf 27700010012) (lf 25442833) (lf 25442833)) (node (lf 17062190623) (lf 13216704909340) (lf 17062190623) (lf 17062190623)) (node (lf 32815645) (lf 15346766466084) (lf 32815645) (lf 32815645)) (node (lf 66975475) (lf 17614509198372) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9804456457) (lf 202021) (lf 16790399774762) (lf 9804456457)) (node (lf 31452649098) (lf 6766276462525456) (lf 31452649098) (lf 31452649098)) (node (lf 8177645701662856) (lf 16521157978140) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33483510441) (lf 7328538151626760) (lf 33483510441) (lf 33483510441))) (node (node (lf 6132957785691270) (lf 216399) (lf 16248963387448) (lf 6132957785691270)) (node (lf 29655601) (lf 14591099686936) (lf 29655601) (lf 29655601)) (node (lf 10891858449) (lf 14179591298094) (lf 10891858449) (lf 10891858449)) (node (lf 8460704723606702) (lf 11288797267980) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758343) (lf 213375) (lf 41758343) (lf 41758343)) (node (lf 16255315509) (lf 17344184225816) (lf 16255315509) (lf 16255315509)) (node (lf 25473621) (lf 16520352677966) (lf 25473621) (lf 25473621)) (node (lf 34021427893) (lf 6274108103346196) (lf 34021427893) (lf 34021427893))) (node (node (lf 24203315844) (lf 26216546344) (lf 24203315844) (lf 24203315844)) (node (lf 17480430476446) (lf 16516057685020) (lf 17480430476446) (lf 17480430476446)) (node (lf 120549) (lf 15347303863334) (lf 120549) (lf 120549)) (node (lf 66448093) (lf 16377276031012) (lf 66448093) (lf 66448093))))) (node (node (node (node (lf 99973) (lf 34560926401) (lf 17624978221092) (lf 99973)) (node (lf 15829952975015) (lf 17070935568468) (lf 15829952975015) (lf 15829952975015)) (node (lf 28641168005) (lf 16517131430940) (lf 28641168005) (lf 28641168005)) (node (lf 64344805) (lf 55341104) (lf 64344805) (lf 64344805))) (node (node (lf 19682827) (lf 211253) (lf 16379155080240) (lf 19682827)) (node (lf 14911036971) (lf 13763247902736) (lf 14911036971) (lf 14911036971)) (node (lf 31863445189) (lf 8949221255833630) (lf 31863445189) (lf 31863445189)) (node (lf 61707947) (lf 7330049980126216) (lf 61707947) (lf 61707947))) (node (node (lf 28089589389) (lf 215393) (lf 28089589389) (lf 28089589389)) (node (lf 7664330261) (lf 14042952394776) (lf 7664330261) (lf 7664330261)) (node (lf 16520779501712) (lf 13218592358454) (lf 16520779501712) (lf 16520779501712)) (node (lf 12955628752379952) (lf 17615039779852) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7612941) (lf 26218093592) (lf 7612941) (lf 7612941)) (node (lf 11052161375425562) (lf 32241664024) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 42523) (lf 15352396292104) (lf 42523) (lf 42523)) (node (lf 66973367) (lf 16787446980628) (lf 66973367) (lf 66973367)))) (node (node (node (lf 18098693) (lf 206083) (lf 12254361707558) (lf 18098693)) (node (lf 6587435529) (lf 13763241586704) (lf 6587435529) (lf 6587435529)) (node (lf 60658375) (lf 14182002491420) (lf 60658375) (lf 60658375)) (node (lf 62770887) (lf 16797529598002) (lf 62770887) (lf 62770887))) (node (node (lf 20191749) (lf 217403) (lf 16244131530800) (lf 20191749)) (node (lf 5444222897855681550) (lf 26862434328) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14919441995) (lf 14177443814430) (lf 14919441995) (lf 14919441995)) (node (lf 8882986311862476) (lf 14311925772296) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 11415071251) (lf 205711) (lf 11415071251) (lf 11415071251)) (node (lf 32930883237) (lf 17066889341976) (lf 32930883237) (lf 32930883237)) (node (lf 8599858840176788) (lf 27674057786) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65922739) (lf 14312462643212) (lf 65922739) (lf 65922739))) (node (node (lf 17055261) (lf 21215591452) (lf 17055261) (lf 17055261)) (node (lf 17062723127) (lf 13765120637980) (lf 17062723127) (lf 17062723127)) (node (lf 128667) (lf 14522663851022) (lf 128667) (lf 128667)) (node (lf 17144231350488) (lf 8389843368857620) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 10231303) (lf 217369) (lf 16790399770666) (lf 10231303)) (node (lf 15965644998792) (lf 13763241588752) (lf 15965644998792) (lf 15965644998792)) (node (lf 31327621831) (lf 14595931543580) (lf 31327621831) (lf 31327621831)) (node (lf 6489412817325690920) (lf 5850244757067784) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 23526186635) (lf 213321) (lf 8319478650687538) (lf 23526186635)) (node (lf 16380782791822) (lf 14039999593496) (lf 16380782791822) (lf 16380782791822)) (node (lf 10892384841) (lf 16515252404264) (lf 10892384841) (lf 10892384841)) (node (lf 32409245359) (lf 9776968768524) (lf 32409245359) (lf 32409245359))) (node (node (lf 28501420690) (lf 219513) (lf 28501420690) (lf 28501420690)) (node (lf 25683650215) (lf 14594320924696) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 17480549974080) (lf 111255) (lf 111255)) (node (lf 34022484723) (lf 8385169639098382) (lf 34022484723) (lf 34022484723))) (node (node (lf 25461273) (lf 51167260) (lf 25461273) (lf 25461273)) (node (lf 34276212407) (lf 17065010286620) (lf 34276212407) (lf 34276212407)) (node (lf 49759) (lf 29973569572) (lf 49759) (lf 49759)) (node (lf 26130210416748) (lf 6696735035905060) (lf 26130210416748) (lf 26130210416748)))) (node (node (node (lf 4758337232222555140) (lf 197927) (lf 8598066337709098) (lf 4758337232222555140)) (node (lf 11291149) (lf 7048438636105744) (lf 11291149) (lf 11291149)) (node (lf 54368971) (lf 32241664028) (lf 54368971) (lf 54368971)) (node (lf 8742248285587624) (lf 11288260397064) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 7259959083209862) (lf 214357) (lf 34421659704) (lf 7259959083209862)) (node (lf 5480322201191731216) (lf 12530312829976) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 15192072777) (lf 17340694577198) (lf 15192072777) (lf 15192072777)) (node (lf 123505) (lf 8314800625960972) (lf 123505) (lf 123505))) (node (node (lf 7656975893) (lf 221567) (lf 7656975893) (lf 7656975893)) (node (lf 7664849433) (lf 27405621272) (lf 7664849433) (lf 7664849433)) (node (lf 25473609) (lf 16521157984340) (lf 25473609) (lf 25473609)) (node (lf 8883537143515316) (lf 17614236567572) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 30648912516) (lf 26218119214) (lf 30648912516) (lf 30648912516)) (node (lf 21998972989488) (lf 12531118139420) (lf 21998972989488) (lf 21998972989488)) (node (lf 124647) (lf 29975142442) (lf 124647) (lf 124647)) (node (lf 13449173917031518) (lf 8315765919867940) (lf 13449173917031518) (lf 13449173917031518))))) (node (node (node (node (lf 75403) (lf 34559353537) (lf 8315216432485414) (lf 75403)) (node (lf 86569) (lf 33874049120) (lf 86569) (lf 86569)) (node (lf 8036632798268098) (lf 25786610716) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 28371355696) (lf 62245573) (lf 62245573))) (node (node (lf 53287563) (lf 213303) (lf 26324529200) (lf 53287563)) (node (lf 14914708015) (lf 16512031178768) (lf 14914708015) (lf 14914708015)) (node (lf 31867642573) (lf 12528176360478) (lf 31867642573) (lf 31867642573)) (node (lf 16806894157) (lf 18268315656) (lf 16806894157) (lf 16806894157))) (node (node (lf 14313150027912) (lf 197987) (lf 14313150027912) (lf 14313150027912)) (node (lf 15717393941) (lf 16516862994456) (lf 15717393941) (lf 15717393941)) (node (lf 124627) (lf 14180665039926) (lf 124627) (lf 124627)) (node (lf 32409244369) (lf 13487825772556) (lf 32409244369) (lf 32409244369))) (node (node (lf 5155429569463331854) (lf 26222821400) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11056284544029722) (lf 17074673999896) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 114397) (lf 15346491738124) (lf 114397) (lf 114397)) (node (lf 13237654830239832) (lf 8597238751192084) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 43324037) (lf 220075) (lf 15965226037286) (lf 43324037)) (node (lf 14103628297) (lf 19352530960) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 17068231524380) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 31730751544) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27552717445) (lf 209815) (lf 16799258171440) (lf 27552717445)) (node (lf 32123999911) (lf 25180184) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 17338547093534) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17349179197644) (lf 34395418632) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (node (lf 64318101) (lf 26862449688) (lf 64318101) (lf 64318101)) (node (lf 61017) (lf 33317503034) (lf 61017) (lf 61017)) (node (lf 16807945813) (lf 34396467212) (lf 16807945813) (lf 16807945813))) (node (node (lf 25443865) (lf 26218093596) (lf 25443865) (lf 25443865)) (node (lf 8471211551) (lf 21231582236) (lf 8471211551) (lf 8471211551)) (node (lf 25475661) (lf 15346493835284) (lf 25475661) (lf 25475661)) (node (lf 33356411) (lf 17624974026772) (lf 33356411) (lf 33356411)))) (node (node (node (lf 52240007) (lf 218397) (lf 8386135469876266) (lf 52240007)) (node (lf 15490603) (lf 19352533008) (lf 15490603) (lf 15490603)) (node (lf 31325522569) (lf 17344721098780) (lf 31325522569) (lf 31325522569)) (node (lf 32407670441) (lf 8313150821636104) (lf 32407670441) (lf 32407670441))) (node (node (lf 27821153927) (lf 203083) (lf 17623908145202) (lf 27821153927)) (node (lf 29647407) (lf 16513910193176) (lf 29647407) (lf 29647407)) (node (lf 13040393801) (lf 12392884889646) (lf 13040393801) (lf 13040393801)) (node (lf 34288819919) (lf 10189285632012) (lf 34288819919) (lf 34288819919))) (node (node (lf 77335) (lf 212349) (lf 77335) (lf 77335)) (node (lf 16930540709030) (lf 17343110479896) (lf 16930540709030) (lf 16930540709030)) (node (lf 114375) (lf 14595934693452) (lf 114375) (lf 114375)) (node (lf 34021435061) (lf 15962004807694) (lf 34021435061) (lf 34021435061))) (node (node (lf 20003) (lf 33337176092) (lf 20003) (lf 20003)) (node (lf 25683648159) (lf 12530312829980) (lf 25683648159) (lf 25683648159)) (node (lf 114383) (lf 29973573668) (lf 114383) (lf 114383)) (node (lf 26130208839772) (lf 17615046071332) (lf 26130208839772) (lf 26130208839772)))) (node (node (node (lf 22720877191) (lf 212269) (lf 17620147937322) (lf 22720877191)) (node (lf 28598821) (lf 11976541494288) (lf 28598821) (lf 28598821)) (node (lf 54367883) (lf 17074673999900) (lf 54367883) (lf 54367883)) (node (lf 8742248285049000) (lf 5992768952880136) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 12853775) (lf 210263) (lf 17623911290942) (lf 12853775)) (node (lf 15450533427) (lf 14042147085336) (lf 15450533427) (lf 15450533427)) (node (lf 32401366733) (lf 24184386612) (lf 32401366733) (lf 32401366733)) (node (lf 15195755089) (lf 11426236222476) (lf 15195755089) (lf 15195755089))) (node (node (lf 7656974857) (lf 13422884311056) (lf 7656974857) (lf 7656974857)) (node (lf 7664325145) (lf 17482160576536) (lf 7664325145) (lf 7664325145)) (node (lf 23368217) (lf 8954176305952852) (lf 23368217) (lf 23368217)) (node (lf 8883537139837108) (lf 6274520420209684) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 13838868007) (lf 17068649934900) (lf 13838868007) (lf 13838868007)) (node (lf 38467) (lf 14592710305820) (lf 38467) (lf 38467)) (node (lf 124611) (lf 22841946154) (lf 124611) (lf 124611)) (node (lf 6885977045520137278) (lf 14315683868708) (lf 6885977045520137278) (lf 6885977045520137278)))))) (node (node (node (node (node (lf 9733) (lf 9024755801373886) (lf 34402758692) (lf 9733)) (node (lf 24607806119) (lf 25795002403) (lf 24607806119) (lf 24607806119)) (node (lf 11428729413) (lf 24442858524) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 16246161070122) (lf 27576869) (lf 27576869))) (node (node (lf 27022140041) (lf 219439) (lf 8601364872617002) (lf 27022140041)) (node (lf 20630351139852) (lf 8456775602826256) (lf 20630351139852) (lf 20630351139852)) (node (lf 14651005453) (lf 17488603052060) (lf 14651005453) (lf 14651005453)) (node (lf 65919723) (lf 6907562634005512) (lf 65919723) (lf 65919723))) (node (node (lf 12853773) (lf 210267) (lf 17624190737512) (lf 12853773)) (node (lf 24474904210) (lf 17065815596056) (lf 24474904210) (lf 24474904210)) (node (lf 32401365705) (lf 16516863017012) (lf 32401365705) (lf 32401365705)) (node (lf 15195218481) (lf 6274519346467852) (lf 15195218481) (lf 15195218481))) (node (node (lf 15481371) (lf 9189400) (lf 15481371) (lf 15481371)) (node (lf 16257413657) (lf 17344989535256) (lf 16257413657) (lf 16257413657)) (node (lf 33342990536) (lf 17488066179168) (lf 33342990536) (lf 33342990536)) (node (lf 65400563) (lf 17615041877012) (lf 65400563) (lf 65400563)))) (node (node (node (lf 3412485) (lf 17694793523392) (lf 13491315433510) (lf 3412485)) (node (lf 7663276583) (lf 10877012553744) (lf 7663276583) (lf 7663276583)) (node (lf 101959) (lf 25195548) (lf 101959) (lf 101959)) (node (lf 118375) (lf 67151408) (lf 118375) (lf 118375))) (node (node (lf 53302923) (lf 198969) (lf 32779563056) (lf 53302923)) (node (lf 8468059663) (lf 21214279704) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976836) (lf 17475986551838) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34020383467) (lf 16236078456840) (lf 34020383467) (lf 34020383467))) (node (node (lf 13380115) (lf 214375) (lf 13380115) (lf 13380115)) (node (lf 10840642020722708) (lf 13218583964696) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 6128138514200037396) (lf 17479207796790) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17624595028200) (lf 34396463116) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 15277104901262) (lf 25183768) (lf 15277104901262) (lf 15277104901262)) (node (lf 129204) (lf 17488603052056) (lf 129204) (lf 129204)) (node (lf 114379) (lf 29967282188) (lf 114379) (lf 114379)) (node (lf 13237654558650424) (lf 34398564372) (lf 13237654558650424) (lf 13237654558650424)))) (node (node (node (lf 43330181) (lf 199949) (lf 17624173435942) (lf 43330181)) (node (lf 5335924987307509768) (lf 10877012555792) (lf 5335924987307509768) (lf 5335924987307509768)) (node (lf 14112033289) (lf 14595394670620) (lf 14112033289) (lf 14112033289)) (node (lf 16267921993) (lf 16797534316612) (lf 16267921993) (lf 16267921993))) (node (node (lf 27418237572) (lf 220481) (lf 13080607617074) (lf 27418237572)) (node (lf 32128196263) (lf 11566088993816) (lf 32128196263) (lf 32128196263)) (node (lf 32132402831) (lf 12392079583272) (lf 32132402831) (lf 32132402831)) (node (lf 15195741743) (lf 8177086256685064) (lf 15195741743) (lf 15195741743))) (node (node (lf 4974933052512019460) (lf 207221) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7664854567) (lf 32241644568) (lf 7664854567) (lf 7664854567)) (node (lf 36375) (lf 13769690353728) (lf 36375) (lf 36375)) (node (lf 16271067701) (lf 17623898183692) (lf 16271067701) (lf 16271067701))) (node (node (lf 17054233) (lf 26222821404) (lf 17054233) (lf 17054233)) (node (lf 8470158879) (lf 11979749609500) (lf 8470158879) (lf 8470158879)) (node (lf 24422941) (lf 16246155302932) (lf 24422941) (lf 24422941)) (node (lf 66976507) (lf 8174203796737060) (lf 66976507) (lf 66976507)))) (node (node (node (lf 9804452357) (lf 203041) (lf 14316489175082) (lf 9804452357)) (node (lf 61430955) (lf 5921851526102032) (lf 61430955) (lf 61430955)) (node (lf 8177095005538440) (lf 17070110579740) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481411273) (lf 5991532002289672) (lf 33481411273) (lf 33481411273))) (node (node (lf 27824823947) (lf 218445) (lf 16380765699128) (lf 27824823947)) (node (lf 12866065) (lf 22563803160) (lf 12866065) (lf 12866065)) (node (lf 15187877393) (lf 13767274434606) (lf 15187877393) (lf 15187877393)) (node (lf 34288279215) (lf 17612086978572) (lf 34288279215) (lf 34288279215))) (node (node (lf 14429703) (lf 221565) (lf 14429703) (lf 14429703)) (node (lf 8739122741) (lf 26868748312) (lf 8739122741) (lf 8739122741)) (node (lf 126615) (lf 8953350598484044) (lf 126615) (lf 126615)) (node (lf 33484556981) (lf 17624167144462) (lf 33484556981) (lf 33484556981))) (node (node (lf 24337795717) (lf 13426109218846) (lf 24337795717) (lf 24337795717)) (node (lf 17480567057582) (lf 14179586563100) (lf 17480567057582) (lf 17480567057582)) (node (lf 58983) (lf 16795915315236) (lf 58983) (lf 58983)) (node (lf 67500781) (lf 14315683864612) (lf 67500781) (lf 67500781))))) (node (node (node (node (lf 69253) (lf 34560932545) (lf 8601226628356132) (lf 69253)) (node (lf 24607805063) (lf 27431583820) (lf 24607805063) (lf 24607805063)) (node (lf 28642218693) (lf 14180660309020) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 34415137834) (lf 30722597) (lf 30722597))) (node (node (lf 13766481744518) (lf 208177) (lf 13080607614000) (lf 13766481744518)) (node (lf 6589011495) (lf 19352548368) (lf 6589011495) (lf 6589011495)) (node (lf 5984586550283113484) (lf 8456227726056478) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62772939) (lf 11700577260552) (lf 62772939) (lf 62772939))) (node (node (lf 10884489737) (lf 207763) (lf 10884489737) (lf 10884489737)) (node (lf 32528492178) (lf 24174422040) (lf 32528492178) (lf 32528492178)) (node (lf 14390073069712) (lf 24452822070) (lf 14390073069712) (lf 14390073069712)) (node (lf 6633282059200667696) (lf 8315212942824460) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 41760403) (lf 21223980056) (lf 41760403) (lf 41760403)) (node (lf 5624718865319612440) (lf 17070915889176) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 47643) (lf 29966229512) (lf 47643) (lf 47643)) (node (lf 66973427) (lf 15962810114068) (lf 66973427) (lf 66973427)))) (node (node (node (lf 5511685) (lf 201607) (lf 16377544466470) (lf 5511685)) (node (lf 14107824679) (lf 12526286286864) (lf 14107824679) (lf 14107824679)) (node (lf 27041351) (lf 34124362780) (lf 27041351) (lf 27041351)) (node (lf 6453313995429153830) (lf 29977243698) (lf 6453313995429153830) (lf 6453313995429153830))) (node (node (lf 7610893) (lf 210235) (lf 16793084132400) (lf 7610893)) (node (lf 5442533085787212814) (lf 24441796632) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 8318657665534092) (lf 14040004859934) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32408718029) (lf 7330599735944200) (lf 32408718029) (lf 32408718029))) (node (node (lf 47003283) (lf 199021) (lf 47003283) (lf 47003283)) (node (lf 47539861) (lf 14592978742296) (lf 47539861) (lf 47539861)) (node (lf 8600134121530564) (lf 26868748346) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17624594501840) (lf 17616113525772) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 7824008685366414) (lf 33337176088) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697647) (lf 12528165338140) (lf 8740697647) (lf 8740697647)) (node (lf 108187) (lf 34415122444) (lf 108187) (lf 108187)) (node (lf 9024343486091480) (lf 8388194101403668) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 69127) (lf 205077) (lf 13491852304426) (lf 69127)) (node (lf 31317117577) (lf 12526286288912) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877872648) (lf 17344184225820) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16267907625) (lf 16799286225004) (lf 16267907625) (lf 16267907625))) (node (node (lf 6316367367) (lf 206149) (lf 34406428722) (lf 6316367367)) (node (lf 16380782793894) (lf 21221620760) (lf 16380782793894) (lf 16380782793894)) (node (lf 8389164252630158) (lf 13216713310248) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17074789935) (lf 17620139024392) (lf 17074789935) (lf 17074789935))) (node (node (lf 28635900549) (lf 214393) (lf 28635900549) (lf 28635900549)) (node (lf 5588619561984091174) (lf 13769684058136) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 114393) (lf 16518473629760) (lf 114393) (lf 114393)) (node (lf 6705727369736931380) (lf 5992632319232014) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 25461277) (lf 28505319452) (lf 25461277) (lf 25461277)) (node (lf 5733016363414871070) (lf 14591099686940) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 58043085) (lf 14522669618212) (lf 58043085) (lf 58043085)) (node (lf 66975467) (lf 11704335356964) (lf 66975467) (lf 66975467)))) (node (node (node (lf 9808650761) (lf 204069) (lf 34404331562) (lf 9808650761)) (node (lf 12867109) (lf 10877029858320) (lf 12867109) (lf 12867109)) (node (lf 104011) (lf 17070915889180) (lf 104011) (lf 104011)) (node (lf 32407655081) (lf 8313700577454088) (lf 32407655081) (lf 32407655081))) (node (node (lf 7259957204161670) (lf 218447) (lf 16386402865208) (lf 7259957204161670)) (node (lf 29647377) (lf 22573764632) (lf 29647377) (lf 29647377)) (node (lf 15192072781) (lf 14591908161582) (lf 15192072781) (lf 15192072781)) (node (lf 8953355324464302) (lf 6274107029604364) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48053911) (lf 215423) (lf 48053911) (lf 48053911)) (node (lf 8739122729) (lf 17481623703576) (lf 8739122729) (lf 8739122729)) (node (lf 23374409) (lf 17070110589006) (lf 23374409) (lf 23374409)) (node (lf 34021419701) (lf 11289873106964) (lf 34021419701) (lf 34021419701))) (node (node (lf 30648914085) (lf 14594747181102) (lf 30648914085) (lf 30648914085)) (node (lf 98881) (lf 17065815596060) (lf 98881) (lf 98881)) (node (lf 124645) (lf 29974093862) (lf 124645) (lf 124645)) (node (lf 66443997) (lf 16789594464292) (lf 66443997) (lf 66443997))))) (node (node (node (node (lf 71303) (lf 34560406257) (lf 11704603792422) (lf 71303)) (node (lf 15828877659782) (lf 17345813477460) (lf 15828877659782) (lf 15828877659782)) (node (lf 30791801541) (lf 17066889341980) (lf 30791801541) (lf 30791801541)) (node (lf 61196997) (lf 58486832) (lf 61196997) (lf 61196997))) (node (node (lf 37558923) (lf 212277) (lf 16791473513520) (lf 37558923)) (node (lf 8468586023) (lf 14038125811728) (lf 8468586023) (lf 8468586023)) (node (lf 31863445133) (lf 7049402587835422) (lf 31863445133) (lf 31863445133)) (node (lf 8812479994762410) (lf 8385581150655496) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28089589385) (lf 217441) (lf 28089589385) (lf 28089589385)) (node (lf 15718443571) (lf 14180391872536) (lf 15718443571) (lf 15718443571)) (node (lf 43603) (lf 7191380249055286) (lf 43603) (lf 43603)) (node (lf 32409246441) (lf 12250870472716) (lf 32409246441) (lf 32409246441))) (node (node (lf 9998687764228108) (lf 26219669528) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11056284949046314) (lf 33317503000) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 63051) (lf 15343538936844) (lf 63051) (lf 63051)) (node (lf 64868023) (lf 34398560276) (lf 64868023) (lf 64868023)))) (node (node (node (lf 18106885) (lf 207763) (lf 13078997004326) (lf 18106885)) (node (lf 14105727525) (lf 14038120542224) (lf 14105727525) (lf 14105727525)) (node (lf 52792967) (lf 14594320924700) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 29980392504) (lf 62770855) (lf 62770855))) (node (node (lf 20199949) (lf 219451) (lf 16245742149680) (lf 20199949)) (node (lf 5444222897720151054) (lf 27400353816) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 14918915655) (lf 14589760677918) (lf 14918915655) (lf 14918915655)) (node (lf 17349582640356) (lf 15961199505416) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 7121154581) (lf 211313) (lf 7121154581) (lf 7121154581)) (node (lf 32930883221) (lf 17341768297496) (lf 32930883221) (lf 32930883221)) (node (lf 8600133718083732) (lf 16520352668730) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8813030826419378) (lf 16236615331852) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25443869) (lf 21223980060) (lf 25443869) (lf 25443869)) (node (lf 17062723119) (lf 14039999593500) (lf 17062723119) (lf 17062723119)) (node (lf 8811378329097370) (lf 15347297571854) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17625670865112) (lf 8390118246766612) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 37556871) (lf 211229) (lf 34404327466) (lf 37556871)) (node (lf 31182900360) (lf 14038120544272) (lf 31182900360) (lf 31182900360)) (node (lf 31327621829) (lf 27405621276) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298765205544) (lf 9638992943112) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 27821153931) (lf 214345) (lf 8389847395389490) (lf 27821153931)) (node (lf 12869161) (lf 14177439071256) (lf 12869161) (lf 12869161)) (node (lf 13040393805) (lf 17065010315304) (lf 13040393805) (lf 13040393805)) (node (lf 34288819943) (lf 9776970865676) (lf 34288819943) (lf 34288819943))) (node (node (lf 14592727393412) (lf 199555) (lf 14592727393412) (lf 14592727393412)) (node (lf 25683644055) (lf 25795002392) (lf 25683644055) (lf 25683644055)) (node (lf 108231) (lf 7473269960645704) (lf 108231) (lf 108231)) (node (lf 33484564181) (lf 8385307078052878) (lf 33484564181) (lf 33484564181))) (node (node (lf 25461265) (lf 32241632796) (lf 25461265) (lf 25461265)) (node (lf 25954180767) (lf 17339889242140) (lf 25954180767) (lf 25954180767)) (node (lf 48719) (lf 14523743364132) (lf 48719) (lf 48719)) (node (lf 26130210416732) (lf 8315216164049956) (lf 26130210416732) (lf 26130210416732)))) (node (node (node (lf 4758337233296296964) (lf 200999) (lf 17617732009002) (lf 4758337233296296964)) (node (lf 28595749) (lf 11564224630800) (lf 28595749) (lf 28595749)) (node (lf 61709003) (lf 33317503004) (lf 61709003) (lf 61709003)) (node (lf 8460291869348008) (lf 8174062599686152) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 74257) (lf 217429) (lf 34422185016) (lf 74257)) (node (lf 91699) (lf 23369112600) (lf 91699) (lf 91699)) (node (lf 13040390673) (lf 17478134054958) (lf 13040390673) (lf 13040390673)) (node (lf 15195757161) (lf 8385169370662924) (lf 15195757161) (lf 15195757161))) (node (node (lf 7656975881) (lf 26210218000) (lf 7656975881) (lf 7656975881)) (node (lf 16255315497) (lf 16520084232216) (lf 16255315497) (lf 16255315497)) (node (lf 31769177) (lf 17070915895380) (lf 31769177) (lf 31769177)) (node (lf 8883537143507124) (lf 11427309964308) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 85543) (lf 16518892544046) (lf 85543) (lf 85543)) (node (lf 67470015) (lf 24174422044) (lf 67470015) (lf 67470015)) (node (lf 118467) (lf 14523744937002) (lf 118467) (lf 118467)) (node (lf 13449173917023294) (lf 8597240898675748) (lf 13449173917023294) (lf 13449173917023294))))) (node (node (node (node (lf 99979) (lf 17695063011568) (lf 8385585177187366) (lf 99979)) (node (lf 6587436581) (lf 34142485600) (lf 6587436581) (lf 6587436581)) (node (lf 7473132551373956) (lf 26862449692) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 31197024304) (lf 62245541) (lf 62245541))) (node (node (lf 40705675) (lf 214327) (lf 27938287664) (lf 40705675)) (node (lf 14911036943) (lf 17061789089808) (lf 14911036943) (lf 14911036943)) (node (lf 31864494733) (lf 8738252460682270) (lf 31864494733) (lf 31864494733)) (node (lf 32825965) (lf 13074970468360) (lf 32825965) (lf 32825965))) (node (node (lf 14313150027912) (lf 202083) (lf 14313150027912) (lf 14313150027912)) (node (lf 7664323093) (lf 17066620905496) (lf 7664323093) (lf 7664323093)) (node (lf 108179) (lf 14592981903414) (lf 108179) (lf 108179)) (node (lf 34557254377) (lf 14312462639116) (lf 34557254377) (lf 34557254377))) (node (node (lf 21381328527) (lf 26894700568) (lf 21381328527) (lf 21381328527)) (node (lf 66421429) (lf 17349552955416) (lf 66421429) (lf 66421429)) (node (lf 113363) (lf 14522663326732) (lf 113363) (lf 113363)) (node (lf 13237654830239800) (lf 17616115622932) (lf 13237654830239800) (lf 13237654830239800)))) (node (node (node (lf 51712645) (lf 198921) (lf 16240104992806) (lf 51712645)) (node (lf 7663276553) (lf 16512031141904) (lf 7663276553) (lf 7663276553)) (node (lf 102985) (lf 17343110479900) (lf 102985) (lf 102985)) (node (lf 119401) (lf 31733897272) (lf 119401) (lf 119401))) (node (node (lf 19364385924) (lf 211265) (lf 34421659696) (lf 19364385924)) (node (lf 25681548943) (lf 32241629208) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485732878) (lf 17475986571294) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17349582637260) (lf 7331424369671176) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 7121152517) (lf 199029) (lf 7121152517) (lf 7121152517)) (node (lf 32930876053) (lf 27400369176) (lf 32930876053) (lf 32930876053)) (node (lf 45591) (lf 33855422522) (lf 45591) (lf 45591)) (node (lf 16808995429) (lf 17617724144652) (lf 16808995429) (lf 16808995429))) (node (node (lf 17055249) (lf 26220194844) (lf 17055249) (lf 17055249)) (node (lf 17062196791) (lf 16513910193180) (lf 17062196791) (lf 17062196791)) (node (lf 32817757) (lf 14522665423892) (lf 32817757) (lf 32817757)) (node (lf 32831035) (lf 5992772710976548) (lf 32831035) (lf 32831035)))) (node (node (node (lf 43855495) (lf 220445) (lf 8597241703982122) (lf 43855495)) (node (lf 15488523) (lf 16512031143952) (lf 15488523) (lf 15488523)) (node (lf 31329723081) (lf 17482160576540) (lf 31329723081) (lf 31329723081)) (node (lf 33481412297) (lf 17611012184072) (lf 33481412297) (lf 33481412297))) (node (node (lf 23529857679) (lf 209227) (lf 17624176581682) (lf 23529857679)) (node (lf 8737021481) (lf 17063668104216) (lf 8737021481) (lf 8737021481)) (node (lf 15187877449) (lf 12530323844142) (lf 15187877449) (lf 15187877449)) (node (lf 34288819887) (lf 6273007517968396) (lf 34288819887) (lf 34288819887))) (node (node (lf 8139287) (lf 213919) (lf 8139287) (lf 8139287)) (node (lf 16930540709014) (lf 17480549957656) (lf 16930540709014) (lf 16930540709014)) (node (lf 126687) (lf 16520084242508) (lf 126687) (lf 126687)) (node (lf 34022484709) (lf 16236883763214) (lf 34022484709) (lf 34022484709))) (node (node (lf 26147) (lf 33874049052) (lf 26147) (lf 26147)) (node (lf 34275684015) (lf 23369112604) (lf 34275684015) (lf 34275684015)) (node (lf 130783) (lf 15349987703844) (lf 130783) (lf 130783)) (node (lf 67500795) (lf 12254091698212) (lf 67500795) (lf 67500795)))) (node (node (node (lf 27015844487) (lf 216365) (lf 17623369175082) (lf 27015844487)) (node (lf 28598797) (lf 8456225847008272) (lf 28598797) (lf 28598797)) (node (lf 8247326714725514) (lf 17349552955420) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 11425699351560) (lf 120427) (lf 120427))) (node (node (lf 10884489743) (lf 213335) (lf 8601367556971582) (lf 10884489743)) (node (lf 5516420680164066322) (lf 14179586563096) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105874065) (lf 13218323922996) (lf 28105874065) (lf 28105874065)) (node (lf 15195755057) (lf 11426238319628) (lf 15195755057) (lf 15195755057))) (node (node (lf 14955017) (lf 13424763366416) (lf 14955017) (lf 14955017)) (node (lf 16255314473) (lf 14596199980056) (lf 16255314473) (lf 16255314473)) (node (lf 31765017) (lf 17074673999968) (lf 31765017) (lf 31765017)) (node (lf 126583) (lf 11702189970452) (lf 126583) (lf 126583))) (node (node (lf 5298136284355380230) (lf 17343527843892) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 101059) (lf 24184383516) (lf 101059) (lf 101059)) (node (lf 16661580728514) (lf 14525355555882) (lf 16661580728514) (lf 16661580728514)) (node (lf 34560925375) (lf 15964957601828) (lf 34560925375) (lf 34560925375)))))) (node (node (node (node (node (lf 17925) (lf 8989227831901374) (lf 8316590553594916) (lf 17925)) (node (lf 23532490375) (lf 25795003968) (lf 23532490375) (lf 23532490375)) (node (lf 5840188786643076100) (lf 13218583964700) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 16383600024618) (lf 30726757) (lf 30726757))) (node (node (lf 11564235426948) (lf 198961) (lf 17624174484522) (lf 11564235426948)) (node (lf 20630349563916) (lf 8738250581634064) (lf 20630349563916) (lf 20630349563916)) (node (lf 14649952781) (lf 6133646834028574) (lf 14649952781) (lf 14649952781)) (node (lf 62248651) (lf 7329775102217224) (lf 62248651) (lf 62248651))) (node (node (lf 21242381) (lf 212315) (lf 17624191786092) (lf 21242381)) (node (lf 32528492723) (lf 17340694551576) (lf 32528492723) (lf 32528492723)) (node (lf 28105347729) (lf 17066620928052) (lf 28105347729) (lf 28105347729)) (node (lf 15194169905) (lf 11701116228620) (lf 15194169905) (lf 15194169905))) (node (node (lf 15482395) (lf 17578008) (lf 15482395) (lf 15482395)) (node (lf 16255308313) (lf 17482429013016) (lf 16255308313) (lf 16255308313)) (node (lf 47699) (lf 17488603052128) (lf 47699) (lf 47699)) (node (lf 66974455) (lf 12251944214548) (lf 66974455) (lf 66974455)))) (node (node (node (lf 5509637) (lf 197891) (lf 14315952300070) (lf 5509637)) (node (lf 6587436553) (lf 11564209942544) (lf 6587436553) (lf 6587436553)) (node (lf 20746823) (lf 32241644572) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 67216944) (lf 29151847) (lf 29151847))) (node (node (lf 7118946179815563) (lf 201017) (lf 67137584) (lf 7118946179815563)) (node (lf 14914706987) (lf 22559078424) (lf 14914706987) (lf 14914706987)) (node (lf 7754883078391948) (lf 13215371132958) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32408721101) (lf 16373517934600) (lf 32408721101) (lf 32408721101))) (node (node (lf 39660179) (lf 201065) (lf 39660179) (lf 39660179)) (node (lf 10844765592773652) (lf 13768341875736) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 6128983214411523092) (lf 8954172279420982) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16593399697616) (lf 12250872046604) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 15281266963606) (lf 25200152) (lf 15281266963606) (lf 15281266963606)) (node (lf 66158772) (lf 11566088993820) (lf 66158772) (lf 66158772)) (node (lf 128735) (lf 16247763818508) (lf 128735) (lf 128735)) (node (lf 34559356649) (lf 8386957150813204) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 51718789) (lf 203021) (lf 12254897004586) (lf 51718789)) (node (lf 22726658697) (lf 11564209944592) (lf 22726658697) (lf 22726658697)) (node (lf 14114132489) (lf 26868748316) (lf 14114132489) (lf 14114132489)) (node (lf 16270021193) (lf 34415151172) (lf 16270021193) (lf 16270021193))) (node (node (lf 73231) (lf 222127) (lf 13492926050354) (lf 73231)) (node (lf 32123997839) (lf 11978407427096) (lf 32123997839) (lf 32123997839)) (node (lf 8389164252632262) (lf 12529508576296) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17074804303) (lf 8317823746088968) (lf 17074804303) (lf 17074804303))) (node (node (lf 4974933053048890372) (lf 203659) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7664854551) (lf 33317483544) (lf 7664854551) (lf 7664854551)) (node (lf 60951) (lf 14044568262720) (lf 60951) (lf 60951)) (node (lf 16271059509) (lf 17624166620172) (lf 16271059509) (lf 16271059509))) (node (node (lf 25442841) (lf 26894700572) (lf 25442841) (lf 25442841)) (node (lf 17062194735) (lf 12529507520540) (lf 17062194735) (lf 17062194735)) (node (lf 32815693) (lf 34415126548) (lf 32815693) (lf 32815693)) (node (lf 66451187) (lf 8314941286140964) (lf 66451187) (lf 66451187)))) (node (node (node (lf 9808646661) (lf 198949) (lf 16240641863722) (lf 9808646661)) (node (lf 31452649098) (lf 6414432739015696) (lf 31452649098) (lf 31452649098)) (node (lf 8177644761352328) (lf 17482429013020) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481411241) (lf 10188748761096) (lf 33481411241) (lf 33481411241))) (node (node (lf 23529856647) (lf 210255) (lf 34411153464) (lf 23529856647)) (node (lf 29647401) (lf 13216704909336) (lf 29647401) (lf 29647401)) (node (lf 13040392777) (lf 14042152343598) (lf 13040392777) (lf 13040392777)) (node (lf 8953355324476622) (lf 5851894561392652) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 41758355) (lf 210303) (lf 41758355) (lf 41758355)) (node (lf 7664855593) (lf 16519547359256) (lf 7664855593) (lf 7664855593)) (node (lf 8670640303869078) (lf 14596203128910) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484548789) (lf 5992633124538388) (lf 33484548789) (lf 33484548789))) (node (node (lf 30783394469) (lf 26213924894) (lf 30783394469) (lf 30783394469)) (node (lf 17480567057566) (lf 14591904996380) (lf 17480567057566) (lf 17480567057566)) (node (lf 6381115388755739682) (lf 16797525927972) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 67500765) (lf 15964957597732) (lf 67500765) (lf 67500765))))) (node (node (node (node (lf 71301) (lf 34560930545) (lf 17623904475172) (lf 71301)) (node (lf 31052357287) (lf 27700019278) (lf 31052357287) (lf 31052357287)) (node (lf 27567426181) (lf 14592978742300) (lf 27567426181) (lf 27567426181)) (node (lf 26511909) (lf 34418283562) (lf 26511909) (lf 26511909))) (node (node (lf 13766481744516) (lf 197939) (lf 15966836646960) (lf 13766481744516)) (node (lf 8468586027) (lf 16512031159312) (lf 8468586027) (lf 8468586027)) (node (lf 5984586549879670796) (lf 12390737405982) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62772907) (lf 11700579357704) (lf 62772907) (lf 62772907))) (node (node (lf 21258769) (lf 211297) (lf 21258769) (lf 21258769)) (node (lf 92725) (lf 13218315528216) (lf 92725) (lf 92725)) (node (lf 16520780028048) (lf 17066889344054) (lf 16520780028048) (lf 16520780028048)) (node (lf 12955629021863984) (lf 8385581687526412) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 41760395) (lf 26213891096) (lf 41760395) (lf 41760395)) (node (lf 8471209515) (lf 17345794844696) (lf 8471209515) (lf 8471209515)) (node (lf 42571) (lf 29966233608) (lf 42571) (lf 42571)) (node (lf 64874167) (lf 16237689069588) (lf 64874167) (lf 64874167)))) (node (node (node (lf 9705989) (lf 203659) (lf 16789862899750) (lf 9705989)) (node (lf 14103629321) (lf 19342569488) (lf 14103629321) (lf 14103629321)) (node (lf 20745735) (lf 13769684058140) (lf 20745735) (lf 20745735)) (node (lf 62771943) (lf 16247773780018) (lf 62771943) (lf 62771943))) (node (node (lf 20193805) (lf 212283) (lf 34409577520) (lf 20193805)) (node (lf 5444222897855681574) (lf 15218712) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 8318658068973708) (lf 8458289310373918) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34020383437) (lf 13074970472456) (lf 34020383437) (lf 34020383437))) (node (node (lf 7400970914441363) (lf 200045) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64318131) (lf 24452819992) (lf 64318131) (lf 64318131)) (node (lf 7755433910044820) (lf 16519547359290) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 30729779) (lf 13075507343372) (lf 30729779) (lf 30729779))) (node (node (lf 8141337) (lf 33874049048) (lf 8141337) (lf 8141337)) (node (lf 17062723131) (lf 21221620764) (lf 17062723131) (lf 17062723131)) (node (lf 128715) (lf 34418268172) (lf 128715) (lf 128715)) (node (lf 17625670871272) (lf 8599300335509524) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 10228231) (lf 206101) (lf 16240641859626) (lf 10228231)) (node (lf 22726396040) (lf 19342571536) (lf 22726396040) (lf 22726396040)) (node (lf 5912387943877871624) (lf 17481623703580) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489413298765219880) (lf 34423809652) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10615537167) (lf 209221) (lf 8316592432643122) (lf 10615537167)) (node (lf 16378768215182) (lf 13215362726936) (lf 16378768215182) (lf 16378768215182)) (node (lf 8389164117101710) (lf 13766469128232) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819947) (lf 8319473013542920) (lf 34288819947) (lf 34288819947))) (node (node (lf 24198325380) (lf 215971) (lf 24198325380) (lf 24198325380)) (node (lf 5588619561984091158) (lf 14044563013656) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 17068231540800) (lf 111303) (lf 111303)) (node (lf 6705586425683814452) (lf 11289065703438) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 17052177) (lf 25183772) (lf 17052177) (lf 17052177)) (node (lf 25954184879) (lf 22573764636) (lf 25954184879) (lf 25954184879)) (node (lf 66435797) (lf 15347303339044) (lf 66435797) (lf 66435797)) (node (lf 129661) (lf 6274522567693348) (lf 129661) (lf 129661)))) (node (node (node (lf 9808654857) (lf 207141) (lf 8316591358901290) (lf 9808654857)) (node (lf 12867085) (lf 6415119933788176) (lf 12867085) (lf 12867085)) (node (lf 20748875) (lf 17345794844700) (lf 20748875) (lf 20748875)) (node (lf 33481396905) (lf 17612085929992) (lf 33481396905) (lf 33481396905))) (node (node (lf 7259959083474570) (lf 211285) (lf 16386939738168) (lf 7259959083474570)) (node (lf 15183667753) (lf 17477328719896) (lf 15183667753) (lf 15183667753)) (node (lf 13040392721) (lf 16516057710638) (lf 13040392721) (lf 13040392721)) (node (lf 8953355323415726) (lf 11288799365132) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48049799) (lf 217471) (lf 48049799) (lf 48049799)) (node (lf 8739122713) (lf 14183613110296) (lf 8739122713) (lf 8739122713)) (node (lf 31765077) (lf 17344989544526) (lf 31765077) (lf 31765077)) (node (lf 32943483573) (lf 8314801699702804) (lf 32943483573) (lf 32943483573))) (node (node (lf 30645766788) (lf 23379074083) (lf 30645766788) (lf 30645766788)) (node (lf 17071673) (lf 17340694551580) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 29974097958) (lf 117443) (lf 117443)) (node (lf 9024618900871388) (lf 34402754596) (lf 9024618900871388) (lf 9024618900871388))))) (node (node (node (node (lf 75399) (lf 34560406209) (lf 11704605889574) (lf 75399)) (node (lf 15829951401606) (lf 32263430240) (lf 15829951401606) (lf 15829951401606)) (node (lf 28642216581) (lf 17341768297500) (lf 28642216581) (lf 28642216581)) (node (lf 61196965) (lf 25523158064) (lf 61196965) (lf 61196965))) (node (node (lf 40704651) (lf 219445) (lf 34406425648) (lf 40704651)) (node (lf 6589009423) (lf 14175564766224) (lf 6589009423) (lf 6589009423)) (node (lf 31864494789) (lf 7190140077239326) (lf 31864494789) (lf 31864494789)) (node (lf 121453) (lf 17615038731272) (lf 121453) (lf 121453))) (node (node (lf 28089588361) (lf 218465) (lf 28089588361) (lf 28089588361)) (node (lf 7126927893) (lf 14592710305816) (lf 7126927893) (lf 7126927893)) (node (lf 109267) (lf 13768348176438) (lf 109267) (lf 109267)) (node (lf 34557255405) (lf 18805186572) (lf 34557255405) (lf 34557255405))) (node (node (lf 81439) (lf 26220194840) (lf 81439) (lf 81439)) (node (lf 11056284949046298) (lf 33855422488) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 63003) (lf 14519710525452) (lf 63003) (lf 63003)) (node (lf 127609) (lf 12251945788436) (lf 127609) (lf 127609)))) (node (node (node (lf 37032581) (lf 208131) (lf 13491315437606) (lf 37032581)) (node (lf 7661177353) (lf 14175560019984) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 25795002396) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 26328467512) (lf 64868007) (lf 64868007))) (node (node (lf 4830534739116168196) (lf 220475) (lf 34420609072) (lf 4830534739116168196)) (node (lf 25681548967) (lf 27669313560) (lf 25681548967) (lf 25681548967)) (node (lf 14918915599) (lf 16513910226974) (lf 14918915599) (lf 14918915599)) (node (lf 16524545476812) (lf 16236078460936) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 11416121877) (lf 213361) (lf 11416121877) (lf 11416121877)) (node (lf 47532693) (lf 17479207775256) (lf 47532693) (lf 47532693)) (node (lf 45651) (lf 28479367226) (lf 45651) (lf 45651)) (node (lf 125557) (lf 16374054809612) (lf 125557) (lf 125557))) (node (node (lf 8139281) (lf 26213891100) (lf 8139281) (lf 8139281)) (node (lf 17062723103) (lf 14177439071260) (lf 17062723103) (lf 17062723103)) (node (lf 113245) (lf 29967802382) (lf 113245) (lf 113245)) (node (lf 17625670340824) (lf 8601224480872468) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 43848327) (lf 212253) (lf 12254898578474) (lf 43848327)) (node (lf 31182899336) (lf 14175560022032) (lf 31182899336) (lf 31182899336)) (node (lf 28104297097) (lf 16520084232220) (lf 28104297097) (lf 28104297097)) (node (lf 6489413298764681256) (lf 9638995040264) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 21378702983) (lf 216393) (lf 8390122273298482) (lf 21378702983)) (node (lf 17064495) (lf 14589757504536) (lf 17064495) (lf 17064495)) (node (lf 15187877453) (lf 17477328748584) (lf 15187877453) (lf 15187877453)) (node (lf 32409243343) (lf 5780426305054732) (lf 32409243343) (lf 32409243343))) (node (node (lf 14592727393412) (lf 201607) (lf 14592727393412) (lf 14592727393412)) (node (lf 33201942183) (lf 16518473613336) (lf 33201942183) (lf 33201942183)) (node (lf 126675) (lf 14595397822536) (lf 126675) (lf 126675)) (node (lf 33484564149) (lf 17614503431182) (lf 33484564149) (lf 33484564149))) (node (node (lf 10139704829163536) (lf 32241649180) (lf 10139704829163536) (lf 10139704829163536)) (node (lf 34276212399) (lf 17477328719900) (lf 34276212399) (lf 34276212399)) (node (lf 65119) (lf 15348377084964) (lf 65119) (lf 65119)) (node (lf 26130210412636) (lf 8385584908751908) (lf 26130210412636) (lf 26130210412636)))) (node (node (node (lf 4758337233298133510) (lf 216361) (lf 8317003675764778) (lf 4758337233298133510)) (node (lf 28595725) (lf 8455813530144784) (lf 28595725) (lf 28595725)) (node (lf 53843595) (lf 33855422492) (lf 53843595) (lf 53843595)) (node (lf 8741766846058664) (lf 8314800089090056) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 6581132813) (lf 218453) (lf 34423760952) (lf 6581132813)) (node (lf 7933291059) (lf 13217510218776) (lf 7933291059) (lf 7933291059)) (node (lf 15192072721) (lf 12531129150516) (lf 15192072721) (lf 15192072721)) (node (lf 15195757137) (lf 8596275604768780) (lf 15195757137) (lf 15195757137))) (node (node (lf 6564361) (lf 26210220048) (lf 6564361) (lf 6564361)) (node (lf 16255315481) (lf 17069842143256) (lf 16255315481) (lf 16255315481)) (node (lf 25473561) (lf 17345794850900) (lf 25473561) (lf 25473561)) (node (lf 8742593090398388) (lf 11427312061460) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 7394316839) (lf 14594748753972) (lf 7394316839) (lf 7394316839)) (node (lf 67207870) (lf 13218315528220) (lf 67207870) (lf 67207870)) (node (lf 124651) (lf 22838800426) (lf 124651) (lf 124651)) (node (lf 13449173914926142) (lf 17616119817252) (lf 13449173914926142) (lf 13449173914926142))))) (node (node (node (node (lf 99987) (lf 17695063011520) (lf 17615046595622) (lf 99987)) (node (lf 7661178405) (lf 17074693664880) (lf 7661178405) (lf 7661178405)) (node (lf 8036082504795268) (lf 27400369180) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 31733897264) (lf 64342725) (lf 64342725))) (node (node (lf 44899979) (lf 217399) (lf 31165804592) (lf 44899979)) (node (lf 8468059687) (lf 17336668045328) (lf 8468059687) (lf 8468059687)) (node (lf 31867640517) (lf 14039999607838) (lf 31867640517) (lf 31867640517)) (node (lf 29678157) (lf 13487288901640) (lf 29678157) (lf 29678157))) (node (node (lf 27955371148) (lf 204131) (lf 27955371148) (lf 27955371148)) (node (lf 15718443557) (lf 17341499861016) (lf 15718443557) (lf 15718443557)) (node (lf 109141) (lf 16517131452470) (lf 109141) (lf 109141)) (node (lf 32408720081) (lf 16236615327756) (lf 32408720081) (lf 32408720081))) (node (node (lf 25677346455) (lf 27431573528) (lf 25677346455) (lf 25677346455)) (node (lf 98484) (lf 17486992433176) (lf 98484) (lf 98484)) (node (lf 113355) (lf 15347297047564) (lf 113355) (lf 113355)) (node (lf 13237654830231608) (lf 14313536385044) (lf 13237654830231608) (lf 13237654830231608)))) (node (node (node (lf 39131781) (lf 200969) (lf 16789862903846) (lf 39131781)) (node (lf 14107828777) (lf 17061789052944) (lf 14107828777) (lf 14107828777)) (node (lf 14114132551) (lf 17480549957660) (lf 14114132551) (lf 14114132551)) (node (lf 16270021223) (lf 32804497464) (lf 16270021223) (lf 16270021223))) (node (node (lf 14038137640068) (lf 213313) (lf 16799526607920) (lf 14038137640068)) (node (lf 32128196267) (lf 33317468184) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485730830) (lf 8742238190362654) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122479) (lf 8386955540200456) (lf 122479) (lf 122479))) (node (node (lf 11416119813) (lf 200053) (lf 11416119813) (lf 11416119813)) (node (lf 16791892478100) (lf 27669328920) (lf 16791892478100) (lf 16791892478100)) (node (lf 42567) (lf 34124382266) (lf 42567) (lf 42567)) (node (lf 16808995413) (lf 8317824282959884) (lf 16808995413) (lf 16808995413))) (node (node (lf 25443857) (lf 51147804) (lf 25443857) (lf 25443857)) (node (lf 8471207455) (lf 17063668104220) (lf 8471207455) (lf 8471207455)) (node (lf 25475613) (lf 28358762516) (lf 25475613) (lf 25475613)) (node (lf 33355323) (lf 11429457447972) (lf 33355323) (lf 33355323)))) (node (node (node (lf 52252295) (lf 210207) (lf 17616121390122) (lf 52252295)) (node (lf 28079659) (lf 17061789054992) (lf 28079659) (lf 28079659)) (node (lf 31327621769) (lf 14596199980060) (lf 31327621769) (lf 31327621769)) (node (lf 33481412265) (lf 7328125834763272) (lf 33481412265) (lf 33481412265))) (node (node (lf 27824824975) (lf 211277) (lf 17624981891122) (lf 27824824975)) (node (lf 15179472425) (lf 17338547059736) (lf 15179472425) (lf 15179472425)) (node (lf 10892382737) (lf 8738254608165934) (lf 10892382737) (lf 10892382737)) (node (lf 32409231023) (lf 10189287729164) (lf 32409231023) (lf 32409231023))) (node (node (lf 14430743) (lf 215421) (lf 14430743) (lf 14430743)) (node (lf 16929599868054) (lf 14045636759576) (lf 16929599868054) (lf 16929599868054)) (node (lf 114327) (lf 17069842153548) (lf 114327) (lf 114327)) (node (lf 34022484693) (lf 34396987406) (lf 34022484693) (lf 34022484693))) (node (node (lf 84517) (lf 34142485532) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 13217510218780) (lf 34275683999) (lf 34275683999)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (node (lf 66451189) (lf 22026412068) (lf 66451189) (lf 66451189)))) (node (node (node (lf 22720877189) (lf 219437) (lf 8390121199556650) (lf 22720877189)) (node (lf 28592653) (lf 12388858357776) (lf 28592653) (lf 28592653)) (node (lf 105037) (lf 17486992433180) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 6274243931687944) (lf 28628523) (lf 28628523))) (node (node (lf 4463113) (lf 214359) (lf 17624179727422) (lf 4463113)) (node (lf 24609384083) (lf 14591904996376) (lf 24609384083) (lf 24609384083)) (node (lf 32401366729) (lf 7473129837336628) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 8314938064915468) (lf 15195742769) (lf 15195742769))) (node (node (lf 5047131659050690568) (lf 13426105548816) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16255314457) (lf 27674057752) (lf 16255314457) (lf 16255314457)) (node (lf 56994505) (lf 17349552955488) (lf 56994505) (lf 56994505)) (node (lf 33354359) (lf 6696732888421396) (lf 33354359) (lf 33354359))) (node (node (lf 5299825684777029154) (lf 26220196918) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 102083) (lf 16516862994460) (lf 102083) (lf 102083)) (node (lf 117349) (lf 14526160865322) (lf 117349) (lf 117349)) (node (lf 9024756340350174) (lf 16239836557348) (lf 9024756340350174) (lf 9024756340350174)))))) (node (node (node (node (node (lf 9735) (lf 34560932601) (lf 17617730436132) (lf 9735)) (node (lf 24606232199) (lf 26222837824) (lf 24606232199) (lf 24606232199)) (node (lf 5840189336398889988) (lf 13768341875740) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625445) (lf 16385210637354) (lf 28625445) (lf 28625445))) (node (node (lf 13763258682500) (lf 201009) (lf 17624979793962) (lf 13763258682500)) (node (lf 20630351136780) (lf 13213483693072) (lf 20630351136780) (lf 20630351136780)) (node (lf 5984586550283113540) (lf 11566103679006) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248619) (lf 8174200038640648) (lf 62248619) (lf 62248619))) (node (node (lf 10884489741) (lf 215387) (lf 17624997095532) (lf 10884489741)) (node (lf 16654588274322) (lf 17478134029336) (lf 16654588274322) (lf 16654588274322)) (node (lf 32401365649) (lf 17341499883572) (lf 32401365649) (lf 32401365649)) (node (lf 12955629021876304) (lf 6696731814679564) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 15480339) (lf 51132440) (lf 15480339) (lf 15480339)) (node (lf 5622748059043647512) (lf 28479367192) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 47691) (lf 15346490689544) (lf 47691) (lf 47691)) (node (lf 65400551) (lf 19878928404) (lf 65400551) (lf 65400551)))) (node (node (node (lf 9703941) (lf 199555) (lf 15965226033190) (lf 9703941)) (node (lf 14105727527) (lf 11976528375824) (lf 14105727527) (lf 14105727527)) (node (lf 27038279) (lf 33317483548) (lf 27038279) (lf 27038279)) (node (lf 27577895) (lf 67223088) (lf 27577895) (lf 27577895))) (node (node (lf 72205) (lf 202041) (lf 16243326221360) (lf 72205)) (node (lf 14910510607) (lf 23365957656) (lf 14910510607) (lf 14910510607)) (node (lf 8317833031813260) (lf 8457464676646942) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34019333837) (lf 16785836367880) (lf 34019333837) (lf 34019333837))) (node (node (lf 40708755) (lf 202089) (lf 40708755) (lf 40708755)) (node (lf 10844765592766484) (lf 14043220831256) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 32940337861) (lf 25795002426) (lf 32940337861) (lf 32940337861)) (node (lf 17624595028176) (lf 8315762698642444) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 15281266963598) (lf 51167256) (lf 15281266963598) (lf 15281266963598)) (node (lf 97855) (lf 11978407427100) (lf 97855) (lf 97855)) (node (lf 108235) (lf 16795909023756) (lf 108235) (lf 108235)) (node (lf 34559355625) (lf 8598063384919060) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 51726981) (lf 199957) (lf 22831718442) (lf 51726981)) (node (lf 31317118629) (lf 11976528377872) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872708) (lf 16519547359260) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021161) (lf 16386402865235) (lf 16270021161) (lf 16270021161))) (node (node (lf 6316367371) (lf 198981) (lf 16241715605554) (lf 6316367371)) (node (lf 32128196239) (lf 12390725860376) (lf 32128196239) (lf 32128196239)) (node (lf 7825252091006094) (lf 7471616398224424) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17074802255) (lf 8388192490790920) (lf 17074802255) (lf 17074802255))) (node (node (lf 4974933053049678340) (lf 211321) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8470687271) (lf 33855403032) (lf 8470687271) (lf 8470687271)) (node (lf 6165082517612825622) (lf 14182007217216) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16807938645) (lf 17624971929612) (lf 16807938645) (lf 16807938645))) (node (node (lf 17054225) (lf 27431573532) (lf 17054225) (lf 17054225)) (node (lf 17062194719) (lf 22563803164) (lf 17062194719) (lf 17062194719)) (node (lf 24418845) (lf 14522132745252) (lf 24418845) (lf 24418845)) (node (lf 66451179) (lf 8385310030842916) (lf 66451179) (lf 66451179)))) (node (node (node (lf 5509489161) (lf 199973) (lf 16378081341482) (lf 5509489161)) (node (lf 61429386) (lf 10877019896848) (lf 61429386) (lf 61429386)) (node (lf 8177645701663880) (lf 28479367196) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510473) (lf 10188750858248) (lf 33483510473) (lf 33483510473))) (node (node (lf 27829026447) (lf 215375) (lf 16795500060728) (lf 27829026447)) (node (lf 17064465) (lf 13766462820376) (lf 17064465) (lf 17064465)) (node (lf 15187876425) (lf 8739766436665390) (lf 15187876425) (lf 15187876425)) (node (lf 8953355324476590) (lf 5992632050796556) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 48049811) (lf 211867) (lf 48049811) (lf 48049811)) (node (lf 7664855577) (lf 17069305270296) (lf 7664855577) (lf 7664855577)) (node (lf 111193) (lf 8458845508642894) (lf 111193) (lf 111193)) (node (lf 34021427925) (lf 11289871009812) (lf 34021427925) (lf 34021427925))) (node (node (lf 30783392389) (lf 13770111881256) (lf 30783392389) (lf 30783392389)) (node (lf 17480567053470) (lf 23379074076) (lf 17480567053470) (lf 17480567053470)) (node (lf 118501) (lf 14522670142502) (lf 118501) (lf 118501)) (node (lf 66448109) (lf 16239836553252) (lf 66448109) (lf 66448109))))) (node (node (node (node (lf 75397) (lf 34560930497) (lf 17624172911652) (lf 75397)) (node (lf 12530342776454) (lf 28505325652) (lf 12530342776454) (lf 12530342776454)) (node (lf 30791799493) (lf 24452819996) (lf 30791799493) (lf 30791799493)) (node (lf 62247653) (lf 29977240624) (lf 62247653) (lf 62247653))) (node (node (lf 71179) (lf 208179) (lf 16241715602480) (lf 71179)) (node (lf 6589011471) (lf 13213492084752) (lf 6589011471) (lf 6589011471)) (node (lf 31864494795) (lf 8456640042919966) (lf 31864494795) (lf 31864494795)) (node (lf 65918635) (lf 6696731277808648) (lf 65918635) (lf 65918635))) (node (node (lf 19499129481) (lf 213345) (lf 19499129481) (lf 19499129481)) (node (lf 7664330277) (lf 13768073439256) (lf 7664330277) (lf 7664330277)) (node (lf 16520780026000) (lf 17341768299574) (lf 16520780026000) (lf 16520780026000)) (node (lf 12955629020815408) (lf 8596687921632268) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 21247108234) (lf 26216517656) (lf 21247108234) (lf 21247108234)) (node (lf 16524273195) (lf 17483234322456) (lf 16524273195) (lf 16524273195)) (node (lf 63059) (lf 14527762571272) (lf 63059) (lf 63059)) (node (lf 66973415) (lf 16375128547348) (lf 66973415) (lf 66973415)))) (node (node (node (lf 9710085) (lf 205711) (lf 34403278886) (lf 9710085)) (node (lf 7663276581) (lf 13213483675664) (lf 7663276581) (lf 7663276581)) (node (lf 54366919) (lf 14044563013660) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 16795918985266) (lf 61197991) (lf 61197991))) (node (node (lf 7608837) (lf 215355) (lf 15969252575280) (lf 7608837)) (node (lf 5444221935647476750) (lf 25786595352) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 10892383815) (lf 8950870523287582) (lf 10892383815) (lf 10892383815)) (node (lf 34019330765) (lf 13487288905736) (lf 34019330765) (lf 34019330765))) (node (node (lf 76309) (lf 203117) (lf 76309) (lf 76309)) (node (lf 24340417173) (lf 16517131430936) (lf 24340417173) (lf 24340417173)) (node (lf 8600134121530516) (lf 27405621306) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349875) (lf 13487825776652) (lf 64349875) (lf 64349875))) (node (node (lf 8141329) (lf 34142485528) (lf 8141329) (lf 8141329)) (node (lf 8740695599) (lf 13215362726940) (lf 8740695599) (lf 8740695599)) (node (lf 104091) (lf 15346492262414) (lf 104091) (lf 104091)) (node (lf 17625670871256) (lf 8319474624155668) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 18616839) (lf 214297) (lf 16378081337386) (lf 18616839)) (node (lf 31182900388) (lf 13213483677712) (lf 31182900388) (lf 31182900388)) (node (lf 31325523653) (lf 14183613110300) (lf 31325523653) (lf 31325523653)) (node (lf 6489131342348980264) (lf 5779876012365832) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 21378702987) (lf 211273) (lf 17617734106162) (lf 21378702987)) (node (lf 16380782793870) (lf 13765120637976) (lf 16380782793870) (lf 16380782793870)) (node (lf 107089) (lf 14591102855208) (lf 107089) (lf 107089)) (node (lf 32409245391) (lf 17624970881032) (lf 32409245391) (lf 32409245391))) (node (node (lf 28493292676) (lf 217465) (lf 28493292676) (lf 28493292676)) (node (lf 5588619561984085014) (lf 14182002491416) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126681) (lf 17343110496320) (lf 126681) (lf 126681)) (node (lf 6705727163172169780) (lf 11289067800590) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 25440785) (lf 25200156) (lf 25440785) (lf 25440785)) (node (lf 25954184863) (lf 16515252375580) (lf 25954184863) (lf 25954184863)) (node (lf 66435789) (lf 28362956836) (lf 66435789) (lf 66435789)) (node (lf 13378667733375068) (lf 11704337454116) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 4757210232804084740) (lf 208165) (lf 8386960103603242) (lf 4757210232804084740)) (node (lf 28598827) (lf 11564214669328) (lf 28598827) (lf 28598827)) (node (lf 5948486421909898250) (lf 17483234322460) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 8742248285587656) (lf 5851894024521736) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 7259959083474566) (lf 212309) (lf 16799258171448) (lf 7259959083474566)) (node (lf 15179469329) (lf 12392873352216) (lf 15179469329) (lf 15179469329)) (node (lf 15187876369) (lf 17065815621678) (lf 15187876369) (lf 15187876369)) (node (lf 8953285932850350) (lf 7329638200133644) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 12528190825606) (lf 219519) (lf 12528190825606) (lf 12528190825606)) (node (lf 16257413687) (lf 14595931543576) (lf 16257413687) (lf 16257413687)) (node (lf 23374361) (lf 17482429022286) (lf 23374361) (lf 23374361)) (node (lf 8883537143515348) (lf 8596276678510612) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 15692244011652) (lf 23379084846) (lf 15692244011652) (lf 15692244011652)) (node (lf 17068593) (lf 17478134029340) (lf 17068593) (lf 17068593)) (node (lf 120551) (lf 28364529706) (lf 120551) (lf 120551)) (node (lf 130687) (lf 12254093272100) (lf 130687) (lf 130687))))) (node (node (node (node (lf 99975) (lf 34560402113) (lf 6696735304340518) (lf 99975)) (node (lf 15829952974470) (lf 33337176160) (lf 15829952974470) (lf 15829952974470)) (node (lf 30791797381) (lf 17479207775260) (lf 30791797381) (lf 30791797381)) (node (lf 64346853) (lf 29980392496) (lf 64346853) (lf 64346853))) (node (node (lf 44898955) (lf 210231) (lf 25517649968) (lf 44898955)) (node (lf 14911036967) (lf 14587881629712) (lf 14911036967) (lf 14911036967)) (node (lf 28105345677) (lf 7260508821941278) (lf 28105345677) (lf 28105345677)) (node (lf 32823915) (lf 12250333601800) (lf 32823915) (lf 32823915))) (node (node (lf 19498866824) (lf 220075) (lf 19498866824) (lf 19498866824)) (node (lf 15717393957) (lf 24184383512) (lf 15717393957) (lf 15717393957)) (node (lf 108227) (lf 14043226085430) (lf 108227) (lf 108227)) (node (lf 32409246417) (lf 13075507339276) (lf 32409246417) (lf 32409246417))) (node (node (lf 16530959) (lf 51147800) (lf 16530959) (lf 16530959)) (node (lf 11056284949042202) (lf 34124382232) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 6237280849675981850) (lf 14521858017292) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 16271069753) (lf 8315763772384276) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 39129733) (lf 209815) (lf 14315952304166) (lf 39129733)) (node (lf 14107824677) (lf 14587878453264) (lf 14107824677) (lf 14107824677)) (node (lf 54365831) (lf 16518473613340) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 31197024312) (lf 60657319) (lf 60657319))) (node (node (lf 27552717451) (lf 197951) (lf 16386939738160) (lf 27552717451)) (node (lf 23533014671) (lf 28476192792) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 17063668138014) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17349582640332) (lf 16785836371976) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 11415071237) (lf 216433) (lf 11415071237) (lf 11415071237)) (node (lf 64318117) (lf 25786610712) (lf 64318117) (lf 64318117)) (node (lf 45639) (lf 32241664058) (lf 45639) (lf 45639)) (node (lf 16808995443) (lf 16786373242892) (lf 16808995443) (lf 16808995443))) (node (node (lf 17055257) (lf 26216517660) (lf 17055257) (lf 17055257)) (node (lf 8471211567) (lf 14589757504540) (lf 8471211567) (lf 8471211567)) (node (lf 25475669) (lf 16385203297294) (lf 25475669) (lf 25475669)) (node (lf 128635) (lf 17623900280852) (lf 128635) (lf 128635)))) (node (node (node (lf 43851399) (lf 217373) (lf 8315766725174314) (lf 43851399)) (node (lf 87595) (lf 14587878455312) (lf 87595) (lf 87595)) (node (lf 31329718981) (lf 17069842143260) (lf 31329718981) (lf 31329718981)) (node (lf 33483510503) (lf 7327988395808776) (lf 33483510503) (lf 33483510503))) (node (node (lf 23526186631) (lf 218441) (lf 8601228507404338) (lf 23526186631)) (node (lf 12869137) (lf 21231582232) (lf 12869137) (lf 12869137)) (node (lf 10892384785) (lf 8742239532539944) (lf 10892384785) (lf 10892384785)) (node (lf 32409243311) (lf 5991532539160588) (lf 32409243311) (lf 32409243311))) (node (node (lf 28501420676) (lf 211325) (lf 28501420676) (lf 28501420676)) (node (lf 13081309170838) (lf 17068231524376) (lf 13081309170838) (lf 13081309170838)) (node (lf 108183) (lf 8458844703336520) (lf 108183) (lf 108183)) (node (lf 34021435093) (lf 11701382566926) (lf 34021435093) (lf 34021435093))) (node (node (lf 18979) (lf 32263430172) (lf 18979) (lf 18979)) (node (lf 34276212383) (lf 12392873352220) (lf 34276212383) (lf 34276212383)) (node (lf 48671) (lf 28362960932) (lf 48671) (lf 48671)) (node (lf 13378667733375068) (lf 8596691142857764) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 4758337233298133508) (lf 211245) (lf 17618537318442) (lf 4758337233298133508)) (node (lf 12864013) (lf 8948394743058448) (lf 12864013) (lf 12864013)) (node (lf 61710027) (lf 34124382236) (lf 61710027) (lf 61710027)) (node (lf 8742248285573288) (lf 17614233421832) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 10876100109) (lf 221525) (lf 8601230118017086) (lf 10876100109)) (node (lf 7933290003) (lf 13767268129816) (lf 7933290003) (lf 7933290003)) (node (lf 28105874121) (lf 8949361647578164) (lf 28105874121) (lf 28105874121)) (node (lf 15195757105) (lf 17614234470412) (lf 15195757105) (lf 15195757105))) (node (node (lf 14955029) (lf 13421542128656) (lf 14955029) (lf 14955029)) (node (lf 16257413685) (lf 17344721098776) (lf 16257413685) (lf 16257413685)) (node (lf 31765065) (lf 17483234328660) (lf 31765065) (lf 31765065)) (node (lf 8883330578753716) (lf 11702187873300) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 7394315783) (lf 26219692084) (lf 7394315783) (lf 7394315783)) (node (lf 35395) (lf 14042952394780) (lf 35395) (lf 35395)) (node (lf 120515) (lf 28364533802) (lf 120515) (lf 120515)) (node (lf 13449173378055230) (lf 13078728568868) (lf 13449173378055230) (lf 13449173378055230))))) (node (node (node (node (lf 13351210519684) (lf 17695063007424) (lf 12254360133670) (lf 13351210519684)) (node (lf 5513169417) (lf 17350645315704) (lf 5513169417) (lf 5513169417)) (node (lf 8036632260609156) (lf 27669328924) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 32002333744) (lf 64342693) (lf 64342693))) (node (node (lf 53288587) (lf 219447) (lf 31703724080) (lf 53288587)) (node (lf 6319525391) (lf 17474107523088) (lf 6319525391) (lf 6319525391)) (node (lf 31863442061) (lf 21231596574) (lf 31863442061) (lf 31863442061)) (node (lf 32823885) (lf 14311925768200) (lf 32823885) (lf 32823885))) (node (node (lf 27955371144) (lf 207203) (lf 27955371144) (lf 27955371144)) (node (lf 15718443541) (lf 17478939338776) (lf 15718443541) (lf 15718443541)) (node (lf 15725791765) (lf 17066889363510) (lf 15725791765) (lf 15725791765)) (node (lf 34557254353) (lf 16374054805516) (lf 34557254353) (lf 34557254353))) (node (node (lf 25677346447) (lf 27700010008) (lf 25677346447) (lf 25677346447)) (node (lf 66158772) (lf 17350626701336) (lf 66158772) (lf 66158772)) (node (lf 128733) (lf 29967278092) (lf 128733) (lf 128733)) (node (lf 6777679273082794040) (lf 16237689073684) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 43326085) (lf 206089) (lf 34403282982) (lf 43326085)) (node (lf 14105727497) (lf 17336668008464) (lf 14105727497) (lf 14105727497)) (node (lf 14114132549) (lf 14045636759580) (lf 14114132549) (lf 14114132549)) (node (lf 16267923017) (lf 32807643192) (lf 16267923017) (lf 16267923017))) (node (node (lf 27418237578) (lf 215361) (lf 34422185008) (lf 27418237578)) (node (lf 32123999887) (lf 33855387672) (lf 32123999887) (lf 32123999887)) (node (lf 32132931215) (lf 6415535471877160) (lf 32132931215) (lf 32132931215)) (node (lf 17075330639) (lf 7331836686534664) (lf 17075330639) (lf 17075330639))) (node (node (lf 11422415381) (lf 202101) (lf 11422415381) (lf 11422415381)) (node (lf 93751) (lf 28476208152) (lf 93751) (lf 93751)) (node (lf 48711) (lf 17074673999930) (lf 48711) (lf 48711)) (node (lf 16808995381) (lf 8390117173024780) (lf 16808995381) (lf 16808995381))) (node (node (lf 25461279) (lf 25786598940) (lf 25461279) (lf 25461279)) (node (lf 17062196783) (lf 17338547059740) (lf 17062196783) (lf 17062196783)) (node (lf 24422989) (lf 29969375252) (lf 24422989) (lf 24422989)) (node (lf 32302651) (lf 11429459545124) (lf 32302651) (lf 32302651)))) (node (node (node (lf 6977933276680327) (lf 215327) (lf 13079533875242) (lf 6977933276680327)) (node (lf 7931188747) (lf 17336668010512) (lf 7931188747) (lf 7931188747)) (node (lf 8177645701663940) (lf 27674057756) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33483510501) (lf 17611280620552) (lf 33483510501) (lf 33483510501))) (node (node (lf 27829019279) (lf 212301) (lf 15968447265848) (lf 27829019279)) (node (lf 15183667759) (lf 17475986537496) (lf 15183667759) (lf 15183667759)) (node (lf 15192072783) (lf 23379080238) (lf 15192072783) (lf 15192072783)) (node (lf 34288293551) (lf 8313701114325004) (lf 34288293551) (lf 34288293551))) (node (node (lf 14429715) (lf 217469) (lf 14429715) (lf 14429715)) (node (lf 16930540702870) (lf 14183076237336) (lf 16930540702870) (lf 16930540702870)) (node (lf 126663) (lf 17344721109068) (lf 126663) (lf 126663)) (node (lf 34022484661) (lf 8386131711779854) (lf 34022484661) (lf 34022484661))) (node (node (lf 13914661) (lf 13423693290526) (lf 13914661) (lf 13914661)) (node (lf 34275679903) (lf 13767268129820) (lf 34275679903) (lf 34275679903)) (node (lf 12391577405141072) (lf 16246159497252) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 66451181) (lf 13078728564772) (lf 66451181) (lf 66451181)))) (node (node (node (lf 27015844485) (lf 210223) (lf 8601227433662506) (lf 27015844485)) (node (lf 20622296500236) (lf 8456638163871760) (lf 20622296500236) (lf 20622296500236)) (node (lf 10354461197) (lf 17350626701340) (lf 10354461197) (lf 10354461197)) (node (lf 28087851) (lf 11425701448712) (lf 28087851) (lf 28087851))) (node (node (lf 6581131785) (lf 217431) (lf 17624184446032) (lf 6581131785)) (node (lf 32662973107) (lf 23379074072) (lf 32662973107) (lf 32662973107)) (node (lf 28105872017) (lf 14592713467956) (lf 28105872017) (lf 28105872017)) (node (lf 15195230801) (lf 17614502906892) (lf 15195230801) (lf 15195230801))) (node (node (lf 79387) (lf 26210254864) (lf 79387) (lf 79387)) (node (lf 8739115545) (lf 16520352668696) (lf 8739115545) (lf 8739115545)) (node (lf 65385173) (lf 17486992433248) (lf 65385173) (lf 65385173)) (node (lf 31780407) (lf 8315214016566292) (lf 31780407) (lf 31780407))) (node (node (lf 5299825134215644166) (lf 26220216374) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 104131) (lf 17066620905500) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 14527771484202) (lf 30724709) (lf 30724709)) (node (lf 9024756340341950) (lf 16377276035108) (lf 9024756340341950) (lf 9024756340341950)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75dd22a48b92a1758d2ce45d5d573dc8fa574fcf0a748ceca742cafe3d75cd30c6834972ecb962058a5972bc5723764c6f31b8c6a2b25b233468dcd6c7cf223ff4f5b31b8f595d4cbea095861149fc0aa109527b01e8181497c07a8868175496cc1e33852573078d69493cb023d7524b3f38c2e35c51970508b65061c65a350417f05f801a061514b3198d1a8a6842d446c3925575113512910b57583925525093522838a539508f3168dcd199c252199a281422d0ce4aa9149421cb023368f61417d2164654943060892724989422d9474b3f38749416d75255483725fd5057094905301e8299413c86600f480f1fb8a3e203504b2be8ac93dac08a29482a93d6c0ba10a4e973978609161c58610b4d433d68a9e3da4ca72fa8611312cbea373484341280110a1cd1a13141eb2f7842d047d052004400774f800630d9d8a1379d222f484f672b805704b84cd002c12e426400774f816a734811e001800a010805601883e272b9d7e0a19d8a13781ea748428724f8ca507ac66e76486527558e5a758a2b610ca1e674f812e05d818207988fa24f9d8a1338cf63469d8e88784c2144884231285e2442904e44685f61a0868675d856a742411f05a9cd274f811e76284f61379cae748807e04b83e205d818207988fa1949d56091866e7648e5a0ed9d8a3029d6204ba2b610ca1e674f81ea1338cf63469d8e88784c2144884231285e2442910e444904e415905a446925a49385f6350868639e8285312ce5a0ed8c0a1f587423e68d423a592561b7a2f5210c66e76486527558e5a0ed9d628ad84328799d3e49d927a4139056446910e49285f617886861b782873129d0907ac8fa3969d8a302812e8ad84328799d3e1338cf6346a21e130851207a85e21f587423e68e9e350927e4a2925d07ac24639683b6442910e4139056446908e49e8285047c16a734a1e60479cae01f83e219b86527649d56758884232988fa24f9d7e304905e07a4ca705a9cd201f83e219b9d922109b1e6c881823298d773f58fbe8864ca719b9d921949d563969d628ad84328799d3e35d8d723409d8e3299d861298bfe3cb8e9a312927a4aa9249329ce3676549238af85e1210ca3a28f9d7e0a2c7f624f884107ac7ee3048a3e204411f05a9cd274f84da7488d0e0479d9219ba2ce133416b021866a0f8411f39a9d3e1369d22343a2428ad84328799b1e6c8825e8bb83e21949d5675882468bc9d7e8be88fa24884ce3ef811e04e8d6672e8de207a832205a828a421a2a64158876335924a7618f2e329428b0a2816a424928a42262fb1fd884235ca2aa2e6893b2be8a5d248c93a2488b658bdd04e44685f58bcc24639687ee3048a3e417881223e816635c8f9a41962ef74f84da8b69d218addd3e8bb83da006807e72b84da13da2b674862ef8a49d7e1fba1e674f8bfa30d8c3e7629d9213d84de72b9d2201fa2d604b866a1949cd27559d620608a3e01888fa41788118bad2a644652873fd87c5419ce9e0a290664a162e71fd88418b8c0ba2b262df3168ce5464d1924a0d2624a062db00684cd417c24639683b64639192413905e44690964a0828717d8e9a1ba82858b5c07e0f462b302b8425490c41e10880268ac50e34a990e141bcbca41b92418b4c07e0f862cf74f801a04b83e272b8c3613d9d89879e1e67559d6218686221899cd27648c63021898730f83e102cc7fa02c898631888718b2cbd61844d073418d0a2d961e78799cd2186a2c7094a2c302182998afd0e24a991098aec2da1af61e7186a1e58add09a76262b32f784c98abc65274962ab1fd808e31088398a9ca3a28f9d7e8a8c7f60238c4220f509b34384cd419d066426629f2e589458a6c026132495b2a886bd253c95a2ce894d8a5c8ea25462930238c420f6628f01f8175434d28a434628b34881461336287094a2833978611879dd62188863e7559d9275ecc3e397861274dc01e0f8523741692362f25d27181860a0078bd60f84c4b123866e7619d9237d8bfe3128c9935bcd6e2f48d7542ed2ce42e41df30c8fd9076c1da00981dd740c6e61c2964573ce2063cba1e514ec53a73c9d361529d4973cc5221469d7914edd16749853274745171459cf2745852674745171459d021469cf5145c53a1459d3589fcbf636a8d6989ecd0e13451ab4a5929a45f4cf349c91a933bccf22f38ced22bcbb2897489f22b889e2b2627789b8dc989ce23e0d588d30c6803d231c8d22a688c589bcd163448b6589ad21e32ad2b64774ca732a8bc232962670c68149475d2b64874913236891141cd07247562632ec885e23889ee263625f2178995896c8e225162573988611894dcf674c84567504ddb34684d1375cdda2f78dd5893cf221f3624b430922e4b762470c18729890c142133623f0b283160d5623b3088cdd357cd4e3578bf588dc6c61d4a23317a869988bc5ea192622b1fb89e22758809889caf61ba8f39888c34a0c58299887dd8e7628dee74f621b04a81322d962172f4a21302183e1) (ReplayFast.packedGroup 6 0x2e88bbd3f9cbaa3f943332eb83313facbaa3fa4fe32ea8fe125ecbaa3fc49772e9897925bcba625b43c32e989750ebc3ae0f0516b4629169480d22e48051b748b91b542cd22e42c51af48b91ad453d28a453411f4aa811d433d2aa43351c349c91c143dd27243d50eb49c90e9315d29a31551f74a691f547fd29a4a551fb4ad91f946fd2b646f51274ad912543cd2b643c51734b391fd455d2ce45550ff4b390fd41ad17241a520f45c9251466d172466507f485907d454d26245450974989095482d2a648248434a9884145bd2a645b4c574918c552f2d23a2f2520b48c8bc9481d23e2f24b2f4838b2d480d2122cb51ff4818b2d47ed20a2cb4a8f47f8a8d47dd1fa2a351b74808a8d46cd1f62a348df46c88dd41ad1b6237401341a801192fcc4e100c3b2100637b2e8a37992ec4c62fa84c292dc0321845cbb2be8b9672e4fef2ea8fed889cefe889481f2e6881d761cbb67615cd32ee9cd175ec66275e48331fd883120fc7f620f4e6728c8e65096ca360964a6728a8a65296ca2a2964a6328a8a6123dc7fe23d48371fd883520ec7f620e498f2ec898d21cc7fa21c49932ec8991262cbb226249972ec8995266cbb2266500b2ed90093fecbb63fe50032ed90010d4cbba0d443472ee83450d2cbba0d24fff2ed8ffd401cbb640162533e1a2518e3c7a28e363433c5a34188fcbba88f63f33d78d428fc8f068da64b33e58f923699d7e8c58d410d5cbba0d564af2188ac992ac85e27f88cd929cb02409a4a33338f550d3cbba0d3649f8e88f39926c7ba8be64970ae869d207ca2a3b3881d761cf1e7614eaf3b38eae8c26493351a399923cbb22178ac98bdcbba8bd61e73a4a1e5922d2c2471d22e47161e72898b92879648747a92c1879cfa609fa1e5920cf5e3d98eaa75f647f468888d3cfe3be3cf647b06781aa00f63c32bd8b928f0646f2b9a46d91dc6e63bf8f3991ccefa3dc8b9239fa46f4ac8fa591ad2923cc646726ca41d918d1aa1f8645f2788e1d916dd621f864573e38f8a2fd645327d8945469d29a469644f354a44d42dd18a42d644f3518bf5900cf861efa401912ceb23b4a309911cf424a392cb4b38baa4b28fe5910cebe3d75d8b3de8baa1dd8f023f9515b762915990fcf7a1dda38190ecebe3506327383896e34aa32590dcbb636c8ffa4008abe3c887c206fa3718cfcbba21789fe8cf64331b9a42f3bf8f416c7cbba1ee9b1d90acbba36c81ba3fe8abe8dc625f2eea25d909c17200f625f073a25d291ca2629164232368915907c84a225641b0978a5f2bf8a5d905d00e904cf0a3d7506300492164186353217a351428ccf242851eb48b91e9472d2ce472640b9028e1d903c78a8fa640b8b39265900cbb69004a5f28a8a5d901ca7629c869d8ccca262b6827e3a28b862925cbb28aa33126eca2a72e40d73258aee035884a26e8895900d01236d900149bd27249b63ff2a88ac63d763fb2e78d5a3f663f72d98fda8d98d5a23d63f33c38cae3d54a572e78fd9207c81e29563ef04b9e29894cbb64038f0a3ff493b28a8b9a3b58939297ceba2974483813848289463eb0fa869d8f9d2da440d27244052b33ce86b31ac92b18f8e3be3ce63c3289826a8f063df0a5829200f63db2b08abe1ad63d72388b658f4ceae2fd46b34ad92911abc6ae2b186b18f3d0b248b92c18f2cf7639f8fa58e3cf222ed90168e363c7289a3c339e8a49076c97e07662fb2d08b328be63bf32a9291764cefa76463bb1a6a3b71caa3b344ca3af4ad91598eaca262018a411e3cf721e3512f4b3912d8e9cdbe8e663a38b3928d8e7c84a47cd2ce47c8a8d8e6cf163c78bf5461d18a46163974b691d349c91d18e4cd5a28389518e3cf863ff62333bf86d288c638b2e4a38739e8fa58e0c5ea891637f2bb8c8a3d063072ea87928c1637b2b889e22ef637706ea2618dcca02265636f3c48f5d8daccbe2fda3673518f8e3f6636330a83d58d7cbba1e7a2fe734831600f4a5f2e68a5d8d6c1be89851374a69135427d29a42763573c38f062fd5d6375892c98d4cdb2262634f2ed87ae3ff8b620d2634b3e58f922fd634701e829a00c81818d0ca323e48e658cfc1ba263633b28a8b96297633728a8a5d8ccc816295632f27d88e2252632b3078d658c9c8d6255632328a8a5548ad22e48a52573408e26495631f0948605046cbb61ef8db6401411704580160465d7f32f9d7d8c6cdbe3708bf58c5ceaa3b18bf58c3d01a3c28bb63a88eb63e1a30d8c4cf763e9630f3fea30b3668da62fd63073608fe98c0c6ce1a662ff2ee879e8bec2d60d262f70c6819e0d1514346291418bccb023338f658bbd21a8b3d2ce4b262bf3338e558adcbaa3c087623f9478f2ea8f021e38fe58a9cf021d89d918a6c85e233621f4ad92b1879d2ba7658a49478d1e23e9929a4ae51df22691a347792b64685d974a691e1764cbaa3dc9d563f99d8f4ac9d8b4ad92d1761cc5a3fe51d747592b175fcf0a2ed8cae2fd8f963668ff9430d22e43050ab4ad90a9)) (q (ReplayFast.packedGroup 6 0x51464ef2018b6e24491be93b678b2d689459e1caa22b088c99e0c86e06c898d7e8c4f27e8677f0de94419decbea3ba6703041a7019addd8a450a6b59ddc3160b28349096c31609667733ce86b23ec676f0d697259dac38254d67675c9839251e676313b84fa7c6675f59985ea5a36513284a5119d6e43e4569d899d5e7429ce99d59d4c3162d9674f23683c19d2c3820e295019d1c38a59567430e0838a54b64eb0b4a4e99cfc1b60d3673b1e981b60d467372a78aa28d352a34a88f419cccb422cf87ae961a72f1eb8ffd8e7cba68e7672b36d8e45225cba621288953cfcada3cf8a499c9cf7634c8fa99c8c1ce0d3671f2fa8d699c6c8f62d967172dda6a19c4d2024b0670f1db912b12ca0e515fc4c2133857e3e59009192ca4a44a86499c2c57e130670734f8fa99c0ccd628488c5692cefe3be9a499a8ce7e9a866ff39f8e7a67f48b72b988b59bec1be08f66f73c09661937c84a93766f33fba6ef8bb8bbd22dcada2bd970d228c8b62288ac9477cb6e29249cf27391dd9bae6e69b88ae62bd8aee5b166e72b48ade2b596c59b8d7162ba9ae58efe3be29266df46f89154b2d2ca2ef66db30d83e19b5c1ba0d166d32ee8bb61f466cf2018a459b2e486755649f3dca49e3f966c748a8bbd9b0cf3a9afdd762ef66bb3be8efe59a514345092e144ad1ea44a66b71dda2319acce8a39f97199abcaa20d266ab889a3a38e89d899a9e2ce76266a34aca3c98ecc2ba17a87763c0a43e8ec86999a7cdb6401625b356a2599a6cf721e0a46e7638fe59a5cdb640066933c4a6594b2d2ca486668f32b8d410abcb9e35689450a8c2ae00782a19a2e5a225d66872c08cce22f64b33c28ffe92c90059a0cc5e10b51e72b591e599fcd823fb667b04084a948dd2362376677073899999ccf72879666f3de877e3f9666b36ea66727c8991998c7fe2d94ef34728ef1997c802252665b40ca2f1995cdb226266533328d41993ce928c4664b1ea8dc640166473c4901e98987a23d98ffe4018ec6316a349990cf663e58f923168c222fd663f1dfa56198ee34a3fe66373be8f3998cc406127662f30b8d022fd662b10184a5989d01e9046623481905e202661f1628dd1986c70a3238f45985ccda3d96613118a149983d19a437660b062834521cc8722b266078ef8f31980e21e46c65ff3dd91714a8d1b64a865fb0b0878e97dcf0247d92d597ccc3a20c52c71ca916b45a92c597bc8ea25565eb0498175979c9fe978c85e26265df357a4563f665db2c98915924cd5292465d72369171974cd5a2838e55973c08220d643b334a439972cc3a20f65c7212a35193ccb6e2b489ca201a4f1970c1b200f65bf3348d4196ec83e30c89518fcd0268fc41c307081ca00f65b7325a431896c9f2896528b3c2928996cd00e3e1a5af3c28ff941acf02938401341a801196accca2fd65a7310a2e5968d1d2489659f269a351966c0aa12765972008e6a8c8654f2be8b9a3568a0626e881695365931ee8349477c8062df91de29163e38f88a49963c08220e4f9f9218f9d962cbaa0ae8f0246d92de3f8639725ba3963f865872b18349960c9fa948657f0b58f221ee86b595ecd2a39165773c887ba40250af24591c242b65733dca5573bea55595bc02a0a6656b9158b65959caea09ca4c9958cd823fa655f3dc8fe1956ca8a3ce655735f8fe1954c07601a894d953c94625388ea952c07a05d65471eca429950cf1a17f8e6533ccb263f848972a38cf2225653f2fd88ee367898994ed2d2887a46d94dcf7294ccefa3f8652f00c8299226c89a468d1a2290484321090c941cd0724b0652b3dea5273be8fe5260e26e26088f590bc6ea90b6523217898d947c84a25c651b01d8835945c80229065130418cd6090823e2318082943c12606052a70b692a5942c08206065073ef8b65940c1062c08cda92a64ff8e5896d479c806291890e47091e575ac2ea75a64cb2db8e8a93264fb25da3963fa64f71efa25193cca4632aa4ef4878bbd91fcb7e201a47e29164eb0b2803d939cefa938cf723f963272c08cda8c988c9937d1f64b58979936cc3a20e64d739a8d2a3eb64d323889893bcc84a25d4ee73bc8bd63b964cf2368971932cbbe89a8a49096c2ca09664c74189205930cf223ff6483309883991bcb928c4643710185a190ac4061af62bb103a2b9903cd1a133637339ea2258dac08e31083e18d7cf863fe6353236896d8c9cabe3d8627f8c8a3360a5883989ccb263ea622f238898d888cd821e28fed75fc4061ab491f2478b65740cf728c143cb0f283c68b952cf3c48f614adc06e01d8a594aac8268c852a70b3803d4a6cba68c9529732ba3694a2d01a9205273340a27d498cb7691b525390aa435491c2d68d7523f2eea27148ecbba88852333c0a40d48bd01a75f52171b1a22d484c9fa8d4518b2eca3713fccb9275545f71c09d010fdc3b20fd43b70ed85f50ffc3b20ff43fb0ec83f9202c7ee20248131fb881125ccba625c4a4b2898a49290ca262904bbf) (ReplayFast.packedGroup 6 0x87d87c96c9c7de1f69c2e71387d62ed8fc640e903e19b8e3e6c9818a08ea9096d7c66e40e5b4b70984f671d503b2ad8bb62a58fc640e903e38d8f616cecc5e1085b276c99b3a6d79ba213d84da6f09c1a6e65b3b13e84ee1389c3a6da9c1a6f85b276c99b3e6cc84f21359b4a6ce9c1b34385761315b5b7139b5a1369c1987dcab62ae84f613e84ea6e89be2194a1f5a5accd240f5ce32bb9ce1a59cc2a125a96301c83d9a4ec492a4e695f436907e037695b0de9869a55cc5e496695360698421dd98dda53d30e4da83724e8694b0e295b96c6c3665ca5b1765c9b0f0d69729496ce36496594b6529b0e6e8846a6c55b0f11d845e6c3594b7099bb21189b19566d59a65253c750393c60d993856eddc661179bb5a51c36e5dc69430d683665a9559b0e29599a4fdb927099ba210e9bd56e4e93e6e4845e6f6693f11184366ec693b317a93702a8429a4cc37255d692f0dc98e9a4ad8765acc38a5ac69273198421a48c0ae107691f0e29589a46d54e0dc974da45c54aa45a91ea469c25a45c54a10c9ba26ec844611d9b92a459b0da47c43210d845e1189bdaa459b19a46c43a11a84321529bd6a459b156dbc0aa1075b676d99b6da45c0aaa44cc5e10945fb17e86b5a42cbba0dda90aa43c3960e394d5a42c3762eea9075dc83a652143770dd83620df94b187dc56a1ae617b0e49949703c09a1005bd31a887c96dbdc0e1479b6d6d9cbb22ee8512148852e14d9bd26d980ae04981e1841c2f603760e33d98f5e32ba3156eee0e2642d90a6ee9799838cbba8389749531e10664395860e794c5841e1060dc837a5126107575836a539590b0d69909838cbba71bd90e70dc38a561590b0d995d5570d90a5e1835a5705bbb0dc95491a5cc668ac454b1529c6e70984666ec454b1529c3611b9ba1152c45e11e9bb914cc532855a0a2152a17914cc53287d85228384533146853284146931a58a8a1a4661f04e856e132519b3408c6638b897e987483b8aa883a01d84a9420d19a42063b31b3a3b19cfc7a69cf644340aa441a40cd963fa68ff21289b225c68fb397860d0d0c3421fa68f718d86227ed68f3a3c86361889fe1a3cdffa18aa18da3bcafe2e68eba8c868eb36a886a26268e72e588e227c8d562098945a38c1c6899656b2e7a569a37c8b2309807620f68db2b889b22ef68d72b88b762ef663f3dea63da34c2d61e78351968c9be35fa8ce3f88a722a08bbe968896da33d2da4b791d248a896e29b8bbda32cae227892c9a31c07630988b220e68c33438c3635a599b3238c8a66668bf01f8181819c3ea1e2a065a2ec38a56457835e0838a56f68b70e295b1a2ce84a65ba76e639684ba12977a0e295b5a2bc6ce68f5ce7a2b9ff67e1845273968afa2b843a11a9d0da2bdd6610fa071a14d2f24f4839e4c764ef49b9225738c9ca93b5cdf7388466113847e7375ce373884721109cf5738e85273868ab01b8111a29c38a57168a3005802a0a7689f2b989d69b0689b00d8022060689750b8c8a504689330d83d9a23d42a50489b6506688b30f83d5a21e88605981565446887526815a60e688312ca02da1fcd1a015687b13da0d9a1dc4d613784da7f7a18e9ea9e49a1ce12a8528626188861e8609f263189fd9077cb9a3b381de8c8686f844a12e1c6a08da13c4b2a1360177eba0161379fd5a1addea80584f67f568677f69dee13da019a18e74a59661f38a28d1a856e2422d9600f0e2980579de0e685684d613784da803a1f29ea9e75a17c5b282466bf9af8f41a16c9be9b168579f08241a14c45a7de684f1699f95a12c3660dc9579a11c36660968430d99849a0fdcd200f5f9b7e6a83e84784d67f8683f13784e67ed683b00c82a97e6e0ae82284f27e668375ec838a5786193886a7c205d5fe753c97ce0e095fd7cad0161fa5ed37caa1927f9863e7b4619318e86367cc5f2b8649f2a1909fdda0ce83277584d6789683313884da7ed682f781a08a13b9f99a0ae73a06e8dd13cfce8a3cf682730d83d5a08c07a0aa681f2e381660c9681b0e293759bdcfde9aea6f5a05d68a39f968da04e81227689ea5b9681351d89d6519680f0e49551a02cb9a3548ece3f6680703e82419fdcac20b282d29fd898da00cb722ef67ff1eba4799fecb722758bbd9fdc1c600f67f3395897e39167ef0218a659abcb429ab8a619fac0860238a599f9c42e3c78c66402663b27ca6399b7e6de48767e32c6896d9f7c3522d78ac226667d78c8a7d68cd67db8cda322094a7d702282999f4ca1e26e8a199f3cac20b4898e23c803d9f2cb5e0d549bb2be89b99f1cb420d267c301e808229664ff365884a236a4fe25e647b9dda4799efe4ea0d167bb74582ea7bb647b91e88d39dd83520d382d223467b78e690059ecc1a206b803d9ebc0fa03c803d9eac07e9b667a704981d598ecdb22388e522628cb23308abe98e67a38d2a3a73ffa3a6400679f2f586099e6c10608f67938de89d627a89be58796229e494519e5c9be4b267938dd96259e3c392))) (q (q (ReplayFast.packedGroup 6 0x969c08e9696a9747d8b2daa4c1061296a8f12c8d3a7066a8b0948611aa1c41e10880b631b6a8334e85d60569e39051c146134671f2f5a71da9ee28a2d95d6b03c840e1265cd77359d69663ea7a1c286ea6636483229a4818f1cada8f16a7fa9f963e1ba99eda9fc6fa1b49669a9ed5d21b99655a9dca9e2a886b5930cbd22fa8ee1876c7a29305cd70bb82f67355987661962e1bd95d5874e13e8748df68764c3b30e80828b96a73a3c9f3e7b6999b1879f2d33bd99a33ba201a9bcf224016a6b2a58b65a99c4061646a6330b8c322995d6b75a9f3da97df460ba9d7197fcbae97f6a5b23689a6365a8ce3fb6a5734384c5a94c9a6a006a4f06c823d970c1a69706a4b40887e9a91ea461e0879266f6a4769e877a67959871be870a6616a432808991a8fcc7698c6a3b1c2990da8dcdba06f8991412cbb22179049a8cc9ca276946195ecc7695e6a2f12ca0a5a8ac5a6829659b96684a9a89c2ee4786a1ba8784b2a866a231df92c9a87cf769c1495b2a78959966e59a0436a1b45a872da85c78294a6a1334f815a24569b727ea9b5a83c7aea82c1ba0d354eb1bd94e9a81c85e6f86a03264899a2178a21923cafa923677b2f4a779a7fc7aa7ca69fb04083c612669f712c872d1acc6b23cd69f3361a74d976cb1297646c318486c1a7bcaf61c18f41a7accb2330a349a79c4ce2f483e1a78c7fa28b8ac9a77e9062699881a76cb728de69d74da837e4e843cb0f284a9a41c9a227298bd06bc376a4140bf06b841602f6017805a9d613c84d683f69d785c84e682869d37908a3e76c60eba7484f6136a0e9a74e16213aa09533acbd22f78ce99beca029be69cfa0983d630f8fd9a72ddbe76a84f276c69c72aa8a32a1ec6121ae61cb136a879219e1ea7d18a3e87240bf21980bd277c9de27589aa54a69c34b4a3ae1ca69bf2898b7e47e69bb4e5803d468d37600f40ef468888d03ac0ea00080ed3cdcf3629c8f45a6dcdba97865ff0c2a5fd3e7cada3e753c34f0803da6ccf861ef8ffda6bcefa3de8d7e8e569ab17487e1a69c75a1d4982da68c2d61ec8351265c1be3718995a67ca129e6699b2d783459b3cb7e9b369430e683a252c67272e2a72515fc13a15f49cf2b589cd986caf698664cb2b9a4c991fcad691f68e30d8a941888cf0288868bf0b283459b8c8b69b8642f2bda42d90ed02690e48df1fc88dd6f5cb6e6f5472730e8725964cf728ad48f323ca8e1484c12ea2f514b0b5a591318cbb6484457315c914919dc676318481f2be881d509cf7a1d6a5254fde37a278922649b8e213c5cf1e3c5a34a8c29001412ca2a412498326c884a25b413f2d9813e26052b33be92b275553eb50993ea39e93f5509ce8a39f94259b1e6c64b051e32b48b8239e91e229269971d387e9a64d01ea63c7aa1fa698b9218fa13e7ce7a3e769877b49f421879edda60cdce266697f3bf86d2a27cb72a276897a25942970fdc3e0dca97b0d9930da5dccd212969730d693c9a5bc3824bf693f008803605d81820abca0e0ab690b4d383824e8677f187a70b9a1a0ca13ca08d9a1c4d6139a13d990d0b60c942af1fd87fe0ab51c3470922596aca0287d63a31fd87fe2e78d5a25562ef78a9e661379e0987dc7fe1fea655739c7f61fea685737cafe2965c974cc838a4e15c870b586bd720cb029855c674d39c4f0e193a170fd34e70ec35a4e85c2f34d84b2706c5b28265be306988f22635bdb406a5ad6f5cad22ef4f9f2e08f9e2925bb77379ce51c9ca5220f47231c98b2a1c85b8332ea5a96dfd0069908ffd3ecc5d66da4fa33e88b123ec5b6b34d8e196d9c13a9c25b5f8bb9d89652caf68e8a42d56fdb666f89c3e1539b6940ec02605d428b0208c320a24daf36b8da22fd4bfb005801a0784b4751183925514abb0d983729df470313084c600687011f6c22a05d47cf1338bee00f47cb01e893ea3b829d1dac07ea2447032f483d9152cbba2ed87d61da854a1c0865219686562ae87ca19f87ce1a88b322a5a3362d187da6e087de6df4b476ec87de6e847db14487da186805e2fe83ae43290e240e8b460fe503b6f687de6f54b4714487d60fd8c5202895be1f784f22d1903a71d55bf70f858e6da4bfb2fe8c1a3058c0e7219c9602082892d1dc821f79c4d1c0c54a1da87d61c08abb71987de70b48b304b84c11c0cbba2ad8bb62ae87ce1f286ba1019bb9152c76a1f687d62d28b462ad8bb62ee8b322a584321c0866a19c865601e8e661d095be1f387caa4f994a1528416106a8aa22c88ba8c8829e00c803a49e8d5e25155bf6ed9c2d1c0c4321f687d62ee874256f9b5e1c086fe70695b655e83665c95c1b2ad8a963af8f6219e9bd330a807e0f65b5f1709c2556fc76a19485c21f58bb62eea93e6f49c2d1dacbb66d795be0df876a5cb55bf2ed8bba565875a56f5b5f2ed8bba0e8836e64f875a65d5b3f0e1839656b5b2722e81111f6c7da6d187de6cf47db1f587da7099b4a13b9c826d79bb11f6c7d62ed8bba1f787da70b9b2670e87ce) (ReplayFast.packedGroup 6 0xb1dc7ae7ca6c73486ac6f8b3a63db1acf020b0830a3de85ea8ee6c670c58345b18c1cea686c5fb1794720e396a5b17c3920e5945d7cddf3618d862a8655f377d1861e7cd42830918281118c43e118a05d288cb022886c5b23b8999882cdf6380a209990e64247b6c57093831db14cb6e2dc8b7a6286c4f372859d9afcae69af6a4f27faa4db12c4aa12780aa10b6c47438a2ea7038bc60ed5083300888603a908220259ef3be8efe67b6c431ebaa4975dcae6322a37a75d8f31b0fd21eb0ee21eafb6c3701c8c2a0f76c331a1a3ae1c86c2f04e84c1b0aca3628a82a9941cfd6941519b25289564668e3e4029035b09c30a0b087720cc6c233e190126c763d32e6a80a8f48fd9abbcafaabb4d1f34784cdb00d1ca8b3ac01b07cdb23e19bd93b8ceee7378ee17fdc652329861200ca9e50ffc0a214a83fd7b5dfba7fd844e7df5e6b7b586328005da7769853679a487331b8871b06cf021a76c1734784c5b04cdae3916c0f2e98b729756c0b2e68f863f65f737dca1ea18da021b01c24e0a6667f28a8a323bb63eb1d9a67d38dcefe1b9a3e929eca0620689462528e3601a88c5259ca7a25991f9b00c9760f08a8233c6bff2b08345afecdbaaf1669f408a69d329c01e0068ca61336bf7181860a00a8be210b67172b9a715331c2da1ad4cb73318cb68d26bf3409a2f1afbcb76aee52ab3b08afe4aa69f326aa9f1a50c386a5052071ea9205477cad24776abb284aab99b3cad69b368bf0c5a8bd051cd2205163f7998a3f5864ca2a86452974099295a1cc61aa1c64ff268a4fd9f3c2ca9f364b3406a4b197ecbaa97e489b2b58899aa7cf0a407aa9d9a7c7aa4818db69a78f963938d568e64e1735e8e15349c8e63496beb3ae9cb9af9cafe40a8eba8db6be33908e36253486332d886222f6bdf35eabc5af6c4de3ea6bd73dc8fa9183ca3628c860daf4cdc6af16697406a41148cc6e248c5207408a6953a3cafe8ce4e7339c8e8e4816bcf00b80361fe81d22634e873a1a4c5265c9fe2656a0727faa0523acd3e245414b23a8149998ca2e998666736ca665383cc8a3836bcb2dd9d55af1c1beaf0c9f62388991aefca3628c8615aeecf76aedcd363ea6667238a665198c40619886ad8f5cbb28f56a3f20a8a5999ac8e299a466339a8662a8f8f31aecc4b216ca0a5aebc7a21ea95e1aeac8e227ba5e1ae9c57e1656ba33c887a2401665723889f29956b9f280a655ae6c86a4626b97217a8e18e4cb9e8e46b9336192994fdcc8a4fd6b8fad992d1981e6062926b8b6f589be6186b8747b90b6a076b8335e8599a96cdc606f859d892e24a0cc63bf2dcaa593cdcae62db8e8a8ef8f353abcf86404a80a3abab7f8d0a309adecf7a91168ab47391a62246433323a431a27ce6aa27644b3e19012ad1a44a3fe68a3a28a8a9addc26a2926b7326d896d25cc14e25c52533e19251adbe21a06062ab8cd8a662bea2a93c5cf163ff6b6b20a8a65ad9e3ae1cb6b632829a85ad7c25202182a9ad6c6de1c196591c9c08a1c96b573bfa37dad4c4a61268cc20f8645f322a45d936ca5a936a335911cefa9116b4f02183d125cc22e090818a2678971ad2d01236d8d5a2838e4d265c85e26540bf03d82da02f6b474048f868fe68e306f8dba462489321289a22244363a3883618fac2c21e1a3e9acfe21e9c14363acf836255750a30be90a29076b43030a41dacfc3720d6ab3d4a8caf61ba8efe4a86abb2af8a9e335aab9acfc36261a622f27da22d6b3ce6a2985aaf60c9a670e2966d696cbde3595a5369489e226c9a65694da5226f9a596a9daa627889b26b35aa76ab89be6a96b3b1e8aa49997d22a47a8bbe290899e9976243343a241acdc7a21fa6b3334aa2ee13a84f68236b2f20a8949acaca0a2058949ac9c0fa08b43cb0418cd60f2a701ac8d2c248aa379ac7c23a09081a2029c0a600f6b1b17983e61ae65b72bba5b5ac5ca0e0906b133229561ac3c04e0eb65bb96e8949973c92e9736b0b4829275ac1ca0e2536b033b688262996aff2838239abec8e227d8951abdc84a2236af30418241abbc8224ada7c29fa8091971c9a297163c78c6aad51edc4063c887b61af504f2e0a3c50dfc8162be904e03d88c10d8c36e0df836255c66c32b9a6c1956ca769566adb2848e559bfd6fe97196c93d1cc8a2bb91fe3d18a828df64cf269a4cd3cdc6f63cd5a0fab6a6fe6836aeb34a8e4d92bcf2692b4c3330c8831494d0124946ae73bfa771ab8d426ab7dd62a6a6adb186a6fe3a29ae98f9e3e61584f373238f35965cc8a90b504f1fe904d3d1d1fe4698f46965888dab5cf221ed9009ab4cc8a3886acf3c887b69a76acb29e91f9243c8022436ac73bf86de3ce6ac33078cdda6fc8daa6f6abf2e2aa1da86cf762e2aa1922bc9fe22b6abb04188cdaadca7a8d46a4336caa41aacc24225f822d4b1d2c68c46aaf38f8241aaacbda2fc8ee1aa9cbda2f98cdda60cbe61fe8bee1ffa981aa8ccde12763e32b6a3e1aa7c7aa9a76a9b1af86ae3c68611)) (q (ReplayFast.packedGroup 6 0x1f5aada671ac0e96d85e1467c7a65e199da5e187a666f879e66d87ae6798a8e76292d28878f7ab3251432e988912a3d7861e987ae45099e5224c9a22128a262df880646c91f22a391be46791d222451435e187a666fa79e5e1879e1e9874e66d99e2450873666c679f5e187a657f57875e1a79e1e987ae1d3adb6579960e577a9c21e9954eb6dd7861e9838a5eb87ae1e9838a5f787a69e7838a1d391425ed57879e787a61eb874e1f98736b6eadc2b6d8aea2dd8f023dc906a4b292d24b5838a267a21e47f97b63e98faaafb8e6a34a97d23938e560a18c7690b97d696f97861b8ac0e137a0d5b70cb76579960e5538f7641a83064b4a3ae887872a1cb8faaaafabee34a84ea13784e657c9602791ac0e7f68a0e39586866f4848e8176dbf13a8325b6ed60a0e297d9a0de8365796db70e297dda0dc38a5ed679f1e787a6a0d43df9e783ddb6ce8f27cf6daf2b492c9b6acbba06da73e9ceada22d5831a2a88ac60dd8bde319ada7133859db68c1b69cf8592168831a9036d9f117a05d9a0c49a9a084a9b66cb9e8f569c30c18f7aa706d97267a799b64c9be35fa621b63e3fa3e292969746d8b1dd9141b61ccd239551433c091427626d831e2a3bd99ac1ce99a6cdb0998b86b366d7f10ea1399c1ceb29c16d7b2d78945b5dc01a0f863031e88f224078cb63ff514345082ba17aa30197ce5f220c8c263506d7346e8915ab9cd7eab2a5319c4e7129c96acba6baaca4b449732b68e7aab9489322480c225c65470b58f129516a6f1eeaa6d8b8e7ea26148738b8887103bcad620189a221280edabac39251b675328da75190fc17220f625b3c08f7a90fa06f4568979812cb9e8965ff335eaae93c3cf0e32b8f6549fc79a49f5fc719ba8897e0df8284da06e10d9ff17e0e04a7f184467e0604b10e845e8124007a59800598bce5698b8e51b5bc2ba48c6d6b1e987e9b4fd12e88d5d0b2e68a2aa3b8eba2978d4274287f6309808a2ad8f0e3c1ac062fda456b4f6d671e787e9904cbe23c986121ad63f32e68afe3aea3f16dfc7ae9cd9b7e9046d633b5ac09b57c7ae1fa42df00b803a0b7a9e1b56c7a21af4cb73c28b0232d8f65119e072119a041b55c42e12965871eb92060468b6296163b78ed8691b54cd723916d4f108a9263c7a35db52c3520d38ac62d8a72db51c422a48841e2f980162346d4300d803a0c7a661978c9fa9784f3f09f8f3d48ecafa8c8a33620892393cfcb863cf6d3f3418fd9b4ecc1e3898d65b11c626b22648324ba48189dcb663e1a275091c246b116d2bb4a81560599465b4dc90a28f96dd3b8cbea35c4a4f05a866eb4b8eee3b88a4e9fa6d3349d84ba4826257194a255b4bc66e261506728f80620918e5a18c9065b4ad4420569565b43e29229866172c08f1298564fb212a4f99b3ed0e9b36d2740c87e99fbc08e9fb6d230e0962db47d14a2d8a575b46c1b6a686d1793a8ac925cc84a23689722446d131eaaa4993ecd9693e6a13236aa11988e6226f568ff2b989b2b44a8fe47291d248692da2ef8b129496d132b98efa2c98b0e4b2649f39e8efa92767073e2a54133ccb929c14983a368d9648691ca8b38cf22605a3b09a8a45608c77eb26565f5979a3a6086d0f47691ca9716d0b06da47a9f092b608b5a3b0e29a39b41c18a0d36b772e1ab75b40c296abb6cff3b28e8d541d82259783825416cfb3c29085b3de3de8cd6cf32e68b658f3e3ce0c96cef1dfab7b4b4a3aeb266b2b18586790dfcb72269ab79093ecea2d78b4228289baaca824eb01816e0dfa3ddb3acb5e2d08a0a20681722526ce71df8d963de8979841c1fa8416ce32e588162516cdf1ef81ce4028b5a2d8899a2b083558f8ce8a8f8696b742a96a3d86acf408aacdb36ce8a1bea3e1856e28a343a159ac3ca1a72e8a1d4fcc61e86b53eb4fa93f1696c4ea7e5543f2f39a59508cc16ac353f350893f23a4943db35c93635b6cd3b0582863fe6ccf06ea8d1921ce7a91ba4864136ccbaed97cdb31c38253c6cc30d69911b2fc93605f6353644835a57f489b20188992a0d1ca8b3a3522a08fe1b2ecefa75d6cb73c486b5aedcb92aed552f763a72551bd46e54b6cb31dfac96456a66db2bec3e8de6cab2b889caaaf94af475a80151bd4ae51b6ca798fac3bb0e92d152bc38a52b6ca31e687e9b27cf7a1dda9c317aa9c27626c9b0c1a9f5b25cf76a7d6c933dda245b03e14a1f9a12d958cf729586b7b36588daa33a901a98db1e2d89149a56ce6a19e40bb02e84259c5cefe9c552c73dd92c5a43cf7617a92c5988ec024865d637589d89355cd562fd658f0b5834985ec77eade54d3269a802b0392191fbc7ee98851933c2900524fea62299a33624f8afa963483f309883d229c8a620c480f28f880e4648e990ddcf5a10a80b62b241af06b8376534a95a52754d30d7836654741af06ba90e85e94d106bc1ae5d76c8f009801a0426c8b39683b5b21cc16190805e0eb6c8330183adb11c686b116c7f10e83adb1ecb620d567231e9a721) (ReplayFast.packedGroup 6 0x5078a262cb9d968cc9c971cd93ed4dbd4323dd8b8e4d383824bf835a4f2936eb109436939ab3e4b442af4e883061fd87fe2fb80360ab8a0e50c84ce3dd8b927258b964dbac42251943634aa4e67638fa9725d3a250c8b924d380222fc803a2f6829e5078ede39ea3c209a91ee7c09f2242d84da0c9536f1d3933aa9294354cec7761df93feb4693e14cddc967d58aa2504a73a93f93e14c7ca8e134933e4dba0024c782ae2de8ae60d9838a4c6933ab1d89a64d78f7a3be92ca7b487764c8ad1a4ca531f2de8ae60e2935a3dd931e4ceaa52acf921d4c7c3664c6935a2de8ae61fd80222fb8bf200d8bda28384ce80d9292487a8da4cda7024c783da82c8ede4d08e7a91da0164caad1a1e793221fa8e2a14c60b3008803a26e9cba19c829980dc7f61ffa21e3eaa38a34aa29e4d060034dba0020e292e5800c3924db53bfb1d93bd7d5cafa725cb9a1fd802200e8a5a725a3214dbd36e2dc8b764e3a3a24ed536f4c38a8e4cf936e0e792e97b0cefa7b4536f4c3802200e803600b936e3bd8efe3be91a24ee87a24088ffe2d8914a4e4536f4c387f67d5938a9c0936e1c2a0364dca94e2848ae61fd802200e87fa00d802e7b0ad1a9cea0024688aa24ee877622f8c7691160374c387f67d5938a9c0936e1c28a122b987faa53a0024ee9ed285e877e2698c764e388be0ab8afa4eda49e4e5600328487f61ff87fa40887ae9cca736b5288c222f821e31d894a9af89a64e35f577d593ba4088372b5793697d5c9b22128ae6008803a00d802e3de83727d592ca4da93721ddad1a4685f573be8f7a7b48d962c3a3957d2cf7a1dd92c97b4cae63deaa217b0cf7a3dd93bab1d93b57afc3ea169a0257a9dbb6a1453e739e92f514fc53e0e593e579ac2d61ed52a30ae92a1725ced60a65c673dd8ba6236a711034c0d24c75c4f1d5a9f5503dc6614f53e70e1934d4f5cae62dd93cfb0f8bbd4f0c26a92153bf3e1ad414bdcfa6887a469034c0d203393cd134c4d2a4284d24bd83924c352f70e784d313492f64d794360e293b94bdca8e4bd930e4e893024e4c3724da52f72a392f68719303407ad5d4bdca8e0e2934e407835ab5793c94bbe0027b4862618b9e692a3dc4e14f44d371384d214fdc9650344d380d9ea670f853e1348fde4cf80222fb803a2f98a8e37293be4bd92ee4ba93020b593922ee89be35fa9862c0946e0a78a1e09a9f554efc02200e803600b9f4a7b08bbab4682d6a3493e6a61818a26f8d7e98893d52a3c02200e803600b9ebeb498a8e4ef879a4f0603714f9ea670f84d21dd8f022ba8f7a4cfadc29e5a03640c838a4daa0574f787e980dc38a4eb5ea770f84d23f78bee00d8be64bf93ca4f893de06d87ea1339032b13453f1348fde2fb8be64b9932214f8dca871923340cad6914fd3222fb803670f931a4f781b6b69451fa5e9319134cfde4cf8bee2f985123658dde48c934e8718bba147818a13482d64e4a9862c093424cd89b298844d3365877e2fc803a185932a3c0ace64b6910212c8bee00d8512134856614fa0b1147cbee00d85121348bf200e8be600ba8d2185932a10b9ea6147a0b280d853f1a1a0cd147c53e147a055871dc3e4c652333f78be62fb8512377933e48ca1c6a06dc3e4f261c70dc9f4b0e2936948ccd961df9f4a48c82baa065f4b2ee802200e82d61e7a986871829e0bb9f4948ce81a3c0ace64b5913648c8f02b3992d28eb877e3deadc6b2693a1b71cf02b3992de48a877e3de87f61fe8aeab70838aa3692ca4db938a2678b0233688bda06e81a4ff5ec30e291a17afc38a4ba5ea77af9ec21a19ea5464d01e4646dc3b7093a22e48b86b716dc32ddadc1b74cb623f66dcf097a9598e8e93e8e85c4f7139c65176c6d617687e1a2ac75ab725c4f713a8a9b70cb7a2dbadc1a2ac3964c366cf2018ade9b3a5c60baa8a997dc2ba97d9d89b72cf7a35f8fe9b71c7f650ca8ee5076dc31fd802200e803600ba9baa3b93b5894c7ba894411b3c2901a0466c3717a87528615c4f0e89c4da78ceca0a669872bf8f12a7860037b4a986188862a800541b125ac354e4cf124e4533f4cf94194e4cbba0b5a9e14cfd33e0e29391919cae29196dbb05cadb703f8241b5ccb5e0d26ccb2e6a3211c6e0ca1c6a18db0ec08619a83d1a70c652a79679f35eaa0194eec3a76264d74b4a21eaee622740a87367425fe70e7946d48dc84a2139235782cba62369172b5c5cab78a9dda1359e095e1e4e639ea5394f7ca8e1e99fe64f7944e0e4954d4f7c39e0e2948d46cc39e523519f0e4944d445cd429358e452a3c79e1e987ae1d397862a399b6679919e44599de46c99bd4f6c66aa599bd2733832272a51b340c8f7a76292d28eba21e5f38b920c1a46e3ea872e39a84de13984ea350a5be7919bd27f6511746787ae1e9978667999be3dea79e1e799b60ae93da4f78a8e1d38af61baa52691192d24b5a3ae88791fe44da226b0697ce39d8e6e3138b920c18faa1cb8d2a33e906e44587e631d86ea37881e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0812e7239b3d0cde28a2ee833620687a6b05ac2e130831a2d98aae0d1481b9dd813a1f384c200b81ca23443370cd800610ca28a00684c213387a62f48bde3438956254881a8a480761fa9bb63908ce50cdc00610ca28a2ee812e015800a1308d1e2f48bde34687a6b688176020806a01f89463cc8b560cd87ea6ed8e422288ce10cdc7a60cd85a13cccbba2d98aae0d24e07001843218689ae38192ee1d18fc23cc50932e787453ccc61a38187ea4f787a6b0b82867cd9b3d04ec01a00d813a2344e0738184c213387a62faa7761844e07009801a00c8036491860526bc3d60f48bd28b6421bb0b84c20c6834d001d092725a776766813ab0b81ca1f38006127807212940077259d9a062ac2e07381b604e8d1e9dd81ca1f384ce2f48bde2fa8d0e424a28a6d9800608687ea31d94fe3819ff6184861612689dea7e865a0b5ad1e8be806a01d8e421af89522998ef69ba8f3226b98b26288e7a62b49af5fb89aeb14a9dea00921e887839e52faa1e5264f333cc89aea779f5a87382ee5fb4f3362c98a662b98b62dd8f724bd4e078a29c96766ac2e07381b604e8d1e9dd81ca1f384ce2f48bea34390922f79b6600194fe31d818a08687ea1ab87460f1a9fa3819e9a1268e6a4818e4201aa5523cc96ba62b98b660e994a6044f335fb89ae2dc8f3126bd4b262f815a26b9ddd3cce9de2baa802487922288791fe3ccabca8c498553ccd8fe6928f315fbd57e55c955ab2a956153fc7ea9dda5463d386161d18e070f18679086c7ea9dd87460f1849e086a5463d3ab29086c7460f1849e31d849a01d806aa7e87ea7a69206390abe2381865a1ab94fe08696bb5ae964e5b696ea5b896765bc8776a3f55070e0838a54954ff0e0838a9d2951654f994a54d4e079dd867a185a2fa2998e060e0946e0e2951654e93c254d4e0708689d35b88392519421b086ad2a777421ba8c947227496c5001e7761cd9f2a18487ea40a8fca3f0902e3d2821a277800651495520e4962d001e2d2287807273580065fe8d3a5fb400700194fd277c49a127810233740078b480729fb8a1e1299cd628689de00182ea76d49df2778e0609a99f953fda060e494fd086d2ee8b4808e01ca7ee28784a6286821a6b4a0026278266768a88676d8e06541a75a6b14e073818dea7c75db700182f67ce589f62798a262998ae52998aa271a5656b4ca1a4bb9ad276d82720998d3a6345db776889062429f51768ddba770862676d5ad32869f56768a81226b89de6b45da37688005086dcd67d5ad2a78e821a79e6003593956659da75a5bc5f5751694427b4d4829d694557b1d5320e294b57aacaae2d95e9b0f1a9faaa85e37396880d77fc07eaf85dfb26baa11777de3677784f279e5093766ac2e06d9091768c21207e9e35766dc962ee834e2d08b562d8831a87c85a21305093424910b44283820e79799424d0925124a1f2548a1e206c81a2555c974f787a61f9ac2e0a19c96737a08614d9ea9737c52e14a9ec5725e05e7ae855285f5c8f72384f213e9df278f85527685c8f723a05285b85527ad5c8f13b9dfa14b9e7d6cfdb3e7e4852e8075b3f7de9fd21549e996c9c23a6c9822d5d7e08213e9dfd071cc5a346857a1eb8dda3779b2200680360c681c638ca7ce0d14f4b0b5aa99228cce63d288a1566c362566975e55183a25dc559b6cf9599504c76695853d7371acdd4f4cad28794917245943147ccefe0ae91f14cec7f6008803a0a6aaaa29852f34868bbd479d1e695ea47d034c0d24bc42af4ce82ae50053cf4b983864ba53bf1728e192a0cb72236a8ce2a08fe24868a722ef536f2dc88da3dca5a14cfcd7e3c08fe14cec2ae4de82ae0e2932d324cc9290753230e293192cbc7f6008803a2bf8b968c8a9e22e59cdd134c38a4c842af13482ae50b93b20e293550b9c9be4f342af2cb82e64cf8a8e0ab93ae4ce93b626f93d54cec9be2b9933a4868bbe6f58b6a2c393964c793baa6b884a7d593894cee2ce4a693bab1da94d2cbd33e2a382e62b98b7a2cb89be2ef921a8b3929a4ce838a4d7ac760d993194ced33e0b98b2e26f933a0e293594cecb7a2b993cd4cdc38a4d7531f2ed93bd4a6cf7a9554b2f0ab82e60e29351245ce7a50742e74e88bee0ab942a2a384d24cf8be64d389162cb8dca50d8f7a3be8d7e95592d60b99f56507acda72542e746991fe2bd933e2e9aaa6a25a88e5049c8e9078f4221282e647d49174cf8a8e0ab89164d393a20c184d250c8f764f0941e2e5a96e50c87f61ff8bee2f6929a35989454a6cb9250a899e282aaa6a2594124a6814e08a8936aed8d364b09d9a42c82ea0c9529b2128af61fd87fe2558d2a3ea92ae4b092ba4af91ca46b91fe49ba41e90b929a03080da4ff8d864f4a62a4f849174d393a20c1942a50588da26a8b8e4c794362cb943234ca7264b091c605989154c7cba63deaae52cbd3a2b1da9710abca8e134933e2e9931e4e8934e0c1835a0e093ca4bf82ae50588da2e3936eb1d94363de8efa4ce9336) (ReplayFast.packedGroup 6 0x6ff88c2220821653840e7079822203888826ff40a36f783b60fd80a203943b714a80e50a3c5120fe83f631480a2702858e6d842837008c4e92f9c0e0289b12039c0a66d8400f010805e6fe80664359096432a2ea438800210e80e60039c120809be60a39b760bb83220a0428f01b8672b0a400f0f98aaa2ab828e6dd83b61ae9be61a1ac4600384020fd8c521449c0a70587e64a143b728c8a3619586110a3c2ee0c88a3e0a3420328c8a361968611039c0420179bfa01990da41f843a0ed9b11017d0da41f805e6cd8202437920e10e8a2a039843e6c4a8de22aa51a700a5ca24a8c4e7049c063cb8c9a3809bdd10fc05a10e83b7026a105080c0760229b126dd809a07e843d039c05e6cd805a10e9bfe03980760229b126dd809a080843d039dbfe6cd90de48390da41f8b4e28a8b360399c0231383b621da5ba20d43b73278e0a6f740e728aa8de20f9b1221d809a6cf405f437920e436907e10e8a2a02083b66ff805e700a8de20f9b1221d804e02682f603943b70208a2a920892e7008c3a20d8c4e70488763cb8ca1017ca2a0a29c060208c4e37f8c9e32688763cba5ca704404328a804228a805d000ca2a000805f3068c0e6fe9c060a29b3613b9bdd000c00243990ce2aa8aae0f986be1498a2a010ca36b1f8042017829e6dd40032aa8aae0f986be1499bf61a3843a28a83b68ba90ca000a4be1009c022f0ac7e019804e6fea8de6c4400310e8a2a000809ab1fac826c48c1a700a8de6fe4527186861e1839be50eddbf61a3843a0ed85260fe43b76fd868e10e8bc673f9be60ed800e7335cff2aa8aae0f986beaef5cfb28d8615733c3f6149c5266f740a701a8a2e28d81260295ccb2a4aa6910fc43e01386360bca95eb1f5cc3137816a76b5cbfacca2ee136a0c972aeb3284f5ca772984ee13d84da7e95ca77289de21359e15728c4de13c9dcd6efc4ee13d9bbd4fcc63a4fc4c2f30ba67d725cbce2f48dcd074c02e00d81d1723cad68ea49037989e662409e5d1f0e24e1f05b3f08080e1547d3e25a9951e0e098694f8e942b1795720e994414dce9d278c527f72a927e7ee84da7e7527f13b84e28234a7f2dd8ae69bba535134d3e21349371259ca7e259508349fa69d014c0524205ad31dcac696b1e3a29125a4b2e29df968ecb92af559fb282adb9419cc1241940ef2df80ed627c77689657ef408a5855d7c7aeb5256bb2b79a3954ecf22b3454ff1b4a71552fc0f6a934a0728d8a05524cca6a705453340ad394f6cadeadd4ca71948ca5254c7fe25452f7a6082ad4aacb964aa527f87d82ad428e5aa0ab4f4f15ba2b22f7a61d381cad29974cf72bc90a1338cada98148eb2e288e9281caaea714953af382ad241cb8299348a319aa2c11fbcc5e124927ea4e47db28190328af470301a812e1f646977f1ad0d168c7c64f787d1120c58a1a5447f19682568a0447b5d4a26d115c4560e7838263a446f51b956e0e4970d119c46654c97220e098e1119c46651d839255d44670e79ec5118d8f65cd838a6be445b5f699e20e29609115d53a0e294bd0f3d50652943b30f394fa0ec94510f3c3ceb4897f50f3e80e0ecc39e0e29491071cb96a8f400700184320ec844207183360f384c2009801a04b9b250f3c7a6b68433706dac2d071c3b200184420cd81c61f9813a13084ce3438d1a16881ce1169f8205f83ce115846281484fa77c446311784f281d44577de9f8a13d9dc90f3c3ce115445b3908a19115c4567ee9ece7749fce0bb820a2419465115c446114dffa112c4f677643cf10d843a84f84fa78a41c711084321fa93de1e981c6a95ac2e130812e6cfac8e1189cbe5d7852a75443b30cd8e0600184321c09fc68a489ae1e9ada204e881a133804201c83ce3438d1a1148bde10c87ea115844a0ec44539aba7ed112d0224078ce10ecc4561fa8cf62f786521ab817e10ca2927f1895240c8e4233a88760ec845a112845273fa0767ba9df681a82eab4da079114c17e11d870ab4a9ca1112e0428119ee68168a3e66343b305f865210ca2927f183b2112846e11f8e5a120847a114a13684f9e2a850a132302890631487ed114c17e114870ab4a9ca50cdce0600183362d08b9e2e590928bf88a29dd813a206834e0d284ce0108ac60d08bd22f78bea343857e185846602380721159dfe254c45610c9fc63398ce221d8f2a116844a11b847e11e84837c38452732447f8518452753447b396847e114a13e11ea13111fdd4674e847b302880d11be1121149d2d112c4327f1844611293da75b9d5e7569cce28fa951116c46e116847681d9eea818a06a81e8c0a78d445b7449d0673e845a730446f8119ee680fa05a116cc1278d4457115845a120847a11d9d0d116c45673fa04211fa071115c456116844a1139d65116c45674c845a84e445711184561149d41119c67a3b78f4e110c4661109ed611184567f244672548466117846e81349537df9f7a11e9f85110c436110ad7d228c00610c93de1e987e6a95ac2e1308286)) (q (ReplayFast.packedGroup 6 0x6d8c80eb01a7196cfcefe75d4cc71ab8c6633154ef3c882d61af94dfb4784820d454db53794ee536ad8a5124c4b2f88c49331c4221098f223315b3727aa6c54b1c3064b15b139dd82d60d48f4a904a2b1680cf0a3ff59f30b58f228d3591b3c284023ff552f54b9d89642c6d291c55cf09f8a49538d90a6439c365d254af8ebac914a1e21eaed520fb258d3645592ae3eb51532e5a5ed443c98a2638d7a062a24a25e50e700583c69a042332d78b4205c89f606e894a01d8231438cafa03f8a12a1550d7a0d99bd433c8e291450cb041a325317e30e31750977299fce82684e278e507749fa82672a4eef7959fea138a0b938cc6c6b0d4dff18786268084dfba7f84c5372c6ea1a0868657aa88259b4ca35c983866394c9f8869279326cc9a327a1261879fd5327c63a1899fb5326e1467ee862e8444c5f2c08f0a406a4a1314db823504c43b17838a5474c3b55c89d655d4c2f61798a60e89565306cb9e2524c0f0ab8dd29e88dc9301cc3605a4c039b888b62b48ade5c94bc70d697212f0cf923e5a31a9ed4b3745295a928cc35a64c48ab22a95ad25fc38a0d6996924bce7ea2c492b97a80169e948a71b285ea220488b2298889242c01695b48bb0d688ab0d9835e51c48a70d6836658b488b563838a64648870e094d5220c76e0faa3b520fe0061889fe920dc9d652ba725203c01a94b47df0d6ac4264f47270e095151c5c7fa0ab90a20748db2266468f0d69681183c37a52545e31dc830ab2545cf63986f65e6458f1e8858740787e915dc3725d5456f0e79499149c3725d644930dc9775122d0229ca443f0da94b1100cf861d143ff0dc977d0fec6fa09c8e8a7d043f717a86d286142a71b4a1950a3cc26308a3210a2c35a65c42830d995b9091c39251f421706e975d083cabe40141ff585838a67c41f70e8955907cc7d656640eb09c9571029cb920c1a3ce91b40a30e2967d026c2d606d8355017c576b0b405315bac2d012cc26229404715e8285003cc6616140030009b96003a9660009b960179c120119bfa7008a2a2aa8a926fb8f623cb804a026866a6dd8a3e0bb9715012c0026e59bde0149b3630d8049026c0026e5800e01c83e1017ca3228a8aaa2a48c3e19b8eee3ba8fc23d940530039bde0299b6201781f2014405f0009b960038072b4b9c120119bfa7008a2a2aa8a920109b766fb8f6228f863e3cb9a01014c0026e5800e01cad2e7049c020119bfa3008a2a186866a1949bee6dd9be63cb8a3e0188e5a51b880e08a887e6ff404770080026e5800e01c9bde28a8aaa2ab8a928a88c4222a9bfe01480a68b483dab4b9b62194848a0419c123d881f6011405328a80026e5a2a200388aa6ff8c4270080726f78aaa2ab8a926cd820e8da83dab4b865212281067048f62011dbee6f986ba6f38f2e1a19509003dbee6c480026e5809a6dd82f20119c0203a800e6cd807e028805eb4b961e18f9c11003c0ea0009b968da9bde6c481fe03a804670080026e5809a6dd82f22a484762a99bfa2328052221890a5879c0618f800e70440eb0119c026c480026e5809a6dd82f22a49bde28a8aa62aa866e7048f623cb971628f9bfa969a2a202888ce6cd892a012c4f670140476c480026e5809a6dd82f26f7847628a804a6cd804612395d203a866e7048a3e8a49bf903ac0028d89b95026ca2a28d808619a82a5011dbce02680466f781fe11d82f2037907603a81da6f9862209141db28c8a3618440eb6f784760009b9618686520919be5012c0026e58c2a6c49bde11d807e6f483e205a848e18686526dd9bce6f9804a0bc8246026868641d914603785ce1c340e701c848a0f440a328a8aa62a488ca233892e969406731383fd000c0026fb405f28a81d9000dbde0399bde1f7845e28a8aa62a480666c482f6084805e13c9c060a280026fe9c022328886573405f6c49bde11783ba12a80a2000c0026f38c5e013805e28a828a3079bfa30683ae43590da454907e1c580ea3ca88762208cde38e9bfd019dbde0009bce0299b6207c8b562ab834628b80aa01a87de117805e28c8a2a13c9c060a29bfa0198c1a0eb90da433905e443828220288fa0a38c5e1248c1e08584262fd88ba1448d026ff85e237e9c090a3c28e0edc06a2a98a92044810a08a88bd0a3c28e041817d0a3c06a28a8a360a79b760bb959e55883665b1428328a828a6fe806a21d8216700887e6ff822ab2f421702a849204441db21d88862229bfa9739bfd039c4ee6cd40a313c9c05017ca3218686361879b76aa29be5010c07ab0a400f3f38c2d000c3e6000861a2818525000c43a28a8042436907e0008c1a3038c163019bfa7019c12700828aa379b366c4805a02681fa03880de21d82f21c99b75000c0021a19be628c867e73e40030039b36010805e6fe8066436907e43290e2000843a0f983ba0a0828e0289b120269c0e0fd8c5270280e66d8852a6f740e76c49bfa0399bde6c48b561268216076897e38c8dd6452821253642176c49bfa2a98a92) (ReplayFast.packedGroup 6 0x5f584d2b6286fa5eca70a72aa2fe3d29b120c6840e00f807e7e1ddfe7ee5e7716c8d82733984e1be9bf672aa1427ee9d9b725a2d1733c4b27665a0b40a87e640b8fc21cd9a0a733821a553955a7439575766c77e8245ccf9dd9cce55e86d21bd95565529cff1018f49733d57a5569cce0ac82d69ad9555733d5760d4a73a06281ce510956a17589ea35fa62284dab0e55b5a0b3f1902a1f9902e3f09a0a5565a130ef85ca7ee5a0b0de954567bd7561dd86d20fd9d2672c59eb5d299b31bd83be17290767ee58033de9802456a5290decf7a0c2878260091668eb922a4b4aa163f98fea63c8a7235e8d8235fa7fa5f598c662b837aaf194b9600c72e1ca85e679d57ff1cd81ea41681ea1cd88895f8dcfe76657af16ca09d554cb6675bac55490ea768ce41ff7bb82ee82341eb07f97ae1cdac7607a95521e99cce490838a682524307f97ae0c18736b1d81ea55487a673393de1e799ee5f9ac761cd92415ebc73607fac7607a95521e99cce4f784b21e787e61d398025ff97e23de8af61baac0e911a0d616c8c76a95828639197f9554d7ae07aac7607f873666c955258f963658b8f7a3be8b7a2b999ea58487ea1dd9d8a40b92ca4b7963248aa79167aed1a9e359b35eb81eab1d81fe1cd99b260099eab4683b167ac7365ff97e21fa87761ba994a40b8fc684ba1c238097f966cd7ae9dd81eab1d81fe1cd83b2684838ab46adaa9cf81b64fb9a0a67a87ea0c688d21dd86ea3f1a7ae72c807e08b57af07aac7607f87367339f860869fa25eb838a66c5fa312c877e82485b27e8838a7e297f97e8da067e2d02e1fa5f871cd81fe07aac766849ccf554963e5779f7e58d5a1360092430e29a1107ac73688982a240a81ea73380061fa87a61e79f5a7a692420b4a681733c1ea1cda2260a8ac7607f9f824f7879e12c9cc658f84b20a89cce731dcc60ba82ee7465cc773182f67bd5ccf5549612729c3060cecf025f941eb1cda2260a8902a0ce800602a87ea1e9879e07a84c50cec1fe40a8bba1cd87ea7d593de12c80027e1a3fe0ce8fd23ee8fce998a0a62ee9cce729806a93a5f871cd902a88982a27d587ea4f781fe12ca0d67eca0a67c184ee13c83b216c82ee788a1028bd963201a8d5a060509772990957e0d02a1fa5f7f0c19f7b3be97e57dcc3065f95f5b130ac2e05083455f9cf7a12c877eae3a66d07fc73607f97e57d5c072a5989863505f538a289557cecb9a8daa2e2b324d5f3578a557cdcb9a2995f0313da0897bedefa7bda0d218ca0a97bedefa7c0862282d5efb18f86267bc5eeb26b9d7e7a65ee772fa2c67b29caa787863e7b6defe7b5deee13d9dad787e0a278784f683f5dbf12b9caa1889e4e1379e2576cddb213684ea7c65db376c84de76f5ecb8b49db68b25ec772fa2c67be5e9b13184c279ecbd2b5d5cbf74b8ca60f85cab72f9ca941de8268b589ae41d5e7772784de798e19a870862687b507772f9075797cd5aac14d5f3538d5e8d58e65780c4d6137a019774c4d613b9e21696dfda82984e2791508f3408e2642350974259dd213e9a59774ddd21399e01766dd9a7ef5e3784fa70a13ea3ee1305dff9c29df977addea1369fad250c01e095894177cdbc21379b99199c66677c5dfb7e784de7fe5df76f784de7b65df3aa28252398a8222e68fd9701c4d69c284f218e9c0683f5c771cd8fd22e69c1f75b92ed6ccddf27079b31716c4f2a3c999b666adb120fdf3620f9ee1709c4f2793861e7995c1f70784f2716861e71d5c1f709861e7075df36d29df26f084f66e85df318784fa7165ddf4bb82a22038b9a4268d1e3f65dcf3e2a4b63475dcb33684a9770c7925ed5dbb76e9dc27c3862a8445dc318d861e7c25dbb7eea8f67b35db700c801e05d5dab7749e2a187863a18d9e26790866676c5d9b85384e68245d6f006a8396e9c6266e95d4777b9fda1369fb1112dfba7fe9d461125c2313d9c216f9c1da6f95bff12b84d66ff5d477ee9ffe7fe84de7515d671149fb9756c4f67fe5b7318e863e7b39b7276aa15a1369ec9002c6367c884ee13c84d67709f6a0029f01190df721909d4f18e863e7b85d47a1f9f9d190df46190a005750c612aa68bea10184c574bcbd22f5a4b61335d1312c877e7be5d0f12c877ea175d0730a8169727dc9e84b4eb73a88eb6334ac1173fdcfa80284d68365cfb1379fa173acc3e8b45ccf006a21a2619ca5700e28a13184c29de8142700519746584c172ce12e87084f27fb5c0b1df87825d357a35ff984e5e885c670289ae3265c9f85586268455c373de830a1e0aa1679d92d212bab65705e87283584d613784da801a1e29ea9e71704e3feb2d5c0fa1da0a9702c6f2171a86d2d2c60a1818bea00c84cd2cccb322d28fd9701c3ba83286361879bde1999f99700ca2a2d95bff6fd86367bb9bfb1399f196fde6868235bef7ee9b9e7b39ba2a3d9be711f8b656f7defe7bb84f27b25bcf7c39f3e1379ef56e5db9613c84f67275b9773a84ee72c5b77a1984f213b9e85))) (q (q (ReplayFast.packedGroup 6 0x3f2873605a82560de985663b98fa640958277ea28a086881a04e84ce3cc97520569fce7f2437b0de9b060e297410dec37a69e9afe5cb9dfa8a2821a206813a1338f325d49fce7f2838254f453b09f8b86990a3310dec37a0fdc38a5ce437b0e296924cda7760e28392520a47a0de860659a83f67f3876e7f2960d0decf4aa34acceb468052375970a5838d8612c97ad095d78265d41eb8449fde13ca18d05ac08a405873607a9921022d7fe3f1902a1f98fc205a808a09583669db42570de835a0d99681022c08a05a902e095a8b665a4257173808a05a8fb63f1902a1f98fc23f2873614ea75a3de8256a2c89de165a8ba64c459775f8406179859635ea5324b4912633795ae09986fa9c28645337d2d232aa3324b7922a2de8ae60e2a7fa8de95aa5689cba56749df66c9c6d095e8b29d68efa09548a3278a6bd095c8a21be86f656b95925618b7a75f84060959cbe12795aa31d827e27748a3337acda0e2993265988a20959d7d228c8a26434cdf5648cde2289585337dd7e101825672f849e56a8c763cf48a326b9a11173c08a05a8fc6405902a1f9902e3f0873617388a214e836666f9a6e1f9879216c9e2e8539c9e0c884fa13a9ec67ef48a333783660de9af622899dd337c30641d8cde228c77e74385b2360828685445cf22c85ce0c188a233890776459f7a65e4ce32289d0e337e91e64448a30d9837a6bd9d0e67745cf22c853a0d999be69baa4616c8d825f89d9a854453b64f81d70e29595039ea4664f408b05a8fc6405902a1f9902e3f08fca1cd85ce039853a08681d602288a205da5ea04a834d228e77642588a2337408b7f3808a337defa76c832276f41d7086a77618186128bf82d63d2a4126c48bd62fc8c4a0c6835210381d64918cde9fb9eca7b980862869db1337d09605f806aaea8cde12a453b1f9a7763ed8fc640a902e3f08fca1cd853a18186123d2a9a22f58bf2101805207083d6805909601e80822998a1a4fe9bce0e286fa69c453b14e9fce02292ee8daa7ee2869db27689efa7d4a885286c27e099967d022dfce021806e02290963269b968a28212255951a544a88634e9e664fc9de114ecbba206853a42592ee010925d14ee7760f88bda14cc1c223440e79dd8532b46a73a06d86062a8a7d60a892ee14e9fca08b881a039859114ec07e8b48bda91e45339dd821a435853219f878a1819c9e79885b21379a7e1b4a0bd14cd0d6086a7762868ce28bf9b12b338b5e03e8dd614c853a41d909601e808229993fa09982f66f353fb5a28e8a59f50778da808601f9caa255863e0bd967676c96860598d3a7854ce31819a1a7f39caa1be9641286c9024fea479240ecce0aba479173c7e69dd816a3f1902a40b8fc23f287369d6830624085ce0868a1a33897e61df9cce12c9d0e3be97e2169a1ca783965e66b943a01f8f4a1039245338c21a3dea75a134a47a41da2fe6c4acce2d7944a80590960e28ce1512c0fa8da807e25582420e2899e57d960257c8d7e2a0507708699ba5979dfa5784ce301e808229996063a295f9286c7e6086830640a902e0e283922869d0e5134a1b53d9f7a55045cf240a75a9dd8a1a5978f4ab46a9a20148406173839253a9541286e75a9dd83922868f4ab46a9a20148406173838a287d44a1bd9479286c3922dea7761818a1ab6aa73a9cf81b62a88b5e9f582a230092ee8da8a1e2ef921e32a838a598a3325954a1f26789d6278a79a2519a25286ca1a8da88a2299950a51b83fa5154a1b32685d60e29455240c3069d6a7762409a3e181965e3be97e666d965a77e881a7f39fcaa1849039dd82d63d2835201489026bd9d0e677ad1a101858a07395366699ad605585d60ef8d7e7f4a2d678f49030b583529dd8f4a01483063be97e624084066769dfa57f49df3a28ce1240c2d60d4a7763d2805266185cf9c29caa41d9dfe7eb416b3f1902a1f9902e3f0873605a984663998e23be837a5dca77624082fe5f998025f38776607ad1a3d2a9a252c840601485d61739076256dbf67ee49038bf9572b62981d0dec30a1e0980105acfb63f1901640a87e640b8fc23f28736682816a24086fa27785260de977667b99ea2868a1e75f8406256a7d9287de765d34a1b0959eea75f9c0a72c42578a2a7da2a89cca0959d41277c9020a883fa5db837a6104903613837a5de416b7e89f868a2881a04e84ce3cc97527f39fca056984e52ead8a5e89d7e609415b04e84ce3468bde2f4881a8a2a77605680523d2800605a8c9a277839e11985ca536415b1be9fce9dd83522a88ac29f5ac5a0a88a1e4bb83fa6288a1a8da946e05689017f2ed1ab6a81b6ac95f879dd9f860e79fca1be9dfa72a937a526ad1a91e86067f3c07a01f92ed7f2d84e52ead8ab46982577ee7761bea70a72a9fae1759dfa8da88a201fa2d229983fa2f6a47a51b5fafa1b9fba1848bd68b45f8761298f2b6286fa597a70a72aa2feb46831a8a39f857e8c21a7e89e7779d984a63c84b21df86fa82f5fa39dd97b6) (ReplayFast.packedGroup 6 0x40b8d1a3918d223e385725598b7200295561cd955a0128b9a2a484c2a7f95826d7a801012d55a00295565ff85ea1cd8b4a15c9566280956a2368a12558884a31d899e40b956e01291e603b880618fa189309c00a15c902e3098c9f35484ce1cd97fe492801a2d283e27774c2715c8b7e0118a125588ae2267800a5558dfa5608f025598b727d295592dfc57240b8e4e6d9823a08f825704b825515cd02e2838d5a8a28e4ea1fa391112c98a6d98dba051898d011c73640b87ea017844a011813e3938e46283a966484822d112c38a5ff800a1cd8b4a40b9dde3f3844a1be86ce1bc98265e28cd215c444b40b87360e297fe0028b4a7778fce2a58a0e1fa805e07a8b7e17a8c261129fba0dc9e36b5a9759112c4f27a7844a0dc85364f79759309dffa327a13d2dfd02e1cd838a5ff800a2d29dde3f38a962838c262df9ffa327edb213ba3467994c277ee837278dad6a5d54b7f40b87360e297fe0028b4a7778fce2a58a0e3f48fba13c84f66ec9bae776a1f232783723918a065d54ab71b385ea865457339185721274a973939b66a1f82392a4c01a050880e732a4d9281c00a40b8336001a93a08bad6a22c49430e283725d248f72df9c8d20ec35a65946a33938c5a39546671fe8ce20ab46032c18871080cdba0ab8dad039c0e6a9199121df9975069cba6a6f41273afa68d002e38e40b9f8a1e68736049800a497813e06980faa5983e23958e462f38bd22808ddd069c13e08f822e280a2d22f38bd230a8dde391413f9ea90d69b6400b04f9f8a40b8736049879a1e797fe0028fd63f38fbe3568d52351aa56069a34619041a7a67823a1048a0238e82a2203ac5623d883a732a321002d7fe04f9f8a40b87361e6800a92e88b21308286b059dde6cc9c763918cd2700400b04f9f8a40b8736049879e425a93e00282a2203a346199ac56010807a2e692a6283a5d208f8e4e3308cb21fb81b21ae8ab689b400b425a93e0de97fe40b859600286361888fd23ee9f9a08086a211f8e5e126849e08a8cc232c8e4e2fd8d1689b9df26fb413f7e28736049879a3cc97fe04f823e08b8a0e8d181a60de800a16586227e6a282173c0320078181165dbde6ff83b5002e016002863e0edddf67b341a740b8736049813e08f8a0e08ba3462809f8a1e797fe1e68f323f58fce3ef83b638e92ee07686a211095c256f8d76250831e8fd413f7e2879e5ff879a3cc8736069859604f837a49f8fd63ef8d5a01aa34606092ee04a81320768b66a459bb904fc13ea2c4597069902e7e297fe1e68f321cdabe63c48f5e0a88a922a585ce1658379173cfd63ef8d5a104a21a095c06a06041a740b9f8a1e797fe1e68f321cd8fce0de909608a806a39587ee04fa8b23c4a692044802a0b6a2821ae413f1bd86fa661954a0d99585049df8a1e7879a04f8bfa4fe805e8e3902e5ff8126078802a75a80ae0b6829a09590960888e563938c5a0698dde3c48beaa1e42573f58fce3ef8d5a9438411049c12620385cd069d7fe7e2879e1e6813e2fe93fa017a38e40b84822818256425822206942571208fd63f38fbe3568d46423a50e11084126ee9b61069ce564258c5a9438dde42488e62f48bea33aa366b388ee904fdf8a4fe805e40b81a604f97fe354a7f24258c22309a04a49e864105ac88a416413f2808bb27e293fa017902e5ff813e05aa93e943909235688e20de8e4ea3a8d9e06ca4568fe9be676e9f9a70186227b841b309582a105ac13e40b97fe06981b22808bb27e293fa017879e42582423f58fce3ef8d5ab508602104aa8a4a9a44e49c8f2605a8e51104d096104927d04fd7fe7e293fa017813e087806e173d27e4258fd63f38fbe104d2ee00281da6dc85cd04fdf8a01793fa280902e5ff8412069879e007831e008824205c807a04f8fce190400b18e800904fcbb20dea7f23938c5a120a456281813e3f48597753a015104c02203e849a09086aa1a8841201e859650eddba0de9f9a701862277d53fb1e6879e8e3902e1cd93fa50e8a02512a2d2a0183e1512cc2a30da7f150ecbfa0f8a6da30a93fa3918e5608984a610384120789e7a37753fba09a3620f58e469fc8bce2f48ddd4cdca2ab3c46033c6860200f4e6755b976e0dc98cd2f8d9662acc35a5c3493f0e288bf0d995a9180c60239946c32f88f261b043b73f58fce3ef8d5a3548e2e389823a08fa34601a893e8b98182009812a04c81120ed9cca2d98ab222f525f8b583d2435c07208b507782984f2840415b5e083660564f4b7ec9e027f645973f38fbe1654f3f8d497cd3ccc8b2130ac2e08e822e009801a2848111338ca02263495ba7f902e1faad6a1e6895a337d84628cc68e64f495b25689df5cb99760d698ed256c95a5dc981e55c86ce6b4495b256a3b228c495b9d69659206c27eae1a331173ddea7f54597399a44d0deddfe2564257915a3d105ac7ee1ae413bb539ebd022c13a022901605a83660d6972d05ad8ee056c372560413b0228fb63f1901640a87e640b8fc2)) (q (ReplayFast.packedGroup 6 0x3498d762cd8b7e5e0851a0e29539462ecce0ab918954ecf224d0893e0b5ad5a462aae9146c7a2407991a0e28f221e8901e3ff8f963db919235e83062de93425c4a6468c08aa2a9d96c2b5685e6278a37a319921a489a316455926e350953a1cc8c761468e1d5e0d7825e8c38a57e57830e295c15d4cf7a3dd9af1570cb7a5c4971e3dea63e24f877e4b492de0b5879e8eb922a54e8c022ef839226f835251b81ba5bd553bb2d85e68914b373498d760e28b3637e4eaf2e7a3a23ab4b3757097520e2902254e8f221e88ffe2d895fa12ca0e61de8b355d4c38a5b7d5fa5c79f7e5c555c30e28f1740c8366b5995a93abe7063af9249349cd762df8d2637f8f163ab838a54455bf1ba85b2b0355130c18b7a57e96565c4876e24fac765c6916baee916ab254eaf0e28c022de95fa595971e5c4876e24fa6f63dea8ca4b283925b089be3ab946d3c5e7460e28f162de95fa5c495121cd971a3ddabba45a9629544d01e5444f170e295fa5c797123b4c76e3ace63e3deab79349d5c237f47c3ad18eb23b48f862eda3a23568b9e6b18f168c28aaa8e687c22398d262d9831a130551b54695bd59fcebead1562b1dbac99570cd76aba95c29d190220e2893e5d795fa1eb83369c355c39d1838a00295425c755bf0e2971d550c3060e28f0257eacb25c65513544951b0e296569d69629544c38a24f8daa5c7550bb46aae953dc79a7e254eb40caca1536c4026f6544b03b8441355cd4a35553fb139a1754fccd5a2e78a0e8e4a43e251527326682ad492d0264a58d41479cd9694d518b3c882d62eea7feb33914ab3a86032d58601416cd963e3c9beb004f5b0bfa2fd3ccc16e9094c934078f0a4648ffe3708dbe3e48c913c9d9fa91e4eaf8dd96f5397c3a26194dff0e2956e37ec3965a848bf22f956d36ac7ae6464d9f0e2971935dc0a26104d47073a7caa804b7f2df96dd346c00aaba4ceb0029fe5327c79e7e044833198482324e3163144c274068c2392c99192dfd8a20e29ab121ccdb61ef90011aac79e91e46a71a986aa21c4b1b8e58b1a9624b731e0adc92adcaf20368c912a4d29a236aac9286cdaaae64a072998b05262c2d60d1459706e84362808596261c23e01a8239256c4369eb823d248e9263d69189226df0e851863284446a336c866706e8a02264918a2d7abfd165c1ba00fa7cea66a78111dc5cea084413104804613c93f1104c61e189a869078c12e49e4183003a1967fa863a86e40477759fb613d9fe1003cdfe801862e87a400b0038736011800a5ff81824258d5a351924a3f58fbe49f84128c7847606ce832a0b41835ff800e1cd800a40b81b206081e2356a3464bb41e340b800a1cd81b206097fe003804680581e27e641b35ff800e1cd80460028fce3a59f9a06c837a1888595160d27e11dc4763264573a489b6e08b4183060860911dc61e1899de911ac2ae10d8bb206ead41060c6063e28032007a3fa06041b33f48fbaa4f873640b82a28d18a52a028a0e25186a223981b1078c6260de400f1cd8046002902e8da9d2600381e28d8a826b0ea5d2ab684750d0de8218c9e4d078c7368daa702003800a749804640b87ea11a801600680720218242ac5822e28084763518e3a49284a63509f361608b069b481e210b83424f78c6e0009b8a5ff84b2286955a09c984111dd7fe11d9db27b6447772a82ee15ca0ea0c895665588476201a8ee55b457372a862276f9e0511dd5561b4957911ac736003800a749804640b83e29b689862f38bd22f58bda30a8e463958c5228085723ab846a0a8847515cd02e3918dde40b87ea1e987365ff9caa256a8b21b486fa281955511dd7fe7be84da76f9db111ae8725ff400f1cd800a40b807e8b5a2d29ea8c2a3918e56974822a06080261fa800ead44067113852a2488065117c016009818110dc7fe19940ef11780eea4e846a852843681f446b10ead9d117e0067f684761119ceea4e9f9104fc0ee8019fda11d9ced03bc0ee75c845e75440ef11aa611012c7fa1ff898a0ab40472a4804615c800a40b87ea1cd8b4a04f805e01282a239197fe03b8cd2497902e2264a9315c800a40b8d46327444b1fe87fe0ab8a02112413f40b804615c800a1cd9d0a5ff80ef03b902e1fa805e2d28ab61b3813e6119a5e25681660a19e9a22c8a9266f4ab703b902e1fa805e6079a2e68f895a05986fa0a19e9a22c99b62a4dda676a413f40b8ab503bcb4a596968255c96e258b972617a816625686d222c9e49011c0461cd800a2d2857240b804a1fa805e03b813e4848e46506822d03bc73677797fd011d02e011804b0a1857a1fa404740b8fce39180ee1cd8fd23ee85728a2902e3f38a962848a92130a9fe002804a011ad6a281c36605a815a564a75a56540ef31d902e3f38a96284899e39a8736012804615c82a228187ea0178b722fa805603b4b7340b8c221cd82a20028b4a3ba8cd27f1889b20f97fd03bcb7a08b80c20d9893e568889a567404b0118c263518b7e28495622b8899e) (ReplayFast.packedGroup 6 0x762a52a98fa55694c95aa595874e57e96f635e82d6b468d452ace38ea7f951122fc38a1a8c37e69a9aea1a89ae20028dc11a8d8ce3498b7e6b9970e1cd82a267f82661be86a26bb9206397a742b3399b26b291d24b692991a8d0167d1437f0df984255b99222ac8d262df8c0252f981a0dc976e1a88d2622f8b7d52fd8d655b94be4088372637976e3be9fe65b0cd262dfacceb4698ba5f2877e8ef54bf3498b7e30088bf20d98d10dfcab202899222ac8d262df8b8a30083923dd946e66790225b7893e0e293425c596565c7a6ba22f877657e92ca0df899e27296f65b081ba52faa06a2f898600f56df0e296de0d9ad1a56a599f3009781648cab2300992255b98423498b7e66798d2675981a0dc976e1a8eabe2df92ae4b0a2ce48a9d8aa94839e63798ba1a8946d675c372b59976d667cd2620d8b7d648cab230099223498b7e66780a20e2965624f8f76aaf92ae455a2ce58a9d8a57e97ee5c759bb8878cf1667ed6624f59233498b7e028978320d838a5c44ab33498b7e633970e69a8ab267598ce5c399ba2ac902239783069d09ae66bb8efab4697812acd9ba6339ae65c3941e3498b7e2e28f9a3009ae240d8d329c992ae4ae91ca47f838251b8ab265999b29ff9a361baa42e90c992231d999e0f180fa12a59bb6339ae65c38d262df99ba0d69966b5999d768d9287aaf92ae8b392867629aed66ed70e2df8f9a6b88d329c992ae472838251b835a65999b268d86ea35ba1e166ced1ab33a8d26759aca062a9f166bc5b212ca089483cf764834ab32ac98cd669cc9eb1d9a366bba3b21cd99fd663c83a3c29b7d443c30a3de87824434dbf3c2a6263d98c5a8c544830b586be1208355349cd2623e8dbe69a592322d8efe683a771645c79e59757835f999d5349c8fa36f970e6459aee63383063499ae264890321f99ae63978efa5f999d65e0a741648c8fa36f8dc223e8dbe5c398ce0c199166bb8d266b887ea0d69966648879e3c09a35648d7e667593de5e0591723e8dbe5c38d266b898ce4a1d2861eb88394a1d0220d699665fb99d6086a70e67c9a35462c1ce0d44d2723e8dbe633970e4629a3634999166bb92063de9d8a5ff92d24a19ae9645d8ce645ac7620e591740798ce6ba8f76aed92ae455962aa6399d5349da365c39ae61ba8d266bb92063de8776762994a5ffac0e4b48e026baa21e2e48fa9349dae63bf86ea507835a659ac766ba8f76aed92ae4ae915647f962a0e0a37e675946e3499aa9462c8fa36f970e633918a1639aee3de835a65982d63279aeaaed92ae8b3a63e9d5518b23e8dbe5c398ce0c19ae64629aee3978efa0b597e69d5518b23e8dbe5c398ce3c8838251b835a65982d6462ad59383c9b638358a30c18b9245a5887b05a5ad600ecee98f57a355bad8a60652075c39aeeb629a353c9d8dea8598d5397d70e20e98cd370d46e5c383826334dbf2df8d7611b956e3998e5e370981a4818dbe6349396b1d87ae6368b7632d98d61ba8efe0e7946e9ff8f269af89e226f988662e9753b3aaa0d3c9d3963228f266214cb7b1d98da2dd93964078f0a9cb8cb65e84dc35d48dc15e8ecae62157533998dbe63492068e398da4e582d65d4a7fe452a73aa34acceb3a97ca06298ba6a99886361884a9a2a8d55d4d46e0e7956d481d20655b55d302287e9481dfe64818e5e39982d66378f7a36f98d24e5879e9cea8d2b33a47a0d297ca06298bab3a877e26fa4fa62152076378dbe634981a76283a2b6292d261997f28878736afb98d9370d8660e8956d36fd56e397956e37083725db82d636f98de3c890228d34dbf3708dbe636956e0dc976e2dd92066358efa7f9879e4e5ad1ab338f265f298ba2609885481cdc255b8f1f0dc976e37ec79eb494dc355b981a3998dc27f990221eb9782086a70e5f24dc36068dbe6368c226358efe1ba82ba2ba8f762dd93962e898dea54906a652839e4b292d64b7946e47f91361a783e63709796b5ba5b65f28d266214dc331daa9212798868a8887e21e9c6a46d4c234e5903237087ae3084dc340c981a2ba8f762dd98dea54906a3c092ca4b492d6267a21e44d87ea4f7ad6e3ea979634aad8536fccea55b4c0f0c5823200f451b3beacb1122c7d2b49446f0e28dfa1468d762df848a0e29752aba97124d0846e2deabd25bd89be3038c025c5893e2efa7fe06d8d2648881725b091a608b8c8aad04c0f4d087aa40791926468dbe3708c928c58c0e5748d4230a80ed11bc38a5c4846e5c748bf5c78f7a22f446f0d995aa2de8f1e595ad1a11b4f9340aaca13c7cf7a4d087763c0a8ca5b0846e349c7a63c9448b1468b7a2df8d260e290221ea8db64018abe99582ae3c78ef64818f92aa7aace5c59082355899e1228c76a7a998e9af4d271468d265d4c38a0d9950a56a4d273498d761468d1a5d4838a22f5783283abfa0ab978122fcc022de9342595971e9bd88be1dd83921e992ca51b899e5e0e47a54ec1b62614d271468b370e290320d9ad6a56a451b37f97a2))))) (q (ReplayFast.packedGroup 6 0x1f5a5be92995d65b188064f8ad1a57f85b6b4695fe3c4a4a60b596824099f5a35084b232f883282544730e196822e1965a19287d60e190065a090465b893e25968f021d6934e2ea902696f95d605985c2224847230cccce9298a12ab68e523c18d5236b4893575965a5a095fe1f184b20faad46086a02d11cd6e25b18806575934e4098bba28e81b62248ce23f68c3278c9c321daab6e7f0898601a8e3a74e84728574ce34098b623e283464a58aa22b18f55224c1b65b1a6e62ce8b420d182b22b0889233896f9411c3865a087d64118eae1ce50472e1965a411864b39a8ebe192962d411cb9e4d390261f5a3fa3e2929697493e1405cfeaa408d7a19996f9401c3863d9c3965cb4097025811d387d4fa540a75a545440b009842d02ec0ba1ae409702588820e183965cb95fe1d98eb25a0438f2e7a5dd025c096047c3860e59721025c38e02540dfaf19961025c7d65668e1e22087d60e18096b4693e1025cb8628987d60e596825cb965a0c187523dea75a2ea9d8a58b92d24b88ebe42a90f28eb91fa461872a1cb88d617685e617b84ae04885d2a6a86864f895d64d393464d28b8606d8f520538326097827a096867a0ee850e34e96e23cc809603c840a0479cf641e80dd3d4c22e89980fa9eb8f2793aac6531bcb9e8cb40bb2b28c6e02e4e1f1f58e1e4f84f1f75885d9387c8822e187d640f83860e5959a5ca97225cb96823c5965a3c4ad1a57f941216f8d824b492da887926e3fca72639a96e23508f5e31d8a9a2c08e1e19196c626d96f93c5e4d69644e871eca58d399e6ca2924e5f156ab1a1c84e270d99979220c8822ad4dff9eb8499370cf221ee9c8536fc7be36aa7760ab853136ac7be4f581ce2b18351367cfc64114d773c887ba02f4ca334ea42102fd00602f900931cd0064008ac6b1e4ab70e58ca1220c38e2ad901a220991a1f58c721ee959931cc8822ad8b860e18c7239a839658b965a5a0864b1b1827e19246c758b86c65964c730e184026f68db628e82a2406a5be0e5962e57f95d6367827e16d9f0d220c88207c47171ff8715309d01a3508cae32f922e8d2a541220cab6220901a1eeaa6e3098db20ab48832ad88822ad8ebe96c8d760a1ac1e0ab901a350a5be32f8e26adfa2ae195837a31c8396367d5d61b5965931cc26a1b686fe6f7998a12c997d220cd9e35d8f0a0e183965ca95fe59696824a283063dd8a9a2a888823b18eaa3d4a30a6f68daa2d8a34a0d1a92231c48834068d4296f922e575a3421b585e62204dab6f68b5a3db8f0a4068cd23d98a9a2e18a265a094720c1ab9e39491165be8a0e4ab8ba697596e1367d0a24f34d771f5811a5664d4737182ae8c64a778d2a5ad192c5ea485864a4488a7629cad3d349cb420d14c431f58c41346da5269b9a526959a5226d9a6133ac55a1a1872132dcbea3744ab70e581f20e197225a08ab65ca900e96ca4f657f85be0a1aa2d2adcf9a1a4c7d61d0464706ea22d177c9b62ad44bf31986bd0afc8da26a8b8e3608baa0c1a63e3de85dd09dc6461a487223df8f820af82c695682760fc84be3a14c230faa40690c46470c1875e17aa2368e0864648586921c882be0b18b123df8f8230583f212f8326016a4c502fcf86411409b0b5809a06d80beb3a923d2a4cf7a2ea8a912f8c1ce89843c3386926649a91ca887a2720f04b7f2e98efe1ba8c8a26da37e212928e4a891ca9f84b370288dfe0289a920e1970d2acd4ae4b4493f280aa3522fc16634e84b216c850643b90fa45591c6976962920ecae620d45df4b492da47e91d2aad44833c2a6490dfc1be8a2859d0d5cf02b6040a302898420df8356636883ab1d98de32797a21cd97f10d5c0a2633956e2ba98420df8d262df883a0d5981a30898d29fe8cb6486a6a6637435720e80a2633956e2ba98420df879e1208be2637ad260d544836338aea4e584826378f1e0d5c79e0b598ce3498b7e63489d634ca7fa4db921a48998ba8b3926eb33a63e51b97ca95181ce5e583561778b5e9e78e19120c79e0b5acb617f8f12407a72eae88b623e5848120ece66028c83a0288ab220e837e22f893eb1d8b3632795192cdcab20df883a1cd88bf2cd893e2f888be5464be34078da92cdd71a4d08d262df893e2f8971e22f965654b97122cd954122fcf1657088bd2f8cf0a40787ae9cb8cea4648f965e08ace36f4ab30e2883b0df970e69a883a6698be120eda6a0df883a2ac4ceb1eba4b12acda366ba970e3498b7e2ac92866b84ab35078d262df952e6bb901e663483b0df9aea69a970e2ac9ae240cad6620e4ab35c38d262dfa7264ab91ca0e0946e66c88391a8c402876437f1a8837e35d48bf54295f90dfc6a20df88be2ac956e33a98d92acc8be1a8837e3468d9d22fc6a20df8c023498b7e22f98da63598d29fe921a8b38ab23c998de5db8f7a3be9d8a94aa63e955a532606874e5f298ba35e96c20b58d452acec7639948bf1a8837e3008d262df88be5c597125c6a7fa486a2ce2ac971e0d98f7a) (ReplayFast.packedGroup 1 0x5b708087fe99d82ad11cc166549409702588821a483960e187d6411847216d8ebe1ce45b73c496e24098a3a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,13285853838996),(2,34020360849),(3,17624978188851),(4,256661320673644413977103364),(16,28367202957),(17,8315765928256548),(18,62496963),(20,44912271),(21,61429389),(23,50157199),(25,2021311396764721167),(34,67500737),(37,8771851175363101),(38,1894419000505128533649),(40,55673428),(41,4406025896863756),(44,32130567823),(46,1163753641889510270259350),(47,4602414281461956798),(52,7050297302077449),(53,11548799724179985),(55,2198861664608160095262),(57,17478142443583),(58,6608492181525),(59,17623506569257),(69,26887659657),(70,17556950048415),(71,32241648157),(73,9024618765864629),(78,317530398665575186217255588905),(79,34402799657),(81,53304491),(82,7224499296082059),(86,34132786273),(90,47266868),(95,53551245),(96,17624981915701),(97,17625667168947),(105,14680278366460442),(107,50412688),(108,12254926936114),(112,6837815472627332),(113,14872049166469),(116,13423693340815),(117,10870711663645),(118,55404723),(119,9024618896928981),(120,27425319565),(122,16241730285618),(124,80961),(125,13036188700),(127,11702187873305),(128,16662522611887),(131,17626474057406),(133,9024750555053713),(134,25547069087),(140,7297273896444549),(145,8876374039476760),(147,7508385776350865),(149,27425315465),(150,23932512403),(157,1127265605335162604778113190901820468721530111525403159),(160,8877336112151064),(161,62741675),(162,8877336111888921),(163,16042431721685),(168,55666837),(169,9019447576390194),(171,105667),(175,2291809883939167773),(183,8670640299928734),(185,2255782325891669563),(204,10066995192540174),(205,22992986767),(206,8735306833434),(208,2254760447494271019532),(209,21381065870),(210,25543128214),(211,25543128206),(212,25543126158),(213,4475091667938863),(216,98335),(221,2273100658525699920039),(222,31720032312),(223,8388132784922257),(227,2365749485905554545346),(235,10280715587439108),(236,47259700),(237,8315216174532628),(240,591340036788951420002318),(242,4348943173466542737),(243,14038120542736),(247,6415949295078020),(253,8953340125823517),(254,8595173534886425),(255,8877336112150553),(256,66975412),(258,15829952974475),(260,2254760449147834493489),(269,32397664910),(271,9908497692697),(272,31182112809),(274,32397678225),(276,8314800612336164),(277,33860679705),(278,33868544046),(279,53549703),(280,33885845616),(281,62988400),(282,17212273428113),(283,14581570246685),(284,7187520403283981),(285,14595956746893),(286,4313724856513947827),(287,64317083),(288,9024756195885743),(290,4584434717404257438),(292,8455122036471833),(303,8671810542988950),(308,51207214),(325,6696735323741704),(326,4477021445709338),(327,26213925400),(329,10870711662617),(332,6838848415671428),(334,4263157299426316),(335,51216413),(338,58550849),(347,9908638988313),(348,6415535501550220),(349,6414426430781465),(351,17556534023823),(352,4401787758904896051),(353,34290893502),(355,34290893495),(357,8493679984059018),(360,17480430476334),(365,4367979567635062431),(371,53552781),(374,11266773109730857),(375,11548249968366105),(376,11056490703773215),(381,13218598908457),(382,8668436843801747),(384,1173419843942477375288982),(387,6413464358108700),(400,17624978237493),(401,14252498304657),(408,910270951882206552070089816),(409,16593392058001),(413,64309909),(419,12900122141),(420,129089),(421,14872039475860),(424,17626462252724),(425,2051487105161052909223),(426,6839055647842948),(427,25549431974),(428,26198391443512),(432,4168023686254242962),(433,6415938127950360),(448,28096404105),(453,17555864247454),(454,4257672563292665400),(456,21586252686378),(457,9908504771097),(466,32945569972),(474,31853726349),(483,26267918560799),(493,17548074373782),(496,2365785831289837939374),(498,4566420045618816141),(499,11770662554756),(502,8777501773238977),(503,4602164329350445593),(507,16037592256137),(514,11406618723912196),(515,47262347),(516,11406619798702596),(518,4263160526944794),(519,34017225417),(525,4405824854202939),(526,4406376759859771),(527,17616119867445),(528,5280543270716836868),(536,8776811894903492),(537,9023993152580152),(540,9024756339007135),(545,5569039287466521),(546,24200636445),(549,558200063828146558086152),(550,8597238735465008),(551,4439755275991616150),(552,1118157698477461639736),(553,2199836282807144986),(554,10877029857816),(555,16383071298190),(556,45700749),(557,55636569),(558,37764637),(559,2038447080671567389),(561,15970888681608),(564,13357121608836),(567,13940306100655626),(570,11689812225725452),(572,14247790450827),(573,23380213668425),(576,6803665117323908),(577,26130200688181),(578,47262343),(579,5987719060522048074),(580,5984022775561750540),(581,8881056499690080),(583,2310120247737570400922),(584,2226568056908965290638),(585,4511953607518925965),(586,14179603914381),(587,17063669459509),(590,17414668774036),(591,16589230005905),(592,11566103941145),(595,16245767637132),(596,14319869312144),(598,4348800023405075594),(601,7516304312079519258),(603,11759150178276422),(604,2256064556781826103),(605,11759150178274318),(606,13449173917031486),(607,16513910192665),(608,2291987044768715311),(609,27955371141),(610,24603604110),(611,14321487285390),(612,16383207117966),(613,17551302418065),(614,16383071587470),(619,24204103845),(622,28642218644),(627,2039292057778137096),(628,14038120544792),(631,34132786272),(641,4476170964603865236),(646,16592452526734),(647,4473491708131422224),(648,8777430504675472),(652,21231596573),(656,11970670340647492),(657,11969020535539732),(658,11970670340647444),(659,8883330578757797),(661,9024618900871373),(662,15147331848340),(663,34022468244),(664,16796599290004),(665,16797136160916),(669,4620675176463976642),(670,4638194996462850693),(671,4477021459104336),(672,2292128676281622093),(675,100032),(676,600858610210406355203610),(677,9023792378631825),(684,13484212781605917),(685,33317487133),(686,37798431),(710,307644377235611824921538073),(715,33476156099),(716,17626207213791),(717,55617565),(721,10877030120472),(722,24474904235),(732,13449172698822175),(735,2183725623458164249),(751,24202299093072),(752,4620675312551296175),(753,16507731983901),(754,7173748923172946978),(760,14252499099295),(766,14179607584389),(768,65120345),(769,62212757),(771,1912937800038806262918),(774,8915967357323404),(776,1778471226612733412400681),(777,4602449328517770933),(779,27430787100),(780,1211263826926757506277009),(782,16503566252056),(784,37782045),(786,17487425035950),(788,4620463727171962025),(789,7588221101526518822),(791,8989434393760450),(792,17555867407561),(795,8915898636247692),(796,9024754715016846),(804,2356452293683421994665),(806,16791486097968),(807,17419498516127),(808,5984762472144083468),(809,24069884549),(810,213845),(813,8566327230438574),(817,4602093766156311720),(823,41467962),(824,1197078280734077411212942),(826,760632585085710318541233706),(827,620143384398177138406381664),(828,26130210396701),(829,491865409691184547768328),(833,8354875116201114),(838,16520375738938),(839,65885834),(841,29703875726),(848,34425137384),(849,17556010027183),(853,8531211309390530),(855,620167088700051423168398514),(859,33885903564),(861,4602413868864597663),(871,17694254553792),(874,34279874207),(879,34271477380),(880,34273578143),(882,465126372298793924449037875),(885,17487022103726),(886,32123737738),(894,17143546867359),(895,3500750899205710474),(897,2027928063067759774578773),(899,6633563740605292105),(901,6637715496242290736),(903,3284963628377192976),(905,4476025953465713181),(908,6697271503384117),(909,10915477798539807),(919,389444526923394545342885158442),(921,2292234641045760532),(924,3728498226572526126114),(929,24607800986),(931,17143954774676),(933,32931145907),(939,8918789688487605),(940,4476188893142557),(941,1211263826961946575986345),(948,4476188489440797),(952,17349985290444),(953,17350658468020),(955,9019454181677106),(956,14538715573293582),(963,17625669553880),(965,2292234434881287735),(967,2291808919853231657),(969,6836714349335684),(972,7226147490568838),(973,2183724730905022996),(975,23395352622),(977,1990149329748908232970808),(978,17623906076708),(979,22995357327),(980,1866621937733729590412),(982,25952075291),(985,17471675578904),(986,16862759955090),(995,7444422779761630734),(996,17419498516143),(999,4406446555965972),(1000,51035564140),(1004,12956454058762257),(1016,26267917806702),(1017,26267917806654),(1018,26267917802558),(1019,26267916753982),(1020,26130479638557),(1022,17626477227246),(1023,17626477227198),(1024,17626477223102),(1026,17557085609150),(1029,924758885640666729688882712),(1038,19364384388),(1042,16933634019990),(1043,23381431069204),(1044,24198325389),(1045,24206191245),(1046,7444422778012065294),(1047,207685),(1048,7298155903778819076),(1049,4370911592200213),(1050,26267918564407),(1051,7335878509758284834),(1052,195407),(1053,17623906014245),(1055,207625),(1056,8988604247671471),(1057,17144231334569),(1058,160549),(1059,17486887375534),(1060,58038964),(1061,31720032396),(1062,62215818),(1063,215833),(1064,34288797329),(1066,213789),(1067,5137909820337460236),(1068,219933),(1069,221981),(1070,211743),(1072,219935),(1074,8777703231672977),(1075,8318657934755985),(1076,203557),(1077,11358212528261),(1080,8494580599431813),(1081,6416017343713413),(1082,217897),(1084,213805),(1085,217901),(1087,211759),(1088,217903),(1090,44060689),(1091,984165112332262958710294),(1092,22586347544),(1094,13207175442449),(1097,213813),(1098,9020278788617775),(1099,211767),(1101,215863),(1104,1339517746444584129046),(1106,34273574554),(1107,203577),(1108,8318176627595403),(1109,211771),(1110,196411),(1114,2255781978260135450),(1115,199487),(1116,7444245549811274778),(1121,222017),(1122,14250479009430),(1124,17556949271230),(1125,4511425704497863851),(1126,83561302351645188558490950268952204),(1127,6131989379299864),(1128,3283766948358286364),(1129,215881),(1130,193345),(1131,219977),(1132,6131989379299353),(1133,7732335187937758230),(1135,213837),(1136,181069),(1137,219981),(1138,211791),(1140,217935),(1141,195425),(1143,23380216818196),(1144,4406446553082388),(1145,13449174320455215),(1146,219989),(1148,3811435706829984263705),(1149,7588219999861902358),(1150,7516303143849202714),(1151,215929),(1152,7732475925962986522),(1154,7011619336587609122),(1155,1155015156998521773594),(1156,27425327757),(1162,220001),(1164,17143546863263),(1165,276136581428261460399113226),(1166,2254473452774069714582),(1168,4403021620610688148),(1169,6839055647837316),(1170,4566420531645364418),(1171,17625670871241),(1172,8989433311101073),(1173,32140284620),(1174,9059457927859368),(1175,12392097718926),(1176,2256100638004920888),(1179,217969),(1180,16382399448718),(1182,27419548298),(1183,22860077112),(1184,204661),(1190,13449173781487163),(1193,13356179985540),(1194,33480354509),(1196,2292234987865419832),(1197,15147331818117),(1201,2255887531376403485),(1202,1173570163732780195902),(1203,17143959761079),(1211,16791486146613),(1212,28325467697232),(1213,17487010552974),(1216,34290893471),(1223,17557481424577),(1224,13421529807901),(1229,8918855859934362),(1230,8883533243582132),(1231,13449173915704887),(1244,4402419562538360844),(1252,13421529806873),(1263,12955629021863977),(1264,4406372991777305),(1265,26222869568),(1268,4406443328694813),(1270,23380213643801),(1271,25954172462),(1272,50405441),(1273,1155123526656907587669),(1274,8883532701984885),(1276,2337862807919836893329),(1277,2183725488440119856),(1278,17623874033189),(1283,51216480),(1286,31320001161),(1288,10281883818543625),(1289,26267917517371),(1294,8315766739904565),(1295,33885903591),(1298,17616657270825),(1300,33885641449),(1316,24069884554),(1329,22590070824),(1332,2201175560589974042),(1334,17556950080692),(1335,4600369248871464598),(1336,44121128),(1338,17143546867375),(1339,17549015994527),(1341,17418424774319),(1343,4406374602403381),(1345,14038120544793),(1351,50405472),(1355,4477020376692279),(1358,14317181018757),(1364,1182643179950810281884821),(1382,98462),(1391,3481043994989583897),(1395,6128983214411508253),(1396,66421438),(1418,11056284545343005),(1431,32260022326),(1439,8989434393762485),(1452,8879672574378013),(1454,11969020128410137),(1492,2355696076524269412997),(1495,17626462240398),(1505,2292234983696791069),(1515,8385578063650346),(1528,16243342526526),(1529,8743226727962),(1531,17555863723679),(1535,66421300),(1536,4476814213537309),(1544,11056636599492125),(1569,9024756204002475),(1575,4475982331013661),(1576,4405820148964893),(1602,2292234984097606173),(1605,8457537837654070),(1606,17626476936372),(1618,4476744286105113),(1633,12392086159417),(1638,2179928144054429436436),(1643,6274515724952623),(1646,28672831035933),(1662,27567399557),(1664,17626477228734),(1668,11285175495209),(1678,26130479634461),(1682,22831664241169),(1686,17615046121520),(1689,13207175459869),(1707,25795264570),(1715,14872046807157),(1716,4472477235046943),(1731,17333976317469),(1732,6697630566011039),(1733,17338547093533),(1734,17333959277080),(1735,17626477194911),(1736,8953355323399339),(1737,4203275810640039044),(1740,8318860190095413),(1741,13413024109998097),(1742,16036111405223),(1743,2183831385153770039),(1746,31733870605),(1750,34418283660),(1754,12956454058762288),(1755,12530342776457),(1757,17623904491569),(1760,8777570231616681),(1764,15346766471721),(1769,3807312189445138980),(1773,15965241806889),(1774,58544168),(1775,16246159467021),(1780,31316855437),(1781,47270111824),(1783,8315216174535700),(1784,14321486209675),(1790,8313688749263380),(1794,6132955482977820),(1795,6345441874568241),(1796,9024343203475122),(1797,9019592695902261),(1798,8315209318948394),(1799,4402984716636067381),(1800,28348542989),(1801,4257670494322706956),(1803,8315210930877999),(1805,4618383435707479583),(1806,26197638681),(1807,99871),(1811,11056285351697946),(1814,4257672156341887525),(1817,1154960374246271120922),(1824,17625670849193),(1829,17487022115502),(1832,5992632068366860),(1833,8735306833437),(1834,31720020024),(1835,32122949258),(1838,32805067465),(1839,24206202533),(1840,2105997087206264809484),(1841,11702210941977),(1842,17209454072986),(1843,6696730069065775),(1844,25543126155),(1845,16237696440345),(1847,9023573561990695),(1848,2183160955518882316),(1849,17143550808771),(1850,32930613901),(1852,9023585660496494),(1854,6696735048236081),(1855,3429186849932131986),(1856,13449174318341663),(1857,61164181),(1858,17626208512692),(1859,6696730083227183),(1860,3428727247600377364),(1864,17625670855349),(1865,24474904229),(1867,30783137451),(1869,30648912531),(1871,17626476948149),(1873,17615046121508),(1877,26130479638620),(1878,8314789336205325),(1881,16239844945956),(1883,28501420683),(1885,2183901962205182025),(1886,64317093),(1887,13081309175465),(1889,17626477220583),(1890,51304494647),(1891,196477),(1892,4477021460674622),(1893,215893),(1896,4401786243832358924),(1897,4292432654349131276),(1900,16237697455636),(1901,38609037),(1902,12254117390896),(1904,6130816587939356),(1906,17138171857032),(1907,17419763541675),(1908,17615039783461),(1920,17623904444971),(1922,577126495305366597022732),(1927,8601227439958058),(1933,16241165099045),(1943,8918235098456716),(1946,17548074373791),(1958,24204891813),(1961,4186212973952442504),(1962,8811378326975639),(1967,5992758082556969),(1968,2292092597885236783),(1972,2346020188500989849616),(1973,5991532556735508),(1982,8597241712372266),(1984,6274515185718285),(1994,34291942078),(1997,17418832677012),(1998,17415074572453),(2005,17625653529225),(2006,23398792854),(2012,8743226727965),(2014,8743629381146),(2015,8743629381149),(2022,16241731913778),(2033,64311461),(2034,3483475990314031237),(2044,17624587099757),(2045,32527701669),(2048,8950873731394072),(2051,12519979117593),(2053,16799272355956),(2069,34410413614),(2073,3428585057472503337),(2075,11091820987079742),(2104,2365677498612075037877),(2106,16244147783693),(2134,8812409392309419),(2148,4511425705306038413),(2164,8390129521842232),(2166,17626477200055),(2169,4406442120735261),(2172,8812546831262891),(2178,9023586195264049),(2180,30648912533),(2181,31588436629),(2182,8811378329066123),(2183,213885),(2184,26267915415087),(2186,5840647836106263044),(2187,14252498297486),(2188,5588725115503012374),(2190,8742592823282888),(2191,25543124622),(2192,62215835),(2196,17557489020575),(2197,33735658130),(2199,8388202044153503),(2200,27836912270),(2202,181077),(2205,612852041217945619853317274),(2206,31855302282),(2207,2254617815286635663541),(2208,32930621074),(2209,32930621077),(2210,104107),(2211,22183746186),(2212,51728549),(2213,8318658068945035),(2214,8177645703238280),(2217,4477020783280695),(2218,8600133716494996),(2219,47802021),(2220,15828877659791),(2221,26267917779511),(2222,16930540704391),(2225,24206199445),(2227,211839),(2228,30648912525),(2229,24203315853),(2231,8460704588861608),(2236,17625670869705),(2237,21380014731),(2238,29712019103),(2239,25952075418),(2241,13449173915688479),(2242,8988677405264066),(2244,26130208831547),(2247,24474904213),(2248,16797136956100),(2250,17349582640361),(2252,23380884744733),(2253,16797136956052),(2254,16796599294612),(2255,14252096437905),(2257,27427678861),(2260,11978420542493),(2261,17144362944706),(2262,14252499099281),(2263,17626478013678),(2266,51734693),(2267,17625670332599),(2268,13237930102648345),(2269,14252499091089),(2270,24204447889481),(2271,13237654829437496),(2272,5660817893913029149),(2273,13378667734677589),(2274,13378667734673949),(2275,34291942071),(2277,1173570164624520418374),(2278,17556679805122),(2279,7444104398663094806),(2281,4620675243831819439),(2283,213819),(2284,4472477100292633),(2286,577218187782886806533142),(2287,2291987043023354927),(2288,11971292707437081),(2289,4602484373706075823),(2290,13378667592840757),(2292,1211263844835263740750530),(2293,8811239547181722),(2294,26759229106),(2295,7507627165947014),(2296,2183900309168876052),(2297,6903389177123722254),(2298,13449173378826799),(2300,17419511114434),(2302,9024618900873933),(2303,34425137303),(2304,17557486919327),(2306,13483394602147888),(2307,62740106),(2309,17557489051864),(2310,34022468117),(2311,5912387943879447048),(2314,8668436842238614),(2315,25854790888985),(2316,13237654151786025),(2317,8386961865527950),(2318,17419511098025),(2320,8918790362464949),(2321,2292129433137478712),(2323,8918308660563138),(2325,17419776673986),(2326,26328300023856),(2327,6633563740602405424),(2328,25915983163440),(2329,11547633910583816),(2331,26130208814621),(2334,13357121610372),(2338,195405),(2339,8670021022487190),(2340,8989434125343426),(2341,5588619561984085017),(2342,34283548319),(2346,8177645567419016),(2347,4169151857939541654),(2350,24206204075),(2352,17350658479796),(2353,276136600307031751799606276),(2354,4263986241497620),(2355,11758256690334734),(2356,16383207119558),(2359,157513921144741622433232223254),(2360,26267918593086),(2361,26267918594622),(2362,13352958760068),(2363,189281),(2364,6677217972756),(2365,17557489016479),(2368,17138985554577),(2369,8917962505950362),(2370,27432131210),(2372,16588827087505),(2373,11976239840538709),(2375,11757088458445326),(2376,14321487286926),(2377,26267917808190),(2378,26267917515835),(2380,26267917808238),(2381,26267918594670),(2382,4477020381935159),(2383,2236405611061233683650),(2385,17135757513375),(2386,20036262538),(2387,8918236174586512),(2391,26267918593134),(2394,1196884210842746260915354),(2396,13449174320472655),(2397,17557083483807),(2399,34273584287),(2400,16589230019214),(2404,26267918565943),(2405,13237654147853849),(2406,8176540945817732),(2407,11759152459979334),(2411,17626477228782),(2412,34291970798),(2413,25854782762537),(2415,17625670345385),(2416,7296516234747524),(2417,22967089928777),(2420,9024617689750161),(2421,3811453721503374023194),(2424,16593392080073),(2425,16383071589009),(2426,19364911748),(2428,9024338912186565),(2429,1173064704009599479321),(2430,2292232715553500703),(2431,7444350964144305695),(2432,6867644059482622998),(2434,21381065743),(2435,166693),(2437,17625659043497),(2438,13237654560985625),(2441,17556950855873),(2442,15967526408840),(2443,2365605300280283996354),(2444,15967526408868),(2445,13238067549745208),(2446,4620674622540842153),(2447,26267915417135),(2450,9024755793232559),(2452,17625670339241),(2453,17555867409094),(2454,17144230548161),(2457,17555867409038),(2458,16589230792351),(2459,26267916727855),(2460,4477017023343133),(2462,15969940752517),(2468,17143548969655),(2469,17556950868696),(2470,2292234781698309661),(2472,1155105404916419293237),(2473,55465244215),(2474,4476745896717849),(2476,8881046566496792),(2479,2183901135422660664),(2480,2183901960056381496),(2481,26195163918416),(2483,3876132708717081),(2485,14246312750225),(2486,31856872068),(2487,6362888918982235148),(2489,52474453),(2492,1173497824663765557310),(2493,17066891210264),(2494,16589222912648),(2495,1579487732577985384978968),(2497,34020880053),(2499,9020278787829295),(2503,32677944012),(2504,14250881662618),(2505,26130208037435),(2507,9024756340327071),(2508,17626469597855),(2509,17626468549279),(2510,13286388870289),(2511,13286388872337),(2515,11759150178277902),(2516,8811378326978195),(2518,8735306836509),(2519,8878985368069656),(2520,16237670443021),(2521,17061789055512),(2522,8735636013988377),(2525,49888915),(2526,17075375286452),(2527,16240627443237),(2528,14321487258247),(2529,15969947823752),(2530,8847524773337796),(2534,14320673301134),(2538,31856872077),(2539,6837401410671753),(2540,6837813727534724),(2542,5991532003873817),(2543,6836715288859780),(2544,15147331820165),(2545,29712006806),(2548,8458914655447184),(2549,8600134121515154),(2550,8600134121515187),(2551,8388131031955086),(2553,4602480794114018950),(2554,15147331832453),(2557,3754291962408939140),(2558,24204447887437),(2559,8985372406915716),(2565,8883519915321880),(2566,51199072),(2567,19526673773588),(2569,31856873637),(2570,1135576565280464180945551),(2575,3501489288104184964),(2576,16507732259871),(2577,8738247354379295),(2578,33327476833),(2579,5992621180473892),(2582,15101873970262095),(2584,12526297312285),(2585,17623904491556),(2588,34406427184),(2591,62740109),(2594,32930615461),(2596,31853726340),(2598,53577357),(2599,4417793067936160312),(2600,14595416730249),(2601,11557906436125),(2602,13449172698825275),(2603,4473982645308779033),(2604,65092728),(2605,8455122036472861),(2606,6414426430782493),(2607,41756302),(2608,16524537583269),(2609,31326309001),(2610,1173570164832963957310),(2612,25952075406),(2614,24202299088457),(2615,31328406153),(2616,16589228957329),(2617,16592185695949),(2619,34022468292),(2620,8315765919869461),(2622,16860746704530),(2623,2292092596138572814),(2624,13449173906783279),(2625,14167104066076),(2627,1155014416064719907354),(2628,16035036089990),(2630,11978420804636),(2632,12530342776463),(2634,17343110496832),(2635,17333959276569),(2636,16507732246044),(2637,15829951401609),(2641,10870579279897),(2642,8877336112151581),(2643,51199004),(2645,9059457927827623),(2646,12462159112309),(2648,30645766793),(2649,61164169),(2650,1201809870659558281937065),(2653,17143540567176),(2655,2183831385149828661),(2657,8776193013542550),(2658,45801072748),(2659,34426684079),(2660,34290893487),(2661,67207743),(2663,16588416033422),(2664,24607800974),(2665,8949346196026908),(2666,22005416229944),(2668,9024756742971039),(2669,16589230019247),(2670,3824198903642761244),(2674,8314801708083212),(2675,4620604874010218661),(2677,26213909020),(2678,24204447881801),(2681,12392500368516),(2682,8989295878964393),(2683,13237654827074073),(2684,11759356201950734),(2687,34291942063),(2689,27835835019),(2690,14250474812561),(2691,8986265760117905),(2693,26267917514271),(2694,4403346247802394),(2697,2256100635178201625),(2698,17615015400489),(2702,3031986408339553305),(2704,8988604112642702),(2706,34288796350),(2708,24202298039885),(2709,62217387),(2710,8986265361667217),(2711,17612085948441),(2712,34426678943),(2713,6697629893874318),(2716,8315765930383413),(2717,29175148210),(2718,8811378329081498),(2719,8949361647612473),(2720,16236616653329),(2721,4006810749039628455),(2722,32527967893),(2723,8315209310828079),(2724,15969940753553),(2725,295536007888346133676176406),(2727,17556950057647),(2731,9058976868407432),(2732,16451776092296),(2734,17006110003857),(2735,51035544123),(2736,8742248823246024),(2737,13237654554444343),(2740,6633563740329513520),(2741,17557083483823),(2743,26334743264312),(2744,2292093693768267320),(2747,15146926024837),(2748,14320673301132),(2749,5912387943879447108),(2750,8318657934729868),(2751,16588946611340),(2752,8072368135432852),(2753,8495679036007052),(2754,6723388960435897378),(2756,7045204668594200),(2759,3753832703699785860),(2760,26197312714825),(2763,3970676264559777925),(2764,22853769784),(2765,34426684087),(2766,34288796343),(2770,8989433310568081),(2771,24203315861),(2773,13237654147854391),(2774,12523210310201),(2775,14592735267477),(2776,3772235298386251840),(2778,8600133716748421),(2779,4511425704498371204),(2780,6020792505978098246),(2782,13484006623174173),(2784,12048769031279),(2785,23443683947540),(2786,3250344686243617734684),(2787,13484006623171610),(2788,233661715312371593230330330123311),(2789,16589229743761),(2792,17626474054327),(2793,4602343356234550415),(2794,31998188233),(2795,8985303391427608),(2796,17615032710703),(2797,26130210415133),(2798,26130208045115),(2800,16383072346766),(2801,16383072362129),(2802,26130479638625),(2804,17551303466641),(2805,26130479634524),(2806,13378667727053355),(2807,14252492268143),(2809,17419503764151),(2810,17419503770313),(2811,26130208047675),(2812,17419512439497),(2813,12531150970023),(2814,16589230792337),(2817,24199899780),(2818,9024756742478037),(2819,25920303152),(2821,65887403),(2822,5588936221332884502),(2824,17557486923423),(2825,19661703626254),(2827,45700751),(2828,7514189671637472295),(2830,44124821),(2832,34288796319),(2834,8178604277584548),(2836,28507685469),(2837,21247109770),(2840,27831131807),(2841,21380015758),(2843,28398219195951),(2844,24275050591791),(2845,34291942047),(2847,5263726725977360900),(2848,10281059184822788),(2849,20081801185813),(2850,10774465299375634),(2852,11056491107476509),(2853,11056491107474970),(2854,11056284949044765),(2855,8735306836506),(2856,34410426031),(2857,4477020381935151),(2858,8602973934139),(2859,4405824855249467),(2860,4477021043056154),(2861,17136699139222),(2862,2292093906378340425),(2864,6132951317756441),(2865,6131989245082137),(2867,14250883759761),(2869,17349582627469),(2872,8318177032639689),(2873,13449173369910831),(2874,14114511200901),(2877,2254473559152356824198),(2878,17556950848169),(2879,17139791915668),(2880,15146926041733),(2881,25543128079),(2882,2033040465814479519377),(2884,34288796335),(2885,1163753641890543205946500),(2886,24607800977),(2887,34288004767),(2889,33483489982),(2890,27418177549),(2891,64309892),(2892,3442375006863686915618),(2897,6697561039654559),(2899,4620675443810980007),(2900,2365731365679588821196),(2901,4187445390123274374),(2904,9024756740369077),(2905,34410426015),(2906,34410421919),(2907,10915890115400217),(2908,27296087702),(2910,8318658068973723),(2914,8735306836505),(2915,1211263826926760059307153),(2916,4476193597595150),(2917,13835335703633),(2918,8918854247750298),(2922,3483476473503891089),(2923,1173570163732779409470),(2925,14320667007109),(2927,5119930601221403668),(2930,13449172698823739),(2931,12462159096341),(2932,9024618093459611)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33003,get4 s33003 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33003 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b86b52c9d2c69cf4b1b7d1a31e8654a6f26d8af23c08d7e2128b19265c9fa31c904925bc2d6b2da7da9dda28122dcf7687948531e99cfd20cc7a69c881ce9f7471f02596a65cb96825ca962e56b95fe1df871e0b5879e12a80a25c98afeb2d85e6b248ce68eb8e6a4b4a36e98f90325c8471f99c890629c907a4ab44ff5cb965a4db968112ace7e11ccb9276443871b49205025c386025443713ea1750fce59665443973bf86de3d042c70ab81ba10d92f509ec15611c41a705f8b96864411f39084a9025c7d6566839631081a6b4696820c180961d68f7a20c94264b4a3ae1cb84ba12d872a4b891864b591fe88790aa4d1934a31081a606d8efa2eaab5a596a9aa1f8ac9e17b85f204785c213684de5759a3aa6796c62bba6363d08bfe31f8bca4a08e9e2898b860c9827a93182c621491f509dcf72aed41a720c80963be8396057d5fe7dc9681025cc42057ad1a06985d2378815e02583961f5972e57f96821ee8d761d584b20a1a091069c15e0e587d65cb9722b088741057cf8e3d9839605787be31081b688f85d220cab5a596968238c8efe1d48306a6a917645e917e44b90f247fa37e5b189965be8dbe0d383522d0acea0acad025b8869a2cd81a61c78191057c5d220c8c420e5934a4d1ab5a596968257f8efe1d4830612c98a2a6a972a45d917a45f90fe44b915647290aa43c912647f8c2258a872209da37e2c48b263e08f7e17b962e5b183ee05796fa06481ba89896e1064c1664d0415f20c8efe8df96c64d1934a1748d8615685620fc81920578a6e22d896e3b59cba26a96e1057c8323bf85d248d8f42320a4c641b815e4378326b2184fd0fbc3ee4a1534334e85053e3c3961f5972e5c88f8e90087413e3d68257f84b216a8306596875220c8efead693464d280961f587e245d917a45f912e45590aa43c912647fac961c882765ca85e658b90121f096e2059a81e14184fe0978d2a0eead62300a95a3ce46ef35f8f8d09dc8321bb87563bf85ea88c82768e04e33596968258b860638c52870b1869d49dc2962e5ab6946ac31625645db90c91aa176525326daad148dc6de918aac5481cb8609fa3e147cc5be8fa8d828f94a832698a812c3c16e2c341274098125405c7ba53b4f1b197a2c53c5c4f67284697b0e86953b0c7d64f84db71e98db53acc00a494457f017857d16dc7fa16d4e9b195a31d120d01e1204da72e196b9366c0a261940973ca80952fdcda63668db20ab8bf51fcc7f248d4e072db8e0525ccb8225c4e1b2bd91f136ded1ab6a4a4f30f8a4d33ec9ba19c9cb931ccabe3c6a53d302e4c23744bc30a581c52c3ca0e8a54ab723693cd20cc0962ad411b3c08f7a44b91568b3869e1cb811a25e45b72f68bf216d46c71ef8db606d8c71192c14eabf44bf1fe87fe49c447b2f0a3a5092cd7a0f98559046c3e612bab81025c24a0e58386025970e4d3811a11e83860e595fe1f5959a12f972e1d98afe28a8bba4f88f9a2e48f7240592d28eba21e7558e6a1b1965a3c482d64a196820c1864a1ca46c70e1839657f87d656684be5cb87663dc93e240592d28eb962a5a044bf2bf934e9a5901a3c28ec23b28ea68c294d9046c3960e1934e025970e092811a11ee3f25ca411b0e583861f5959a092811a5cb96823de83064f8ad1a20c965a06d93464d280965c38b9296493424e5a75a4b492da42aa3ae88791d21cb872a68e8cfa17c8c0a3a69276482847a08e814e0c9825eb3f8cf25b8447b2838a1228096e25b196fa363a5c5092c0960e583861f5811e56693e25c3934e092ad1a5a095fe1d5847a3ac972d11ec2d68bdad1a3c48a2a2ee87bab47a49a0d484be06a81ba4a88dd211eacb5092c3960e1965a092972e2c386c658b4b0f0e583869d696811b1c11e0e58386092972e59696821d88f020e583864d387d64f8959a0c18f7a76292d24b690aa8eb926e1cb86c65ca8a5e0978296174a81e5b8abea5b18b0e5be89f6238a7f69e0a2f68f74b0f35f884a26da3963868b0eb6f46c72e48f15092cf0a0e183965968afe4d387d64f8959a047941257f85be1d7941e1b18402485972a2e487e245d917a472a21e481824a5b8a7265a052075ca8e6a8c49681092cb9628a8bba9f59cba8ce831609296c62d9a3d62b288d65be8846481541f0e583864d38f0a2bf9d22403972a59687d656693e250495fe1d798a25a0541306d87be0d392c72d0ad09103c2da10386b9339cb924b1441b1068ce53b0cafe3b08cbe3d553d70ab8bb2a6153cf268a51d4e5c3864dbe75a58b53432e4a2a54a8cafe3b2acf54a5ce6a8ce528b2088a610a3ceca89f828e4b352873c48afea5a45976f8859549ac98e0ab52672af864548fda7a12c99e548be2829f652172bf8eba9055207361ab71445cf127484863282886143bcd06359507b8b3a4e1411c2ae9ec50072e9a5d536be78a29540970258ab5354ec661654d4b35e8665224d93e9d69931220cd4aac141f38d5a0e1025c09607c48331d8875a685464b17980b9) (ReplayFast.packedGroup 6 0x2e485d605596824d39726aee92be22190f649b87ae141850e12c83ba57f8daa14c96fa271925238896c631d8c8e99e91094bfc38a0e0845654187e634d8b9254d95164bf96f6aee80a24ae8cfa2e591fe548a5965408f22221a7768bf82d695f8dc20c6835257e865a02bab6a00f58771cc85e675f55070e28d362e4953654596f6aee80a24ae8cfa47f9522965ab3654049d354189d10e1cefe0e150af23690ad331ccc6ae850030a1900142bcb8e059a81e34e90ad619cf760c19171610c80609aab86369581b201a0ed600e17e7a284da84257f31cd98fd5f2dd520bda1495c7c0963c4971e3d742e32b692b25468a2621282e298040ab164aa6602a81113fbcfea3fb8f723de8f0268757a33de872d1b5c6d61f85543025955a55095555bdce7a5bd550f543809652657970bba81d5e0cbaa97d576f3cc894d5c7c2d639a865a3fc86b64ab87b28b3a63e57a571b59b9d8a59155132e0951a1ac92c231d91ea94588c51acc6b2546550b54295110badf1e0ba9d495c5dd8eaf55713b359cd55c3d66e1dd96455bde98a8f056df5a68cfa5a545339dd85315b0cf7a60056bb33e9761595cefe925562f5f28cfa5ef55fb19586b5570c65675f55ab35f89c63ec48ab34c88a9550c6de1d6aae141ceabe9229a492add0722ad4adb2b68e7a2e08e65549cb36366551b2e0a3854accb8239e8ada4ac4ab32b68ab1542d50a13984e279f551383e9e1a13e9fa9542e01213a9de5536cbce53654fb25f98e1536cbde35c49a326889ca2699a8152fd6a61ba9a2152bc07209053e748d822d446cec24f9911949ac00a05f4ea72bf8ea63d54ffb1fe87fe49a4c1f3078ff951bc01e181541f1e684c54f9c39e54749a36a189a26a34ffb8e68ff94f8d6020e297d14f3d72e0e098ed4e5e4928d7440b102928540ec01640e4ffba7a8ff94dbc38a517511b446951d4d2cb42b5e534702595754d0da9602598e131ad9c202597cd102cc6a10284c14b1cc2a8b751272fc87fe35191254a6cc5a3758dce7258d16948a2dd4a1ec163fe5003b0590014a0d87649cc3a255f5237009801a044522f3c4a2f147bcbbab454c671278c66b12518b4a986b9450c07e02389552aacaaa2d48ff9449c7fa49c50ef68899c20fa9995437cad645050b712c954d41ed7ba12c9831413d85e61698629b38d993a4cd2aaf547633a4a9a661587626014e9360c987a1dd98091d7ce921d797b61d497b13a4d8325ee876e60247673a4904e1d58766615504f5ed875a5f7475f1d5875e6014ee33b88d7e36097c525bd04e360896d413dade36199e53e3da7a691876e6794f5bac495793b8d8fa5f78d866324e935ee98321df9879390da7212c99dd1acce7a1ac48ab2e2abd5221c88622a4e1f5ba95a2a85967537cc4c24254b2b19b866a8aa4b1b2f58bea3594ab33be8f724f944d78a49bd225343b70ed9bde1359bf92a4cb8641391ee76590b64ae83262caa38523fc26a28983062e4a7264ab92c245c90b247a832623f8da5296dd8a1dd8ab1224c12ea794267099846234e9abd099cd3634f9ab5029c94e2528b5e43b400f025800e1d197fe67d400f1ce800e1d1808a29682a202982660d6ad6622488863e4800a3cf996a16c9f25296c73a1d1808a003abe6224c0a60d6ad6664f996e65d8efa7dcaca23cf400f1ce80a6099800e0a887460228382387835a00288927d186ce59787ea7c985b24f7400f029873a1d1808a7428df202282667d18b1a203a31e0038086a799c15003c08a801800e3f3a1e213ca149221c35a221496f35f99d1206c35a65d44ff203a54912addc613d9f25057c4ee75640a7029962d039d7fe1d140a70298f8e5cb84fe05797265a08f7a13f87460028f92327972257f80e656bab7a8c1415f5a08efa057ad1a1e695ae1e09c3612a808a5ca471f2f58ee1193c25ea0741c30ef86f619340a751c835e02996e251c8f8e56b81c21c7896e5c9471f58b8f8e5cb8efa1c780a22068f5a390471f5cb8efa2e3962e3e38b9a13f9682057879e8bf8306a68a7762d881ce21496fa5758a920ef85c62969721070d5ae02996e251c8f8e5cb972a3dc8cf24b091c669296fa13f879e0b5918a1c740a751c835e51c8f8e56b81c2029972a25bcc9e13f40a7055962e3e3896e028827e3a480a65a0496f3e38afe2e584fe1e7896d070d4725c981c25ca8b9e5cb8efa58b8f8e13f815e5a0879e8bfa9a29dd8b6207388525be95d60ef85c629697224a68d7e2718c8e9024a5b40ba9ce7f641c35cb8efa055962e4d38f8e2e484aa39f874e3fc92c247aa3320288b969dd907a59682d605796820d481c221480a620a9986097a6a22b38a5941ec67e13f4f8f02596a53e0cf825cd8d3e5b94f8334d8d3a5bb4f7f3a4a6b25cf4f67563a67256e4ebb1879e253a3c35e5404e4358b83865964e1f387953d38cc35e54f4893224997537cc6faa2b4a9326a8a9135dceba0a84ce737ca42d310d03296f4c23097826a3a380a12f2c2d61e78f128bea776)) (q (ReplayFast.packedGroup 6 0xcbc3360cb93525a195b29ff83063dd8daa9cea73e1b196fe2a88b429f0817202896e628994d10cdcace2b98c024d5941256d432f2e4832e4cb95969ff8daa1b1967a05c89be59d8bbe47083350cbebee20d92c248a8bbe26789be0cb953a36f432f568abd256942cf2e496825c895ae0c18f76aee92ae4b0915647182ce57f84b258a87325968323179a57d0b3d34e9ff8daa1b196fa05c83365b841a30d9830208587e62e4822605596825c897261428f7634dabba4ab92c24af90ba44b9156471926e068965a0b08efe1dcac261cb818a12b859e1648d7a37183e65be869e0cd8e0e1b996e25b195d6282a799068cb9208582265a09722aee92ae4558d363dd850a5c983021f981563c881a212b857e1cc872e179832e75f86ae57585ca3239eb6a559eb1068c7e6068aa5a5be41a32e49682aee92be49b90f64b091c64ab8d363dd934e0c08bae1f983365b881a226d96c667e8cfa0288a263e791720c889620ee85ca575aa661ed82ce9ec43bb1438e120ee8c76323a63257541a35a0abba4af926e34d87e6068818a167aa6635e93be57541a35a0abba4af926e34d934e1f988ea06883c217295d61ed9d7e10182ce1948dfd0f0c3c23888d7a32383f257548eb34d859ea998d7a57585ca0f0433705989aa23688e9085c22605589d20cda98e085968a56d96061ebaa62086a70e59842172e482165a195965798d365d785b206281ba59e8d8626f83c1085c21656c96021ebaa62086a70e59742172b98b92afb92c248a8bbe26f8216a6598a1085d58a08595f50cdd68256b87aea98975e59681b60cda70e57f49d30898366a63850b5a0972257f877a628422705582260e28509209ca0e09147df19b866a19492411c6ea8e59746c71ea9fca36f450b142835ab109971142d43269d9b026be850a67885b212c835a65c87ae086a7fe62e9a4295f901619580fa9ee450b1ea835a65c8dbe06d89867f2806a01eacd605c8266735420f1ea820e75f83f217f8d45083cb9608342270e282261f7871a34f82264088b9205583063dd850a1b190a64aba81e3eba8b2097826a39a882602846c740891561b199de0d6962a65baa6268f46c71b1897f0d6996d142cf760c1871a34f81662e4835a25f874e1ea87a21eb8f3e64c84b2b2682ba1ba8efe4589166455a3ba43d90b24ab85e6142a81e3eb83bab73497fa928225209e7329cda3351c6c156089871a0d6ac4265b471b1f78af642890223dd835a1c68a0e420aa4a1d387a21eb99323cf82ba1ba8efe58a84b24579d9644da3c259580a20fa8cfa538995298e99622e9884a47d82466fa471bb109955091ea562a54227055822623e816634f8d6e0919a7250096f6028835a64fa7fe0a59cd601a80fa799870a664424708988fa35b8246177c30634f816623e87e6aaf92c242ca81e09782ee7359e6687082561c686520de42470c188fa35b8d3eaaf92c242ca81e0bba1e1089c1562ed824669b9a725009a5e34d96f60288a2a2e5835a64f87ae08943f33c88406ae9a435091c1560c18f760919aba6bd942ea2c87ae9ff8172aed9fca4ab99de39091561cc962a179a57e68f42472ed835a09188261f993c20288a2a2e583f250a897e089e7fe05c829620a8bc25418a662a880a619b835208980910fcd3c20288cfa1f9835a3dd830634dabb64ab92c24ae92be45591ae47f90f649b85de27483f20868c6296593fe66da7fe16c84b20a585060c89eed318d2fe68a49d32e58cfa1f98f222748902452a8d2370817220a8b5e2d89199274d9526448c8a16c84b23848e22494873235e899e65885e68f6a4d1177d1fe2e5abd20ab85de0fca7fe24ac1727f243f30fc9931177caf6b4699526588c8a26d85de907990e0bd87b62a88f45209c35a4f080a2a63882650a897e9ffa7362f048270c18b921fa874e1eb916a644424735b826650599569ff93c2005801a028a3de73580fa01a807236d8df1083c8263b6a3222998656a9d4157083a766083815623e817e24a824640881662e389d22e88ae60e49b5251683063ddaabeb2a94d24ab94623189469274d022059968222197eea9887ae57f9002636965924ac20e24a8247091972924ac20e055892a51d947220e945924ac20e24a83925c8492b442820f055816623e817e0838382408838a22197eea9895161eb94f240098da540420f055816623e817e35b8382119838a1158d325458306aaf92c279990b25e54157274902254d815651688ba51187ae5fbaa62086944e9c39455055d53627498d60e48156408968222187ae5fbaa625d7820e57f9002596892a636c4b21db9e0d635c3925b8553727483820e2902254d951622187ae5fbaa6253c900254098d312c98bb1ba876e82f55072e5ab01083cdb2083a655318d8662358c614bfd62a67149d311989d24bf950651f947251e945a2e48d362b9abee3dd92c24af922a43d8bbe0d9a37a26f9446518946a33e8be211b944e47885b212c8322141550744283925ca510b0e48d36) (ReplayFast.packedGroup 6 0x887838aafb84911decf0a407a64a1ea82ae32446e7407a7351b1cf0a42186b25a589e25aa46b3406a5bd17eea52a36956672e9561143c50e6a7457f60c83925434547446936e527450f02598e9102c6ea83543f30a19f5a2b192850b9cb760b943c334d84b216ca0a6a95a1750eecd3e2e28fad0ebe37a603432f2dd9b36afb43230e494c90b3c76e62841ff54680a1068c4b2169a84e823843a809401334b8011055ce6a39e927602840a705581a2029957e5fc977e07f90221eb98525fbaa625f6821a634982907fc7ae61493b6115a7fe07f97da08684b262e982a95f9016195823303e9cc507fd3b69ff98f608c86c634e817262c40a70688156029957255e95465568ae607f957640887ae55697eea98954e400a70e55541ff2ddabee20d92c2559922a2efa37a27a89be5589442071e37655a40a7068815602981c6b109779071c0a60688156071ac425d641c7b44ac42ace90225d3975612c86ea1dbac0ea92a0d601782861029cde81f40a7068815602998465d6984e4de984a2dd8d360e7949a9ff82325ed85b24fd98360718e6a39e80a20a58afa4a241c72ba8fa24b0922a9fe99fa60e40a7068815602993b263c977a639abee2ba8b764b0883648a98ae0e78bbe8de94ba26f98929ff975263140a73dd81a20558bb62bd81fe2dd839e0b383224eb97769ff87ae0cb97d208684b200083ae02882960718faa4b0922a2ef899e0298d6e7bf82ee83240a70a58b9605c950620a80a5071cd2a34f98aa2e58172071882a2558aa2b5c43af2dd8af639ea38647892c20bb922a47a86b22ef8a42267887e62380fe544432f4eba7fe08c86c634f817262a43230e782ce2dd8af61868fde34dabee20d92c24af922a43d8bbe8de899e26f832e0c880a20cd87ae08683ae12c85b2141814e8268d6e08e8cfa06e98810ebd62e5f043375ae97650c8caf62ddabee4b0922a2ef92be43d92ba47f91ea34d8f7639e8f9e0c88a4298682ee09b84b216c86b21408c820eba60e88a432f0cb823236f432f5d9abd25da43232dd8af61f5a37239e8f9e29082ee09b86b23208e0a88aac0e463916e1e542cf2dd8af652d9486afb88364ab92c24ae94a643f922a47f8bbe8de89be52894aa33e8daa898abaa028948e0628d7a8dc84b216c855e52583e637041ff4e898e25dc8d361eba77607fa7fe006823213097ce12c85b262e981e95f9016195a7ae9ee41ff1eb98e234d8f7652c85d60b3821a5f384b262e981e95f865607f42cf52c87ae63893a214c8daa62f89c60b398ce0a5a7d27c482ee84d42cf3e782ee1ac8972323981e79a979908ccdb606d86c601ec0fa261807a5c441a305581a255c957a55f955a2dd830a3dd823255d90222aead12553877ab25aa1a4599156559922a4ab8a0e5468faa0288d2a33e8e4e5588db2a36956908cc30a2b98b76afb88364ab92c25598aba455922a2ef89be55aabd255382271deac95068c156068a92d083ccfa02841a305581a20dc9845068c1a2055820e0dc90223dd830a0ad8bb6b4497ce12c877a1cb91664308332062819a62f8a0236ca666a90823a2618aaa2ce8b5aadb420f0838372639420f0dc98e234d820e5f384b21de85b2b0386ea60787a2824aa56853420f0dc98e234d8f761eaa98e08c820e60786ea1dc897287098ce35b943e33e988aab08c8a86f420f089820e6334233638979a1c285ca323a13e84e943e496422739e8b828e18f9e4ae82ee47f86b29868c76322979a98a8106622420f1ea9d7e1ed8406570820e19686522a8849a127a8c629842172e29c65068c1560dc843d055c22606881566c6ac4256e415708981a25ca973e2b98b7a5a381561f5861a5cd821656e87ae08c960a08684b216ca092823876e599a57e405865a195865210ca0a27bb9f961c3908ab2142334d6a7fe1eb97367f28daa05381725c18f825bb89be9fe88da9b742170899b1a068c22605581a208c8216b109595085c21608cad120b3ac4256d42cf3dd83064088b92a92874e1e887ae56283f2a86916645595a248a92ae283951a3ea80a234a8cfa393959e36ca8da56942330d982175c98216b1095ad085d6823dd8306408ad1257f84b21de872e457916644d90c2085ab3a59642174288e36b0995d6062819a5be8a0236caa423948e4e23b8c1d068cb92089815606882ce0cb82164d496865cc95b2580a7fe0c18f762b982325bf8322459922aa36aa525b299fa5b9432312c830658a87320c8965d08cd3529ffaccea83965e08c876ea8696e5085c156089821606882ce0cb87e634d83ba5a2935656d96060cda7fe08684b216c8ace300a09a2f08d6d0eecd362e48ae60cd932e56595e69ff821a16c93f659c99fa35b9676853a09a05989d61519e3a85982227ad43372e48f76afb88364ab92c2455922a8de8bbe26f83ba0cd83c20fc850b06e86462b083510fcd58a58a95910f0d64e58a95f10eecf220cdacce4c695a256799fa898aa0697092a617e43370ab95a65af96da67ea7fd))) (q (q (ReplayFast.packedGroup 6 0x418a73e09b97d2291ad6e20090ca5e748cb4eb8afe2f08cfa91e988e1f9a8da3d7926663045872dd9d8a4b4a21e7558e6aaf5a3ae42a87760c1838a29697a24d485e612c84ea4f796020c9825e119867a14c83c636d43af2dda53a16195562baabee20d82e60cb92c26049816525922a06ea2620eb458794e8b7609d83920e296c24b094564ca93de578922a91e8db68de80fa0f19dca5924103029815a02981020fd98f9040c0a604088ea59a41032dd80a60409582afb8aea4b088360cb82e648a98b653098ca8de88e28cf9899040cf7602981020e2abb64ab915658aad6a58341033dd8b761f983920e294824d7a47aaed92ae4b0915648a962a8de960e5b5a73a36d9fca2c081022b08cda02088c911bd59a029846e21f96a911bc5263dd8b7611b8762602906a3c092d24b7a8ca887922a616a7266178cfa3669bd627a858511bc46e0e2964511bcf762dd8f0276287760e2952e4b7a8ca48a8a762b496de11b4a772dda8ca1dcd69a29d9695149d87a0e296b50f0c3c21498772250e842650477302989421dc4b13615836665145270f080a60568b122eb849312485252ebcae63dd8b7620da53a0b9abee4ab92c28b3922aa85a5328de992a64b8d7aaea99252c4cb1276292d2887abee38998f12c4e84664d43c302983c22c48b8b5a1838a6124b132dd89425a48f725a28efa2b98d36af592ae4b0a2ce48a8fe28de8bbe35e899e95c8d8225cd67a579a25e59c494314b89228038f722ba8b763c08d36af592ae4b092ba8b3922a47f8fe23398bbd248c38a613452f0e298550f0c52e02990360f09646597966a1faaca64f743c314b80a640d87420f0973a3c087ea4f79f7255d43c3b5a87ea0f093dd23ac38a60b487f0e2986d14bc0a640d8742b5a852e597abee0e292ae60bac6e5ec452f0e2839e14b94b652394c252e85b21e2887d14bcaea0e282ba2dd8ba21fa874e4f788ea3c09d8a0ce92d24b592de2c8a21e44d91b6755abeeaaf884663c98aa19186ea6529656375ac0e31d852e73c48eb63e95be640487f1baac0d1edcb162c49c4d1e8cec6994458f02583a255d443b19195690ffd7760cb94850b3df1a8588a3e85c40a70b38742029901e0ffaa9eb10871610e8c261e8865a331443b1d083feb10843a1d080a60ffaa9eb108b8a0b3858e53887b655c965a57f95ae0fa835e12c85a68099472a4889227ab819a5be47b716394e2029aa9e2e28f0a996901e74f8f3e12c85a6178e08e0bd82ee745a8a27bb458f029aa9e2e2901e16394e217883662ae90b6555954e7af85a6a4889227ab819a55a45e356284b2a8a458f029aa9e2e289420e283725d5974e1b884b2169a08d0ffc3fe23a843b1788cdd0ffc742029858e21f87420b388ea2eb8f3e0ff95725ca965a5c895d62e4830634d876e10e8e6a48343ff25c94fa2eb8f3e029901e74f80a25388b823dd8d3610e8e6a3eb92ae45583fe089993110ec0a64078bae3cf84b29898d422c09b3a1ed828651492c6832a03210e9fa51edc0a6407a5ae62187b63e5a32926dc88626d957121fc742029901eacd8742029901e74f80a22db82ce30788ea21f894212483720e285ca5d5974e1b8876eb034c6356c82e65694c1f1d08bafa6480a52e9cb422a8ad092e2d01a0a198852d1c3ea12ca0392aad01a74f49d327889be274969529dc3922ef945e26f89d38dd969d161d49e26fa37661842cf0b387421e8858602942270c28225271ceca2bf92cd26dc43e5dc47b71ed972a5c89c2e57f47b73cf84b253e87b625cc28a63a47b734d9c191e1c646374477b2ae86e72d186b30e7838a52145e31dc83721ed452756c836655d44930dc838a5dd447b0e298310b3c2ce1d080a64078f0a11e9a765ca9a4263a877a678835a65ca72e1ebac169c3447b11e8cde11e849239a901e74f80a22e08f768c492ae4b0915647a852655c965a1de85e1149d01e74f80a24f6981e1de83fd11ec4923b18e6a4079d3e0288b823c29c829b9a72e3db8fa64ab92c245591ea292847a611826a5a0447b3c2901e9cb8f6e1eb9d3e028852609a934e596847a178d62a57f45271eb8f0a407a72e607877ab05a70e5f344934079d3e028a6261ac877a1b98cde124957257f965a5c895ae1e198a1124c49264c835a60744932e083fe4ababba53e43ff3dd91560ff97ce17897710ffd15658aacc10b3c742029849239a8eaa3b188ea0b382830ff82810b3d01e74f80a22db8ad21498772407a3124b0922a2ef899ea6389720b345272db8ad20e289b6487a21e8c4852526dcf0a4079c822ef879626789733348bf639448eb1d0930202944931d080a64079d3e0288b6e3c29c8298986b23508c7632e8cca1b9877a124877221fc2ce0a0c28255f4773556836656542cf0b3830a0d99576555954e1dc91690b3d58a55195b20b39591124c4920ffc38a0ff44932b48b6e1e5922649b921e124838a4de983661297b629d89e234d85b238547b70e297591e5c38a0dc8bbe5dd89e25d84493) (ReplayFast.packedGroup 6 0x36084b21df85b24b492dab0390f2887910214185023e8855a305805ab1f40af5b0a055024c0521f9809202b85b217585ca52c94f2539827695192ae9a9a86102bc0ae4e894b207d846314c801600684620cbd2ae4afa2ce49b9d8a56a981eb1898bd07dc21a73397cd02bc2765b092ae4afa2ce49b9d8aa1882d63c4a2fa1af835273495fa02b846e0288102073858a07d838209a952a35f9f1d07dd47256a96f9040ecc657f40931f98d3601480a60cb82765b081024ab92c2172a2ce47a9d8a07d99b666080920b58f128bea2ba028a2f611b41f7b4693fe07d40933dc8baa57f82c666d998223f8da60b586aa3c480fa0f199ca20095fa21580910cbc7e634d80524e8a47a005801a0cb92d28878463aee8b6a2e092a2028432f4e89d8a98f81f65f341031f98d3601482765b092ae8b39d8a040802224093fd040c7e601480a607d99b604082d6a34a2fa028a2f606a92a107dc7e6b46853236d81b6596807b01e9fc9040c7e657f99b609a82d63c4acce57e8dd625b9f1d014c102014928202596b1014c10211881020a080a6014903604083fe0c481f65fc957e3be84560cb87138bfad1a0bf97e611641f75b0ad6a1164053040828204080a60c483fe01481f60cbc32e81544b7115947e0e4957d0cbe63e36084b216c877e5b092d24b6ac0e60aa3ae4408ce907dc10201480a60ff83121f981f62a8832e12d80a23b287120e284564ed8b251c4d57e4d6839214c947e0a59fca0208a6112dcf7a2b48b6e12d838a115982a4eda47a06d8f021dd8986161c99e4b244b72db8ad23de957e59983923c0877651fa8ca4b281b636dad965b4432f086832d07dc3fe0c49cd20d283522d0818a07da73a07381ca11582ae5c192a2b6480a107ddf5a0cb405302983fe0c48f120b5879e734a2fa1af835201480ae07d846e02843ff641838a5d141f70b5879e0d4818ab6481f60cbdd0e1164313614838a5a341f70b5879e0d4ad1a07384565c1410307d810209b82e70e8887d09bd3465aa410307d8b8a07d84660408492b4682d67d693e21e7826e1df912a04081f6124879e09b80a640d84663dc8b760b5a2feb46acb60bf93e27d685e6194877e1ca91564ababd673e9ccd07dc2e6040826e0c481f66ab43132dd831255683720e78d365d6949aaf5a8d2b46acce4ab818a5ed905a60f43133dc838a0d98392565945aaeda8d2b46acce4ab818a579905a59e42e704083123c4826e3dc80a60b987d6025875a40f83a60e89116510956e2b48836559832e98fa8aa3fa954eaf795690cbcb764b492de887922a755a37a39a924e55842e709b832eafb92ae8b383f612d82e62ae83fd12dca722baa4e21e095450b9cb76afb92c248aa37a4aba2ce98f88360b984b60dc87965d397668d6976912dd56655395628d695690fdcb76afb92c248aa37a4aba2ce98f8f722e883660c1838a0e4958a56794460fd8a6a29c91723f888d635e8d7e97995a50fdc836318a35a568432f04083123c48f2a09b861a0b585861e7a2fa0d49cd2b2d86be01480ae179865211b80a22898ad212dabee0cb82e64aba2ce98f84ba0fd948d12eed1ab3397c512dc3920e288368bf82fe0b5879e0d48f7219f8b762e8abee5b082e64ab9156619873212d84ba237914e1c4837a49f8d6e215944e0739469215c79e05c8901161c1020c48f1209b8b76029903e161955e0e7949eb4697ba98f92d24b7a21e48a9d568de8e6a4939859161cb760e283925c7945e2c0ad1a5a595eab1ca37911bd3d64a8431309b80a640d831207d8f722dd9aae11b8d36af592ae8b3a996949446f24896890c4c0a640d826e3dc81021d08312b59a8b2afb8ae64ab88360cba2cea85a63e94c8e1e3189446af795890c4c26e0408aea0dc838a0e7846e028856e0c4977915bcf72a8992b111bc38a2ba88362dd837211bacae0cd446f04080a640dad650fdc1ce52a431352e82e6b3398c509bc0a609b98fa02983f609bc0a609b80960c4426f029826e11b8102029856e056abee4ab91563c48f760b5879e1ad85e68bf82fe1cc84b216195825838392b469481161c38a0e794c29ce97dd15bc0a6149446f04080a6149815a0b5879e11b95825d083922b994820b9acce5c2446f2ba838a0e7835253081ba0b998c907dc09607d43130e89581040c69202981020c48b122508b7607598065d68d365c5878d075c366075431309b8b8a3dc8b760c498063c08d36af592ae4b0a2ce48a933e8888fe28de983e5ed8d7a60d81ce22b83c315b95590c4c3120e296410c4cf023dc8b7609d83924ab92c28b3922a4cfa2223f8a37a0e2967a35e967251689fe25c426f615838a5a441030f0846e040826e0c4849115de9325dd43af0d9a8b50c4c26e94e831215d95550c4c366a2e426f0eb965e2dd9d8a4b4a21e7558e6aaf592de48a92d644d8caa1dd8f023dd8ba216193a64ea9576aaf8d2e2ba839e62a92ca52d88ca0288a265e0884619198c2a36895e2168856623920239c82fe0c4830e)) (q (ReplayFast.packedGroup 6 0x2e58156260906e2c3976a3118d922138c7e315a8e631c83e646241ef551830a07b40cb01e805a19f81ca1e6838a07283060d987d63dd8b7618693164c495b63be8ae60e4944609d80a20b695a60a2921a48792228b3a21e469a536af2abd6aaf8d7a2598d8e3628e6e39d8d2a568920a2838cfa451918e392959e31d89b29afa466223870e03288110b6cdba0df893d0a2ea52a3695a233e959d09dcae62dd8ba2289951a4ab92c28b3917248aa5362358bbe24f896256941cb0d9838a5629f7e56d407b016879e0b583528be9cd201e828a16dad1a14c81ca07382da2dd839e52e94aa15b80a28f7aaee528acaaa36827652942db2dd957a510956a2b989c241c8bbe09d95650a2c07a8bf82fe0b5879e016821a07b80920a291b1024c77e12cacb282f8ef60bb80910a2e2fe2d8879e8be846a1aa8b765f584ba15b80a243897beb2aa8da09d97c107bd54e146957901ee2fe0bf82d61e79cd28be8352016807a16dad1a14c81ca073838a3dd8b760e4947a51a81ee028a3deabb9462b2aa8da51982774878156887abc907bcad22898b762e8947a51a951a4ab92c28b3917248aa5362588bbd01ec38a1e7821a3dd807a1df98227dc9cce8eb8efa16b92d251ea902b33970101ee2fe2d7879e8be8f7658184d20e4944e1aa807a02890e257bacaa57c8856283ab2d01eecce57d8ae68bf8b5e0bf879e8be8a265468e7a53492c257c8856381405b2dd903248bad6644580a22898ad253a805a01e83725d8974eb2a84b25d986b25d390322838246829a0d6169974a96f8e6a0bb8e6501ecf762dd8ba2558954e551acaa1e4830a08995662aeacb2459a3ae2838a8a48a90c248092d20cca8da2358fea062956a35e8991016cad20e2836640c8f762dd805a5629822459a3ae455922a4b492ae2ef8feaaf5899e7fc405b1d3ad25014c0520169a76014805a1438052016972a014805a63a828a014805a01e9a4201480a60169b0a1dd98ea0c19d8a4b4a3ae5e884ae014805a6be80a66c298ea5b093de6788456014805a50c853236d81b67f283c65f8acd6261407b014805a63a828a014805a63a9afa0299b0a5b099e2b468455016c052029805a69e80a6014805a01e9aa202bc09663b407b01680a6014972e63b881a01680a6014972e63b8b926bf8f7634dabba029805263b92ae455838254f807ab59ad6a691962a679407b50d87e691e80ae691962a01e99e502bdafe0b5ad1ab339f5a6798dd648f896e5eb405b1d0805a01480ae061d4fa5c840df0b08a260c28ad621291f6aa590be25aac2502bc05a0148cde02980de40d805a3dc8baa01480ae07b95725dc98e60ad81861e0830a3be8af6a85836a4ab92d64b794b222aabba54690c26298b0a028833233e91f6062988a211884a88b98bd07bc0ae09d92ae8b39d8a07d81ee64c41f78b3aa16a2c41ef1e682764aba2ce34d996e56ba53695c838235e996253581beaf188ae90d8d6e33b40df0168052337805a3dc805202b80de55c97720ad8d3606192ae22aabba3e898a62c28b8239a80a22bfa33a4aa8cfa6228af207b981e3c0978229b836a21198be52c88e227d910d07bc6561e689c6570841a1ab41875dc830a1e082b642e91568b397a27628b723fa836a12b981e35e94b21e681ed037c05201680de02883062e480ae3dc8d3609d92ae4b090ba455a2ce42c9d8a0618306014874e1e093ca56b99320e08f1227194d607d825e0a5829257095fa0c9a7b20b6814e6c941f72bf8ecab3f8a6235ba8c673540df0c180ae3dc82764ab90ba455a2ce76280de061d7a23fa8fe6b7284ae35e8a8a061879a22181ef167818a06f8332658418764c835a59640df09d92ae8b39d8a4af926e4b091ea42c915634d83062e480ae3dc8baa1d3878256b993223f826a4f68f1222199560c98e6a0618aa23d88c760378e1217284da61d990d037cd7a35f80dd061cf1290aacb657e990e179865217287321389ecd02bc0ae5dc97ce740915a08940af5b08f3d016c742014805a5c8846601498e2061ad6a6769a6e0c180ae0ce9915061c05269b942a1f9a47a9dd801602b81b67f289863ccacd61779ab502bda6e0c199da08684b21df9f720cea0be3bd965e0bb82d6024d5fa744405b014805a5a0984601482764af926e4aba2ce0298382545809269c903694dad6a36099bd024c05234d8f72024ad6a66f8d8216ca2229578fea3849a163bd874e31d82d606186b5024c05234d940202987e691e809201ecdb606d8079024d4021f9a47a66f8d8216ca2229579b6a6858ef60b5acce57e8dd634680fe0ba405b01480a6024903634d805a02b98e64e894b207b93de5f3832e14ca7263e88156629405b1f5832a18681e6b5a81f60ea97ce43190d201641f709d96c24aba2ce76299de66da572b3399d1024c05202481f602b93a252c81ee4f784625f341ef1758d3698f8d8212c877e4b492da43c910249b850615881ee3ec41f71f5832a18681e602b83aa43190d2815805b34da63e) (ReplayFast.packedGroup 6 0x5ed8efa2b9849660186ea1e2ac0e911906a4b285a631d92d2267978e88780faaf5a47a34a84bb1f98e55125c79eb3386aa8be983eb40898260d446b0e2811e3dc8b765a295e63be8ae611a96421e2906a11c92ca4b492d6267a21e47fabd633c8d2a59d815633e8b9659c8b0e26ca5b693a967a57181ba46a834511ac79eb3386aa8be967ab40898259c413f09d80520099aae2bf8eca310869640c8f0e108813ea29978d09dc46a09d802615f80a20098436125955911ac2761d0802602880520478496556968a579846a39eacce11c878a59044970e2856e613446b3dc968a579967a546846376391e50f0c3c210dc3920e2945909dc026014827660c80520099a6609dc0a240c87ea2b4ad661d393de09d955a601906a4b492d68879136af2ad6e39a8c425e3427740c8f722dd838a5908f0241a92ca4b4899e887abcaaf58cf239a8d2a59d8c423508276571442340c911503ec0fa439411f1e9811d106c77e11c413f512a93604f43230c897550eac37ea959b76a198436791437f6969dd2751405b2838e4e3948cae3554027009805a02981590cdc79a3509c1232b8cbe17f82023558e4d03bd0323508c4213580ee53840271d08026016805202987a6047832f0cb838a0e794c10cbd5820e49481009c0261d0428b6ce820f7d69ebd009c20e01680a60a2838a0e797de60b94c212c876e00999021baac0e0c387e6835aa56b0b828622ca1e213d9da50c3c21a82f402701490320c3aa56b0b84c20a188b2091822e009801a3918a1233481110c3c052029a0d61b882ee5ea9f0619ca5bd0a2c20e0168f762dd8052029966a560935e58383060e484b258a876ea86948245991565bc8a0e48a92ae91b8faa39a8d2a0a297428e28156028a47a33e87e65b58246395a8da829970a13c81ba7eca96608f428b01480a640ca5be35095da09dc4d603b420f1d0805a01480a61e78b760838aea0e2839e530acce240ad26632990209d921e887aabe8c4815662d4277a94a8da62d99fa626420f1e78b765608392520acce240ad265c297422b981fe487a21e91baabe05596f107fea52a3696f267e96d5016c05a1d040cb365a3e6a40407b284adb5016cf762dd8052029805a01e80ca07f8aea0dc97563c0877676292ca4b492de1ac899e887922aaf5aabe34a9766083abfa5daa8da0a2976202887da5469779083d7561dd87d25d384b2b49977a1ba994a82f8c760a18e4907fc0ca3dd8b7655195560c2878e0ce8aba4b492de553a21e48aabd6aaf8d2a559abfa55aa8da55887da33e81fe55e40cb0e280ca0d98b76564877676292d24b7a21e48aabd6aaf8d2a5688392511abfa569a8da56787da33e95b65e180a1032c3060d9838a564833a562407b016805201e80ca08387a604792320e787a652594ba4ba9d8a14ca6aa4b48156887aabe529420f014805a01e80ca2dd820e0c3839e09d8b7652594ba5239d8a7b0994a4b4899e31da21e3a48e5509dc7e608682761df84b2733a0be16b94961ba94b90c3cb7601480a60b182ea2ba8f762dd87ea1d393de12c830e3c09d8a4b292d2267a3ae88782461c8abd6835868634a82f680e8e561fb9d290c3c4b22dd98267b0a52a26792d2091a21e829a0d6af2abd616982f63cb84f25e29d2a83d84967ec42eb1f9821a09d877e12ca0be0bd82ee7479d1201ba47909dd7b25f5877676286ea4b4ac0e82fa21e137abd5083c0ca40c820e0e794965239d8a4b492d68879136af2ad6e39aa5be522420f40c87ea1d393de12c820e07bc4b28ff8d4296f81ee7d68cae1089d8a835a03ab0c92d1083d0322ba8b7639a8ecaaf280a24b08e6648a82ee2efa0d6267824507be3fe96f9f5aa8a9789032cb765559d8a4b492de887922aaaf956603287a6047a66a510956a270a8da6f5820e55840cb5559d8a4b4a21eaaf9566af28e6a4b7922a4c38f762dd954e0ce82fe032957a2b99ec2546815626780a233e85fa558956a27988e29fda6d651040cb553955640ca3fe350a5be32b84225529f5a2d1407b016805201e838a9bd9f724f780ca04783929bd9f724f794564b9947a1dd9d8a14c84724b48156887aabe519411fb5a81b636d85b6234898603e83c604740cb9bd9f724f780c613496064678472938a47a4b48156887aabe57c407b016805240cad6a40c8f760e2830601e8392515833a51340c71dd877e578407b0c187ea1d393de608833a8eb92d23fba90235e8666594405b014805a01e80ca07b879a09d83725de856e02886b215b8b760dc93664d88aea0b6976a0a2921a48792228b3a21e469a536af2abd6aaf8d7a3638d8a39b8e7634a97660cd920a28389b24638e4a31da4660318812abd428ba36aa520cd42773dd8b76551957a07d8ae62ae921a4ab82daaf2951a55a8e6a17e80a107bc0ca01e805a19f8b7618681ee0dc977a4da93624d9974e3be9ec21df84b2b2ca66e1ac856e267830e4b492d6028a3ae8878722af2abd6aaf85e6b228e5a39d8d2a34b97660cd911e)))) (q (q (q (ReplayFast.packedGroup 6 0xa1886ea1dd9e5903bcdba20c40df1e9a66a0ab80de03b80fb055853103be6aaa1840df1e9965a14c87760558471024c0660208f7216d809202887a60b5a2fa0d48532b40818a07380aa03583820f3952254a8ab633c40d751c96fa41c96e102ac2962f0882aa9d865a29940931e985b62e48f722ea8a264f0951a2ac94724ab92c231da2ce61991ae94d88d635ea2fa1fa853220c96fa41c96e229e96c603595d60f1a631020c3060198efa5f98101019e76a5c9405b020801200980520378cde01681e61f58de202480aa63995725dc981e3beaa160ad830a65286ea4b592deb039136430869e019833102ac05a0248f722e4830602a81f64abaabe3eaa8b20d6aa165e196e259692d2028abfa33ea3ae5be96c65e8884a2bb84de97e9c461f99c2902ac3062e480923dc996e56b993293986ea4b4ac0e8eba21eaf697a1024c7761e09931016cf721e6805a63995726119772a8582b60c2878207d92d24b792ae8eb90c21faaabe546872a5e8833262980a217984ae0628a0e33e8b96a9d809202a823d016ca320c18b921e68f72016878207d92aeaaf8faa34a835aa2ca38a5b8a4e602892d21f7a3ae5f884ae5e8405b0c18b921e682da0ab8f7265b95ae6588efa4f08af602880ee03e825e19582920a595c28f6a7b2643870a01690aaa0783261929955016cefa4a492d23d0a53631d8c9635e99521678a1233e88ce095805903ec30603e9292887aabe91b929665540fb3be8f72045a33a03e9955045caf63be8e6a198aa3a98d40fb2bd8b920598d3e33c88da4b090b2471a81e24682ee2009ace3ce40ef2bd8a9e2a8aa762be86be90a85e665483e6643870a32580da3d0928e4a4929e455a21e43a87323ea84e612140df03798e661197725f38efa0c297e5037ca320c180de3be97e68d440df25f9725020c05204780a60b180120098082639957261197ce3be84b299b97e64b482fe2c5a21e8bfaabe60782ea62986ea209a0d5020c05204780a60b180123dc80262e48082037968269c99be6858af61e286ea939a446b0392d231d85a6887999233c8faa03e9a5e34aa47a28384b9037c052009801204780a60b180823dc80de67795fe66d85a29aa9d8a91e81564b499ba67240df1df813d020c11e0b5879ea34a2fe8bd9f5a1faa2fa24081aa0bf80762cd80825a09a7209a8ad901dc0928f78075024d2b69faa7c20374083020877e02497865c9408367793c257f40772a7aa761af865a194808203f80762814083037817208880822998b060f2a91223140dfaab9095033da22025981d01ed81e3a39931018ed4680b405b284807aac740131d080ee009805255c801252c806260780ce19b805a40cad6a40c97ce16b98465f384b2607828a5e68cd2b128c663918e52a9594da27ca09e36598bd033d4b255c90323108d425e68cce1b885c6033811674c406352c957237e805b0da9771004c0ee00993a255c984601490323dc80a609d97720c280120188e6a3aa8ec63b280a22898b82122820201698a60ee92ae97f9006235893e62f406300980ee004981e55c82765dc805240c80a63108d425e68cce1b880620448f020ad98461e08f720c28c425e686e28ee85e640c8d42333988a0368af232f8c764e898be03780a22bf869674881f219e8f06368825e0168cf6a4198a5037c7823dc8b820374113280a8e206fa6fa261886e04440635e6981e1f497ce6cea065004c0ee009957209d9772014939e4e69846108a692028988a0b08e6a00494ea5f340132b78b8228987820c282b63dc8baa089915e459915676590c248092ae23d8a4229283323eb8062098818e066819600442c39a4842255c9846310979a53a97ce12c85a6178ac2e13088b24f9427701493a26119032047ad665f3981e12c82763aa8ec619b828a5e68cd2b128c662f7805ab54428b1b885a67eea08ea959e3509dd8465f384b260790323108d428ff828a5e6424735e8d961999a8d037c2c23c08a262ea80de93740ef1d0827622e82760098052091868e0d6832a2e4965a3c09d8a9a692d239aa21eaf5aabe34a96e228380ed091c2760ca80520098cde0d687820c0832a40c8f72b288f3e12c9822a869f72459a3ae5b88a8a43092d228383323fa824614da0a50cdce6a310427700980521d0827622183361c996810cdcdfa40c8306a18ad6a0ce810109dc7422e48026014827664f95ae0c1833664c877676292d242aa3ae88797a23fcabd6aaf84ea39a995630883250cdc026014874209d993e0c195ae4f290322e484229a499666548ade09a9842399995639a8a0e3108336643991216984b25f2a0a648da27a2a5427740c8f721faad661d393de04f9682685906a4b492d688791363fcad6e39a8c42664413f0c198220cea3ae4b4a9023fa8d4a68c402704f802609d846b5d68372556427704f8026075413f04f80a6009969204f80a6009852d04fc692009813e59b802611e813f00983c204f82763dc80262dd8052029811e0b1846a613955a) (ReplayFast.packedGroup 6 0x3c0833a47c80830bfad05016c012025955a42d930e55387360b58f128949f5a560805209b90263aba3f2afc956697c956e6069561014cf7a1d585aa360a63e4b492da8eb910271385620bfa609009c0121cd959a1518052009805a020838a61e97ba41e9872602875e01980923ac90121f0986261789a61ba8efe0ae8aea2e89bea8318a12616884a47d91b6473913e971a4ce1549655024c0121cd805a56685460148026020838a61c980a1ba987a019875e41e97ba83580121cd82e60e2987260286ea1518d9e02440a723889f6abea7823cc409382fa0ca3fd8d3a8338c2e3618dea61889f6831408300487365ad806602080121cd955e40487c25a681663ac969e59b95ea12c96ae4cc8092944969673895262e6ad622ca93964958c65024d64657a95cab5383ea17da029020c01201987365ab96463bf966e57a876e2b9955e2de84b23e1826e024969a2748bbe4869156b2687222c7808283ca0d628289f61a296968e7969d020d6ae3678081024c9d622f408357a85b25918efe59b876e2b984b24cc89d22ef921a48890fe45591fe1c880823fd80921a18f428328de683340931568556361818aaf0969d020e47a0c380169f98dc9019cf862eea28a0fc9f5a13081423f29ea9016c02601480121cd8546566805a0e2987a4e1a5b235e80663ac967e3178aaa41340670048736009959a1518052016838a61e8f0a40383f23e1907a5ee93863af82e616c8066b3e87a27488d426168d9a32e80123af8d4231d873682382ee0bd89ce7bb8c2e1958d5d019d80a5eead4e7af9791016c0121cd96b657a966e591900e0fc84b2019a43a0164067004873659b95ea12ca5b2403964655793323af826e01986c61e888be9058d425a68a9a32e864632d838d019d64657a805bb539ebe572402701480121cd959a3f787c60868026016838a1d9907a61c980a1baa0bd016c06659b4027004873656680523f787c608685460b180260e2876660c97ba41e980a91e8016020a43a107805a5e440833f782e6360833a83782fea828dd5009c0121cd8fde1f1821a0b1970e57a966e009964612ca47a90e801610795ca016c3ea80b40530048736151959a0b59aae7d6a2f6014805a020838a61e938641e914a1ee8dc23c8831657e94de9eb9cc5020c2d600487365ad95ea55796aeb47ac221ee8dc212c8b7a2b98d7a09b83520f985b206281ba157969ea169105016c0520048736151959a0b5a2f66ab8fde3de82c601680660e287665ee907a61ca52a3be92d24b697e68eb91020bf87220d185e606281ba6188d968efa8fe032856630b985a16983e667e9792aae9189019d5ea5579f7e5ab405b3f7959a7d6854600990420b9838a5ee907a61c8d823bea10a5f98dd60bfa6d5014c0121cd959a014a2521494053004873656682d63c48ebe7d69aae9c185463f782c6014a43a049924a9138b420d1a2b21ae865619483b60de82ee57a81a257240533f780260b9838a1d997ba41e8d8298f85b24b492da8eb9102397402709b95ea5b0955d004c012016850e004805a019805a0048052009811e01dd9726c398e9009c0120168026019c4565ca4027004805a63a9b1600480a60169b0a69d8f7a63a99e2608a3ae4b480520198efa3c09b020099a41019c77e3de897ab398d7a1999ad9016c0a601680120ff405b01680960049271016c012a4a80660168012a4a80120a0805200480762ba8ba20c484560e2845a3de877e60a8f020ae808263fa52a1ba97e665292d6b038b162c88c7644d91f616992cab06887a5e983e6aa49895020c052004838a60a8f0240c84b21df838a99b81ee4b48e6a3b2866e32a80a20ea91de22c82ee83540775a3966655f960a0318f7a3c0962a8eb92d2b39897a5c18d7a0e4866651f405b0168012a4a80670048282014811e00484b5016c0120168066a4a80120a080120c48efa01d8712115407755f9f725824067004973e0e298fd016c0120a080270148dfa1d04013029802600480ae00480a600989de00480a60099aa2019801202980265cb8052047923e679805a6c198ee2e49a7a0c18f7650d93c20288076b26aa1a4559ac24ab8b9691b8faa0558d2a1aaa47a2c39a461f984c21024077014811e0168026029801250d874e3e3a2fa91e821a0b5a8d2b5980160068075016c012029802601680674f3953d016c05240c8bba00980a6004ad6ab5999e648f9a465cb805a0288a2a3b28afe310a3feaa1820e66a405b00480a60099a7a63b9a463dd99e658a916642c915e765923e0148b920c1826a36993daa0783262008e6a6b0814e2208c4215c84c67af99a9004c742009805a26d805a004802601480665a08726611406701998e655c93a252c80825f393de024981e9aa9d8a4b4a21eaaf80fa629409363994b202097ce4f78af63be93a23dc8baa8bea2fe03b85321fa8b5e62f907262980aa29e80a20b89889020cefa1df85aeb2cac0e0bf86ea8bf981d019c082019809203b87a6037817e09e80d6)) (q (ReplayFast.packedGroup 6 0x539e5d047cf7a025812660840630048736009809668882ba6a89a4e1dd83065038ebe03da43a6a299961b8806206d80ca0469a864299842a07a41a6a440636a89a4e688877631a87c643b821a12c8061029c0121cd80264d080966a881166888f0269387763de8306501940a3e6861a566951e5a982ba0299a9a52fa6aa762994a047a3ba4b48c7a32085f28eb8e9eb4c872d029c02600487360259a4e3b48c6a06d96a60c181226a48a5e09780a66a2a81e9a990a5029c01229782921cd8b9a00996a66938f7a5038cfa6a180a629b9a8d029c9f602987ca08e412300487360258026693811f09a8ade2e18a261dd8f7a2ea8306025940676297824b490aa8eb8caa47ea81e0c9872e1ca93da36988d633f81226a2814e17c88023048b9e25287f2ad84117004873600980966939aa20479a9a3be81163de8096566951eb468c6a608877e049c24681b411f0048736009809669383065038116409922e3aba3f26a19a8a6a498425a94117004873600993420259a4e6a8959a547ad1a5b08c69040c0123e1aad637182ae3c88ffe3f0a7069dd82d637081028f18416a0f811320b9f35040c2d61ec95f903ec0124039d3d02ec01229786562bfa8ee2e68a2a0b58f124f5911627180fa57e8fb622781a61ae80ba1039f5a1a988f211b40fb0048b9a28a8f12a3b8afe03e89c6227828d03ec0122e78f1228a8a5e2bf911633e86560a495fa3f186ba02986a503dcebe4098b9eb6340c306d8bbaa38893e36e8a1a0b68a9a2af8aa68a2859a1ec837502fc73656640270048736009959902bcbb2afea8e2280893e06f8aa62ce8b5a08e8986adb4027004802602fa40202b83a20e980963e6861a510955a4c2930656081b6b46875a3de95568ad92e246180c2552a43a55e80de55a80f6a67956103dcf7a8ad92de48a92d647f92d28eb875a2b88396ab18c8631fa8da2c581023968729037cdba19940c317086d502fc0ae0e883a60258bba00980121cd9442556957606dad1a555875203095823e18dbe93d87be55e83520d38ae62ab8ac62d085daa6c80be5528d9e87c83c65f840c300480ae0e8809655680260e99442b4695561d481b61cd95423de8f027628f1e55e92d24b592de4b8954a3afa3ae48a9186a6a80c25589086041a79a4328ac608b8a0a8bda509030cba22b8a9da8de8c2e2c58b0a1ca868a47d8846212843902bc0121cd854600480ae00981b6b4680de90080121cd980a61e8f0260c8f7a1d880264df93823e6861a5578aea0ae80f661c86ea94aa6aa91192d24b592de2ff8c768eb909e44d922ab06869a0f98c4e17c81022ef80fa267985a9e6823e5e480c2110844e0bea292419a131040cb162db97a2b4c8e9d03ed55e2ba8bbea3689ca618abfa30b40f700487365578aea00993863afa43a40980ca5e4811261680da61889b203ba3f236640ef28990de2258c2e31da5d1037c0121cd80ae61b80121cd80ae009ad1a60281b660c955e2ba80de61c8efe1ba80ee61680f661e8dbe36a87be03f98620d4834e26f8b42b3aad02617ac5234ea7fa236a6be4878c7646f890e9e140f75578aea6529d8a32392de5e4922a9e6a7fa2828c2d03bc6ea3bf82ba2baa59632289e24a3994a9af987a2c28daa8e79861037d55e2baad1a602983293d987a1d88f7a3c08fe64b7922a9fe8c2e037985aafa8be2ae28d99037cf7a2ba8a6e8de98622c286462119781035cf7a16140af0e28b7a00487362ee8026151933206dad1a59180ae5ad8f8636f8daa93d87be900969e5ab83520d3826e2b98aae2b18b422d789be02f8bbe87c921e48891be47fa4325728f520538172328969902bc38a00487360098546b46964659b830606d8b7a5c38f7a3c080ae5ab8ae694a92ca4b492de26790aa8eb922a1ca85e6035826e08f823a0538326097825a037969626c89ca5a7abfa5a640df4ccab9603d969e3cc89a65a640d72dea8ca02a40af0e280121cd8026151ad1a5918f0259b8f7a0c181b64cc8b7a2e88ebe02b826e90e80ca04496965a78ae226ca3f25a5884a40996a228980d60d18aa20ac8ac6aa590de3d588d64fc9699035cb422d8a3fa3f6969a34a816678240cb4098c3102bc0121cd96463c0966e3de970e0c18b7aa32971a4b492de42a922a02a8ad25a88a5e19396dd02ae7fa1dc40930a1a0a5016cc8a22840533dea63e0c2ab8d009c0121cd959a00980960e88ec2556954e16a8756016957a2b9805255586de1f8917645f9182455a2ce47f922a1ed94260e58bbe56080923ac90121f0956aa949565024d59a09b8c3a3d689be0718c2d014c012025957a556954e1d585aa42d82d67d68052b0895823de8efa5f982fe0d1818a06e80ca55a40530b58012025955a1d585aa1cd826e01495821eea091016c012025955a42d954e1cd805a555809290e902655280aa019813902ac096555954e55687c6086a70d024c05a004809655385aa55690b61cd826e024900e019a0a5024c096555955a553875656087c6) (ReplayFast.packedGroup 6 0x57796165899636064c9be7b04157055965d054c152578418f39f8419058cf021e981b6026899e4c9961604787763deadae028415758c973a9d69685054d5de583a75a579413f1b29a1104ed61e5b5964a9d69671049cb7a02596ae5ad96aa57a8ae6b1c80ab8de80a9048d5e2594964e3658a81047c7a69ce8ba69cf411b598876e581411728e8f7d027c4f602741130048749041cf7a60840e700480e5040c01200340fb2c0886103dc096a7540ef3b38111037cf063a940db0049091033c01218440cb0048745030c0121ce40bf004873d010c01201040bb004a2d502bd0263ad40a7004925d027dcc23c5409b3fe898691e408306281ce1bb9469019e436101a40e164406326996fd013e6f6360968a5908ae61e2a6f226f89d6278967a59da37659c402751694825b0944d004c04e004802655c873661aa946013802655c806200980121cd8082b0880ce013986a1b6a402004802601398461cd8c6a12c986a16a8082019a08d018c04e004802655c808201898a6611873661a93421748d3a02698e62bd870602797ce1ef80a603387523bf85da1f8979a45d917e44b91fe595a9ee96583e631d988a54781b60418592128a8c285340a702087be79a94ed027c0121cd8026013986a02698e61c18af64d080626298d3a17498464e7939a186875612c87e245d917a45f90fe44b915643c91fe1c885061408152058809e0338efe17683ee90b85ee210ac81027c012009804e61184b21cd986a1d580823e18dc2092a575026c04e00980121cd934261a85d20208f86611900e96ca4f66c7828631a80ce12c86da823408300480be00980120208736547408303780820048026013984663b873661a875a01898a64e7939a3e6861a55c809e0338f020ae86da02998e60269426652a6aa17092d64b68bfe5e6913647480ae94496561a698be6228c4e17c90de9718e9e362ab09029c04e004802655c873602780ce0ae98ee3c0808206d80de01898a65038ebe90e9026032979a030988a03698be2bca90603b98ce2e68afe33881de89f409fb468083004802601398461cd8c6a12c986a16a80de63b875a55c809a90e979a02980ce1f1ad6e0fa913244ea3ae440809e0208555029c04e004802655c873661aa43a5e686fe409984631a84b201898a615280ba48b98ce622a5f220180da757a0c248d84c1018c0121cd80620298f8640487c221cab4a06b40a70048736009804e61a80a652c839a55c40a701880122e78d5a2c380f62838026013873661a940e55c80a6170979a0d8977206d89863c9895903dc012009873654780121cd8026013986a31a85aa55c80a70188012009804e611873661a940e03d809b63b875a63994261c1a459018c0620048736009951d018c0121cd959a0138012009957203780a61cd986a4d085d261187be93d98e61c18062033875284b406302980de1efabd20048736009940e0268061037c0121cd802601398ee54780121cd80264d0804e61a984602995720db9772037ad1a60740df1d69d8a1b6aadd029c0121cd8026547801200987364d0804e004802655c873661a984631a80de63b84b2566806602980ce00980121cd804e61a86da0138012009873661a984631a84b2174a08d038c8e227da7828f5831a30340df12c87561748f7a360a63e4b492da4b8a3ae4409186713872215685621f882fe0c286860629772262981d027c77e5e84063004a4f61ef8bb63c88e860b58dc20408601013c062004873600980966938306503959a54796a60139012b08a4021f08c6a0199a8a12c809e6a498426a18c5e9449a9a43bad4e52fa029027c01240487360098aaa6a694be835404f00980121cd80965a9951e56680623e19a4e0c1940e4d0804e93d87be06d853236aad1a6a683520d39a8e6888ac62d0900a35e8b7e6a1ad02b3a9a926a2826a26a90ad013c0121cd80264d080965a99a4e0c18c6a16c84b2037804e6a28b8e059819243e90b20c9825e09a893a6a4404f03780121cd80260259a4e31a8062566951e5a9806612c80a668888fa33e9a9203e80260048736547810610c8a2621d8096018959a5a980a668881e61869cc619c866ab3e9a9a52f9bf28349d1a7e78e820139422436905e41f880a0388da60278e1a47640fb6938c6a12c934216c99961b8a08d037c09600487360099342018959a54780665a99a4e31a84b202980de6a480fa6a694be16ca08d037c09600487360099a865a99a4e31a84b24d085b20c198426a280de6a694be82340df0048b9e3e18ebe403a5b23f6a4163508d4e2a69d861e140a70048736009940e3c887ba0b58dc291e95fa08c94dd018c0a602580121cd80266a881166888f0269387760c1959a54796a60ae80626a694be0478c6a03781b66a3811a4a390a646e91da0489a923b58b9a0499a8a2e38166a07825e299893a20089a224441270048b9a1cd80265038d5a2838cfa2c389866a1a4ea0d1a5b60c5895a66541230258b8609a8da6a0783262009a8a))) (q (q (ReplayFast.packedGroup 6 0x4947e520947a39f8f763be926211c8a1e1dfa776214944d02ac06e2bf806201380120e4832e9d68bca515406f028804e0f08ad2018804e00488b60e4832e51fa75a515879e327a77651e8efa8cc92064768a1e8b3885299b944d018c04e00483b1013c0c2013ac420e280b202a801201387ae026a776b1d86060318a2a018aa0e06e8b422d7831a0d48aa22b08ac64ce91ee266a7c24adaab1018c01201387aeb1d809a02a80b29dd8606031806e2de82ae01880de03e811604180fe5a1968aa05a97d03fc0aa004804e1eb809ab1d8b7a0c180fe5cc94fe5cd40ff2be87ae026a776b1d811a5cfa7fe1b48efe20880fe9afa6c231d8e6a9e1a7c69f5411b0858a6a20d41175979666598883a590406f01387ae14282ae02c80aa004809a9ddac7618180c603789ba2058afa282829a01b88c20938ac20d240df0ab80b202a801201387ae026ac762de80de04597325cd94fe5a14117004804e1ebac7602680aa9dd86060318b7a045968aa059b3e59c411702a801201387ae026ac762de81168de921a488915647f811a5cf86d2ad5411b02a85ea004804e1eb809a53fac920478119045d6ce53f96d1041d67a5c194fe5c040df59796665989642592ab228f240c72de80a20a881963b9827e0459d967d09f4e7cc92ba1a0a75e8c4964102cc0aa004804e1eb809ab1d84022ee8b7ab4682d66c78f22452a49ab47a8d2b338b56031806203780fa02c8afa48ea4ae30240b30628d7a2de80b22b28ace2ef921a48791ca887a74e9bf967a9c9970503ed6765ba96ee2b9a6c68f240df028819689a9bd5018c0de2758061037d6e626f96d9031ecce0ab82d61aaa8d206a8b5e2d5a7762ee8f32b3a80b22b28b0620a89564668d021b0a82902ac01201380aab10963102ac01202a9612013ac7658e87ae02696362b993269ff80169dd84022de961620d96223cc80c60288a2a20a8b96038962626f8bbe486922667e811e472926e58795de322884aae440c72b988365888efe39e9d7606440ab004804eb1d963a1eb809a58d8ae64c9a7fe2de914ab47a8d2b338d7a585818a589883626f96222efacea4868ef2587409b4079919013c09a013801202a838a02581265ad40ab025838a586404f0e2809a025966e5ad8f7a01380fab46969e02a95e9026c38a004804e03e82ae04180c61e981b6b46811e02680a22848a0e09f813a93ca001031c106004804e03e82c6058800a2de815203197465a4966a3dd83061db94fe229a90e5d0833657640c700280c603796425a3968a2b9990903eca0203e8ac20b2859503ec1ba8bd8d51037d032054800a2de818e03196425a38f020d58f724f4898259d80a204e8a0e3339cba20580de03ea62d031c1520638d962de80c63de989e3fb812259992d24b793d2887922a028a312a368e6a055418f594a75a59e41630b18106013800a2deacce37e81625d196925d0970a1aa8ae68f291d607f416337eacce0028162063819a5a3a8165a28462af2419b37e879e8be800a2de8f7a1dfa9024b492de32aa21e48aa8da065819a43886a9066d6ce8f296d1065cb7a0288c0204595cd063c00ab338dfa058879e8be8b7a582960657986aa3dc93d28f280a24b090e248aa8da57b416357d970659e818e5c041070048b7a58f8106b468162584419367e961d041c01258f804e57781065849ca6585415772e8139041c00a58e8f72b33961658980ab1dfa9024b4a3ae041404f0e2804e004809658696b6049ad1a025804e5ad801258680aa049d6469d6966d02ac09601381566ab82d602595ea5aa96b62de812698f8f124b7922a02aa37a2b496965a8abea412969a0af969d055c0be013c38a032804e016c7a6574404f0668012055819a03280122de804e59a963e06581ba064902aa2f9742a9f8efe0e180a22e6805a04ea2622be96f2a27a7d5064c012032819a01381965a4963e59a81520648c4a18285b2a1c419306e85ea1db80122de88ae064813a8de921a455872215385227ae41975a4963e59a85ea054876e2de8dd65c28d8626f819240a97422b9aa7e3bf83862efa6be9b080a24868c8a39a912e472813a88c9cba2a1a59e5bc419386d8e9a3a5a2ae190404f004819a05482c62de8ba206481ba065a6f6013a66e0c180c63de92d2a32813a8cf885ea8188ae2ce8b4e2358b5e23b91fa0d18dce2898aa22b18c5a02891ee4ada4a9065c19206e801206681520b18b7a5b0964288892de48aa37a04e89fe2c0a5028cfaa0622b929a8a68b5e03fa7bd064c01206681520328b7a0688196013a75a594819259841a3375815240a96c23608b7a59e964226f83563c0a1fe59d89822828139066c38a8bf82feb46acce37580ca327819a5ce96025a19f7a5cc419ba34818ab4682c6327a2feb33879e0048b7a07181a20228d8287e877e06641c72de960e58f970a5d08d8626f8ae62ef921a48791ca32aa9f225da3325bc884a028824e5b5419b5a2819a59e41a357d9606066c9be1bb8ae64bc4197) (ReplayFast.packedGroup 6 0x1fe83a636a92ea134864606e90a28cf899a4eb81a64e28d7a16f808106bec76065e94e042c53eb1d80fb02ca819034cd6aa268061012c04aa2680d22fb8bda35a802200e803600b80631f381d5012ca8e03480620ab80222fb803a2f989f63fe804a0658dce0328b9e4c740d31fe82ae018a8e242882c607980d204293c6002844a03e8b2e0269c3a4f2409b0269391042d34e1fe82ae018a8e242882c614740fb2fb8bdaa2680f735c81d5034c7fa0ab8062a3890a20b180f5018c0620349332025930d034c06203492ea02592f9034c382018839a4e140631fd80222fb80362f68176018810a13280d22cba8ee35881d5034c0222f680fa0f887362f680622fb8d662fb803604284ca00880d103ec1ee0188bee2f9810a373803613284d22f680fa35981ce06440fb07b806204280fa2fb8be6373803613284d206481ce28b87fe06482ae2ec802200e803600b801294181ae32782fe468833a4de41cf008803605d950a3608465042c02200d803a00b87ce042410f4ba93aeaa0938d042c1160188bee2f6810a359802200e87f6a3b829e0ab902a07387a62fca8d20d486162a88ac69108bda00883e220f83b1042c02200d80d305d81d5018c06216d8115018c02200d81760ab87fe2fb87fa132806225481d20808999018cbee00d84ca008817604381d62fb8036132903207b80222f98bda00483e20348cd2018a61696640d313482ae0088be600b810a109851607f89fa38e80d107fc02e2f98426008810a0129ce642380d36ed80d1043cbee00d84ca07b802205d8be62f6802e1e7842e07f8202739810ea5d83da075908e7a9420338b81d507fc02200d81760ab8bb21ff8a2e2f6802e12fa5e20cf810ea5d83da032a50642541ef0ab8bf22f6848207b8bf61c587ae46441ef0ab84823c28bb228b803a00d81eeb1d8f868e3831e254ad9a28882dd07bc0360ab8482130802205d8bee2f68d66075c0222f69096072c0120f841af02c800d066c8e63418945062c0b248580c9056d94e0d99a95055cbba06b40930249f761539e91024c5521509e95014c0ca013805202cabe6055a38e0724053032a38e01481560564053014815611a40530328156014804ea46405312c851205580ca0148116a2c800a40a849236085b2024a17d014c77e94a92da49b8efa05580520328116002849236085b2066a45e06281d62c597e5075c77e94a92de48a8ae67b0ad9607b419b16c8d8212ca63e1dfa3e5055c0ca022ad65014c0521e7815601380c9055c0126c44053032a38e07597fe014877a002808a1fa874e11a815a3de8492538a8b23238ae61bda445014d7fe8e3877a0028f9215d846a05694e20668156553954642d8051075c0b2032abe68e395d21e681cb07581ca05641f78da8a0eac18e56330a2d107cc4ea82941ef1e59561071cd3617593f5055dc0a0559759070c10255c41bf1bc86ca55541a78dea7fa61f4153054984d068ed8a612419b70283721bc974e16eac0d065c1be41141934ee80b250d418f5c8802655d41877269c8a28f9b89058ce3265d41571e09dc1054d82655ead8a640413b51b83dd049c98e264886a6c841237679d8228f9cd9045c1162ae88ba10f9571047c492061411b0468e8e607411b0d9860d045c6e6221977103fc92e0a040fb07492f502ac2ae06f80a902cc39202640ab2f69125026c09a02a836600994ce00280c902ac366004809a02880fa045800a046409b02c801202a8026124809a0d980a200980fe045811a8e3838a5638386564409b0d9809a1ea8402407a5ae009838a0a1abb2562411b009a949045cad2009838a22d958d031c0260eb40ab02c80aa028801203141071fa80df02280c9031c36603780fa03180fe0418306009838a222827e14e8f36932814e561899eabc41070098b7a0e2888a5678e8ab2e40ff009a84902ac0aa02cc02607540ab02a80b103ec0260e2944502cc36603180b2037c02605640c7009a8b502cc0a202c80260e2958e5b0a75a5628f9256440b32b480260e28f6502ac73600981d60098282009815a0e280260d995b200983f5020e4ee917406f1e98531013c08ab284027025804e151838a009406396f8cd2b128c3e0f89f56005842ea5d402701383c201b801200987ae026ac76018804e0e4947e51e94fe515406f01383c20048026100a1da4088f220b5804e018ac761eb809a01b8a2a2de8392119947e51ea3ca2b992c248a8bbe8de89be518a48e51a406f028819676592ba0e48436241947d009c04e0f0806201380c60e4804e02a947a2b994823de92e60b5806e02c830628a8bba8bf8b6203794622bea4ae207802640b899695381a651aad2a5199b525344027013846601b80b22e682d6004879e013948202a947a037946248e8e6a0d4a7764b9806200985322148082abb9112448825e07040df0b5879e0d48efa0138b7a03784667dc94f651340df3dea37aa32921a1df808251340b3018804e02c80c70e49ed102cc0aa0e4879e018804e)) (q (ReplayFast.packedGroup 6 0x57480be0269212037a38eaeb96421c6964d059c0ca02280aa04380e602f801219f9d2605992127be84dea1c416700480be026a36a04380aa05780a20259e9a032a9fe037415f02a801202fa36a7cd80c9025c15e787809628f9ed5057c4de13a9371050c0be00483d200783d62f580baad380aa04380e602689ae1849caa0509ef9054c10e03981526ae8d3a6bd4153014838a05440df04380e6070805205740ab02fad2e004810e0378f82022807273a81667a685121fa93de01780a9059c0be19d80120439d7a73a8c3e039809a027ab31057e00234e818e124409f050815e188809e7bb415f7c09e05050ddb213784ea1889e25037c0be043801273a8676b4b8072037aa5e12a82f272d84f6754412b72a8122188810903dc0f604aa18e18ca1dd04cc01272f412b03d863e188a1ad048e11e79384da82b410f03980be02680de878810e883867675e9f6e188a1b1043c63e1899f6e3c6a1b1042ddb27bf40f77da9f2e1899f3d035c04684784ee79340bf02f80e5033c2663e080520e286ce6048d3a59740bf03380d602f809a00480ca173808a184a2823988fda2e684760eda01618f8379033c0d602f80562fa85ce03340d700480be0358b4a03d8105040e762a7240fb6d29b4503dc79a92e40d7026909502fc09a02f909602f809a0049f9a0dea77e189862280583b611d927a032812a04c8fba4cd9b9a6f084de6e840d3034862a18da8f2139a0a9034d99a1399ef61879ef102fc10602fa28a02687e60328fd23ee80f604080d203585ce22c825604b856a1e9849a0c780fa2d99b926ee40fb6eb9b8e11194e1035c0460359ee1034c0f68a281e26cc80d203e41038a29b9e6e89dba03ecb66050ac561e984c103dc0f607880fa04084fa3ae9e29040e11e187a13d03ec4ee70940f77169db9035c62211440d36e79bbe6cb40bf4bb81e202680b7326841207a815e79b862e77640ab08b8115026c01235b808a3ef8fd63f397fe0268d0ea30a2428a2909a35a9cca74b81de707409b35b97fe3f3808a9c780120268612aa2801e9b68641026c0b635b97fe3f3808a02f804e02698465f384b27be8c06060409b35b809a5ff8fce3f5801202a40bf02d809a35b97fe3f38fd600480d202ac16602f801202a40d3004984655c981e17a86ce703a11102ae7aa30180aa028827e76840bf4bba34603440b735b97fe3f3808a004805202f80b602880d630da8c29ea8c068daa6da35a801a007807234280f62eeac762198186048a5060bd82fe555955ab27958103dcd0a0c78fce02281866d6a505035c0b6004a71e014860a35b97fe3f380d67079099035c0d6004a71e014860a35b97fe3f380d1035c0b6004a71e014860a35b97fe3f384764bb40d316081b102dcd6e3f58fce02a80129c7805218280b502fcd6e3f380129c780521828fd602c80aa02dd7fe022818102acc068aa409b0268d6e3ef808a02a80b668ba1da04040b701480260d9992902ac09a35ba71e004867e18280aa6ad80260d9995902ad7fe02a85ea02d40ab02a80b769780260d9993902ac0aa02da9fe04040b7a9599ae67240ab5ff8fd63ef808a02c8a2a9d680aa2eda9fe062a15a0a999ae67340ab0098366657409b35b97fe022a71e00498aa629983a014860a60485ea0268512a7f98b61ddac9e867830a4f79765026d83aa9599ae5f0409783a9e11020c4c60019f5a2f780b610b4063681804b5fe802664783665fe403b2cfa78900de14a83584de878402f67d80965fd40230328a8e00893a270f936a034802d008c0220d980220099321008c0220328b9a2a3931e040402f4ba839e4c3402302080be03593a203580fa00b802234d93ad008cbee00d803a020804a00b8bda359809a40d80aa1328bf23b7802201881ca8054063020804a018409b2fc804a2f680823b7a20e018c0124fa403b2fb8bda020802e35980fa035802200d803a05d8b7601282ae1fd894e27b93b24eb92ea071938900ec02e00d802205e8bee2f6808235980d6043402f03e80d62f680820ab80222fb803a1fe803600b809a03da65601840f72f680820ab80221ff8bee00d810aa6d84ca064817a03d41930ab87fe042a5e235ea9b6134a58227e804a1fd80224ee93b297a92ea29f894e16b820a38a9e45042d38a01480a24ee92ea0659375026c0d60ab87fa07990a2a3882c6026930d03ec0d602093b5018c17a35c8061035c08202c9432012942e24580a22fc8bda3b7802200e80120aa93ee0f8a33209f9d967b78a924ae84fa3e84083035809602093c6035808203e40d7a53808302080d60288192034810a0098101042c02200d81764e880524dd92ea04287f61ff899e2768c1a4e340d30ab80222fb803a1fe80362f6802e191800a0344197279810b6f5921a8b39d8a4de40d7503808201282ae008803a00d802e00993ba4eca9ba4e18efa2b98b6e0e992ea06e82c6b468ffa1d880d64de4083008803a00d802e04281aea6e93a24e18b6e065804a4ec8ae60ab87fe) (ReplayFast.packedGroup 6 0x6a6d9016c79a019402b0328fd23f08fce025805ab4b801a004a36a73a9fc600b867675e80c204a80ae8a28029025c0ca016ad2e006801273a802e19d8fce75e809e04a405b01680ca037ad2e0068d1e5248d2a7f1802e19d8fc202b80e268080da1239cae025800d036c0deb4b9fc601c80d9038c0deb4b80720069fc6130856a036c0da12940dfb4b801a027ad2e006801293084cd027c4c21338512037405b34a805a0049cea00b867630f9d7a02740df3f4ad2e0068d1e0078012348a77a7ce9cca030831e4f795d1036cfd23f0ad2e0068d2a7f18ea202b816a348914202680c1034de221379e85016ed2e006801273a80c672a8d1e03e80ce01680ca3f4aa79033db427089c7102bc0ae3348dda39140c73f380c9016c0128da9cea2d08b5e11f805a3f3a242293871e2c6894a38f802e0049c15016c0c2b4b801e00680c6130831e01680c9031c01273a9ca9010c04205f40b33f68a562e6847502ac0aa18e861e71840ab6f286266ea40a771f862e6ec409702580a684fa11e1889f19029c0a602a86227c78de67c540ab84e8de685040a78488de684640970258dee3809f628698622875409787480961889f5e37d9f65025e1a237da1a9024c1da02a407b24c891d018c0122d2402f0048062039802d018c142009806200480e65fa40631f580c100fc0c2024803e0049e9900fc0da018808a00f817208880ca004ad2e8daa7aa36b403f00f8096024808a03297fe01e8026033407b375800e3b89801018e8be01e80620b4818606490d5018c06201f90d5018e8be01e83460188b62001818a08b8936072808a30f8a5603240632d78b42018823e03ca292a588c362514097024803e27d81ba23886469e08126a2f807a0188ac234940931e9892a008400700180c9022c0ca02280c1023de1e85c84ea7904083061834501ec16e0c6814900fca0e00f807a05b823901eca0e00f8082061823a01e83461daa2924d2407b283823a05b8079020c07e01c823501ee8be256403f036807a00f801ea24831628d81ba06d8a0e2eea2920f6819a2f38c2a3928e56025816100fca0e06a819206794ae00f407b06781aa283808201e803e023810d01ec082283807a3928c2a0049d3501ec012283807a02080922d781ba06d81aa283a36a07d894e043a2d20b28bce0d280973fd8ddd024ca0e8da894501ec19e06a8d163448079020ca0e004a7aa52ba6d901ecbba9d4806300f81920238949012de5677186327a3400f018800e014965e020804a01e957606898f9020c0ca1cd806101ec0c60034063018986e056806261b80260034063163800d010e54a0109d6e2e5a219003c0ca004800e4d098e20189afe1eb8079018da6e00398e20188082597a3b25c840834d0879e01ecbc665a400f4d098e27ca800d013c0ea5fd400700497fe01380068a4a8268b583d60f4ab4ea2289ae04e80ee02580a1001c07a002804e00197fe5388082684811d020c1be1b286f25648366596407b01380065ff94c60ef807a0209fba1b2811a0c8408300194c601397fe17180821b2811a532408302297fe00194c60efa00501ec3be01e86ca04f9fba17185a652c94d654c94f2b4480dd013c006045800a0268006538801202286a201497fe0138f3e020a2928b58c6e029408316983be7ee86f25cb97225a08d82a1382867f4402b2558099001c0820058006574401749a8099001d3de02080128b58006016810a5ff81220058bba02280da00a8a360c59db6002809202c860a3a58f8a2498fd9024c5b2169818e5e7838a668402b8b5860606484fe76e85a616b8101005ec7600497fe005802a40e845e0b48606002816206a80da24293de0d192ee76e8b562d88fce03880d23758091048c006004a2d6107a9226dbabf640e845e08f890a24d9439042c0121e7805a6c4400722c805604b802236d8bde95280160698005020d7fe00480828a4a8260f583d2ad3a88a26b9f362f5801e0288612025c0960b38122042834218c84da78740830048196016ac2e130a8d200680320a68081069cf4ea348429065c08a0df41035398026522406f0409ee1008c02201b40e300880e1064c0223cc40af00880ad062c0229eb4187008a4e905ec0229ff4177008a3d105ac0226e04167008a569058c02291e415f008a455054c022491403f008803d050c01205a40930249f8e14a9ea1043c0225db40a70f48bfa02940df058835e6b49515033c61a00340bf3b0854654740b37f6a14a187a12902ac0aa6eb9c7a18b9c5102ac0aa6e99bc502ac61e18e9c5d000c00271284da6d5409b032801202c80aa02280be02682a2b0280dd02fc0b2004880e02fa21613380be02c80120a8a34602a810e039a36a0269caa1be80ce022a8eeb02815102cc02205080aa04380e602f801205780a2032808a57480b20fe8272059a2d22f48bd6314a8b21eb8151059c08a12a40b3032815e02880aa043801202fa36a026816605d80967a6804e5978d3a60480b268b417705980ca))))) (q (q (ReplayFast.packedGroup 5 0x13c006022837d012c14e011c07200cc0129b6801900ac0060228f4a78093f9006c006022804a85d81f2791401703aa2068808dee85a400703080060048016032802a006909900ac006343802e3f58fce5748092856941e01880a5005cfbe0324007001801600c802a022802e00480ca0399d0a011806e0288e9609f805201340070058032004808a00ba28a03280067428b32037a5be35082a20268cca32e80ae059401700481060158bd28b488b20228032b28806215aa28a04b8d1e0328006742801603b8fd2126849ea3780d500cc0ca001808a00487ea0198b9e02380da0168032017a2827738fd9017c02e00480b60388045016c0ca0198b9e8a2800602287ea0368956004808e017802e34784c201684ce29580622f48bea3ba8a5201140db00480ca2e7808e8a2808a04b8056a1f88b23478bd22f78bea15a8a56127849a3ba8702393ace288e408f8a2a36a4508892255406702280ca1fa805e001a28a02680160028066036879a1e9857a0188e463938cc232c8cd60578a162ec899a2a980f2741808d03cc0ca00b801202d80463f49551036c0ca00484c692eac167a6a77a03b4067032801600b801228a8b9a036a4ba7a69b3201940db032809a002808a03687e903bc02e4bb808a00480b202d40eb882a1763798e0285f40e70048d7603240e300c9d6e3da9151037cb42b7440db1e98115035c70225140d3197ab5d02ac17a00f409702580f5023c02a00b80aa04c808d020c012566ac062038081025c0961379ef9033c012415409300b801202440ab03d80aa13d80970378899023c02a00b9caa025808d011c04676e40ab0369da1029c0aa0299c55012db7601284f6136a10200b802a88380d20218ca603340d313d801200aa20e00b84da84083e22f59ff686c8626878404b034801200b802a7a3804a0f88bd67fd9e561899e71012c02e0218ca60124047035aa72759804613d8622a7240d713b84f2799861e03540df037863e188a125037df221899f09023c08e18f9db27bb40db0369e521889e6d036c63e18c9e49025c02a00b80960379db213780da7a040df00a809600b9e1e76b80db18f9ca9025c02e13684f6186a0fe0369efe8848bd672a8626025a0ad036c63e83240cf86c86327db40275108026511836651c402751c802651040af03380da02b9b2a18f9b4d036c0ce6e1863e72440af34a84f60339b7a18f9c41027cc2a8b4407703fa8b239f8075025c65eaa24067051ac16465401b) (ReplayFast.packedGroup 4 0xb802200c802672d403300b8022003808a00d802700c808600982f6a97403700380060229d2a1369d5100bc00e022802e08181fa754402f008800e0229cb60849e45008c00e00480be76d90520458022022802e004864220f847e8bfa8f9008d03a004a2d202e807e0278bce0088152b55400f003802a003803a022802e010804600d821e01a803a0204037011803a012815600d404b003803a022802e010c112190403700487423ef8041003c046001808a004a7aa00d8046004a7aa73a805a5068006022802e18f8056012800e137a0f5012c012011a7aa73a803a022802e7c9804aa1c405700b8046004a7aa73a805a18f862600e808a7dba1b2012c742094a25602c400f00b8046004a7aa73a805a18f86268b48bd22f3803a001808a1378e027c1a0ba1d0825289580d2b0281760034047011804d00ec04a0018012022802e00e9e720159dee18e86361879e8e771a2863bb4057011803b001802e004805673aa7aa8b48bd600ea28e76d880e184809500ec0560049cea9ea805a8da808a7d5941a01a802e08a8e5602680aa00e8a5601d405b001808a843a20e137a181015c02a0318053022802e19080ce060402b001808a3d2802a41d404b012814e)) (q (ReplayFast.packedGroup 2 0x30802200380060228012032800a026801600680026d6822e090837e3ef807a9b68136007831eb1d803d005c0ca005802a3f38051005c022032800a02681722e780120229cea9eaa2d28da809e02a8b320378fda4338bce2d48b5a047a2760054023008804e022800e) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  intro h16 h22 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33003 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 62 1 [63,60,54,46,30] (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z960,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z960,Z960⟩,⟨Z1731,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z183,(zb 22 3 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z183⟩,⟨(R (R u22 Z1117 22) u30 30),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z1955,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1955,Z1955⟩,⟨bk113.2.2.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z366,(zb 42 4 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z366⟩,⟨Z1296,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1296,Z1296⟩,⟨Z2085,(zp true [25,41,59] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2853,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,55] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1431,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1431,Z1431⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z35⟩,⟨Z993,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),Z993,Z993⟩,⟨Z1782,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 26 5 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1161,(zp true [7,55,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1989,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1989,Z1989⟩,⟨Z2755,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 48 5 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93),Z1327,Z1327⟩,⟨Z2176,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z2176,Z2176⟩,⟨Z2883,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z767,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z767,Z767⟩,⟨(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3077 u64 64),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 3 5 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.1⟩,⟨Z1009,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨Z1850,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1850,Z1850⟩,⟨Z2639,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z2639,Z2639⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 31 4 (by decide)),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z298 u78 78) u86 86)⟩,⟨Z1191,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1191,Z1191⟩,⟨Z2038,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨Z2796,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2796,Z2796⟩⟩,⟨⟨Z480,(zb 57 3 (by decide)),Z480,Z480⟩,⟨Z1361,(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u93 93) u112 112),Z1361,Z1361⟩,⟨bk43.1.2.1.2.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2960,(zp false [5,53,57] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1588,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z141,(zb 14 4 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z141⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1885,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1885,Z1885⟩,⟨Z2667,(zp false [3,9,18] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z340,(zb 37 3 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z340⟩,⟨(R u22 Z1212 22),(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2058,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z2058,Z2058⟩,⟨Z2831,(zp false [5,9,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 4 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1412,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1412,Z1412⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2986,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z907,(zp true [14,26] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R Z1619 u93 93),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u94 Z3197 94),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 1 [62,61,55] (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z971,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z971,Z971⟩,⟨Z1756,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z191 u76 76),(zb 23 2 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z191 u76 76)⟩,⟨Z1148,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z1148,Z1148⟩,⟨Z1965,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨bk113.2.2.2.1.1,(zp false [3,18,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 44 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2094,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z2094,Z2094⟩,⟨(R Z2862 u64 64),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [11,14] [16] 0 0 (by decide)) u76 76),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1436,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1436,Z1436⟩,⟨bk45.2.1.1.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 0 1 (by decide)),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.1⟩,⟨Z997,(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u22 Z257 22),(zb 27 3 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),(R u22 Z257 22)⟩,⟨Z1167,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78),Z1167,Z1167⟩,⟨Z1993,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1993,Z1993⟩,⟨Z2771,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 51 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u94 Z1338 94),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2201,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z2201,Z2201⟩,⟨(R Z2891 u88 88),(zp false [5,24,57] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1573,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1573,Z1573⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3092,(zp false [9,33,39] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z87,(zb 9 2 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z87⟩,⟨Z1025,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1859,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1859,Z1859⟩,⟨Z2647,(zp false [53,57] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z316,(zb 33 3 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z316⟩,⟨(R Z1195 u88 88),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2046,Z2046⟩,⟨Z2805,(zp false [3,39,57] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨Z495,(zb 59 1 (by decide)),Z495,Z495⟩,⟨Z1381,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u93 93),Z1381,Z1381⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2965,(zp false [6,17,18] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1592,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨bk45.2.2.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z159,(zb 17 2 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z159⟩,⟨(R (R Z1094 u81 81) u93 93),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1889,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1889,Z1889⟩,⟨Z2672,(zp false [3,9,39] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z347,(zb 38 3 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z347⟩,⟨(R u22 Z1216 22),(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2062,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z2062,Z2062⟩,⟨Z2836,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 62 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1417,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1417,Z1417⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2990,(zp false [9,17,24] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R Z1624 u93 93),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u94 Z3203 94),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 1 [62,55,31] (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.2⟩,⟨(R Z984 u81 81),(zp true [41,59] [32] 0 1 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1772,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 25 0 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk1.2.2.1.1.1⟩,⟨Z1152,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1152,Z1152⟩,⟨Z1975,(zp true [14,25,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z383,(zb 47 2 (by decide)),Z383,Z383⟩,⟨Z1310,(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),Z1310,Z1310⟩,⟨(R Z2101 u112 112),(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2866 u64 64),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1487 u30 30),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 0 4 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1001,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u22 Z266 22),(zb 28 3 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R u22 Z266 22)⟩,⟨Z1172,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z1172,Z1172⟩,⟨Z1999,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1999,Z1999⟩,⟨Z2781,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z463,(m.conC 3 (by decide)),Z463,Z463⟩,⟨Z1342,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1342,Z1342⟩,⟨Z2205,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z2205,Z2205⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1579,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk109.2.1.2.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3102 u92 92),(zp false [9,51,54] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 3 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨(R Z1038 u88 88),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1869,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1869,Z1869⟩,⟨Z2652,(zp false [3,5,18] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z329,(zb 35 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),Z329⟩,⟨(R Z1199 u88 88),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z2050,Z2050⟩,⟨Z2817,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(zb 59 4 (by decide)),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1397,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2973,(zp false [6,17,54] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1605,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z164,(zb 18 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z164⟩,⟨(R u22 Z1101 22),(zp true [7,19,35] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2676,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z352,(zb 41 2 (by decide)),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z352⟩,⟨Z1226,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1226,Z1226⟩,⟨Z2066,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z2066,Z2066⟩,⟨Z2840,(zp false [5,17,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z568,(zb 62 5 (by decide)),Z568,Z568⟩,⟨Z1421,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1421,Z1421⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2994,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2994,Z2994⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨bk113.1.1.2.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3232 u64 64),(zp false [17,24,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [59,55,31] (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z989,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z989,Z989⟩,⟨Z1778,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 26 1 (by decide)),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.2.1.1⟩,⟨Z1157,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨Z1983,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1983,Z1983⟩,⟨Z2748,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R Z401 u80 80),(zb 48 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1317,(R (zp true [11,25,55] [] 0 0 (by decide)) u76 76),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2872,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z750,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),Z750,Z750⟩,⟨(R Z1491 u30 30),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3073 u64 64),(zp false [9,24,57] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 10 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z1005,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),Z1005,Z1005⟩,⟨Z1833,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1833,Z1833⟩,⟨Z2626,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z286,(m.conC 5 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z286⟩,⟨Z1187,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2018,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨(R Z2785 u86 86),(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,⟨(R u94 Z1352 94),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u76 76) u93 93),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2952,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1584,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1584,Z1584⟩,⟨bk45.2.2.1.1.1,(zp false [9,17] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 13 4 (by decide)),(zp false [20,24,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1044 22),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1879,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1879,Z1879⟩,⟨Z2661,(zp false [3,5,53] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z333,(zb 36 2 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z333⟩,⟨(R u22 Z1205 22),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2054,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z2054,Z2054⟩,⟨Z2821,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z512,(zb 61 1 (by decide)),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2979,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1615,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z173,(zb 21 1 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z173⟩,⟨(R u22 Z1108 22),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2680,(zp false [3,18,20] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨(R u16 Z361 16),(zb 42 0 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R u16 Z361 16)⟩,⟨Z1267,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1267,Z1267⟩,⟨Z2078,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2078,Z2078⟩,⟨Z2846,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z579,(zp true [7,19] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1427,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1427,Z1427⟩,⟨bk43.2.1.1.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2998,(zp false [9,20,24] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z954,(zp true [25,59] [32] 0 1 (by decide)),Z954,Z954⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,27] [46] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3237,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zl 62 1 [63,58,54,46,30] (by decide)),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk1.1.1.1.2.2.1⟩,⟨Z967,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨Z1742,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 22 4 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),Z186⟩,⟨(R (R u22 Z1119 22) u30 30),(zp true [7,26,55] [] 0 0 (by decide)),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1959,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1959,Z1959⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,18,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zb 44 0 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u16 Z367 16)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2087,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z2087,Z2087⟩,⟨Z2856,(zp false [5,20,24] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,13] [16] 0 0 (by decide)) u76 76) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1432,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1432,Z1432⟩,⟨(R (R Z2294 u76 76) u112 112),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.2⟩,⟨Z994,(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),Z994,Z994⟩,⟨Z1784,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),Z1784,Z1784⟩,⟨Z2575,(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u88 88),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 27 0 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.1⟩,⟨Z1162,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z1162,Z1162⟩,⟨Z1990,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1990,Z1990⟩,⟨Z2762,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2762,Z2762⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 50 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1328 u30 30),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2177,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2177,Z2177⟩,⟨(R Z2888 u88 88),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,47] [16] 0 0 (by decide)) u76 76) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3078 u64 64),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 5 1 (by decide)),(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.2⟩,⟨Z1013,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1013,Z1013⟩,⟨Z1853,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1853,Z1853⟩,⟨Z2642,(zp false [33,57] [46] 0 1 (by decide)),Z2642,Z2642⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 31 5 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R (R Z299 u78 78) u86 86)⟩,⟨Z1192,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z2041,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z2041,Z2041⟩,⟨Z2797,(zp false [3,39,51] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z483,(zb 57 4 (by decide)),Z483,Z483⟩,⟨Z1362,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u76 76) u93 93),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2961,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z789 16),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1589,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z156,(zb 15 2 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z156⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(zp true [7,14,19] [] 0 0 (by decide)),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1886,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1886,Z1886⟩,⟨Z2668,(zp false [3,9,20] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z341,(zb 37 4 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z341⟩,⟨(R u22 Z1213 22),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u93 93),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2059,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z2059,Z2059⟩,⟨Z2833,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 61 5 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1414,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1414,Z1414⟩,⟨bk107.2.1.1.2.1.2,(zp true [37,55,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2987,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),Z2987,Z2987⟩⟩,⟨⟨Z923,(zp true [14,31] [32] 0 1 (by decide)),Z923,Z923⟩,⟨(R Z1620 u93 93),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u94 Z3199 94),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 1 [62,61,31] (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z979,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z979,Z979⟩,⟨Z1768,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z192 u76 76),(zb 23 5 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R Z192 u76 76)⟩,⟨Z1149,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1149,Z1149⟩,⟨Z1967,(zp true [14,22,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z372,(m.conC 4 (by decide)),Z372,Z372⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2097 u112 112),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2863,(zp false [5,20,53] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14] [32] 0 0 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1439,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1439,Z1439⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 1 (by decide)),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.1⟩,⟨Z998,(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2600,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2600,Z2600⟩⟩,⟨⟨(R u22 Z261 22),(zb 28 0 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R u22 Z261 22)⟩,⟨Z1169,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78),Z1169,Z1169⟩,⟨Z1994,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1994,Z1994⟩,⟨Z2772,(zp false [3,24,39] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 53 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u94 Z1339 94),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2202,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z2202,Z2202⟩,⟨(R Z2892 u88 88),(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z776,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),Z776,Z776⟩,⟨Z1574,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3099,(zp false [9,39,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,(zb 9 3 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z1031,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1862,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1862,Z1862⟩,⟨Z2648,(zp false [53,57] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z317,(zb 33 4 (by decide)),(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z317⟩,⟨(R Z1196 u88 88),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨Z2807,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨Z505,(zb 59 2 (by decide)),Z505,Z505⟩,⟨Z1382,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1382,Z1382⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2968,(zp false [6,17,20] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R u16 Z793 16),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1597,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1597,Z1597⟩,⟨bk109.2.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z160,(zb 17 3 (by decide)),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z160⟩,⟨(R u22 Z1096 22),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1890,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1890,Z1890⟩,⟨Z2673,(zp false [3,9,53] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z349,(zb 38 4 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z349⟩,⟨(R u22 Z1217 22),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2063,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z2063,Z2063⟩,⟨Z2837,(zp false [5,17,24] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 2 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1418,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2991,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(zp true [22,41] [32] 0 1 (by decide)),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1625,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u94 Z3204 94),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [61,59,55] (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.1⟩,⟨(R Z985 u81 81),(zp true [41,61] [32] 0 1 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1774,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1774,Z1774⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 25 1 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.2⟩,⟨Z1153,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1153,Z1153⟩,⟨Z1979,(zp true [14,26,35] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2731,(zp false [3,20,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z386,(zb 47 3 (by decide)),Z386,Z386⟩,⟨Z1311,(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),Z1311,Z1311⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,35,37] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2867,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z696 u30 30),(R (zp true [11,25] [32] 0 1 (by decide)) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1488 u30 30),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,6] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z1002,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u22 Z267 22),(zb 28 4 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R u22 Z267 22)⟩,⟨Z1174,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z1174,Z1174⟩,⟨Z2008,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z2008,Z2008⟩,⟨(R Z2782 u86 86),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z471,(zb 55 0 (by decide)),Z471,Z471⟩,⟨Z1343,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1343,Z1343⟩,⟨Z2206,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2206,Z2206⟩,⟨Z2942,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [13,14] [32] 0 0 (by decide)) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1581,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨(R u109 Z2328 109),(zp false [6,20] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3103 u92 92),(zp false [9,53,54] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 13 0 (by decide)),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk65.2.1.2.1.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1875,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1875,Z1875⟩,⟨Z2653,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z330,(zb 35 2 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),Z330⟩,⟨(R u22 Z1202 22),(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2051,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨Z2818,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R Z509 u76 76),(m.conC 0 (by decide)),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1403,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u112 112),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2975,(zp false [6,18,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z165,(zb 18 1 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z165⟩,⟨(R u22 Z1102 22),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2677,(zp false [3,17,51] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z353,(zb 41 3 (by decide)),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),Z353⟩,⟨Z1254,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u76 76) u93 93),Z1254,Z1254⟩,⟨Z2067,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z2067,Z2067⟩,⟨Z2841,(zp false [5,17,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z573,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z573,Z573⟩,⟨Z1422,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1422,Z1422⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2995,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),Z2995,Z2995⟩⟩,⟨⟨Z936,(zp true [22,55] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u94 Z1655 94),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3234 u64 64),(zp false [17,24,57] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),(zp false [18,20,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z990,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z990,Z990⟩,⟨Z1779,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 26 2 (by decide)),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.2.2.1⟩,⟨Z1158,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1158,Z1158⟩,⟨Z1985,(zp true [14,26,59] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u22 Z2749 22),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z402 u88 88),(zb 48 2 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1321,(R (zp true [11,25,59] [] 0 0 (by decide)) u76 76),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2877,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z761,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),Z761,Z761⟩,⟨(R u94 Z1558 94),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3074 u64 64),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 3 0 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.1⟩,⟨Z1006,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨Z1837,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1837,Z1837⟩,⟨Z2628,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 31 0 (by decide)),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1188,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),Z1188,Z1188⟩,⟨Z2020,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨(R Z2786 u86 86),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z476,(zb 57 0 (by decide)),Z476,Z476⟩,⟨Z1353,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u76 76) u93 93),Z1353,Z1353⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2957,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 13 5 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1050 22),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1880,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1880,Z1880⟩,⟨Z2662,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z2662,Z2662⟩⟩,⟨⟨Z334,(zb 36 5 (by decide)),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z334⟩,⟨Z1206,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1206,Z1206⟩,⟨Z2055,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z2055,Z2055⟩,⟨Z2822,(zp false [5,9,24] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 7 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2983,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1616,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u94 Z3188 94),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨Z174,(zb 21 3 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z174⟩,⟨(R u22 Z1111 22),(zp true [7,22,55] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1939,Z1939⟩,⟨Z2681,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z363,(zb 42 1 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z363⟩,⟨Z1278,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1278,Z1278⟩,⟨Z2079,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨Z2847,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,26] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1428,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1428,Z1428⟩,⟨bk43.2.2.1.1.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2999,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z957,(zp true [25,61] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [20,30] [40] 1 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3246,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zl 62 1 [60,58,54,46,30] (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.1.1.1.1.1⟩,⟨Z968,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),Z968,Z968⟩,⟨Z1754,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z188 u76 76),(zb 23 0 (by decide)),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),(R Z188 u76 76)⟩,⟨(R (R u22 Z1120 22) u30 30),(zp true [7,26,59] [] 0 0 (by decide)),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z1962,(zp true [14,19,22] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 44 1 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R u16 Z368 16)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2088,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨Z2859,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2859,Z2859⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,13] [32] 0 0 (by decide)) u76 76) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1433,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1433,Z1433⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 0 0 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.1⟩,⟨Z995,(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 27 1 (by decide)),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),Z244⟩,⟨Z1163,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78),Z1163,Z1163⟩,⟨Z1991,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1991,Z1991⟩,⟨Z2763,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1330 u30 30),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2178,(zp true [26,61,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2889 u88 88),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,47] [32] 0 0 (by decide)) u76 76) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 (R (R Z1571 u78 78) u86 86) 94),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u94 (R (R Z1571 u78 78) u86 86) 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3083,(zp false [9,30,54] [] 0 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 5 2 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨Z1018,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1856,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1856,Z1856⟩,⟨Z2645,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2645,Z2645⟩⟩,⟨⟨Z300,(m.conC 11 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z300⟩,⟨Z1193,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z2043,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z2043,Z2043⟩,⟨Z2801,(zp false [3,39,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z484,(m.conC 2 (by decide)),Z484,Z484⟩,⟨Z1363,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u93 93),Z1363,Z1363⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2962,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1590,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z157,(zb 17 0 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z157⟩,⟨(R (R Z1091 u81 81) u86 86),(zp true [7,14,26] [] 0 0 (by decide)),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1887,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1887,Z1887⟩,⟨Z2669,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z343,(zb 38 0 (by decide)),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),Z343⟩,⟨(R u22 Z1214 22),(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2060,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z2060,Z2060⟩,⟨Z2834,(zp false [5,17,18] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1415,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1415,Z1415⟩,⟨(R u107 Z2241 107),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2988,(zp false [9,17,20] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z924,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z924,Z924⟩,⟨(R Z1621 u93 93),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2505 49),(zp false [17,57] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u94 Z3200 94),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 1 [62,59,55] (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨Z980,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z980,Z980⟩,⟨Z1770,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1770,Z1770⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z193 u76 76),(zb 24 0 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R Z193 u76 76)⟩,⟨Z1150,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1150,Z1150⟩,⟨Z1968,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1968,Z1968⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 47 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1307,(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),Z1307,Z1307⟩,⟨(R Z2099 u112 112),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2864 u64 64),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1477,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1477,Z1477⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 2 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.2⟩,⟨Z999,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u76 76) u93 93),Z999,Z999⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u22 Z263 22),(zb 28 1 (by decide)),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),(R u22 Z263 22)⟩,⟨Z1170,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78) u93 93),Z1170,Z1170⟩,⟨Z1995,(zp true [14,37,55] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨Z2774,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z455,(zb 53 1 (by decide)),Z455,Z455⟩,⟨(R u94 Z1340 94),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2203,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z2203,Z2203⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1576,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z1576,Z1576⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3100 u92 92),(zp false [9,39,57] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 4 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1863,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1863,Z1863⟩,⟨Z2650,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2650,Z2650⟩⟩,⟨⟨Z320,(zb 33 5 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z320⟩,⟨(R Z1197 u88 88),(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2815,(zp false [3,51,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(m.conC 8 (by decide)),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1383,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2970,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1603,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1603,Z1603⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3158,(zp false [17,20,24] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,(zb 17 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z161⟩,⟨(R u22 Z1098 22),(zp true [7,19,26] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2674,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z2674,Z2674⟩⟩,⟨⟨Z350,(zb 41 0 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z350⟩,⟨Z1219,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1219,Z1219⟩,⟨Z2064,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z2064,Z2064⟩,⟨Z2838,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 3 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1419,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1419,Z1419⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2992,(zp false [9,17,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [22,47] [16] 0 0 (by decide)) u112 112),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R u16 Z1631 16),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3205,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [61,59,31] (by decide)),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R Z986 u81 81),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1775,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 25 4 (by decide)),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),bk65.2.2.1.1.2.1⟩,⟨Z1154,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1154,Z1154⟩,⟨Z1981,(zp true [14,26,37] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2734,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z392,(zb 47 4 (by decide)),Z392,Z392⟩,⟨Z1315,(R (zp true [11,25,41] [] 0 0 (by decide)) u76 76),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2868,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z724,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),Z724,Z724⟩,⟨(R Z1489 u30 30),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3052,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 0 5 (by decide)),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z1003,(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,33] [40] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z269,(zb 28 5 (by decide)),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z269⟩,⟨Z1185,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z1185,Z1185⟩,⟨Z2012,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z2012,Z2012⟩,⟨(R Z2783 u86 86),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z472,(zb 55 1 (by decide)),Z472,Z472⟩,⟨(R u94 Z1350 94),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2946,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1582,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨Z2329,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2329,Z2329⟩,⟨(R Z3104 u92 92),(zp false [9,53,57] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 13 1 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1876,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1876,Z1876⟩,⟨Z2654,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2654,Z2654⟩⟩,⟨⟨Z331,(zb 35 3 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),Z331⟩,⟨(R u22 Z1203 22),(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2052,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z2052,Z2052⟩,⟨Z2819,(zp false [5,9,17] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1404,Z1404⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2976,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z801 16),(R (zp true [13,55] [32] 0 0 (by decide)) u78 78),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨Z1607,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,24] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(zp false [17,20,54] [] 0 0 (by decide)),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z166,(zb 19 3 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z166⟩,⟨(R u22 Z1105 22),(zp true [7,19,55] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2678,(zp false [3,17,53] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z356,(zb 41 4 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z356⟩,⟨Z1255,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1255,Z1255⟩,⟨Z2069,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z2069,Z2069⟩,⟨Z2843,(zp false [5,17,57] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1423,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2996,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z941,(zp true [25,41] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.1.1.1,(R (zp false [20,27] [40] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3235 u64 64),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z991,(zp true [55,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1780,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 26 3 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.2.2.2⟩,⟨Z1159,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1159,Z1159⟩,⟨Z1986,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1986,Z1986⟩,⟨(R u22 Z2750 22),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 48 3 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),Z1322,Z1322⟩,⟨Z2155,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨Z2878,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z762,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),Z762,Z762⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94)⟩,⟨bk109.1.2.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3075 u64 64),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 3 1 (by decide)),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z1007,(R (zp true [7,11,59] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨Z1843,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1843,Z1843⟩,⟨Z2633,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2633,Z2633⟩⟩,⟨⟨(R Z296 u86 86),(zb 31 1 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),(R Z296 u86 86)⟩,⟨Z1189,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u76 76) u78 78),Z1189,Z1189⟩,⟨Z2021,(zp true [14,55,59] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2787,(zp false [3,30,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z477,(zb 57 1 (by decide)),Z477,Z477⟩,⟨(R Z1357 u92 92),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u76 76) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2958,(zp false [5,39,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1586,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 0 (by decide)),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1051 22),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1882,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1882,Z1882⟩,⟨Z2663,(zp false [3,6,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z335,(zb 37 0 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z335⟩,⟨Z1208,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1208,Z1208⟩,⟨Z2056,(zp true [22,26,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2823,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2823,Z2823⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 61 2 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2984,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z883,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z883,Z883⟩,⟨Z1617,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u94 Z3191 94),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨Z179,(zb 21 4 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z179⟩,⟨(R u22 Z1114 22),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1943,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,18,24] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(zb 42 2 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u16 Z364 16)⟩,⟨Z1283,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1283,Z1283⟩,⟨Z2081,(zp true [25,37,41] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2850,(zp false [5,18,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z589,(zp true [7,31] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1429,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),Z1429,Z1429⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,20,30] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z958,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(zp false [20,33] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3258,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 63 1 [62,61,59] (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.2⟩,⟨Z970,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z970,Z970⟩,⟨Z1755,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zb 23 1 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R Z189 u76 76)⟩,⟨(R (R u22 Z1121 22) u30 30),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z1964,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨bk113.2.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z369,(zb 44 2 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z369⟩,⟨(R Z1304 u81 81),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2091,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z2091,Z2091⟩,⟨(R Z2861 u64 64),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1434,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1434,Z1434⟩,⟨bk45.1.2.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 0 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.2⟩,⟨Z996,(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(zb 27 2 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z247⟩,⟨Z1164,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z1164,Z1164⟩,⟨Z1992,(zp true [14,31,55] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2768,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z2768,Z2768⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 51 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1333 u30 30),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2195,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z2195,Z2195⟩,⟨(R Z2890 u88 88),(zp false [5,24,53] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3089,(zp false [9,30,57] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 9 1 (by decide)),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1019,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1858,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1858,Z1858⟩,⟨Z2646,(zp false [51,54] [40] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z314,(zb 33 0 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z314⟩,⟨Z1194,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z2044,(zp true [19,26,41] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2804,(zp false [3,39,54] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z485,(zb 59 0 (by decide)),Z485,Z485⟩,⟨Z1365,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u93 93),Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z791 16),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1591,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1591,Z1591⟩,⟨bk45.2.1.2.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [17,18,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z158,(zb 17 1 (by decide)),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z158⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1888,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1888,Z1888⟩,⟨Z2671,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩⟩,⟨⟨Z346,(zb 38 2 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z346⟩,⟨(R u22 Z1215 22),(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2061,(zp true [22,37,59] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2835,(zp false [5,17,20] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 6 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1416,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1416,Z1416⟩,⟨Z2242,(zp true [38,41,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2989,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z929,(zp true [19,35] [32] 0 1 (by decide)),Z929,Z929⟩,⟨(R Z1622 u93 93),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.1.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u94 Z3202 94),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 1 [62,59,31] (by decide)),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.1⟩,⟨(R Z983 u81 81),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1771,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1771,Z1771⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 24 5 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z194⟩,⟨Z1151,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z1151,Z1151⟩,⟨Z1972,(zp true [14,25,55] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z380,(zb 47 1 (by decide)),Z380,Z380⟩,⟨Z1309,(R (zp true [11,25,35] [] 0 0 (by decide)) u76 76),Z1309,Z1309⟩,⟨(R Z2100 u112 112),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2865 u64 64),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1484,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1484,Z1484⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 3 (by decide)),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk1.1.2.2.1.2.2⟩,⟨Z1000,(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),Z1000,Z1000⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u22 Z264 22),(zb 28 2 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),(R u22 Z264 22)⟩,⟨Z1171,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u76 76) u78 78),Z1171,Z1171⟩,⟨Z1997,(zp true [14,37,62] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨Z2777,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z459,(zb 53 2 (by decide)),Z459,Z459⟩,⟨Z1341,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1341,Z1341⟩,⟨Z2204,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z2204,Z2204⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1577,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk109.1.2.1.1.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3101 u92 92),(zp false [9,51,53] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 11 2 (by decide)),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1866,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1866,Z1866⟩,⟨Z2651,(zp false [3,5,17] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z328,(zb 35 0 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z328⟩,⟨(R Z1198 u88 88),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨Z2816,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2816,Z2816⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zb 59 3 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1385,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1385,Z1385⟩,⟨bk107.2.1.1.1.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2971,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1604,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1604,Z1604⟩,⟨bk109.2.1.2.1.2,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R Z3179 u64 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z162,(zb 17 5 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),Z162⟩,⟨(R u22 Z1099 22),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1913,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1913,Z1913⟩,⟨Z2675,(zp false [3,17,18] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z351,(zb 41 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z351⟩,⟨Z1220,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z1220,Z1220⟩,⟨Z2065,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z2065,Z2065⟩,⟨Z2839,(zp false [5,17,39] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z559 u76 76),(zb 62 4 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1420,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1420,Z1420⟩,⟨bk43.2.1.2.1.1,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2993,(zp false [9,17,57] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R Z933 u81 81),(R (zp true [22,47] [32] 0 0 (by decide)) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u16 Z1642 16),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3211,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [61,55,31] (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z988 u81 81),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1777,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1777,Z1777⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 26 0 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.2.2⟩,⟨Z1155,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1155,Z1155⟩,⟨Z1982,(zp true [14,26,38] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R u22 Z2743 22),(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(m.conC 10 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1316,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2869,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,28] [32] 0 1 (by decide)) u76 76) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1490 u30 30),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2312 45),(zp false [5,17] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(zp false [9,24,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1004,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z277,(zb 30 0 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z277⟩,⟨Z1186,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1186,Z1186⟩,⟨Z2017,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨(R Z2784 u86 86),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z474,(zb 55 3 (by decide)),Z474,Z474⟩,⟨(R u94 Z1351 94),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u93 93),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2947,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1583,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3105,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 13 3 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1042,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1877,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1877,Z1877⟩,⟨Z2659,(zp false [3,5,39] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z332,(zb 35 4 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z332⟩,⟨(R u22 Z1204 22),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2053,(zp true [19,55,59] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2820,(zp false [5,9,20] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(zb 61 0 (by decide)),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1407 u92 92),(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.2.1.1,(zp true [35,41,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2978,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1608,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3183 u30 30),(zp false [17,20,57] [] 0 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z167,(zb 21 0 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z167⟩,⟨(R u22 Z1107 22),(zp true [7,19,62] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2679,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2679,Z2679⟩⟩,⟨⟨Z357,(zb 41 5 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z357⟩,⟨Z1266,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1266,Z1266⟩,⟨Z2076,(zp true [25,26,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2844,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z577 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1426,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1426,Z1426⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2997,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z953,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z953,Z953⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z992,(zp true [59,61] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1781,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 26 4 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.2.1.1⟩,⟨Z1160,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨Z1988,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1988,Z1988⟩,⟨(R u22 Z2754 22),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 48 4 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,(R (zp true [11,25,62] [] 0 0 (by decide)) u76 76),Z1323,Z1323⟩,⟨Z2175,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2175,Z2175⟩,⟨Z2880,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z764,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),Z764,Z764⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3076,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 3 4 (by decide)),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z1008,(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1849,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1849,Z1849⟩,⟨Z2636,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2636,Z2636⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 31 2 (by decide)),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z297 u78 78) u86 86)⟩,⟨Z1190,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),Z1190,Z1190⟩,⟨Z2032,(zp true [19,22,26] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2795,(zp false [3,33,39] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z478,(zb 57 2 (by decide)),Z478,Z478⟩,⟨Z1360,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u76 76) u93 93),Z1360,Z1360⟩,⟨bk43.2.1.1.1.2.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z2959,(zp false [5,53,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1587,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z139,(zb 14 2 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z139⟩,⟨Z1056,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1056,Z1056⟩,⟨Z1884,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1884,Z1884⟩,⟨Z2665,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2665,Z2665⟩⟩,⟨⟨Z336,(zb 37 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z336⟩,⟨Z1210,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1210,Z1210⟩,⟨Z2057,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2057,Z2057⟩,⟨Z2828,(zp false [5,9,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 61 3 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1411 u92 92),(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2985,(zp false [6,24,54] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨(R u22 Z894 22),(zp true [14,22] [32] 0 1 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1618,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨(R Z2456 u64 64),(zp false [17,53] [40] 1 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u94 Z3193 94),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z180,(zb 22 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z180⟩,⟨(R (R u22 Z1116 22) u30 30),(zp true [7,25,55] [] 0 0 (by decide)),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1950,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1950,Z1950⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z365,(zb 42 3 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z365⟩,⟨Z1284,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u112 112),Z1284,Z1284⟩,⟨Z2082,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z2082,Z2082⟩,⟨Z2852,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z618,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z618,Z618⟩,⟨Z1430,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1430,Z1430⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z959,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3260,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
