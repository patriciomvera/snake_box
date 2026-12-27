import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878285499884830736) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 139646432919598) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 8560172032700990390284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664330421)) (node (node (lf 110511187370117) (lf 900799095143464976) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702859460787) (lf 138551351017536) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901717) (lf 9445534696641506197540) (lf 8120901717) (lf 8120901717)) (lf 141304224522429)) (node (node (lf 9731956877) (lf 109961363914776) (lf 9731956877) (lf 9731956877)) (node (lf 1564735) (lf 950367284521107492) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 1098981674580869162) (lf 1597603) (lf 1597603)) (lf 3391773)) (node (node (lf 118757524684936) (lf 98966650126366) (lf 118757524684936) (lf 118757524684936)) (node (lf 15503794375) (lf 846770197561163784) (lf 15503794375) (lf 15503794375)) (node (lf 15906726093) (lf 9445804930211334963268) (lf 15906726093) (lf 15906726093)) (lf 3490127))) (node (node (node (lf 1597587) (lf 1335324) (lf 1597587) (lf 1597587)) (node (lf 7315169293) (lf 17046683694) (lf 7315169293) (lf 7315169293)) (node (lf 114912858284177) (lf 1044938477173276686) (lf 114912858284177) (lf 114912858284177)) (lf 16577880247)) (node (node (lf 11476787339) (lf 109960827043856) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930791) (lf 138552693194836) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827037) (lf 8707718976887310499876) (lf 1827037) (lf 1827037)) (lf 141304358985975)) (node (node (lf 7748434236364146507923) (lf 327708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 1062965521945559082) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443613413) (lf 8707908135768241799218) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 999903581552459926) (lf 9150539910550412492830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455598217) (lf 7674728314962298044424) (lf 114912455598217) (lf 114912455598217)) (lf 16040911055) (lf 3391835))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 864791188308705334) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 9002776801278559600660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 113643749955257345633878072)) (node (node (lf 112159850864778) (lf 711652306692849688) (lf 112159850864778) (lf 112159850864778)) (node (lf 31339772813353) (lf 1062965519663857672) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 1044926379994841126) (lf 8389369941) (lf 8389369941)) (lf 70926889590849)) (node (node (lf 810731505810817156) (lf 105557411708956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8657575999) (lf 129756533588076) (lf 8657575999) (lf 8657575999)) (node (lf 15503777959) (lf 1153025966801928248) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 319523) (lf 12214255656) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 846766899294666764) (lf 42336231399437) (lf 42336231399437)) (lf 1153052362330144976) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 1144019866924613690) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 6272640672762163413028) (lf 1777875) (lf 1777875)) (lf 16980599027)) (node (node (lf 711647915559436422) (lf 10200924184) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 66524816023593) (lf 950349691261059092) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 9445534699940041080874) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 10671546515) (lf 14227767324) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 1153037517043269712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 1062963873886077008) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 30239724216359) (lf 14227767336) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 8707664920497642422284) (lf 130305886822541) (lf 130305886822541)) (lf 112434676557187077582389300) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1135012667535654958) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 846767998940528654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150688575524852891828)) (node (node (lf 900799099506311300) (lf 918813493921431568) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915996881045) (lf 136352864600136) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 1062939679261130788) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131196)) (node (node (lf 9731940489) (lf 9150539907251877609496) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 950352991003951142) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852597349) (lf 103366038847538) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 3959660571) (lf 9371765731446508404766) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 882780298319167496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484301) (lf 3342673))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 34637770743847) (lf 9150404814656219037748) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432081) (lf 9002866869972572291086) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 7453250302387237781643) (lf 9371864802941729341456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 139654889193596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 765703199876530214) (lf 1810587) (lf 1810587)) (lf 140204578889919)) (node (node (lf 46732801155093) (lf 109955994992668) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216607263) (lf 12617146424) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547813) (lf 9445795913116475555890) (lf 16443547813) (lf 16443547813)) (lf 3359023)) (node (node (lf 2080612377) (lf 139648580960286) (lf 2080612377) (lf 2080612377)) (node (lf 8560226109437932765320) (lf 9445669789237164769288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1958125) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1597498) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 105565330604086) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406084) (lf 9002812830075578630164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315284696)) (node (node (lf 25840603766799) (lf 83565971046424) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953558553) (lf 950352989259120652) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1044938478783889446) (lf 8389369885) (lf 8389369885)) (lf 141304359002305)) (node (node (lf 954862087049461892) (lf 900825483422728220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 141300197744829) (lf 134154580099188) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500509225) (lf 1099008059235991608) (lf 66527500509225) (lf 66527500509225)) (lf 3277113)) (node (node (lf 1368227) (lf 136347495383080) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 747674507715854348) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 17046986878) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 14227767354) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 6567806592340562624548) (lf 1777815) (lf 1777815)) (lf 1144052860663513322)) (node (node (lf 927828394254614662) (lf 9150395792063801491480) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94300641436780481776877592) (lf 1004407180440879124) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1925349) (lf 936842186350592042) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 12282159239) (lf 16912449564) (lf 12282159239) (lf 12282159239)) (node (lf 125907571875973) (lf 7674485120582419595272) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 1071984267280367720) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 17046683688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1062926485121597452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641320661) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 89620398587928) (lf 1138823) (lf 1138823)) (node (lf 11476942986) (lf 1117002666804314158) (lf 11476942986) (lf 11476942986)) (node (lf 12396576851988690042896) (lf 801718802756026382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523817079)) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 846776247694688404) (lf 116561923440716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564270233) (lf 855787294299766820) (lf 14564270233) (lf 14564270233)) (lf 9445872510601273245884)) (node (node (lf 936828446616682632) (lf 86864505847836) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738356146207) (lf 116009885696042) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693605) (lf 1098976173398360114) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 86871821664394) (lf 1116979577060016158) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259970569) (lf 882808890184990728) (lf 57729259970569) (lf 57729259970569)) (lf 69826438094895) (lf 3473749))) (node (node (node (lf 4630618117) (lf 10939220014) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585067) (lf 105565196386356) (lf 61027123585067) (lf 61027123585067)) (node (lf 1745107) (lf 846766899831537684) (lf 1745107) (lf 1745107)) (lf 66528306077753)) (node (node (lf 5167521805) (lf 138548129792016) (lf 5167521805) (lf 5167521805)) (node (lf 135802505322663) (lf 1004392885984198664) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 8560054953404329705510) (lf 1728715) (lf 1728715)) (lf 9445881521099733975230)) (node (node (lf 83418980840614172431630340) (lf 864790088797028380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551833759) (lf 122608297689144) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 114361826410552) (lf 7047274535) (lf 7047274535)) (lf 3277107)) (node (node (lf 4362330137) (lf 109955994992680) (lf 4362330137) (lf 4362330137)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 17248919785) (lf 3309923))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 112162400469046) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002017000365523092) (lf 1153002877057695764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 81605370723237347941498886) (lf 927825091356852248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524279136281) (lf 950363984375562252) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1153024869840977958) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 3691192343) (lf 1135012667535654940) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 1062972120357503038) (lf 565315) (lf 565315)) (node (lf 13282196222757367775272) (lf 1098982775300456510) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3473723)) (node (node (lf 3557105701) (lf 12885426216) (lf 3557105701) (lf 3557105701)) (node (lf 130305886871749) (lf 765688906225369100) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867123) (lf 3375481))) (node (node (node (lf 79791760605869319544422404) (lf 9150269686876188377104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 7600959383852160712768) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 7231889378995314442276) (lf 1827015) (lf 1827015)) (lf 14020102025499227619420)) (node (node (lf 44531361898509) (lf 9150404799263056248856) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104751532957909018) (lf 950352990869733412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 1098971775351849002) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 31337759285257) (lf 10603528222) (lf 31337759285257) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 6272631650169745866760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 1099008064067895404) (lf 16040943787) (lf 16040943787)) (lf 3375433)) (node (node (lf 126456052375714) (lf 100059450884142) (lf 126456052375714) (lf 126456052375714)) (node (lf 61028331806735) (lf 882808890453426188) (lf 61028331806735) (lf 61028331806735)) (lf 139104933028069) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 13825065006) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858317001) (lf 1044913185855307790) (lf 114912858317001) (lf 114912858317001)) (lf 17114800375)) (node (node (lf 10403029131) (lf 9664151568) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319459988) (lf 136353267253326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007699) (lf 1062952877159186468) (lf 1007699) (lf 1007699)) (lf 115457138711704186634616894)) (node (node (lf 10403094675) (lf 864777994168942620) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 950363986388828202) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906709733) (lf 1062952878098710578) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 4228112399) (lf 109961766567966) (lf 4228112399) (lf 4228112399)) (node (lf 99135754527523827993837576) (lf 1071960074534895624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13503584176538181550126) (lf 3408215))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 846767999343181844) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288)) (node (node (lf 112709673787531) (lf 864774695634042904) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107986125593821334) (lf 1004407179635572744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1663131) (lf 7010564480006927826982) (lf 1663131) (lf 1663131)) (lf 2105473)) (node (node (lf 99516071190661) (lf 864791188308672540) (lf 99516071190661) (lf 99516071190661)) (node (lf 139650863194270) (lf 122608298721342) (lf 139650863194270) (lf 139650863194270)) (node (lf 16040927463) (lf 134153036005432) (lf 16040927463) (lf 16040927463)) (lf 3506485)) (node (node (lf 4362313745) (lf 864790088797028392) (lf 4362313745) (lf 4362313745)) (node (lf 13758980235) (lf 9002677717688710758412) (lf 13758980235) (lf 13758980235)) (lf 17248886993) (lf 3309929))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177462849698) (lf 139650191573046) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 680007) (lf 1062952876085444628) (lf 680007) (lf 680007)) (lf 8523833403)) (node (node (lf 113809185431687) (lf 810731499300438040) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638497305) (lf 1044951121422778380) (lf 31339638497305) (lf 31339638497305)) (node (lf 2089183) (lf 7010564482205951082538) (lf 2089183) (lf 2089183)) (lf 1157564759124410560)) (node (node (lf 10268893331) (lf 1144024264971190300) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 1062965523690389572) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 1062957276816310340) (lf 16712016101) (lf 16712016101)) (lf 3375425)) (node (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 8707628891700623392780) (lf 114912724033677) (lf 114912724033677)) (lf 66528306045013) (lf 3473785))) (node (node (node (lf 110510650499207) (lf 1116971880478375952) (lf 110510650499207) (lf 110510650499207)) (node (lf 11363716797751741530132) (lf 116561118134336) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1630359) (lf 846774597486788644) (lf 1630359) (lf 1630359)) (lf 139105067245805)) (node (node (lf 44531361882121) (lf 7822284261949826400280) (lf 44531361882121) (lf 44531361882121)) (node (lf 138551351550132) (lf 122606552809508) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925315) (lf 936852087995236394) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 84122707067016) (lf 864777994169073694) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630279) (lf 747672308692598792) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8560226106682844512324) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 31338833174565) (lf 1144014369366392878) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 1071960074803331084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905641205941) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 107212047613968) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 900825483422728238) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 8707908114877520871436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298276040563618513108)) (node (node (lf 110511187435657) (lf 927820693310341136) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 103365099323428) (lf 5973385241) (lf 5973385241)) (lf 139104664527037)) (node (node (lf 9731956873) (lf 112160387203096) (lf 9731956873) (lf 9731956873)) (node (lf 35738356244535) (lf 950373881590972452) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 1153024870109413418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 118757524668552) (lf 819741997492781086) (lf 118757524668552) (lf 118757524668552)) (node (lf 13490512007) (lf 7674611221371986198536) (lf 13490512007) (lf 13490512007)) (node (lf 139104127639757) (lf 9445804950002544263272) (lf 139104127639757) (lf 139104127639757)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164929563033612) (lf 819754092120686644) (lf 164929563033612) (lf 164929563033612)) (node (lf 14027448465) (lf 1062952875682791438) (lf 14027448465) (lf 14027448465)) (lf 17114783975)) (node (node (lf 13624270987) (lf 9298059812248247402512) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680295) (lf 139652204838996) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810643) (lf 9002866882067200196644) (lf 1810643) (lf 1810643)) (lf 141304358985967)) (node (node (lf 1220629) (lf 136347495235612) (lf 1220629) (lf 1220629)) (node (lf 34638307647519) (lf 1071972721200316458) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676933) (lf 9003056040948131495986) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 999903581552459918) (lf 9298113863140357341214) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595131529) (lf 8560226073697495678984) (lf 128106595131529) (lf 128106595131529)) (lf 17114718415) (lf 3440987))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 1581201) (lf 12214288438) (lf 1581201) (lf 1581201)) (node (lf 102762974726248130400632852) (lf 801722101290909716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641238745)) (node (node (lf 112159649513604) (lf 711652307900809240) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772813337) (lf 1153037512211431432) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 855787294433984550) (lf 6241820701) (lf 6241820701)) (lf 1729453183732744256)) (node (node (lf 954846693886673028) (lf 112155286781980) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8657575993) (lf 129757338894444) (lf 8657575993) (lf 8657575993)) (node (lf 9076870068535266164902) (lf 1062957271447273528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 352291) (lf 1116992771199516712) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 7010501415318493364236) (lf 59928551710733) (lf 59928551710733)) (lf 7852679219) (lf 3162479))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 13422362682) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 747687701855387684) (lf 1827033) (lf 1827033)) (lf 16980599019)) (node (node (lf 927820697673220230) (lf 1116976278525034520) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524816023577) (lf 1004392886789505044) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 103365501976618) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 12282159251) (lf 1117009263874179100) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 846753704886501384) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315742763) (lf 1071971073140834384) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629901) (lf 9002812825677532119052) (lf 130306960629901) (lf 130306960629901)) (lf 112434528969722038816768052) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 1144019866924613678) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 8781397854696597929998) (lf 1712209) (lf 1712209)) (lf 9298262528114529304756)) (node (node (lf 900803497552822404) (lf 927820693310390288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702859460773) (lf 138551887888456) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 1071946878650089508) (lf 16711885013) (lf 16711885013)) (lf 9445872513900345000124)) (node (node (lf 114908697043081) (lf 136349643374616) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356211759) (lf 116011094556710) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258181) (lf 855781789896474674) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 3959676955) (lf 864777994169171998) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 936823494652919816) (lf 1646665) (lf 1646665)) (lf 139104127590605) (lf 3375445))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 12080070708) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 6272631656766815633428) (lf 14027399313) (lf 14027399313)) (lf 66528440393785)) (node (node (lf 1155085) (lf 113259361976336) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 116009886015530) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 846770199574429734) (lf 1827027) (lf 1827027)) (lf 140204578824383)) (node (node (lf 29139004465157) (lf 376860) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691372703) (lf 14161510456) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 9445831941913494585394) (lf 15369543845) (lf 15369543845)) (lf 3457327)) (node (node (lf 2080612369) (lf 9298275992726942973982) (lf 2080612369) (lf 2080612369)) (node (lf 8560262138234951729288) (lf 9445804897225986129928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1958121) (lf 3162467))) (node (node (node (lf 13221798021) (lf 136352529055802) (lf 13221798021) (lf 13221798021)) (node (lf 92484965266054652776169490) (lf 9150449851752004452406) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117540287063797563540) (lf 103364025581588) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1121531563521933528)) (node (node (lf 43432789811215) (lf 810731499300388888) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524816023607) (lf 122604942196748) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1062952877293404198) (lf 14832804045) (lf 14832804045)) (lf 17249067257)) (node (node (lf 954862087250813060) (lf 927847081589604380) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17248559295) (lf 134153036005471) (lf 17248559295) (lf 17248559295)) (node (lf 13282196222757368004680) (lf 1153055653616320568) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359035)) (node (node (lf 1400995) (lf 139646432919592) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 846767998806310924) (lf 51132458639373) (lf 51132458639373)) (lf 16846315699) (lf 3178869))) (node (node (node (lf 79790579942186610048679940) (lf 17047249022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987412517) (lf 16643981370) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 765702100364902436) (lf 1728711) (lf 1728711)) (lf 2072701)) (node (node (lf 1187857) (lf 819738698957897752) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 950367283447365652) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990885) (lf 1044928579018096682) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 1253401) (lf 17046683676) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 846758102933078024) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 1099005865044639848) (lf 15906726059) (lf 15906726059)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 819754091852234798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 1098955282677432332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905641320629) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 1204359) (lf 1204359)) (node (lf 15704875170) (lf 1144024264971190318) (lf 15704875170) (lf 15704875170)) (node (lf 1513254010252525584) (lf 846774596010393614) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 8121147447)) (node (node (lf 2885787659) (lf 819734300911386640) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675319574692) (lf 136353133035596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711884953) (lf 882808892064038948) (lf 16711884953) (lf 16711884953)) (lf 2089087)) (node (node (lf 3422724115) (lf 810734797835190300) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956079) (lf 116011094589482) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852564549) (lf 1153019369732112434) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 1946329101) (lf 1144001175226892318) (lf 1946329101) (lf 1946329101)) (node (lf 57729796874249) (lf 936852085713534984) (lf 57729796874249) (lf 57729796874249)) (lf 13503584176538450182222) (lf 3490133))) (node (node (node (lf 2483200005) (lf 1335342) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810447) (lf 9150449850652492824628) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 8707601874500905631764) (lf 1728707) (lf 1728707)) (lf 66528305946681)) (node (node (lf 1946263557) (lf 139647641436176) (lf 1946263557) (lf 1946263557)) (node (lf 855784546461073558) (lf 1004393985495842824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 9445498668943998795814) (lf 2056403) (lf 2056403)) (lf 9445881521099197104318)) (node (node (lf 83418980840616371656237060) (lf 12080021532) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565935550622) (lf 116011630624824) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 127555966140472) (lf 7449927719) (lf 7449927719)) (lf 3375413)) (node (node (lf 4362330129) (lf 113254932529192) (lf 4362330129) (lf 4362330129)) (node (lf 5302231115) (lf 6567707499954620760076) (lf 5302231115) (lf 5302231115)) (lf 1941737) (lf 3178857))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 100617462112403) (lf 116560447045686) (lf 100617462112403) (lf 100617462112403)) (node (lf 729171) (lf 855787293226024980) (lf 729171) (lf 729171)) (lf 8523849851)) (node (node (lf 87420906365067) (lf 954846689523728408) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953542185) (lf 1004407179904008204) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 8560226090190170095654) (lf 1040479) (lf 1040479)) (lf 141304224751809)) (node (node (lf 3691175955) (lf 1144019866924613660) (lf 3691175955) (lf 3691175955)) (node (lf 1614019) (lf 1153044112905076798) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 1153025970829000766) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 1116998268757737512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 846770197829599244) (lf 112713566560397) (lf 112713566560397)) (lf 66528306159701) (lf 3408249))) (node (node (node (lf 79791760605869320014209030) (lf 79167924437008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325255864341) (lf 109964048269376) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 8707628904894762926116) (lf 2023647) (lf 2023647)) (lf 14020102025499227553884)) (node (node (lf 44531361898505) (lf 918817891968040984) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532957843482) (lf 950357388916310052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 1153014971685601322) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 3825410057) (lf 1144001175226744862) (lf 3825410057) (lf 3825410057)) (node (lf 8412634141899923931268) (lf 738665109437841416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250155) (lf 1153051259596439660) (lf 16846250155) (lf 16846250155)) (lf 3408201)) (node (node (lf 126455045701766) (lf 864791188308672558) (lf 126455045701766) (lf 126455045701766)) (node (lf 43435743043599) (lf 936852085981970444) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028053) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (node (lf 2885984269) (lf 14227767342) (lf 2885984269) (lf 2885984269)) (node (lf 14027448525) (lf 1071934784022183950) (lf 14027448525) (lf 14027448525)) (lf 16712130791)) (node (node (lf 11476770955) (lf 7527136352371890192400) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 138552290541646) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 1071960076413943844) (lf 614427) (lf 614427)) (lf 115457138711704186097745982)) (node (node (lf 12013707411) (lf 10603446300) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 950367284923760682) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443580645) (lf 1071960077353467954) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 112160789856286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 1098981672299167752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17114718443) (lf 3424599))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585039) (lf 136351522422836) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327403610181) (lf 6567806583544469602324) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445950812216)) (node (node (lf 112709673787525) (lf 900803493189877784) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220062870) (lf 950367282642059272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056347) (lf 103365233541158) (lf 2056347) (lf 2056347)) (lf 70927023841401)) (node (node (lf 117108257235077) (lf 12214255644) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650796011678) (lf 116011631607876) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257831) (lf 140750105870392) (lf 15638257831) (lf 15638257831)) (lf 3522869)) (node (node (lf 4362280977) (lf 12080021544) (lf 4362280977) (lf 4362280977)) (node (lf 15772278987) (lf 6272631652368769122316) (lf 15772278987) (lf 15772278987)) (lf 2105577) (lf 3342697))) (node (node (node (lf 11208351879) (lf 13826023502) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9372062982216054931510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679959) (lf 1098981673104474132) (lf 679959) (lf 679959)) (lf 8255332411)) (node (node (lf 113810124972175) (lf 819738698689396760) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524279119913) (lf 1062965519932293132) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 8560090984400371990570) (lf 1826975) (lf 1826975)) (lf 3162371)) (node (node (lf 10671562903) (lf 13690830876) (lf 10671562903) (lf 10671562903)) (node (lf 46734412161093) (lf 1153037516237963332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 1071964476071067716) (lf 15638241481) (lf 15638241481)) (lf 3408193)) (node (node (lf 1026919682161262724) (lf 13690830888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323533) (lf 9002776796880513089548) (lf 130306155323533) (lf 130306155323533)) (lf 66528306044981) (lf 3506553))) (node (node (node (lf 110511187370119) (lf 711647909048991760) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716797751741415444) (lf 9150539929242110165056) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023575) (lf 8560090981101837107236) (lf 2023575) (lf 2023575)) (lf 139105067245757)) (node (node (lf 5435957261) (lf 105563317338136) (lf 5435957261) (lf 5435957261)) (node (lf 16913006781) (lf 116011094540324) (lf 16913006781) (lf 16913006781)) (node (lf 1925283) (lf 1044938479052324906) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 972861642219094152) (lf 10603577374) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5302198343) (lf 846767998537875464) (lf 5302198343) (lf 5302198343)) (node (lf 8389501005) (lf 9445669822222513602628) (lf 8389501005) (lf 8389501005)) (lf 3359055)) (node (node (lf 22542605918217) (lf 105557411708974) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 1098981672567603212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641074869) (lf 3506559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 918839882200645678) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 9445795892225754628108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298276040563618513076)) (node (node (lf 684626317392527492) (lf 9664004112) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 134702322573477) (lf 9298276011418640646208) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 855774093315080228) (lf 8120901705) (lf 8120901705)) (lf 139104664395965)) (node (node (lf 114908697059465) (lf 113259898847256) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356244527) (lf 1062965521542905892) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 8707718980185845383210) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 1269787) (lf 7084369466302363254814) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 7674647250169005228040) (lf 15503843527) (lf 15503843527)) (lf 16980484325) (lf 3211601))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 164933992267788) (lf 7084369478396991160372) (lf 164933992267788) (lf 164933992267788)) (node (lf 14027432137) (lf 1071960074937548814) (lf 14027432137) (lf 14027432137)) (lf 17114783927)) (node (node (lf 11476885643) (lf 112159850332176) (lf 11476885643) (lf 11476885643)) (node (lf 93694038668630720082395158) (lf 138555109113976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 9003074047650059616292) (lf 1810635) (lf 1810635)) (lf 141304358985919)) (node (node (lf 29139004497941) (lf 138546786926620) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216672815) (lf 1098994318964588586) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 9445777898717966041138) (lf 15906676901) (lf 15906676901)) (lf 3391789)) (node (node (lf 999903581552427150) (lf 136350046027806) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8560262142083443769540) (lf 8707800026287440527368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144045712696983758) (lf 3490139))) (node (node (node (lf 13221601413) (lf 1116999922186387510) (lf 13221601413) (lf 13221601413)) (node (lf 1573008) (lf 1116992771199549494) (lf 1573008) (lf 1573008)) (node (lf 134704738771093) (lf 846774596413046804) (lf 134704738771093) (lf 134704738771093)) (lf 9445854497302812360920)) (node (node (lf 112159850864772) (lf 86871619387416) (lf 112159850864772) (lf 112159850864772)) (node (lf 66524279136309) (lf 950340894631034892) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 882808892198256678) (lf 8389369933) (lf 8389369933)) (lf 141304359002361)) (node (node (lf 954862087250813074) (lf 475164) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1441222253865320504) (lf 130856850522222) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1908841) (lf 1044949469739221048) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 417827) (lf 1144014369366392872) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 9002749775282748817420) (lf 59928820162629) (lf 59928820162629)) (lf 16846332147) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 13690830906) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 846768000416923684) (lf 1777863) (lf 1777863)) (lf 17114816755)) (node (node (lf 927828394321764490) (lf 810731499703140376) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 66524279021593) (lf 950352989795991572) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 855777391849963562) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 10671546503) (lf 1135023662652096540) (lf 10671546503) (lf 10671546503)) (node (lf 112713432342661) (lf 7674476113383164837896) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960491) (lf 1153035866433650768) (lf 7449960491) (lf 7449960491)) (lf 3178821)) (node (node (lf 88858040197222780681601030) (lf 16643981352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 9445534683447366664204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 112434676543674628493180980) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 107212584484888) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 927851479636181038) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 765690005736996878) (lf 44535523156041) (lf 44535523156041)) (lf 9298276040562678857908)) (node (node (lf 900803498022609030) (lf 9664053264) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 134702859460757) (lf 139651399532616) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 1098968476816965668) (lf 14564368537) (lf 14564368537)) (lf 9445872513899808129212)) (node (node (lf 14026940557) (lf 138548666662936) (lf 14026940557) (lf 14026940557)) (node (lf 35738356211743) (lf 122608164323366) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 1044932977064607794) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 10671579283) (lf 954849988058759198) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 1044909887320424456) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930598604) (lf 3391829))) (node (node (node (lf 4630585349) (lf 1335336) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 1116991671687921716) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 6567779561946705330196) (lf 1728595) (lf 1728595)) (lf 70926621122665)) (node (node (lf 1946296333) (lf 116557896908816) (lf 1946296333) (lf 1946296333)) (node (lf 93696104730988573316399126) (lf 950336496316022792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 7010528451209908797478) (lf 2056415) (lf 2056415)) (lf 140204310388927)) (node (node (lf 46732801187861) (lf 138546786975772) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 14966816824) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 104466221613112) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 4362330141) (lf 3892690984) (lf 4362330141) (lf 4362330141)) (node (lf 8560262142083443769480) (lf 639588116658765836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2105583) (lf 3195235))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 9298023804341949300790) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002018649834406036) (lf 1062930883168108564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058410315186392)) (node (node (lf 43433863553039) (lf 819738698689347608) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772715033) (lf 116011094343692) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353237) (lf 1071960076548161574) (lf 16980353237) (lf 16980353237)) (lf 141304358969537)) (node (node (lf 1237015) (lf 954868679756480540) (lf 1237015) (lf 1237015)) (node (lf 17248559293) (lf 140751649865856) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757368004648) (lf 1044939579771912254) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803)) (node (node (lf 1466531) (lf 900825483422728232) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 8707610877302113878028) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138) (lf 3277173))) (node (node (node (lf 79791760533807327459983364) (lf 684626310076760080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987412501) (lf 16912449594) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 846770199440212004) (lf 2023635) (lf 2023635)) (lf 70926889558125)) (node (node (lf 9346855575561) (lf 7084369463003828371480) (lf 9346855575561) (lf 9346855575561)) (node (lf 11584834533905444192282) (lf 950373880517230612) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 1062942977796014122) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 1677893641) (lf 86864505929758) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289221) (lf 7674512142180183867400) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846282987) (lf 1153049060573184104) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 127005875298439) (lf 12080021550) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854107422429315212) (lf 1152998479011184652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576213) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 128654337392778) (lf 13690830894) (lf 128654337392778) (lf 128654337392778)) (node (lf 1513254010252492816) (lf 8781451897892126474254) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8523800631)) (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319574676) (lf 138552156323916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007709) (lf 936852087592583204) (lf 1007709) (lf 1007709)) (lf 70927023726655)) (node (node (lf 3422740499) (lf 819741997224149020) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956063) (lf 103365502296106) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564517) (lf 855787295239290930) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 10478164980977407000588) (lf 105563719991326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 1044938476770623496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13503516619794991923246) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1597486) (lf 4630683653) (lf 4630683653)) (node (lf 34637770711055) (lf 9298023803242437673012) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990867) (lf 9002749779680795328532) (lf 1990867) (lf 1990867)) (lf 70926621024313)) (node (node (lf 5167620109) (lf 83565568294936) (lf 5167620109) (lf 5167620109)) (node (lf 1107989974220161190) (lf 950352988990685192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 801731996895559718) (lf 1728667) (lf 1728667)) (lf 9445881518900173848766)) (node (node (lf 99516071190675) (lf 1116991671687872540) (lf 99516071190675) (lf 99516071190675)) (node (lf 139650863194294) (lf 129757338239032) (lf 139650863194294) (lf 139650863194294)) (node (lf 7986798631) (lf 129754989428792) (lf 7986798631) (lf 7986798631)) (lf 3391797)) (node (node (lf 1946361873) (lf 376872) (lf 1946361873) (lf 1946361873)) (node (lf 13893214411) (lf 666609714423037964) (lf 13893214411) (lf 13893214411)) (lf 2105581) (lf 3211625))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 136351656640566) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 882808890990297108) (lf 974937) (lf 974937)) (lf 8389615675)) (node (node (lf 113809185431691) (lf 10200875032) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737953542169) (lf 950367282910494732) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 801734195918815274) (lf 778271) (lf 778271)) (lf 17249050817)) (node (node (lf 3691241495) (lf 927851479636181020) (lf 3691241495) (lf 3691241495)) (node (lf 1630403) (lf 950373883738456132) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 936856487249707076) (lf 16712016103) (lf 16712016103)) (lf 3522875)) (node (node (lf 98967120789636) (lf 927851479636181032) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886871693) (lf 7010528436916257636364) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867093) (lf 3424633))) (node (node (node (lf 79791760605869320014209028) (lf 79168729743376) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 9002776810074652622884) (lf 1826967) (lf 1826967)) (lf 14020088513050675347548)) (node (node (lf 5435957263) (lf 10201022488) (lf 5435957263) (lf 5435957263)) (node (lf 139101174472885) (lf 1004400584444756004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892547) (lf 855787294702420010) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 84122774184073) (lf 819741997224280094) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670170696942895236) (lf 846766899026231304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 1153052359108067438) (lf 15772246187) (lf 15772246187)) (lf 3424585)) (node (node (lf 1035927981061849222) (lf 12214255662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556239) (lf 1044938477039058956) (lf 61028197556239) (lf 61028197556239)) (lf 139104933028021) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 13087473688) (lf 1597579) (lf 1597579)) (node (lf 7315218469) (lf 16643981358) (lf 7315218469) (lf 7315218469)) (node (lf 114912858316945) (lf 882808890587643918) (lf 114912858316945) (lf 114912858316945)) (lf 16712130743)) (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930803) (lf 139651802185806) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007643) (lf 1098981674178215972) (lf 1007643) (lf 1007643)) (lf 115457138711701987074490430)) (node (node (lf 12013723795) (lf 100059182333980) (lf 12013723795) (lf 12013723795)) (node (lf 34638576082975) (lf 950373881993625642) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241477) (lf 1098981675117740082) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 105014032031887) (lf 113260301500446) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 1153024867827712008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943823) (lf 3490135))) (node (node (node (lf 11074084997) (lf 100066497347638) (lf 11074084997) (lf 11074084997)) (node (lf 11142112669538808283150) (lf 138550545711156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 765693304271880212) (lf 64327135043605) (lf 64327135043605)) (lf 113643491687329514818043960)) (node (node (lf 79174300680324) (lf 10200776728) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 950373879711924232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 855775192826708006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023841345)) (node (node (lf 117110136316053) (lf 1116992771199516700) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581121) (lf 127557510332520) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 882809985133166648) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 1297071879068254224) (lf 100059450884136) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 13893197963) (lf 6567779557548658819084) (lf 13893197963) (lf 13893197963)) (lf 1908945) (lf 3195245))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (node (lf 1089970077883973778) (lf 12885426234) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974871) (lf 1153024868633018388) (lf 974871) (lf 974871)) (lf 8255266875)) (node (node (lf 113810124955787) (lf 83566776401944) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524279119897) (lf 950352989393338382) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 8707664936990316838954) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 10268893319) (lf 1117004865827602460) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 1044951125986181200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016073) (lf 1153029269363884100) (lf 16712016073) (lf 16712016073)) (lf 3440961)) (node (node (lf 1026919682161262724) (lf 1117004865827602472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629957) (lf 801717703244398604) (lf 130306960629957) (lf 130306960629957)) (lf 66528305913909) (lf 3539321))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915996995749) (lf 9298113881832055013440) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002143725928598) (lf 8707664933691781955620) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304224719085)) (node (node (lf 5435957257) (lf 9150449835259330035736) (lf 5435957257) (lf 5435957257)) (node (lf 16912982196) (lf 122608164306980) (lf 16912982196) (lf 16912982196)) (node (lf 1990851) (lf 1062952877561839658) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 118757524684948) (lf 1116979577059917854) (lf 118757524684948) (lf 118757524684948)) (node (lf 6912811079) (lf 7674593206973476683784) (lf 6912811079) (lf 6912811079)) (node (lf 13429788191944845590604) (lf 8707908145663846449220) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440975)) (node (node (lf 57727112241189) (lf 475182) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 1153024868096147468) (lf 114912858300559) (lf 114912858300559)) (lf 139104664461525) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 918841536031588368) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 12885426222) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 846766899428884494) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298276040563618382004)) (node (node (lf 7379382255801213173892) (lf 900799095143514128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573461) (lf 112163608428616) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901657) (lf 1044925280483213348) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345131228)) (node (node (lf 14026940559) (lf 116558433779736) (lf 14026940559) (lf 14026940559)) (node (lf 35738356244511) (lf 1071972720797663268) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 9445588743135569625130) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 2080612379) (lf 100066161770526) (lf 2080612379) (lf 2080612379)) (node (lf 13893165191) (lf 103363220275208) (lf 13893165191) (lf 13893165191)) (lf 15906676941) (lf 3244369))) (node (node (node (lf 872488965) (lf 878307491057238046) (lf 872488965) (lf 872488965)) (node (lf 164933992218636) (lf 100067638165556) (lf 164933992218636) (lf 164933992218636)) (node (lf 114912724066449) (lf 1153024868230365198) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 13624500363) (lf 9150503874056812068880) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 139654620758136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 9445831934216913190948) (lf 2056413) (lf 2056413)) (lf 141304358887615)) (node (node (lf 46731190542357) (lf 105557411610652) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672799) (lf 1153037514493132842) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 9003074055346641010738) (lf 16443547845) (lf 16443547845)) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 138549069316126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 9002947931467330224136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960233) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1335354) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1144014369366425654) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 8707664924895688933396) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315284712)) (node (node (lf 1171471) (lf 9371657641756916432920) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 950349690724188172) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 936852087726800934) (lf 6241755165) (lf 6241755165)) (lf 17249067261)) (node (node (lf 7822230218758660702340) (lf 136347495383068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575613) (lf 134153036005459) (lf 12953575613) (lf 12953575613)) (node (lf 66527500754985) (lf 1153049056546455608) (lf 66527500754985) (lf 66527500754985)) (lf 3522871)) (node (node (lf 1351843) (lf 475176) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 9445471633052583362572) (lf 44535388872717) (lf 44535388872717)) (lf 16443662515) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864371) (lf 13825065018) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 8560036937906308562980) (lf 2023641) (lf 2023641)) (lf 17114816747)) (node (node (lf 927828394321764486) (lf 98966247473176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 94298575369917379513745432) (lf 116011094409236) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1892581) (lf 882798990016839722) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 12282224791) (lf 16643981340) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 846754804398145544) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846266603) (lf 1062977068025610344) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 88859811120685952419553314) (lf 16912449576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8117504253868195217548) (lf 103363488710668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104933028083) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 89620398538776) (lf 1597573) (lf 1597573)) (node (lf 32438747488267) (lf 13422362670) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523123217) (lf 846770197963816974) (lf 44535523123217) (lf 44535523123217)) (lf 2023543)) (node (node (lf 900803498022609028) (lf 1143993478645399568) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702322458773) (lf 113263388508236) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 1153011673150717988) (lf 16711885001) (lf 16711885001)) (lf 9335178535360133824700)) (node (node (lf 14026940553) (lf 139648178307096) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956087) (lf 950357389318963242) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693637) (lf 1062947375842525234) (lf 7315693637) (lf 7315693637)) (lf 3277089)) (node (node (lf 10671579275) (lf 10603675678) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 855787292420718600) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1597480) (lf 2483134469) (lf 2483134469)) (node (lf 34637770743823) (lf 7822284277342989189172) (lf 34637770743823) (lf 34637770743823)) (node (lf 696403) (lf 738671706507608084) (lf 696403) (lf 696403)) (lf 70926621122617)) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642841255) (lf 950349690455752712) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 7674611237864660615206) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 83417800140907063963435012) (lf 139646432821276) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200686117023) (lf 116011227922488) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449944167) (lf 107764756545592) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 2080579601) (lf 105557411610664) (lf 2080579601) (lf 2080579601)) (node (lf 8560262142083443753096) (lf 846754804666581004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1958097) (lf 3260771))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 9371810780636921724982) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 1098959680723943444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410180968664)) (node (node (lf 43433863667727) (lf 864774695634141208) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136297) (lf 122608164110348) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 1098981674312433702) (lf 16980353229) (lf 16980353229)) (lf 17249067201)) (node (node (lf 2080579607) (lf 12885426204) (lf 2080579607) (lf 2080579607)) (node (lf 140750441922748) (lf 140752455172224) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282128667113555558440) (lf 1062953978281427006) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440955)) (node (node (lf 1351717) (lf 918839882200645672) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 6567806579146423091212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 83572547584016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 17046683706) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 7010528450110397169700) (lf 1728663) (lf 1728663)) (lf 14020102025499227619436)) (node (node (lf 1140973581) (lf 100065759117336) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751532957909034) (lf 1004393987374891044) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 1071950177184972842) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 3825410069) (lf 86865311236126) (lf 3825410069) (lf 3825410069)) (node (lf 8412670172896167502018) (lf 6125057697579801018376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 1071986466303623276) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 100066766635142) (lf 1116991671687872558) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898083468) (lf 855787292689154060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664576181) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (node (lf 128654337392778) (lf 1117004865827602478) (lf 128654337392778) (lf 128654337392778)) (node (lf 1513254010118275088) (lf 103363622928398) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16712130803)) (node (node (lf 9597722763) (lf 918813493921529872) (lf 9597722763) (lf 9597722763)) (node (lf 1098977826827436180) (lf 139651667968076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761883) (lf 1044938478649671716) (lf 761883) (lf 761883)) (lf 115457138711704186634747998)) (node (node (lf 3422773267) (lf 86865311154204) (lf 3422773267) (lf 3422773267)) (node (lf 34638576148527) (lf 122608164356138) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778560549) (lf 1044938479589195826) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 1062952875280138248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13503584176538449985582) (lf 3359063))) (node (node (node (lf 4630814725) (lf 136352529055790) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585063) (lf 109963242962996) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728659) (lf 747678905762365460) (lf 1728659) (lf 1728659)) (lf 113643749955258445950943320)) (node (node (lf 81000833945388945089052676) (lf 819738698689249304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974220161174) (lf 122608164077576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 846774597621006374) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054)) (node (node (lf 117108257235091) (lf 100059450884124) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287656606) (lf 140752454680632) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6912794663) (lf 130854501072952) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 4362313753) (lf 139646432821288) (lf 4362313753) (lf 4362313753)) (node (lf 15772262603) (lf 846758103201513484) (lf 15772262603) (lf 15772262603)) (lf 1941713) (lf 3260777))) (node (node (node (lf 11208302727) (lf 13691543628) (lf 11208302727) (lf 11208302727)) (node (lf 819754100241744018) (lf 138550679928886) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729111) (lf 1044938477575929876) (lf 729111) (lf 729111)) (lf 8523833451)) (node (node (lf 87420906365063) (lf 1116976278524985368) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524816023605) (lf 950373879980359692) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 846774597889441834) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 3691175943) (lf 13422362652) (lf 3691175943) (lf 3691175943)) (node (lf 1663171) (lf 1044951125180874820) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1044942878306795588) (lf 15638257865) (lf 15638257865)) (lf 3350935)) (node (node (lf 125356406513826) (lf 13422362664) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306155323589) (lf 7231889365801174908940) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867061) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 9663905808) (lf 84122371432583) (lf 84122371432583)) (node (lf 11363446580124630417428) (lf 113262583201856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023623) (lf 801730897383931940) (lf 2023623) (lf 2023623)) (lf 14020102025498824900700)) (node (node (lf 1140957193) (lf 1116976278525132824) (lf 1140957193) (lf 1140957193)) (node (lf 12886450356) (lf 116009483042852) (lf 12886450356) (lf 12886450356)) (node (lf 1990891) (lf 882808892466692138) (lf 1990891) (lf 1990891)) (lf 3326223)) (node (node (lf 119307280490633) (lf 86865311285278) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 8560027915313891016712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 1153055657642950772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457353)) (node (node (lf 1035927981061849222) (lf 1116992771199516718) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465414) (lf 1062952875548573708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905641205973) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 107215269134364) (lf 1335443) (lf 1335443)) (node (lf 7315218445) (lf 16912449582) (lf 7315218445) (lf 7315218445)) (node (lf 14027448521) (lf 936852086116188174) (lf 14027448521) (lf 14027448521)) (lf 17114783987)) (node (node (lf 10403045515) (lf 7527172381168909221904) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796967) (lf 136353669906516) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 1153024869706760228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 12013756563) (lf 113254932480028) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 1044951123436044330) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241445) (lf 1153024870646284338) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 999886538786652302) (lf 116558836432926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 7674701293364533772296) (lf 128106595147973) (lf 128106595147973)) (lf 17114718439) (lf 3359067))) (node (node (node (lf 13221568645) (lf 864791194952532022) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 139650057355316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632900) (lf 846770198366470164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643749955258445145505848)) (node (node (lf 918813498284261508) (lf 1116976278524887064) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558581) (lf 1044951121154342920) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 936839987327336486) (lf 6241820749) (lf 6241820749)) (lf 70927023808577)) (node (node (lf 117110136283269) (lf 1135007169977434140) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592313) (lf 127558315638888) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 1098982770468175928) (lf 16577781927) (lf 16577781927)) (lf 3408183)) (node (node (lf 303139) (lf 864791188308672552) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 738667308461096972) (lf 1679437) (lf 1679437)) (lf 2105553) (lf 3244397))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 1135012667535654970) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 9003074038853966594068) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114833147)) (node (node (lf 113810124955783) (lf 918817891967942680) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953443865) (lf 122608164126734) (lf 35737953443865) (lf 35737953443865)) (node (lf 827459) (lf 9002812842170206535722) (lf 827459) (lf 827459)) (lf 3219847)) (node (node (lf 12282175639) (lf 13825064988) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115941660810297348) (lf 1062965524495695952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425608) (lf 1044949475376562256) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473729)) (node (node (lf 1368103) (lf 13825065000) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 846774595876175884) (lf 121509793800333) (lf 121509793800333)) (lf 68727329169461) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 79167924535312) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915996995733) (lf 136352327729216) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385289) (lf 9002812838871671652388) (lf 5973385289) (lf 5973385289)) (lf 141304224653501)) (node (node (lf 79724190736521) (lf 7527172385566955733016) (lf 79724190736521) (lf 79724190736521)) (node (lf 138551351550132) (lf 1004407181514620964) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990819) (lf 1071960076816597034) (lf 1990819) (lf 1990819)) (lf 3375389)) (node (node (lf 972861642219094152) (lf 1144001175226794014) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 8560036922513145774088) (lf 13893181639) (lf 13893181639)) (node (lf 16980484331) (lf 9445777908613570691140) (lf 16980484331) (lf 16980484331)) (lf 3457359)) (node (node (lf 31338833174537) (lf 136347495383086) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967695) (lf 8707718963693170966540) (lf 131405666967695) (lf 131405666967695)) (lf 139104664461493) (lf 3244417))))))
set_option maxRecDepth 524288 in
private def p25793 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117a720c61f0c46140a3b0c7630ec138fe3fc877f8f921dfa71ec5891c7710a41f54e398cbe1ac26c6c613058a363271bc4c91c6b17543384e338492060a226c13d089938c621184069c5f18743244e2d8ab2140c2bf86630d0d38ae28f81d69c53136c1958e2700aa0692713c4db065638146e7818d00453896266844c8e831f5c3a04e238c36185c2814ddd9bba1fc2710c5a30801387e26c832f0d6212ec0d04e1d8cce19942814e1b8082050400c80c29c3310d433285cc9c2f10c4265844c9c2b10c4226444986c61122709c4310891023e08d8256811b0234003808e9bc715646f14e118bd617e42814e0b8d96186426c85e70be2197c7054e0f8caa19c2706c2491a29382e3578e098b36167c2814e07892605f2702c4db0656380e0b381a09c03124c6f04dff831e034c0cf47478ec61d1a6fec48f0aba19326fdc7f30fe137e626785890d1937de2698615061e1a626fac4d30c2a0c9c34c4df38fce1f926f8c7e91bda110a3c7c78f0ce21f5c3f44def873a1e363c687e70ee5379e2498de69bdb1f5c3c74deb89a6194c35e8dd90d321f946f4c7e70fe9379e0ad817c9bcb14e43574de38c3213642aa85030cce166c3574de182be05f22b6c4310bee15b42814ddf8bce17c4281470d8f521c32380c7e70e0137763f987589bb7057c31282b69bb31af46ebc6530ce1375630c8dd38bf6374624586489b9f063c0d04dcd89960d8c225471b80de1c6c3ef86e89b97150429f847c9b93189435841f5839215040fa4dc789f613c402b81f29b8b01040614dc38082361405e4dc188f20e9a077c0ef016d36ee08080bc970b0a842998b849b0f14ec6c34db1814a12f2062c2430183030400480c49b0f016c0fb4ba788f605fa5d1c1cd055e14ec0f84287839a0a1a5d0c5270c09178631785e084bf073412f4b9f8a761be2143c11b050e36aa5c2c1bf03f208dc0f34b83814208525bec351079a0d823b6c7a70ed90f561ea83e309792db604d821896d30e0c011435f86a210f41af4b65823609760e6825c8c9f0124223814883eb017c0fa46478c8e119c32746f38fc21bca36dc6db000909360e0829f04991efe3e787be86ef0d4c1f0837687a30f741e884bc8e5f1f7c39746a78d4e0cd2348c4b707d51a2634484a70d211f361a983768f97017c23e471f86a20d842f2876b0e1f1f143e641d5838e010c0ea46f980b607ca370c1ef03e200446dd46dd8fbe1c6a2b4c1c7009614ac0ed43af8dc21c7a125c7c50e1d07b62b3856909790776281802303da140c011862702d20aea098c1c7171636c45b6813104c20772098cdb116da2e2c0e383af0aea2e845b28dc102622e7c12581d9000e07cc0f7853b05360abc5d18b850a16044c5c9828b174e10f431885c30f96093a098c3af1b822d945be8130849736c45b68529174e0ebc2ba851f0752361c5c58ba30c6214142738dbf170637045b28ba1006a0d440e381f103e6013402d8b69012a092c36e8b9f055e2e1408985c3000a178c37c86da84970a6c6d88b6d0a522e9c1d785750a3e0ea46c38b8b174618c42828dc116ca04c45cf82af049536fe0e38dbe9b83071c0e18b831b7f36fc0ec84e9042536fe003800903e636ee278821496fb2d940e386dd1706084c10884e916f91b7617586dc96cb071c0eb8b6503a9092e5c285c304961f2e2f1872f0df31f7c3e54131971604c414e86dd9b762e12098cdb10aea2e846df8dbb16da2e9c21e8035170a044c125872f0dba1be40984dbf838e36fa1d7c1c7075e2e9c6dfc52917260a2c0eb424b8226092a398c1c716f91b8e37187309b5314a45d4c1c7008607625bec00903b115ae2b58212875f2df45d48b85075e0a6c5c981c704fa36a26dec353009614ac1b94d87887210f45d086fb86a6012c2958374875f2df46d88b6d171615d45d08513006a10f46de8ba30c6214c410083af0dbf1c6c36e87b30a990ebe5c582010a6207045b683af000615343da86df0df604c66c381309b7b2ea45c281c70a3e075c6ddc27d17252ea60e08db116da2e2c08985c3053e093c39786dd0f9615d45d08513087a178c318862f174616ec5d44db9808e36de0e381d49b6b057c24681809b67132c1f24db1808e071c0ea828917250fbe23482ba87d30fbc25283e89b5f0ee41f54dad8dea2e963e7876896cb010c5b28009038e13a42928ba5042a087c5c14575838e012c29581d8842f010c05e40a78aea029c10b4dab8b8e09720eec26504e62e145d385290b8e097400581dc9b53095c12c800b09d60772384c1c300a608ac0f440e78fe61c22072c0e50022039a466c2e105960b8c46648ed859e0b944764da780a214c40f44da5814208662b582189b471f543eb875c9b431f643bbc7c90eed366e26b8d9a95a7026c05e4ad195a22b4c23e4d9f8ae608522b7c18f00450ebe29881ea87530ebc23283a88adb15bc2b684bc9b3b12440c045538fce1e322a8c55309ba15423c0c78f0fae1c0a1e7c3b3079d1b9e37387809b370dfc2034d99876a0f926cbc5cb04b936562b882189b27189419c4d91892606020c1c18905e105e60c1846902f11e163b387e10f09159629785650b29363e15f83031b1b09241544d8b849209e26c4c48705a218ea474c8e91b12292c1618a3291d323f447882bf11d1362616a82c91451361e5b6816f1715361604c809d0979) (q (ReplayFast.packedGroup 6 0x18ea775c3ab1dd311dc3264ee7807e00e41f44ee587ca0fa41dc8ee3808202f22e6c62104aa17322cec50307770eec2ce84009dc31fd46f98e2c9d73121c16e8eae8f3310bc1d683a906f20d643cc8553087d1e3600c814082c71e3421f412182c60482043c011010d39ce1bf840296fb39cc754868a82d305a45be4e3f8e7a36321fcc3f91c7e1a6a75ac4bf06b63ad42204eb78232067a758c16100453a4e3088e8d8ca61a62090c25302411e96728843e8c1b0ed420046078c1a13ac3034005800a1e9273ec6590d3138c631286b09c5b13247074e278136030a710c65f0d5d37fe2f686ae87ef0ecc1fb4de3876a100a6ecc37f0749101e2c784069b4f00ec01f844a80b3016423e436b86d6384a5bec163004523b62aa8e2c8adb17a42b647f38d963ada3f3c48d1bfd1f862498eb88fbf3a3474947d782ce389a38fc5130e3d1f562488eb08f9f185473e47c98d96378a3e3c2bf1b151f1620f8e208f87135c71847bd899237622b5c1c90ad51b860e586e08f77072c2b547a98a1e2df23b1c2e111d9093e1018da68427072410941e5838207920e2c1c5049d09460e2825083d307040f441e78382079a1aec35106b90d861a88360888710bc221443f885e10fa34cc4d30d31066e26a819a8d37134c34d469789a61a5a34fc4d30d3d0fee26883fa87f313441fc43f789a20fda0e9c1bf03a51d563b187548e771d8c39d47a18f521e823cec7a90f391c163d487048ddb1f3c37647a38fc21e8a3b3c7e10ecd1c4e3f087128f631f843de47278f921c9a22fc7d708bd1ebe3eb87d48e6f1f5c39b479b8fce1e6a3bcc7e70ef11cd63f387348e4b1f9c392479f8fe61e7a3a5c7f30e951ca63f987288eaf1d5c3e347a78eae1eea3c4c7570f111dbe3ab876e8ddf1e9c37747498f8a1d2237ec7c50df91eae3ef87aa8db71f7c36d47ad8fbe1f0a272c7af09c91eae3d584e48f4b1ec427247a38f5a139224fc7a3093d1e863d2849e8f3f1e7c24f479b8f42127a22fc79b08bd1e763ce845e8f331e6422f4edf8a6207ae0e081ea8893122426584489dbb056c0d0469d89a61a726c4c6131b11379626c8de49db7124c74c4dcf89b6373a047c1cd011d361e0e48d869707072c5c146f983921be26d2c1cb1b4936ae0e68daa9b3f072c6cf4d97839a365a6cac1cb1b29076e0e381da86df0d4c1b7437586a60dd22e6c4350b99048621b812083af071c0eb41d9838e07620fbc1c903ed08460e5821083e707240f941f1839207c20f7c1c903dd11462188450889710c4225444f8862113a1b8c35306e10dce1a983728807135c201438986aa0e2276cc1cb042508560e58214880b135c202440189ae1002203c4d7080d102626b84088d6f136435b46af89b21aba359c4d90d65096e0e6825a84af073412b4259839a09626c8c15f1b21069626d81a4833f136c0cf41a189b60682358c4d90d611ad626c86b49ce3197c7384e59865a396270cc61f1c312db60e58b6c973f07245cf40a78396029a76bc15902f53b5632486471ce6185c7164ed38cce19942cf8de31c22191a0d3c4db034d3b461bf842107593b3e24786d11d9b157432241a389b6068a765c03901093b2619884a09d8f05441554de58c4637922f6c5fd0bda3822762c57f1c813b0e23d817c9d831ae432986710aba173c3254ebf84e609d46414ebd9c8e1c2a6ffc17d030204dc7274df189b637fa3dfc5df1be11da63df87689b3b020c0ad8d9c9be310bc2648df09d771e4c3f64df18ce204b46f84eb98c323ade324864d0bd6378a75ac78d07293ace06980d700453ac6215808302f611e41d64eaf8c221aec32984c90bae1f943384ead8fa618da755c13d1cad368e6d183449c57071c7154ddd9bba0d12754c6630cc2140a753c75d0eeb1f5c3ba47078ec61c1a752c08302f53a8e2f785ff1c113a86308865906121fc631f87d10fe6134c3f886989d3f16243444e9d8c3a3a6e2fa86489bd31964269831b0c2a1a623a6cde90e993a6630e864c9d2f196418d8e329d2b17d43234e9389b2168c35786b30c4a0cca748c2cf0c2618fa747c4250b811136246844c9b93136c1988dc89d1b136c2d180db0d5e11dc7184e8b8176008a220c42f08810e6e1bd839a9c4b122c7124e89838e0a4a743c6c51d07186432446e585263a0c14a4005800a1e9c372444d8c021132742c57507513a0e02381d89c430dfc7104e8188f205ea3c9c7a90f251dee3f9877a9cff00e405e42198396086273ec3251cd539ee3228e191bc539e639e87589c4b10c47124e77885e120409685dd0986110a224c431089137362188dcc9ceb133c2c486869ce7186c2aa86449ce3136436286190d6138962f98e249cdf332c1e48bca889b10c4266844c9cdb056c26d819f030205f406981351c9d39ae0f082aa9cd3107c6cd472b8f921caa733c43108991f9631d82b5856a1f92732cdf30eb5398e24384c9085e049c2ea84431cc3394431d42b58fce1f4a159c2b308f60ad272fc7050f521fb272ec6551cb7175c3384e598c4a38e272bc15f1cab12340be4e3989b21b2471c4e03885e175422143ff87fe0392250c4a90942380a729c0831b3939462a987d29c9f01f403b80229c5306040be803b1c5139361548e4b85e2392639f8e478fce1d32722c42f06b610fa6fac6531be91cf63f9873c9c870dec3cbc7f30f2e) (ReplayFast.packedGroup 6 0x30b6521820d13e91cee73b812d0f2a1cec13d4c1183a20b6c647496392c623ba2fec4cd08ce071c7d181db09d213b42fe48e391c608bc71c82f50c461b2432f86b31cb207c44228c1105460a744f58ca898231b2432f86b3108a396471c862303e2238c11782f518220a7c67282f513d530464228cad13d727ac4f64be191222f3e0d5898091c738e41178249128a22fc16282f50c4639644e381d111c528a644c89c98356263a471c9c703e227f40f08c6311b236dc47a8047024a30da2fec4cd0cbe39042fe8f9f0d0d22fe72c8e7105ea08bc425ca3b14d6092452a422f8d92197c359822f108b15c476c460983163dfc18c8faa845f18246168e3908ce396417a86c91f4211ec738822f0032002c6db8837109602f2117c2f51cb21b246168609045e38e241bc845106e087410d8be0906f31f410f8bbc845f3e8423d84671ce228a441b822f109636dc0eb856911b2011c294844f11c622fc621484b9452212c0c088e31a1e349466a484b82122724422422f9ce23e84514847708f6119c32f86b3045e166c2d585af030205f401d8149099a3e9c3438e41088e00541d28088908b33746348221179d20de42588451ef220da117c22f11c7238c472c2c314a9238e47188f11ef223da117cd0b19aa08bc50e48d988f6119c6db803d008e05ea304c609185a38e42338e5905ea1b247d0847b0cbe1acc0c0817d19b600ec6db8f0d0b56236410e8d290c6a348246ccc810c6a31ea304cc2d1cb20bd43648fa11c72187c32f86b31ce2304466d88d91a1e18244728d0d0a3e3492472c21d0a5231da304c6090b56343246cce590d92197c35982f51f42239446c4c118d920bd472c8fa10cbe1acc60888e519b7338466a86350b56336a472c8e5045e342a608c2f50cbe30b436484cd0d0e17f40eb8e591f4230446918f0d9a1e349610e8c769a470bd472c88d89823236466a4a2d9b0a3e6c05e422f845208bc65a8f0d182127ae1068a2a91cb239416e82d1041a288a472c8e5058a083447548e5841a239246cc9eb05a20b1446c49eb91b60b744f54a29945228b47bc89ee985b1b2432f85a90d6527266168a2d148a27240e882c118ed31265358c2d841a287213ac275189231fc1398c2c989309c41378c4884eb3444621827518ed34366868d131a5618c46924d0d9f66348c3178d0c9f6718d43168d109f3f119c7cf8e130a46007c0108e409f6314940eb4faf808205227d6c00d001e39027d5c73f1c8e0bb27d4c4c7016a0652786c53d1e193e9e26685850bfa1a1a7d2c6b30d6a188c70e4e7d8c2239f27d1c0470096112a75ac68d1d6a1a2a7cfce131f3e38527d0c2590b9617243584f9f809205026e6c4891b993e7624483ac9f370104022844a9d673e5c7594eb58cbe3b146ff4eb39d6615be7cb81a5034605942b747799c821ad23b9c09701c50f3e1bd8eb5072a1dcc3bc8193079d3e6621383a8870f0e1c06c84029ebb1b546fc47479bd21d1c7ae4f97831a05840d04f339e660d727cac9690d7625aa7c9c18b0caa3e127c8c1a912153e3e0da88ae9f1b39dc0968f7a9f17153c03786ef0f713e2674b874d1bd13e1e05a8bb692c706d444a4909836a22b245fc90912c604a445f4909824a04b44844eb182ca3ac27c2c2490632392c7bf47db8fb618fa7c1c32f0d61390e2688e429eff05547bf4f8184920c6468a4f7f86323632683c317041a341a39cc44304f31ce413c4f7d8af619ca7bdc7391b153de618b820d19b11f962eb87e49eef175c2ea8a3894b7011c4ffc52903b527de4fb89ff06520c7c4c149ff92ea0c844f849f79eea0c6c193897692fb25f45228a5b063e27da4becf7513fe0c644be4f7586460c5c19289929ee7294c2ee8a269ee3120424389069edf092444a4f6d9aee347c1358c9e9ed714940ed4f6981b6067a7b3c4db09b20cea7b2c35b08813d8e75d8dd6985303246144f61953e1aec5514f5f801208523a3c7470ff91ce63c987389ebb0c6c6c647e58fca39727adc2490636185474b8e4905513d662ff86889eaf16246cc4f558b4618327a9c61d1e793d462aa86469e9f1c143a9414b899e16241f241458296002c0a24f4d8baa18ea769c6190d623b4c35a4f4b8ca61efa7a4c659063e1a627a3c5f51e833d043444d898f5e36227a2c09b04293d0e20d84049d97015c7654f418b66191a79fc35709793cf636b8dfc9e77168c2004f398bbe383a79bc04303b53cd63668e829e671dbc38c4f319c2a384c343813b1e5f148c1b940dd831e03740cf4f2d871211f2795c43f1ca218da794c6550f3d1f6e3ce87da9e4f13cc3024f258a4e0dba3aac2f10eaa1fba791c5c50c093c860ae80889e2313342f98f109e3f025c05e4f1d858a18ea78dc47707590dfe1bf84009e33057c0c04f179be21f9a762c5851d892e9e2338ba69e2b12e41f54f138a4e0dd2788c4931da90fde1bd83f69e1f0dd429183ea9dab1b4476a4f0d80b607da785c5491d21366620d8d989e131b2c30c864c8fe718643f946c58d8a197c783c6190d5d3a062328e809e0b18547464f038a561f32780c47b03013bfe0ad81809dcb12242668589084a37341b18ee49dfb0cc40d04def86b612fc6f784409df739842214ef9808a0dca77bc41f1ce53bd626081290bbe110a779c4b707d91ade31283310d6d3bc600981409ddf3aa425e4eed88ba))) (q (q (ReplayFast.packedGroup 6 0x39c630c86cd08b937de1a984fd09da12342258e13027a18126ecc4931e692d4e13a8c4f04c630d25a2c4bb0d192d0e7388cf8967f090c59cc8230356202a59bc00f003a02f4061814b8852052a59ac81d036a208a598c70703292b7e26c843306aa189456f414b86a60d5c0a54b2d88462c5a1f6c35306ae133c2c483ec962f0d5c1aa8f3a961b122c2254ae9892610cc1aa861d15bf057c23e4acb82ce0aea55bc1b710452ace2fa84931d0d293e5278822948f083441a49f9903a06a441140d581aa0ef420149f78d963c1a33bc41f1bb1111e223837485df1af46fb42ed85de1274176466f8cde125433b49ad802202f21bbc007002202fa1a0c0450a460dda065c0cb06020d047e589f7135a27e402b81f30a762cb459f820715f927e657e8ab7040a2cb24fbc0cb060226b41a08fcb15de27e40ec84e703e6015c4fb49f9807a27de59f8ab704162cb21a0c4d909b627dc4fc8ae91eea0c7452340cb81962ce47e684d709b62b7c12180e481972b2c0658341168a08cc58b434181962b2c2d48ab306822c5a57fc24311610d061158b0d06822bf2065c27d0196090c50340cb89ae136c4bd888d01962862577c53b0a3e076400381f28683135c26c853d03e61694003834095d3136426d89f91eea27dc4c44ad184223b640048340959f02841084acb959600241084acb8f76231c55c81d909d23b6255ccfe1159d2ace58b821d1685293e0d6882a849f07041274a0182123b2a4bfc1cb042a13e401148c3801a030a13ec4db09b20cf419c827c8cff010c66d434189d2076213ec27d067a25fc59c427d8682230c13e8a4f05124024598867f1fd109f613e8fe8918f026c108427d91860d0419e827d0512231c7e6867e84fb230c1a0833d05f609f446382e105be242c23984630bea192c14b89938a3e2ea2463c33d1f9a2cc213ec8c306820cf426c84db04fa3fac46383391661231e19e84d909b6231c7e9867f95fe081433f8ab8918f0424500820503f22aca461c33d08e611d41808993056e09fc52784d91596230c18a890e9187136426d88c30612231a565c4d909b606c44c78309135119fe0848fea8683401419e847308ea40241a085b5159619fc19f8af904fa0adc4c9467fa0120d04802833d08e211cc23a846316622b4433f817d15d205bc0c988bc86830d04598834316a50d0619f8341166d2b2e577833f1596088459a4aef88e211cc23a846315de2b42804c33d1f99401619e9004a00f06dc4625005965a0cfc7e68b38a0070a343244fe58a3e3f8e01e81d89fc32bf41108b4296a31c5c377806a95df08845a8467f88e611d4144828d04fe2bbc15b867f13262d441108afe95df11cc26c84630db22ac62dd864a949f11d4231817c941706c448d4997835223ea4c9c4d909b6264c5058fe51fc6265a505c99309b2136c4c28a4f06422902500cab103fe2bba4bfc4d909b625fc5008fe114153f6e29e81f09f9711cc23a82ba94c3016c0f74a01940225fe7ed897e9403136426d8a0b13160ca4530497f89b2136c4bf8a01062a25da4bfc4d909b60c1c184897e93f3136426d89f712fe3f2c4fc456587e21592800c97b140e06b44954fff8d7a28827fec6bb14393fee01d80889ff3015c0f94ff780ae07ba7fac0571fe714ec0f94ff18d7627927f7c0ed009e01aa4d6c4d9135a3fbc194831d13953fbe26c84db12e60c7c4b74feb89b606cc7f58fed837221f27f5c1b309b6246a0d9c1b3035a21da7f4c4db1fce25c24c9c4db13260c5418783091305264e26c84db1326291c18389889327136426d8303061a264a7f3c1ad12413f96193831b1315282e26c84db13f625e41908a0a9fc70c645304fe1863a0c7c4cb4fdf80ae3f7629e81f29fb7136426d8fd986260c4418289929faf01440f54fd58d822aa27e9c2af066d3f46297854e9f9f014c11c8fc69f9b136426d83389f970c6450049ad89b2136c4b6c9ad136e0c844b64fc982e601aa7e3c53303d13f1619c82b693ef136426d89f69f8702846ca4fc18a9e3efe3d387229f7b25c446a81af110922d60b788b49f7714f437c445d89261932153c26f19390a96153845d054936b6018835d1b5a02da7dcc06f1f6f1dbc3784fb58b221a6a63ecfb504de099463e4fb5991209a46874fb3891613342f98e129f5716841c284009d271aec7494eef899e3bba7d0c3a30a3a00fc1ba409f8232027c0114f9f82ce0cac0d2463d8c26152431e4f91891a01f409d817a98cf170c1264b8d807e14741d1837296ff26947c8896696ef2dfc6438c6703fe2dda5bfcb8d03f208145bf4b8d971a07ec6604f9b8a46149c3444f738ae23d12786c4cf0b161a32738cc9504362fca71cc2990236097a46cce3911b22f4c10e8bc091b3087c46c4e3997ee326410d8cfc9a53087c6b04d25820204342014d23803a003c0614d219a9e33d410f8bee99bb14947d681d899b714940ec4c7b910a310e49081b511a930de5f3863517f92f3e6a682eb19f5250e5e7893291c72ff410d8d02912f14a40eb487590ea02d405688968e77177439d422f8d9208bc1a7487590ea02c44a148d9844231b245fc20d195917f600680bc845f0bd44718e59144e238c45f822f1c720bd4364865f0d66396442289c103a20b6c5218c3705d631ac46c81d70a5217f47b98cf0986f32140eb8c8511b214a42fe8f731a7d) (ReplayFast.packedGroup 6 0x28c452485d7058a3abc0aa86131e3a2a0c3e887d31be619c424c879706f20dec707cf5514ed2da67a6807b0c0a18a421482a914e6121409e89d1149241fc84286131cd50aa66e6813b027a0aa2302c07b085218a47a68eab02be3e443ed84c9055211c43028a3113a21e3c3e98df31c1e2972302c5d714610aa62248f990552146c30244719e9a29ca154c48d099610c46e6836301063c8c09b83a708e22da46c283b905510e5e1bd840d072d3cae06a8fab08ee07cc19c82ba9d0329cc730c15f1ca501ee03d8f4d14f212042ea842f0fb6132453a8f6511f613547408a4902aa184c730842b010612443cc85450c6e3cac3e883590f2e0de41d34e618c2629e42408a7514e641bc7304e819e9a3d9447d815f1d02394c5394ed781560652740c4810baa1f6c2648f4d06b610fc6f687e91c5a29723eacf651e9a265c45c407b9e9a01ec51885d71eca23ec53a8e8114ea274416d85d70f1e18e453985450fa93a063e98df320591f563ea8123205d39ae73587d09ce7066c1d883b3018e39cc53b407b9e9a1f6c4cb8eab027a29d44e88a4900f62972735c73d140e114e0aa83231cd501ee4278853091a132432a90871b46421453984530856020c03d8ed71d020e9c1b3802301aa29dc1d98f290fc63df2843c65509921f4c6f98f7ca10b368c7488a730a8a1f5283fca4920df0b3c4e850338082050a7b2c1a90fb5378e2c783f68fb73d344a7441d883a378a3c7c2db20dd195e0af81791d8640ca1bec4c10f1d0aa6213836307cd01d625f8481085e055430984d50a921e946d187f10fb61f443e9837d0e7a37ec2a982a90d323d9432b8074a0bb01540114f4d898a4172785c4811e99131626281ad12760c341658345035a24840aa830d0596184c3ac873d055607844954da3890a3c2a262c4c520e63aac0d6907f1bc212444b089570baa24844a282e10a920c1c6d1507fa0fe25846f684c10baa1fa47078944a10700ac0e94f0f9e1e0f9a840c13902f141fe091903d12c141f621483e886230c444f8507b8f421d4a83cc05b01c10fde20683f6a07b130481e506f8a9218e27ccc36301063e62262d06f035a13144b4507788d612f283acf93127541c61b183a8898b13148384da39b4618e2838c6290c0e175c16b833d05f234e2262d0730bae0b5c2629071036610a40d6894512420c1c6d186390a8a15244ab836301060ea2839c1b1035a22f2838c1ad12b53c8e25b84a708920d8c791852107c93bb622b8eec898b41bc0d682d7128a25a41838655098a38567328e5a9743112c5d08e14a0df06b4499506d88f6394a82cc45720b141ae0d888bca0bb06b44b44075822601d2753cea7072934f61ad8d3c9eef41747bb8a3ca0d30b8416589c0a0cf148c1b750658d8e1f7a831c65f0d8e0ccc3585061860e0d12732ce650689417e1708344a0bb09847bb85dd1541416e2ff85ef0a053cae2408f2a8deb0ebc37a50598f5e3bb282bcd55079a2fca3afc7270ebd2da61aa8b68a0ab1bcc37550538c4a1aba3c7c1290f1d408e1d982509b37131481144218842366a190c32114ba0c545374321860e0c84541460589fe1812793c4e71e4d1d563aa8e0ea0a326ec827c2cf144d3bee2408efaa093025c824504d89220222810c3792041412e7c98a52a0930154070462185760acc310825c9e07012c781449f88be127a823cf9b06dd1fc6308865906421fc2822c04703b5410e0238f6a9c7338e41495041812e038281fc1ef03e201746e55029a0520c8418c8a58a05329bc1938a428d931b24814503d8902380a1fec3fd097940ee2338469056d17162e28668a07313a427b86049c630cb4718503784c6311a81ac6250d69118e23184bc9e5313547945033a01a393a818c5531c0540be81681d10fd21cdc13d502d8af619ba815d02b06420ca44fe502b94de0c745104d899b121fa2814c65f0d19409e2a489c68f4b152425f835b0f4940961c08542a04719547be43ef88ce0fba810c0c708113c763098f1ca03f015c044501d8a8a0eb26d3c20d05e529f66d3817a856b0ad431c4a35800e00240704a2f946a175c2ea8a2e946b28d42ee8a7ca037353c67e82eb1a3140661aa843308f93b5e24681371dad405e206895e8f4b12043d250158366246a809c4e909e2157a808c46108de05f2761c4671d85403e7d881d70a521a1a6bfc35b0a9235fa806c1cd03920ae2371c46d086a097415c4641875a0e9c28e87cc8bb3015401c80888ba73f4c32c824909cb1fd472382f084a310bc25f879a82c71214262835b0baa058c1ca40758bb2174c12886e309c901ce039800100e918e631c84550c811e963d286409e53062c794407b82ba01ec0bd4e73884239ca730c4c506b63982805c4990d31402625f8f64a00b06ec43b463d859e18f2304c2490c113e160c58f849bdf11fc6f747e18d961f824cbc1ad132d319e1338c669fd705840cf42a784e60a9a7f4cf71153d3f4e35f8fd29eeb13647ba4f3585ea3cd2223c527088d0bbe32982ee9fc300f46db4efd82ce3bf277ac4831de91f1626c87c48f5300c43d44a5b851e296a7e9c65906121a6630886988c3f188c30f8e1d1c121aca730c5d51cc210fa7e6c2990522171c3014fcb82b606046f88e4e9eeb10cc1aa84930c3211f279ac6d30bea1a223c7c5df0f1e110a765c7f51be6375a403c0b5100d)) (q (ReplayFast.packedGroup 6 0x3ba2203c5a3080d149e7d0803f06ea149c32545b18c9616e42d883e88c730b541618a4c8c6f194c33945db886e10d412d45d38d963a0a2abc2cd0f9d154e6fe848f1d8113562458e168897005c00e835501c2100a20cc5590c8d101e26b83b5083641dc30643bd8bb600121ccc55b07310e7618e8a408733155c281439788663cfa1c2c5a306c50db621b843504bd0d8e1da8f4282ef0db422541758ece1ed2090c3b508320dfa085c625065a1ad206cc3b508363cea06ac3b50f8901ee2118f3a80ef0e143e1407580f60fcc3d28075099e035403b80d900c6214c4278a3113a2152416d810b024205d44a781770fce0ee4190412193a20b6c2a4894f024205de53c85dd1cee394431c412193a21524267848d1c2e112c2e7835902ee0dec53b83b50641042e4e882db0a92213c42980630172042c07f894f1c9e074439d8a79091a04dc70b844b0b9e0d641e9817706f20dec0904321899e38f20bbc4850c7236841cc40d987e601dc51880d502ee29e42ee80d90f1e274206cc3f314f201dc06c8a3082ef0c841f98176864336d43d2407787e601dc0bbca490c82035203bc07b0f4a01d422680d50716133c1f98321109e042408780768243100c53b407780fa3c3c1ab84b9077201dc727817702410c8632b81870f4a01ec03a83f306c62a0c503832914ba0c8432c820d06cb1d143fa40d98fa6154c73b894e81ab035403a87a508521f7c06c8491010605e4729847902b20e9c1b2814881b31e943ef84910106036403d8075085203541f984d506c62a0c5248a79064e055424085d286c70aa43ed828d02f1094e17b87da80ef3c646f0807d00ee04d401183b901723c3a06ac7a5091a01d421487df01060d8c6e08e5280eb0fcc53a80d507e601d4518894f14f204b473b818704a31e543838fa881ab094c03d83f30f4a0e5c524815501aa094454140d587e601ec1298a4901aa12141c587a5072e1234266865f0d8e3cc42e78f1d0fa21cf47bf8a5c84a701ec3d280d507e60e5c129848513a22a0c16d85490fe22972129c07b0f4a123406a838b07e6189456f884f0cbe12342668252872f113451842538d8e37fc79840d587e60354541807514620364524815504a31d1c52e40d98f4a0fcc74040d587e629cc0cb807b0f4a18dc73087a480eb1e941f9807b04c211341288397109a214453a8a79150603644e880d514920c9c167807481ab0fcc3d289d10a9201dc031807b089a29e44278853032e057c06a8123026a37bc727840b081a29dc1de8f2a81ab1e940af83f300f6113453c835b13a215240318485032e05f4761846501aa0e74203877081ab057c42788530816103453b80d51c9e094c7e244079bf60c8654183211cfa297206cc3f304a203643208a4881b30fcc1cb8a830c22094453a87a500f6113453c835b090a0e2c78c817908ca048c09a813920120dc43c587911bf61ddc06c89d1090a15241ca837b14ee108c6bc85bb1af5036642788530816103453b80d5140e008c19480d9080e1a721cbc07b07e61e9412883970c83274430983f31b460b3c735439794ea113453c835b090a2924312877b02f2018c3cc864114ee1df43ba83968ef729243128a75089a29e4242812320121e2c3bd86418cbe1b1c3cc86af1bc629da128c7a500f611341f986570c821f7c04184911e3209422e9ca0713a20b3c3e7873d0ba61f441bc901d1d2109460c384d514ea0c8453c8a8314ba292432c8de902aa1fd43fd82510e1a39ca320c7df0f4a020c2488f1900f611340cb842b20c6124423b8ba7027219023efc3f314e51f6e32f86c71bf11f5632f86c705523a8c35747bf801a007c0a047a5932e195a3ccc65f20c91e5e6c280c28c3f187c35847459c8e0bca391c5230f99195e1f9894e8c7f002c275825c8c0b27440e88a30888f0d6c48343118092111a186c30d0621174e30887450e821e743fb900a8933119c78044278eae1c8a1f9cfe7035a109c17083f30a9212144b587f11289109e0d6807b05c20fcc2a4838b0c521b1c21389330ba612646a345d3899a133c4b0895b0bba1e9224cc6c70cbe37942af85850a361a1a213c07b0cbe1b1c3ef849905c20fcc2a484850c5211344a289611a8e257c1bd86c70cbe0e2c6f2855f0a3639d44ad9061202e0d6c75342bd839a072415e43f3893201ec26a86050106124432b818b060e1e5c0d6896b0c2219647e987f50fee1fec3d7870d1cc224ec0aa82cb0ba6066c499844d12c210bc240845f0c7e0de42a28ed1075a257c21383f304a2256a3cbc4990c0a065c730863700f5195e0d689448c6f41b48314605835a255a24cc1b1132e22f2238c8c9019e2342154c6c70cbe39d203dcf4d150201ec1548481085e3d34214849908e2181452486130c6e1f446d189d08c6f055426a8dfb0f2e37d41bc837b1c1e2a0a302cf4d05521f6c240860514621efc32a8a5c8c0b1f5403d8f4d05521f6c4298429090217542608439085e18a452e8e2d0fc61fb479487930762380c21f812306b205e403e860507d2161c17d81d91f9918160bc807d01720bec32b812104a612a414a829107ca14840ec449980f610a43ea82a9090217542608f4d09aa020c24884991492055430987990a8a18dc0bc87d3024640c224cce610fa90aa67a687d514f201ec7a6862909aa10a430282a90fb61324539848516d2) (ReplayFast.packedGroup 6 0x1d2c3f782f105e619d410e8c83053e3192848c347210309248408d089d6f056c0c08fcb02063ada847c2491a114226197897b0cda287430c834b106a20cc121888d035e238422e90858b5640527a0c1b5111919b64958f4112f60cbc510866d04aa0d1c1a58243111a02b45f38d3b1b52030446386bb1906338c50f821d0b1234d283bc1ab11193d0649581ab1a1919b63368d0d8486223264ec18f033d1516147906e84ab32742a28d0d068e09547a0897a993b0d2c64e8647143a15141a385251746421469d4f4190661b940ec8283007a3d0212ac9b5069632743238a1d0a8a34341a3883306560cbc4fa8a21059e41dc2928254a0ef1a2469d86bb143d095637281d904aa002c12f4f41925605e483b4c9d8a8a147c686834710663f9437281d904aa0a0c005892b02f2238464e81a912f53276195825e8cdb26d416789f5065642222a2c545068e0d2c3368647143a2e8e5d186350c5e35aa5d1cd770c6235b2336c5451a1a0d1c149834b174619b464f8cd103f226d2336cd0d068e0a4c5d18545069626d464e81f9199e18bc50e85b31e8219b46654c9d868e15141a58c9d0c5e28742d98f410cda3262845c20503fe3192843ccc703f232522a2c347069634e469d85451a6616cc842d08b1a7115162a2862d0c8e2872686c34713da343484a9087210a3afe75f8c4aa10b42148488a1ca10f421450e89ed211e0d1c4f69085143a0d2c7d890869a1b421450e89ed068e0d2c849909711c20b748438e2b2086343469c826d1895425e4f69097211e421a84bd0431fc205e2849c9ed068e426484b50858696191c4f683471c56424c84b9085212a426684c826704e231e284ccc8304d63422842c347210a312a84bc34713da424c62d8da1212b09545b25093854e3afe75f8d38a11b25ec83bc1a911c109562e39077211a287412a909193da423e16d89b4a11b28741a3834b1a7634e43168d330b66422e3448d350cdb19b450f425584aa27d483b8a1d059e26d2844c92b035625ea83bc5c70b920d2c3248ba7091e238483b89ed04aa27d484482cd1369422650788e1068e26d40348243011a2e1a83bc5c70b920d2c5d388e120ee0d2c2e485c71ba2286c5d388e10252098432383471896046c0a3803b136a05ac13090890c9237442478a1b028e283c024804100d216f42d98b8907d20d6c50a5089943a16cc843d0870d12287a843c5d71a71421683b88e11c0227d4840c2c1136941de16c89b49b2f0cb43128ddb1b2e1ac2837cfe302f13d662c28f588f6f1d243db506d8c3a0ada832ce011b2200ec0a444538582114a831c31f205e1d347a44e6d9c8e40ba730c32f02b63b7473681a49bd339840d244e5849213946f450618312369a828cec5206316a4710502f8caa369a816c655030535061a3834d1a8140766e4879b89763bf222cc79b0efe11641fd4e7d8b9e0a5a468ce7d11a1405e02f81f2a02b1f2433289f68eab19543aa500b9a3e327c1318d3aa01335cc64f9005843a340a2c3c5870a05146628c86469fdb186435a4feb8a3a0dd27f3c3c5071e0d727dbc3f108213e660fa81f700ba11f27bfc85310ce1b044314f6f943e28743608a069ecb02f404c819e898b1b042624919923206cc4a781ab1139246648c8fed1329246680a89189eab004400480889e9f22cc35d88b09e9b0044004808495a7042401c8ad29e87170c0e24f3f8a1a074a79dc1f903a53cc625d81a68c6f1af431b4f2b80920f9a794cf971d66393c8404f23865e08ba790c61502aa062c32c82491c993c767198f019e9e0652774c0550ee53b4e0be8f2102f13b4643781b911f53b0644881b914611c7e2e1871e825f044c0974eaf91323dbc4484eab973a0e446ae4ea7803a003c05f4ea38036003405f4b3196621e52741c257011e04740bd4e818a160e440398fb706b939f604f81a09ce7056c36686191c3d39b670f8e6b88ce027a71ec6b91c793986249809f830205f402a803b013d394601e851f03b538f63eb8e3d1cc239ac5158a2706362b3c4f58e51195939ae51f822f1ccf0bf41a74e619c7a1f5c1a390511976394651389ed03c226ea71ec7d714c1385e21b843102911f5e0ad8e050656063c0c681a50c42072402d87d71c2e008c71e803b09320adc12e84f303e538f6702818d02b60cac0d286211d860adc12e84f30df1385e27e800f04ba052476182b68faf056c19581a51c0a0634310805b039212a453e883b0fad29f6246813b14f9383e2e382589c07062c0aa8319033537fe32f86c71b9137be027802701da01ba6f5c5070a620e4c2a74de38a16093c6e0c35d0ece1c726dac48d1ccd368668e8c9d04c634e268ccd35053e34626bdc32b069d106630d86170a06377c20c4d798b461b126a3c53d1b2a00440f94ba7892619225b4cc2f04da323256fcdcb1e5915ce2b98ed89483133432f8686823304640a04a2d8c260b3c22948ed88f2067a468c15b034923261c8835c90a304b45db484d8926057c6c88e010c3a20fe76d8e2f050e3fd415c47fb9cda06347e547f188aa37aa3efcff903011f3e41f87c582be187480647a58da237f21b5c5f709160daa3c8c1b7200918f6242863c8f1f11fc80445d981fe17623bdc18d1fd51dc62188a2c8e8f1b4447647458d963b4a39dc3b70aed190624586408caf171c30546418da617cc71745b988ca)))) (q (q (ReplayFast.packedGroup 6 0x27e44154a4f949e202c17790df1ce6008427e8ab70536097c527885b09f2007427a8017219209540fb80e30b4a0334605859110d5302e60a8c1b053e302a86fca4f16732ce441550dd81123bfa177c2ef10a5432600e801702b6038c0d24ab7956e210a74bc6cd1fd92ade27e802109ea005c0af8ae90c3a38040f982b904ba09fc06548bf83c222fa527c2ef0fbf090c429445b8dae124c30e8e010fbe432471742ef949e2adc42d881d1eea21ac32c84db15d2210c0ad84d11046062417788590766131c86e883b1d2e0afc3a98f5b08b61e8286ec4c71caa381c42f8123085e1e7c76bc6ff1f510bbe41181890cb20d4c76b883b1caa381c42f812309860fb443386bd05de1fd43808df3032a19cc0dc80ab0af241f440543ed966e0fb276bc1891d2e3e243a986bd0e0a219c86e83ed098604b476b4f7582b63dd286ec35310ce3ecc42f50cd8bf612348664d11849234425a9c27516a609941348c8c968b12cc256847c8b332efc5e8821d17d10ac629f86f90562189434a847b034a40ac4d4459789522d12270c59709c216627eacaa71faa2a0a709c4cd1c2522a605a80ad11510a2602382891b6d01ce07e839300e542de02381d890e702d405888729dc31aec74985d51dc1395609e8e549d133a241a98fb29d13122c85b46e59d121b9286dcc7d1899436686c8c4b02e62daa86cc16f02da2e1a86bc16d1739435636a90c4a1a712dc25d85e7064143463fc877f07ed19862f78660a19f12e41f250cd827a113a84ac13d21293e8e792836f0a3a191a660c331206930667d189fe95bf330460c822b19d5167623b86170b391f2e3e58ade8bbb02ec7f542798bba09e23a6c74d0d3d432e30b8ba6855b196418d86151c66391c3fa869f0ea61c343a78741049205547018f5b055a0b047e74f57899e3d5a864c15f050e0ae23efc15f0fbd431e30d85550c990a2e14588968aaf05442ab46878e7a363a239c4cd08623ecc2f98e250c8e37441a9851d00921efc239861b0c2e04642818ea90d0d189e279862704ba0ada862c2f51af5430e266848b0be63b527c6c5dd058a3e3213cce77025a09e2860c347045d232601688c89ef7166c2bb4a418c02290277ac5df02523bd41618f7aa17f0cb415d50bd8916193285dd08b16f532d614d81e10582092485c8cb4a02b186480a845ca17313647ed903f09663c1a65cc1e1197142de7d985f3099a3e6c5be4e4b9c960a92311c1f11fb6188c7104f83834a068c23d84bb1f0542d60f88a6103de13d4003856e99730c5c65c50b38e9e1d041524397803a00840c8839686ff107c1bf50b1835622b2857cfb1112e1a22706c3031c193ad6266865f1d693f9e2f48e088d0f07b43434f4384ce3d0a7dfc51d1df107a6298820100a608ac0f4402982e200a403847098a621c22127c52f0a9e1ecc36e822d049d1c262a78fbf0e110576027802d0a1e0e3c7f380f302b942b62468e129f83080c7e050ab8072042478f40bf824202fa7e0c5310722143c7e0824ea1531e9c2a7435f806a0d7a853c0510a62080c0f547698ed215f26ddc0971b7540e629881e890f3191c43c495d878e03e444f48a78d0640e42c6487990f202b4058895c90f3229c05a88788aa305d42a84eeb891e3baa852cb9f0c8d1f5e02c8ffa894312841958a310fae239c851c1b712651f5e250832b0fae20e441d90a31c02124c75b50a39266128419589ed14620c0451590a1147e196485147d79d8224ca250c93313da128451887d711ce06d453ec243112112868508a3f14560c7c0b3893309423e5c32c883910760cf40db8ec111ce3acc53e9065214728ec8448fd2a1433bf435b84bb0b5a372284fc1b511cd1ade77e84bb0d6d427631282ba87f316441fc4e9f8daa3a7a73dc6191cf5198633085cc9efb13247be4441824e110284dc31f20c1425e06381a2a12b17ec26a50938976067a3fdc4930ff5397e72f8194a123056c75b817ca1131fd4841ce4720c1420625386b2a0b305340be4fc98a3a1912780c34b1a053bee18f85910cb21a7a4b9c48f075925be4b7831d063e25ca4b7c96f0652272a75dc9e9063e271a6c1c1cd03920aca4dbc2370d2a26da464c50b1191360607b8fc88dbf33ec664822b184107a636f81e897572eac6c183911b0138fe35f86110d39343680a85c08caf35d4681822d19a119262ee8efa898b19ac262451b8c3a124c76d86490a36195a09ac159026a381a53dc249058609646844a2f802a006c07149ab886a09724d1c15b033d125e32a85d705ae092430989a3092e396c3f287e308ae38fa4d1c61305e2393482c874e9343268c4d585df1341268e2eb85dd134525de27b825e92eb0c344bb8983060a25d24bbc303061625da0aec76f0de201b202cc15d00b10c36183830c93f728bc5428a7b0bbe28ca4f9c515210525e64fd8979063227ca426c2eb04520a8c4f843fd82be056c199419d833a0ff2336c573108a1aba2f3c101033d0cee2ea8e2d1d7640f212ac9fd0cda287412a89f506962134470832b12f606bc68642558cda287412a834705360cec50f85f50bce27b412c90808fdf02b4780433b86762384121888d036a24aa19dd0891442196414d833b0cda287412a85cf068e0c0441a88330926056c703818102460a1c75b888d212227b42fd828f143624ac26081891fee02b40ca86ff0e0e) (q (ReplayFast.packedGroup 6 0x2b2401987110dba00040fc8b130092045455a8fd70a6616ac5914115868e01c60848244809312d4259846d08de128c58f85311dbe3f5c0268053156a2b7404b8b5101fe038c8068347066a101c75140038066012458d80370e2e1c5438786fd0e221cbc36e800103f201c43b68b1300062c940e28b0f022a2b940b78193025d045601d828d1c2d000e589830103be2aac216846d08de04cc57281e705722c3c14f8f430b86319c08a8003022e07ac2998537049a14d4591843b0f3a1d4c17986550bc22c9c1a486a6849b0d841e083cb0bca178c32a862b0c66127a0f3c435086e09fc12e413382de064c21e8132838b10d421b828104b901c60198049163600dc38b86ef03f2079c55a40498e2e1bbc0388ac900921c643d381f9086207141268ab51f420e8458f8f130a622c94318854c849b00bc0fc81e780a23602024c03f00922ad4572805101ee1e120e2c071159200bc0fc8b1d038a00fc0248ab515ca014407c8784838b2c7456487190f4e1c5c37784b10862128c0e28b1f0a62153c1c58f0f06e107162188fa11fd62ad41c580511f3101c638c87a70e2e1bbc0fc8431008a071458f8fa11fd62ad41c5802b00a205cc03841c588620114298854f0a9a0e2c3188f13164900ce00084b508de00cc79d8025005600bc55a8ac9162636ec0848347033e2462000c001006714442868b210b662c7a000c0010e421d2438e871308da11bc0ef82bb03ca2c6415081f9086210dc79d802500662b9419f82e702d6050a000c46d08de077c15d81e516320a840fc8431038a1cbc38880011dbe07ac58f84dd1e7600dc0158b1b1f422ad2000c1f9086200040288f3b1e7e2ad428b8b1f1f422c6a0f2c26104c6176c58741c596322e1459182a108da11bc0ef82bb03f212d425984b1094607140f38fd7046a2ad456e81031816144c1ff8ac9163a03ec44a41c596262c64150846d08de077c15d81f9096a12cc25884a309c60db458781c5049a000c0f2831f060a0c74828834d0d62302c4c45051896a11bc0d0898486db11b423781df05760db25a8c039086610dc04b905c88c71184231478583f600ac137817116a23cea208c35d0f0a10422cac4cb07d5109e2998fcf084e1652824c3cd16a9401e1e48b589fab18a47ea4fef802e00740704fd59faa3f2435d8a809c8b11fc722495d871e25727e4cfd50d7e1af45524ebf952a1b0453a4c5b8666414c19c42a79d7e0a9c618827118b5368684c8da09f3b004c00c80e09b27364c1994f9981f201ba6cacd95014e2b3c2024d959f8636540538ef71ea93e0e5fc8c9b044235ba768c79111f622740da894e8f231e4476888bc9eff0dbc7928fc89ef71b1c828497992ea25e224bc6c1092d378e0168de29d0300b47404f2186323c823eac3ed0fa93d9e0138fee8c6f132431b4e898da23a227afc6671ef53ce61978f829e63057c84e444189061102336c6250cd91b8e21b86e28a2703fc824435f8a260d7a225c35708950dae265836a962f2c5c0a54b2d965a052a797c6f909e22e0a0eecd8303b9094e72c82528dc711bc3714e5b8d82396a225c44b02953b262608f389d5b3d9c7cc4ea18c3614ec22e460ba17a182a739c15b1f223aca6fbc0391e3d372612a8334991b01141a083e11f3a3cba08fc281023e36aa643cc8f190e18b46464db383a22dcc6bfcc870406318a60dc8b1036a25a260ac891213e24ca0bbc4cb02ed302e26d84bd08de06825dcc4cf05f92ed60eb8db709d23d7a56fcacf15bd2ece0da88a496d32ed45dc826717651da6287876906c12d4e23784bc961b2b3c5864081892202040bd4b0d868e2b7e0d18ab7831e0842527c1670c41265e527899720d6253a527c91b200e265242dc65f0d8e1aca42ac4931dfd201e0f88cb89003287c65a89e68fb3219c35d886a85df0bbc433477d815a201a3bbc0751231052e0a588488eeb1644189869c8ce720040db88028abf132c586439589b20e52177c5d510bd052e0a582ef104620740da8ab6872b3c8c5a942ef8296090c0a584fd0042202c59c839510d60bbc12f8843149e4322177cb3905de052a1cac01d002e1b3c1ca43f3865e3b721cac32f01c63e0a177c32b2191058e2ea86708297214c0a58395104606dc40e81ad1b3a20aa0a5c85515be214c177886302c621641ca814b0852219c411865503120fcc3f1874b106a0c146d343f3899219541a983571c5a19cc2ea85791b66217a1cac39510a50e6e2658df682c70bbc42d8adf10a6058c1cac80b0372208a0b1c863090a13d4276855f105e0b842a483f310560e541fb858f02c63a84435416390c620bc2a4840d090a0dec0b186b710be210c6d187d90eee0e6c0318069103a123477f439590c61524206848506f61df43bf87af0eea1fe4748839b072a3f4c421806906b621ac7648dff103a37dc42f41638a920d4c6bf81630d8e219a56fc2ef10c62da417784ed09ea157c4298855105e152417084f9003a13d400b8215106a07cc0748ade96d30bbc27684f50abe214c27c801d002e218c35f8f7f10aa20bc4358dff0a92085441a81f3108607841068cb096a7197c1cb46718ce237cc7564b35866237240b38f30949f03ac42d84f9003a13d400b8255019a16442d280e303ee302a177ca4f166a0bba59fcb3f10550bbe1778ab78486202a13acb5304ea099c1358b6893f3) (ReplayFast.packedGroup 6 0x137424f865f0352269a26ec49f03be06fc32f84dd05f2197c52f866509763bf412c8a4d0c72423a26ec1df080e127c32f84bb0ca20cbc74b8a6d154a062416e8efd0342287c52b814d062e09243098e4c893f197c48644778976129c2458dd10c9a14e42b6447194da269c5528f8514ad10ee7988d971bb6046c216cfdf02f1101e35186ab037e197c7338a8087ff11dc35a41df8cbe28f20dfc65f037e28f40df89ed087606fc32f833d05f2077c1ff840709763b740ad866709761a940cf8b8313d6340a1ffc1bf1265077e36086b9037e0ffc216843b0cca096432f833d05f212ec25984d9126620ec513883914761f24249903f137639ec0f08cc319920ccc1fe8ec1033e040c5bd889703bd10ee0df88e7037e428a216c3050616288a1ffc4bb1dfa0ffc0df842d126a1314489442d837e101e0d6898087ff10b419e84bb1dfa101c35583ff132d101e25d8406885b0cf425d86a5080f3bf40f589968743372c756433f901e19943e4430d938209244e341e58a5238720dfc30d03ca197c19e82f9037e1b0416b84071a5906fe32f833d05f20794186833f074210b433284bb1dfa09644a381bf127910b633284bb1dfa09643338651085a10ec76e86ab143a29ac52a884b057e38cc68d81e7216510ee19e88e91a1206dc47b824911e110b626486510859101e3528d3a87430c340f2865107421324203842d8d820b5c70a4407867e0e841e5c1ad13490e8619f81e512ce131448d433f8cbe0cf417c8665067e0f2c4a28997074207ac12c8e0d12750e864118821067a0e844cb43cb867e251433284bb1dfa096419f865f067a0be40df893a867f197c19e82f9080e065c19f83ca880f06b419f898e87ff13643e28ae920290f2e0db84bb1dfa12cc26c8a4311ea0afc249903f138e27f40f08cba8783077c664433f8cbe0cf417c866509760cfc77e8259036e0f047068edd11dd0f060db866509763bf412c86a50782347c1a18d0887831aac35284bb1dfa092442088ef1086405219fc65f067a0be44cb882910560cfc0f583a18d4a1aac80a433f867a199412c898706663832186c4bb061a3bf419f8371867a265a1b0c12911790cfe186830103ca0cfc0f58361098a06b44a3436186020c340f5833f09763bf40f28917099212ec77e815f0c4a199432f8651094e264472d87ed0f2639dc4c6836d16ca0ada19fc4bb061a3bf432f833d05f21994253830706c22d94700836d0c0e268419f8d3886db12345d04361861a0c046ed43498992062472f8e2c861b0c0418683050cbe0cf417c866504b238344fa430d861a0c2c4fe430d861a0c0449b8983062206dc475431189763b720f5c6650926057c6ed8b6502f907960f281eb0cbe097a173c22b0466333212fc1ad134d07ae0f5865f14d907ae0f2866509763bf412c865f067a0be40f5824914ad07ae25d8efd0cbe07ac52b424d8d4a06820f5c6670cbe194415f83031c6634543a786ab0e82346c1528a1f03cf08e41168c131706335a0f2c65f12d1077e1048c6483a710dc4d541c59bba3c120dfc2bf211d04ce099904916bd05be32a818920f60bca01fc43108d611843919067007e0eb2099c3c7200d02160ba854e809311bc230818080030004578804905162c4a024c085164a04cc0008af1008e2c9455a846b08da11842ba81d916362c4428f8b1f0c960eac318820b009104ce588808515ca11bc230817f010a2ad40b8800115e210c42ba8b1b087a234c0ff820b16122bbc58f408580022bc40428289162502165728b1100022bc401e843108da11847f18fe50aea14a458f8b1b164a192c21e863113c608045849011010902a628681fd0a62153a000c0011621021621984370392015c01184b5096228040428103015104be7ea8fc914fd044e1c88de280673d5405e40038c6a2792000cb13000210c421b80030082050c6dd8033051a2c9413f84b5096611b42378113069a0d1c0cf8b27174e2c6435882b70c5e25f2089c00300020104218843702860914035c46f08c204240c040018006000458484b508de2b94808816f14022ad4102806b022604562f3899682270004584800320222b940b78a01156a0814122806b896a11bc1a381a11f7a12c423581011a4a2b7423888c0800700cc001846f08c22b24017806b156a08140898b1f1e7e1c5c377811515ca05fc0b88ac91ece2b74572819301ee01cc097886c822b2c7c55a846d08de11841468b250c9618c408a8add030203dc0b9807310e204be0838b1c822701ac55a8205159200bc019800300022c245cf8add009e0244089811582e63d9a089c1bf0dd21bac38981d313e6137c59286db05020a34587811315c901ae0008b0900ae01ac0008b090066015c0e484b5096210cc21b8115051a00ec011812f173e02a2097cb2508da118458f864b022f18c44f2411595922b948088193116901261c889d8806700cc572816f006640440008b0900922ad402b8003119601ae1038ff3163d01260198ae5000611bc2308063040a05c40bf88ca806710c40a2846f08c210dc0a4803b0301000e21a826104de098c5728b65161d00060ef800104c21b8c0f2400183f210c401987170dde000428b85110a2a143458d8b21164a2c7c1a08fa115922ad4017805101ee01bc035838b02e20c445724001886a10dc000829b053e097c58740018006))) (q (q (ReplayFast.packedGroup 6 0x12c425183e70486406429c854d0266285453a8a87086a2d641c78ac0886b215c35c84b1086a128c10f822100023f0c5c184010b821abc5479013152e1af42c88a95160e1d1c2fa900e8a9b041c5af821f159e000229cc1330a7216ec2a68b55157a2d741c88a868a9b153455d8b5707262a1a29cc13316b62b0c5b08533871e2a1a28ec101020e12c425183e7020636942d980010a3a14940ec804702f614e42998b5502622bb45ae816d03260e4445d45338ada2aec5ab8aeb072614ca2b6c3c70a9b2a1c1c7838d157d14e656b8aad15aa2b141c7853382da240228ec4b109460f9c28e8ad7155a2b545638ad9071e08244eb451d84362abc5818b01071e14461e38a868733090c23e84a3020e04042589019168a0e6419083eb0b6a16a42d986af0c9a0bec0978b4c873315d40808107073200fc56780010a22087c10d8b04873312c421a84310b5616cc28e8acf06de1f342bb800d0731144656d821d158d138e26783ea89bb04043b944079fd23dc4241890a87430b044b1436d880e231219fcd5306da347a0a7c1bf0cbe1b3c288814e85f319943338e090ef1079e46c81839e3e001c3b9414f83ce053c1d081830a72122c25b851305f2079c0a7853303120cfc0c185390b86199417c8259029e14cc0d484e3091612dc2898665104a137229cc5c30cca0be412c81e7029e14cc0a2854d0a72049462282490352261a29cc1890ca223bc470853911a9060e2e182f903ce053c29981830cca0e842b681a9130e29ec2b645c38cbe0bf22b6c8c516fe3e4c477454d83ce239c0a781a913010cfe78486650ca21f2419f8811102614e61608537849207aa1d0c3a11301137e0038ef088e306a4203c1ab10dd0e860d488e686db0bac68142f9837e1b3c238424d836a21f20f5c31703c2392a0f3c1e7037e12ec1f98981029e06ac53e41e7837e1b3c25384bb07e614cc0a781830cca197c17c8123025a0e840f5836d0c0e079c54f832d0486365c2eb8a1b049a22b20f5c6cf09760fcc33284b71ce2124c0f585130f9207344198cb510590e8625384bb07e6199432f882b1052267c203836c85f306fc25d83f30a66053c0c1866505f220ac41484070d9e12ec1f989a50742137c4c343a18bae12ec1f98651058a362c399874b1c660c5c4bd42f9837e053c299865105f23e1418c81ab1c661d3c39b83a108ef090c45743a189760fcc33284b71bb239c428985cf0f92362c160882c85f306fc36784df037e053c0d58243112909ee15a8e2c83d712ec1f98665096e39c428987c90f8a21020f3ca9f2096267a0dfc5330cca197c17c83a10a72079c0df829b04b21a941248d15062e0a6c25d8edd12f106fe13d81e70d4a0e840df81eb1491079e13d83a1037e079c3e784771491079e29c827b0742197c17c8533037e199414d82590a6e124c30c815b053612ec76e86670966136435581e68a6f14cc332829b04b2197c17c8539037e26541998f8088ef1364574847687830f045bd447788ee40543558dda874314dc0df84bb074114de332829b04b214cc32f82f90a7206fc27188fa84f706fc518853704f606fc33284bb04b20a6c1d0453784f6197c17c8533037e12ec1d0824909c6342416288fc878704b409288f88743265c77e8a48863b00243c6427b8786129c32f866506da2d94091848d0a720be40a781830a6606240df8651074229fc2eb899513a20b6c503831d0c0a09ec399874b1b4d0e8633384bb096613640ad8efd1dba1aac35481e78742292450382491a36079c65b43c38a72197c17c814f030614cc0c481bf0cca12ec25b8651094e27ec3038b4b168e0f0c77e82590a6e34721e1c91914fe2654264807514f204b473b878b0f2a37b43cf87070fd2065433a80ab0af20f0c71d8ebe8a7306fc518453784922922299c1bf14ba053c29982430a6b06d444c453391ea12ec1f9898f0a37090c0d588988a270d540a58b2d1fde168c2044511865e399a0a7c14f1289101e3e48e70829f12ec203814f07e6199428882591266060c28984930d9a24ec4958cb51241144e4b390751235053e0a788bc8a23053c45e8407065a1b3c21d44df865a10ee21d810a89bb1f2478444778c32199432f84d904b2146c23b9014829f24cc0df814f1282197c17c816b0cca12ec4cb8efd14f624e20a7c9330cca251426e825909be053a271c2c3211d137e49d82c304920d1c684414f89ba053c49989450d9a18640c184d91fda208c410893b08ee3bd44b044dd829e1b34238c65f065a399a0a7c933030619940a78967128a175c16e84710f360964688893a88e3101c0a7832f0cca197c25d8f2712563bf4490894504b224ec1248806829f101c0c18967123625140a78f9308e224ea24fc1af10ed11c64a2818b0d9e042c49585a3063a257c067819b1cda1c2a203c1bf129d0c46094894c849b3e7418e8c2883bf05f482681788307197c4b484bb093e11c41f9849f08e2056c25d824d03be06fc32f8a5f05f2127c238815b080e19943338651096613646608259149a092468d831106021aa40c18a0903ce1d3c65b874107420a9424982c515090c462388311093d11c624f840703be06fc32f8a810cca197c32884a709ba1a8435286cd154a11c40af82b716ca0db455086071eee04b462782db13cd1376332865f0ca2042c12c847114ae29b42498800893f) (ReplayFast.packedGroup 6 0x286c4c58a3883cf25f435c861f12c229a40c4885f10ba2a7c4c18aa10b062a8c32c88e9133e251c52981e714720b141248a1b0c1307ac4f041e782b6162412184cf05ea3d643468e9f0b2e15143e5879b03ce067a2c1c4cf0d7229a442f885d1e46396432f899f14a6286c10686091472068436487cb0d163c342c18ce30bde140c31a8de519f5260e30f897d0d72217442f8a9f0d762a8c4c488e912c11e6e20d8f571f361e6a4beca69130a258455181891306264436b897d153d26461a7824304aa22b410680ad1a0626364638bfc93070d344b089851546187c0c48983153e24e44bac97514a5260e4b0898513062a8a4c2c61f0d9e26124c5c5c9196a27824c4ce61133d25e64b082431e4625e24c2c96110be21747308909933e23a60d588e88c3f241c4b0824312110be617c861e930706244bec61106ca286a4bcd0b1133d25d64b78a1a907f057c2498d910c3a3804369883e823f057c08f49358dae24e2331cde710aa00ec24987fb126905fe26d87c515d21fea08fc7d507da133c24987c50c3a1b443aa90c7174e198c1db8df9023e0ae40bf801303e525be30a836492db129c25b83e684a718943638253201a17fa478c7c507da23c2216c27f0859251e70284bb0656360c0ad81a51f2e0fb436a90c51cea027c6d5903a926b052400f80211d6d1bf66f388550076124c86384db099e0fb449a8e170292007c0c68ed50eaa17c437e49419d5237e249cc493218e116a3eac61d099e0fb43688e9d0cc217d4234900d0e8d17fe15485ef0bfe197c26c83ed0b12133c3ea861f1c1211b47208d93076e1cec55b84bc926f0c5c83049358b123cd2478c61d0da21e943aa88f11db524760a789f6922f1b3c73045878b02161a0bfc493218e05fa489c4cf11f317d476a48f78a3e14a432548f1876e17762c484cf08520c842ee83e482ff07cc7fc8007029205fa476c40902951d1e36887470c8d23ae05c8e8a91d3090c45648d782ce0cac30e82bb20da38140c681a50da643146d590a491a71b2c3a28638919f359c64b822117e916860fe8b7880ef168403b43c383fa32ea188c3c3062222e2465cbb718b2087c61f48c3973a327c1048d6c91832ff46b988bb843e340a45ac96b0d7a25a2438cce30456305a421c9e510862742436cfdb03ea1f0a1c3c387076a203a42bca210d7e28722ccc5a3109515de2bb8ced0b32086c644484b81b6108c20287c3097223b2421c6bf13d10e761ce8d13190209c4695439d873a323c1358d4a872f052c3c284d701b60e5a412c391100d204e7b589ff0d1120460158806901f001c00880c2900f01442988f8a8f0b0d5c3c2480186aa0d5c200814a8f9b0d541ab814b08461f3204dc09b16da367c34647cfa052261c4c7831b13511f362008fc3014e100a25fc4bf1c891f2e3dd85730d191e161aa878502951e7e00d88c28e2b1c54815897b063e26a2268c4d120451e762fa8f508f3712dc7d58ea88f1b4234495478b863e0c5c52c47858846100a3c0c00d003e05223bcc12d04a239da0d0c24303411d5624990c71bbe10645d341a18eaa068417a8be08eab0bd44994749892638bc0af8e01050e41b239bc1b511651cbe09684c3166239da38ad02b131d1a6631082bb02363b0a0d0c2f50342090c60a44a1807237dc7b241a185ea06841a38de710aa00ec369815b1f2e06940a4805502063ecc2f9864707463fea0d0c15b0e2a0bd434c872f034209540d28e3d13dd06860d084a1144d068618f815b0e32083432c829b068e3e5c0d081a519ca095c0c280c719b20bcc14f87510e5608f2397cf2305ea28fa34cc3470d311c860c483648e33084456780a5033d0d9632c820d063e0d947a4469985ea27b40ad81a1030a3c8c38a82f5041a28fc51d8659063e0d9434c4717868e18b238ac2f514551c4e01e8fe513fe191a388c4cd0ad230647094451899a1142387c70f187a33c41368cd48e1f1c3c620826519bd1c3e139826718751c2e81b90da8dfb0edc77741d38032002c05e411f83a6047a094c12905b230ba375c5291e6d1ba62498e2e823f047c25e436986d20ea235bc6b71f760692371c05501ca038c0c78edd1e991b6e52d8e510c8d1aae3298ecb0d3118ce31989708d53011c5b284eb03b51a9e6968c910d4e09c41378d51050e314a353cd2d1922098c68a46a583121d52351cf9702ce1a860d28a4f0c4e1be233ac96f12d91946328831f062e2712328c9bd064a272a31cc619029e1ac2319c92103562212316c15b1bd23b72302c60512e118ae723902c8c0b248430281ab04862212302c921035a27421b9c373089d172612c8e0f0b922e9a2f2ce0b0a39178e12a8edc8bc31f2c15c439d84c6099c653430d861a26ea191c97512f20e7418b832313150e761ce89848bb7176c2f08c6f043e2f0a2f0c221043a2f522edcbff1942086c68245c3923a0b8449e453382da233429945778b32087c1108c6a8adb242c0db89668a9b36146e2453999e233cc3168cea8a670b7c16388f08a3b123c30c86cb1d9912c63c0878e886b124c74d4285850a27fa1ccc50f00620d72050c0a101c505b60b688cf119a235a0b6c16d137e0b444e9416d859223344e1406d82da01b2099c47d0946041c080810309620e641d383e70a3a04cc56b8aad15b62b541e2853282672d1423e83990206041c1d3851d0202)) (q (ReplayFast.packedGroup 6 0x173c79284c3112222944508885025a11fc1ad82d30e722ccc1d7c24705710c3e19e830f0b920cd4757889511220afc685407d826a10e403e41c5816a22920bfc493116621ac434909080fb056c249817d1dfe01f40a480210c5504d636884931d3a162a06fc157002a037c0dc8439026a219c31588b0826b10e409a86c90c1220ec41c88910bc2071209ac43910d621a451088b30bc21a1a06fc1b902ae037c43388650ff622c206fc64302ae198432c81890d92056c24984db002a130c21c86bd026a381c77f81230272162c30e87c502fe2ba444680dd11563ed43fa87011be613440ca87bd0aa6229405585cf0a4e16c206ec15b09b6037406f83af0045162e0ad8e070272124c77f8135067a0cd40d28dcf00aa162c06d880b1012008a2c5c58b01c5198633988988b63187424985b10dd1190e00a815710d621a43fd8642838b18244dd8a3d144e0b1c35e81c48b17124c2c5436f8aba19da13bcd5f192a07f46634157802a1bf40db86d108720cf40ab827706de17d40a288e7025a1d5446a436f8c3a240c3688439067a3b3c46a890106b61e441b7814511ce04b43aa436f91c2187476781671206206440e88f50da2198438c86470e8e02d4106855909520dbc0cf810117ad09de19e81b70d8623d418488d511de206447a88e1066a08340f090b515be32b20abc1b711ea10e419e827702ce1f540a288e7025a1e446f888e104220bdc0ab4277898623bc3c585cf0bea09dc473478b90322074368833d1cea12dc25d8791064202ec05c87819d62179a3aac2f7215e074461847338612182237ec015067a1b0c0db879111ea243432a83090d7a238439886fd0fe91cc634d8fb50b1e212c48246fd8612195484146c986260c244fe46c3836e243a35bc891112a3e2444c468794de28fc26d8493067a0cd452c82491dba3e5c25a8257207e32e44f445e182b6136c2498fcb0bc206347b442b98cba0ae2339c84710921fea187c30f0612224a1d7c3af00b1197623e8dcb202d196e0dc888c8c8706e44594639837222c2315c15b0926381c3c08eb68bc3056c249861d02fe38048328d9d086e046c2f0461f9f1228f2304c6bd0986177c3f88f4a8b17040c77f44439ec6110a1fac1b9115d0a5e17b8df8802b0fd42c580150796057c19886b7052d0fd600a83cb0b1600541fa860906861ae450e8a6b154a29540ad8719041a279431181e11951182600a858b07ea28745358aa514aa056c38c820d0d8e279431181e11965115e22b885a87eb162c0ad8015067a06e44578609143a29ac0c48a550cd6130c21782fb0e3208348178b1502de1d4439589e503c208f411f8cab018e0fd44368a988c1329541818a6a8b1700542b645158e6208521c4c05501410a5e3128331159505765c38d351a5e34c40ae8c16802b005414b41bf835a20a20acc15904ad005600a833d037e27dc36586190b5611720acc01302b23cb200ac1ad002a144c41487e0802b1b2c24990c70c3237f47ba87e1002a003428a83890b46212c86e451582b61b2c30c845d09262d142d589f6852f06e436582970c720cf428a8331132d145614b84c3036e14542e788e711de23d413bc583025a09da2c1c8e7057e23ba28ac33d037e27dc36585ab0c8d0a5e14b83708a270d5c28944958d96191c2aa85590f9238742e64297852e0af6365861902ce0cc415e8cc111a6115e2d1814a852f115c2fa8d7902961b2c21c8647052e421222cc8d5058e23ba22bc4570c3206dc48688e1103223bc47a87f303121954232846908b217e42f586431c1227dc25d8e1d033e29842a1445990321b2c32387c911aa3864163824703d5115e5968672852f0734006801f038e050c14b441d9c3a3c1a1dec2c7057e26ea151cd0919760a8c69643af896a067a13bc2490f8e1ce4399845708aa1a1a107c10f07d1078e4b8897b131e0c1419e8333130e0b1c0f08b2f207e32f20abc20d187d054e06d841c82570e4c40340df81ba037c0114005800a0a94176865b0cba054c0ab8eed0256078c10783bc800b062418582491b1e38cc13b87c7054a0bb40a98157092a196c32e851503c6083c0ca802f0009079e04f8a79036e241a04fc96114d2187c484809f085a079c5488243115a02bc36a8f230312131c42f8aa310ba1964529831b075e2a7c6f38755024615fc79a8f1d14710ebe484809f1e462a8c2168a530cb2062450d83af14720b141248608875f027c484842d14a6079c5488243115a02bc17a89e1059e0eba216c32b21aa1a8a04fc09f0c3e242421684591bce048c5508a1b0f16090c34588ac88b3187c484842d08b23d8455044598c3e2424216809f031225d4551409f8c3e2424216809e88772ba4316409f8656056c0d28d831c0a217c3168d831542217c5518a1b153e027c18f903b1d26091c31587f4885b1b3c19783f309761acc2d1814b10ba3982196c15f0c4a0cb485f8ddb206a10ec216834e8767134c1d985911f6a1fd422c87f8875f03045f342ad829e38c20f3c97d0d72187c4b0885f10ba0cf453481e70c52124c2c18aa1107e294c2c58a390d861bf44bc87ff133e2a8c1d782ac8b170bd426785f51e6a162c5be45838c3e079c4be86b914d2258442f885d1272294c2c18aa311d20c6c4cf862d0cc6379c12a88ad02461a2e26481890fde40ba2c1ca53092629a442f885d0fe6) (ReplayFast.packedGroup 6 0xcf417b8ce313d616c40bc8499098e023c3638d091c42188c857830d0b5636ca2d8cfe10212320c10d8be6879707ac0ad871902b600544f482e11ca62a342a48ceb0b5616f42d9884b19de33a454e83f1081a303454b810120fa15d42bb4279837222cc0ad8719214206e44468899041a202400a833d112a0b2c13c8ce305f61b1c2d885ff01822f4213cc01503722254165880910160cf47608eaf07960bdc13c817f1159174e34084bc8b9b006c2fe45b18d8e0cf405681c5101217fa0e2c0ad0389167606084cb0ee10f2e44883cb1129165669d86c11ede083453643cf890215241ad840d079d131e0c0848d0c0e3ddc69c4407899636d2152c1e105490f2e44c83cb1161088e2648e5c800b0cf44cb8015000a184435f81cf91c21c8447a4005800a42844874005921e23d44778015119a206419e88e1041a001435c86c1121a088c2ff8903016a073a111c8f5103a206400a833d05ee239c0bf8f8d03cd073e47088ef0c4623540f08ca9118e2f22002c8f511c208340c488ef0606005430988cd102e206c40c80dd067a0d143ac875b0eba1cf43a587010e4a1cd43d7902f05da0014486824711ce1b1c2ff8903016a3ea41128223024615e40e78a41080e39f431d4005802a0b5c1828613049236340028e3286d3130c2638a9080ff01fc1b4458789021754221456d8b0e0f9222cc4c3025a1922224c6cb08b10c4e32c8448817302e418945658da21e72299c33d0a65154e1018dea8a8b090c3cc41bf837e208229bc2830d510e661e683988883130c22044e5813e253226ac48d0aa5037631480dc8937167c2cd85a30296140a24bc6c50b36167c6bc814b1bbd120e2948544849f080c127447d8c36167222cc8011a19067626b819c88930c6c27244198da21062213c1c92169102e29088a687f708cc2b243f98da23d1a1bec48306f90f2e18184968767315c0c98bf4875f37341468448872f0fc411c842686e7056c72a40158372037400a88ae862710a46d741598d8e0c4a00ac0dd07960dcc00a80dd02b22a7a1b9c0dd0ad90c4e3128e210cbe3e9c75a85ed1c12173417b42f189360fea15ecf7b0b6e2c5a0bfc6c71d690566431886102b63c5a09bc35506ae23b208fcd3719c608cc60b40dd835a005419e82f101ba06fc4cf858b023e0ce40ac89870c3a057c7008d91057604dc3138ff882b306b44bd81bf0b16260408f89a9131e19640c482bf0a6e25c208fc82b0926174a06ec4930372136c0ad83af0862056408f8809101622341898899031219640bf88950c3a38046c8847d218604ec09b805906f218e406e802309921af4455818f1f6a067c3fa80c70ee6028c6f983b307f218dc452840b0af216520bfc65903120c4c0dc858b1122202c40484e50d7a3c4431c411f82b21a4c2c5815b09b60cf46f88f9106e2047c19a8edd1f2e069425481850976035c1cb8023107221044238833105a196429b41598b1610c426d8493037205fc45988091016186415e891d0b6211642d1859f02b105fe2c5815b09b6124c19e8df11f220dc408f837309aa3dd40bf8459107221944238833105a062432a85371081116636584591cf51356434833510d639ca1d7c8ad10be217433142f1836e0054483881d103213540db88e1067a265c304890f0626122c21884db0f22194c35e87310fea391c30f88ef0c3a059c47a8189075e0bc230fc1b7067a265c4708609121e1af432983130f221cc43fe876105360a5c1a246098916206440e85d38ba61166365861908b217ec2f48e0912391356861890c86e7162c24982591c1e3a0c04784eb010613541b945f789921a922eecd3f190a09ac68542d585aa289a2d8c6190d96247428e84591fcd162e24985fb027a425486681791d860fd222cc48b0bee15643224297852e11622a9c13b02ed149e7c488e689a3187c53644358b5e35921facb8d0c95078e21281e286cf0d9c22743bd8b2243447da43718f8a2ba43f34321942a29440f089da861f100c0a5429785920b7c4e041eb94de083451041e38aba41c20bfc48b0be63a1a09ac61d1ba5037e6fd8e8c80fb0d6c6ae401580fa0f2c03e80151476037c53583090c122a9432c8189025a0cf40dc856d115e04d435c8a1d02fe2a4c76b874b20c105fe0ad90d3052d04d603e81b902fe22ba00ac07d079601f41fa80df00fa005419e81e31f9204d453583090cb2059c269834310ae01f42b68a6b0312130c21787191b4e08343a987050f420ec40f58123032605e40848bd083d706547d480ab06422a4a0f1c07d07ea01f41e5807d02ff037c5358659061228748448fb50d362a642c7884a826b01f400a833d10c621840dc856d079622bc0ad8df1066a3ca206fc07d002a2a9a03ec17f026a037c03e8015035a0c3c0f586d10dd2173c30e87a5067a25c40af81e3048e3f12187c981131e1ccc4d341eb92e20cf44c0898f130e047c0c48659049207ac80041e3898626044cc812d05a611fc39c417f81be05fc30e825f035a078a12fc6d10869078e19e807d01be05fc0af861d026a124c261825f1232380472986bd0246266423f84430b9e2ac4374417f835a01f406f827d0926078a0abc4b70bb904d60d6801500fa26a206fc37100fb00540ab80df037201f208fc3bd13820b4c513407d80fa05fc09a86d102b6124c26d8439061e047c30e86e90f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc53c812d1f521bfc38180e71bf637b43c78a73010636445248155064e18540cd869d018e163c2108a77019e281a0dbc00514ea149c53f8493050e2a047d985f3036e29246c8861d07e906de00281b6818700145188a75050e2a0405a8853109e189c4e881d1098e124c0ad8df11f221c4406182f717810a1e05a86530af63df43f58727000a27440e88226844701d4060800514ea02d45188223050e29e4315863714fd0a1e111800511f601d424687110182001453a80b514620bdc5e08be704c609bc1388bdf176e0a1c176422380ea03040028a75016a2a0417f857b17fa069e2da8bf680eb001451888fb002a069c1118995030e0dc403a8a7f0bc2297418988f114911786002807514fe213c17b8e8886e32464111c1a7000a28c4429884f11f600541b882230c4a29fc263c5e1098d088e0028a3114f204b444e80ad044600145188a79113a02b431586d114fd18ae09684c3000a39dc3ca8707032a062452e422385ee2ff41118c5c86e3001447d815b09b628c400a862b1be2189c1b884c68c4f0014313462b800a23ec26a848d034e056c44e859d015a18ac31bc6d105ee2ff2315c005002a189e53f86258c22001452e8721140d069e0028a3111f6005454084c9034e26543128a79025a3d2c154858708fe1f8c48c8a7f14e637ec0418df51b222922312c005034e265417f8a3111f61354313852714fe0dac0ed862509aa0dac0ed84cb146227440e88afd19060b04524815f06e216d405c46279232069e00a80051502194c51881a714f23d2c154845508fe1f8c5398dfb0d2e163c0908a770b22281a0d3c00511f6056c429884f1e2e001447d84d5091a056c17f8a31002a227405681a70db20dac0ed859d0c422f022cec4db0b3a3c7c84941a7800a227405684d5091a056c26d82ff150228c45fe859d1e3e12ec0d38301035a29fc1b581db0c4b327c310c1d113a10bb600280c117f602b405a889a85c3326c5fc821b19fd005600a80051506091e12185948447074c7d74015947e00144d4890f1506056c53780151bce091c0478a59044607ac38c82490da6338200ac005150626a45378aa7002a027c09682e1067610b45544015954e243c0028a83135221a4435848d0c3e29641628a6f0492056c0f5871914420c5c176874f0e82363400a808f19a9187e0ad8e288c37296c64f4609869a2fda303c1ab0bd917f60d588ae8bef06ac44a45ed8d6e22ca2e9c6210c4e07ca2d8c34b1a7516560d588b28a4f065c3bb44d185ba23921bdc16b06f5131e0db8a4888b305ac60a443b86561a8a1e5c31f064a290a161c2d9058627021decc51011e344a1bdc09f028a049c62e437986f20dec0a98a7686d30c7c1de430b930e3e244c74305954e29ac51d8f8914a90b865378a3f14b23e3455342a98bbe09e62648dd6848f0cac6c184db0875037e00288fb121e23d448688e7118a238418f80df02ce0cac0d6809f1216122c83682470bee173c36b8e2e81bf3d2c764845501be1f8a129c4c91f12263c4fe83251e0a1fd46f98dd70b9e175c5358de710aa023c36b86db0739088e4d48aa914de28fc52c886910d6288412483170bee173c2eb8aa71bce2154316808f0696191c728839c8373243c477852711e906de7c48a5c835b175c26486aa80d70b1422c4005836e06b40024015891a4162002c06b002a001430886bf02b325ec390898e800b06b411181b900d626a4035801512e20b84002898f12f6197c41588290d8e414c2cf859b20b619b410685ab0a7100160358981002a01ac4158829000a057c19e8159131e094c4cf81890ef2266a111c1ad037201ac4d4801500d6261c165865f09b20cf44bd830b0666263c5978d2d041a33940538845042202942e986b28373088c0dc81ad00d600544d3897b131e1b04182827920be25c213cc655002a1b04002815f00d61d6c6f98e371caa267a0dcc1ad044601ac4d3806b130e25ec03581b910fa25c4002806b002a184c36082cb06160d143ae87af1e16267c09e848d0eb21cf40f08da3055626640a68ea4844706b4035897b134e26044c780150d820b5c11183051cc906362688a5680d7005403586bf04f21b240c689fd1fa61ff43b0905f1369063600a86110d7e1c840c682e1138d09e632d80150c221afc39081b91131063e0a580db0f09063635f8ddd0c221afc7e98e3f0eea163c4258a6681bb063c0d3406b800a09e41e580dd002a00140ad87192142131c2cc85950d8e1134311806b0fb60aa40c683688a9b28541068a64831b00548348e53031a32ea1b4ccab17a602d419042a98fb61b1c2f3879f057a165a035c595002a001485080dd02b61c64263906900d616c20c6c369002a0c840c689b51432286c1e78a0e831b083452181e1138d01ae36386230cbe056c26d85ed031a179c0358109095205e4154854c831b1b1c5968bc9031a05e424c82891c4216a42bb418d82b637c4081819f175a063411588331c9d17b636386230cbe064c05a821b043e17b4144828d18c639d419045ed8d8e3b0c8188c4c8b630054834800502b637c4363865f0b622f440848179051a39d46e245b18d8e188c6548193016a30f419082a9851a0aa22cad0a101ba0054002815b0e3241a419e82fb19c6165459584db0b7e16d469a821f043a2f9c64185e70aea010c25484b909760f943cb44c7a0d2) (q (ReplayFast.packedGroup 6 0x4d403e8960835b240c2238900834f124c30e8edb1c0236442ae87d6833f0834503419b927624ac49081e119a23f6c53086e11aea309c1198d02832721bc03389008233090c08c418791c6327a0b1c21b17f901f67bf807c824b0c8c1998d528233256c43b80c101622ff2073c3651255037e2ea82b4818f061c1b640b38c22194c0b140ab82ce1c6204dc4c3207a1e546f687070fd2065424e8e34802b00540b5818d00ca19ac0558b4f169a037c05980e7028a0c7426f87bf0872133441d80c71c3601041df88eb1026046408d8c9f1a3e026c1f083d51aba19e401b871f1aed026e6b9809b2009039e05980ab031a005462e80e70212435a073cc5d03262ff2059c0b301bf02ac032818d002a05ac0928c5d063a031c02080df0281031e5fe80c72086327c10d819e81bf204c08d900a818f35cc34482210c3502ae03280ab147e001451886d3147618440dc40b388b20052055c065031a005405580050daa1b4453f82dd13a207446dc8c828157001400a818d00ca049405580e7018e1b4c53c80b30cfa3ec415340b381d6049406f80b281cf3894063c0e7018e0d2c6258c5305b219d2073c0e714fd037e08490d8816721440cd88cb016602d42b48e2b1fc236fc62a8c5716d630e41c888c900a2080c7dc40ab802a063403280ab02d60c747718ed10da60d2c0da8187115e037c16e8219208605665f38c830436338a06fc01502d60c74771818d1f2e0504023821111b102ae0b58ed10da6049462582dd1f1d021e5f38c83044234d2032c18d002a02ac06f81a706f6090c0b58891015a2ff4060806502b23732032c89102d628dc0328b9d0072021c05e41a781be03fe0028a3081bf03fc121801502d60634055812518ba0c740a28ee317fa02b40e288b301be0dac8228c9f0442086c6b9819f8432340a07fc015031a02ac00289d105b234ea055c0ff015600141218a3081ff00540558458818f312c21d82c28157031c12180aa81cf0b7462540c781561b5c07340ab802a04940c6816b000a2a0436c8a830992194c1be8a79035a265c0558a751c3602d42bd81a681570c74768800510a6213c265836b208a06dc055804102323acc7588301033e031c06d80ff140e29dc0f18fb50b2229cc3fa87f906f21c043bf82f1032906de21485b511b2029c1f541ad800a06b43108c30835b122c00285690abe113c53a86eb1f0d06a605a8bf6833730c462c8221176d0636002818d05fa0684518418d802a05ac17b818d05fa0d340cd8145002a04940d48c5105b20b744b888d713c9066e17b82fd031a190400a816b035210ec4c789a513521844390878c831b0bdc00a812502d606340a2834d058631420c6c01505ee05ac17e834d08e61344182834d024a31441de8289069a3044186418783520932073c0e70029056618e8ee281cf06d439b80df98363ae445740c3816a29d203ac1a105f901ae7f08db7008e05e200ac015048601d200ac0df00ea0054061883f01cd005600a806b115e2264308815880d706ac03541598e422232073c60700d7037c061807500d620fc06f807500d61b4c0618015036e0c2c0ad88550bda17242508713015a2f945f68263178d01ae06f8075002a056403581c50182037c03a801501ce06845138a2b03120c6c4b7825517dd039e0e280c100ea0c1400a8187058a039a035c07500d6037c00a8159885a2694308815880d7005435b801504460054056830b018601d400a83050c2201ac0c3c61114861c844fa406b82b601ac162809f091a13542ce80e797ce0d345f640df818601d400a80df01ce061c0d588b0830f061c329818d035622941438f7d1c021fb409187051f5106363298187035622bc44888a5035a3df419387790fda225404f87051cae048c7d440e7818601d400a80e7134e073c0c640e7818601d40cd893501be071406080c301ce06de111801481cf005432981b71336261c7be87e31bf6039c78241b780ea00540ad82fd0e32094c6168bd28337037c0e280c1018601d40cd81cf036e26020e7c15f06563e5c35041b7934a266c2eb857b036e0b6c4b8419b818600540cd8222836f2fac5f3840b17d1037e0618075002a06dc24980df1162073c43288670c3e063206fc0c300ea06dc00a80df04f224d4143c891032e225430a8df50fee1d0444684530c6509e60d580df818606dc249807501be2024405887d0c3e17b206fc1b7018601d400a893501be088e5138615037328ac39089ec81bf02b426480df013e04b41548f4b0fc61fb422a8dfb0e0a3a340ca8301030a3b74073898681bf02b426a84cb01be0bf4185849302b616746f38bc117ce023c1318bde836f00540db88af112222c40d681b9065222320dcc0c300ea06dc44888af002a22c42eb82790fda1e4c73b809f091a202c404887d0c3e066a0dbc015036e2a9430881b8839f06ac4d341b994da1c8450f41b7818606ac00a81b714761844515818920c627b20dbc4c9015a01d400a819b036e027c2ef812d0692161c53541b7815a12341cd8e57024606dc4d288610c3d06de0d685d706020d246c1861f131d066e03a8015060a06b412983cb13e9039e192897a81bf12342b48c192159030e43781ab00ea231406f80c301ce242a06fc0df0371039e46b81b88187005430881ce80eb005400288fb146201d453a8223018626540c3852714fe) (ReplayFast.packedGroup 6 0xe341c78b948c9321c465d46438c7619060988203198d18ee1c6863995162a243608a728c6f279c7f889e886f33f0c1bc88a48c5718ac737862503fa0f2464c462b9ace0f245fa462781260e241bcc3790c4a03c461081fd180d18965e081fd17e904ae013812a8c4303d4442461b8a0e143464c460b88aa359a303c34908a61b7c2ce822b0a1a2e040798393102117b66af8c9504122e4a2f4c0f5111917864f389d10d7a27a22efcb75172e172610e8b808b3b31b4632822b180d154e2a983d48b0f0dac6b045838b06325c5ba820b1905160e2c18205040e2e522c1cd3304122e1a2b8cd6919f608cc610455f99ea324410e8d4e8aa708040fe8c828a2b2fe45e98233175d137e37c8a3509ce076226ac1f103de139c00381d889a32fe45e5822d17a50c4e1fa829f0626332a1e5c3711ac20f2c5fb44c7878e2fda205cd5917e2087c67b429f87ea0a7c1018d67079a2fd20f2c6191e0e191c2dc854303c90f0620583c0893b308c5d78221180d0ef66488d4f04422fba1bec37d077a08846b78239184511ce2b986ae88b315cc3594397872e332a1a4c3491995115664b821d19f5102e20581fd04062dd2127cd6f1ace326467e8b97199614341274453888e308a227ca8b0d7a2a32223cc07043a303a21dcb81173208cc5b34435940e3ffc50f4421845a2dea205cc97172a07ec66443f59aae2e441018cc487af0b7426c90350d6a119c81f43d5999231941038cba87970f1c6ac43bd993608e4603439797960884632437d97f208e45d7437b9ac232541108bf286f32f2c0788c0886e3415c1e483c517e10c9e54b832715250b9e1738ccd195608cc60442e786e20b9c1168c2486e333fc11c8c0e86db324c10e8cf686d733e410e8c9486bb358c11c8c1e8693319410e8caa8653249449681e1127d0c9e35d8a948647253c18ec9670d7e25aa045c0110012022a189c3cd17950c362f48dd08617253c4b386c112d10c1642b8a0685ff264c6db81d90bf2191a178c61d1bf9024e049889c85870b0c53a407d80fa2742176c86b10a61afc43142dd88da12cc35742d5804e01ba169c8b5129d0b0e54b86bd15290aa67ca8966853f2d8c5cb83cd17210a267a788ae8447191c78386190cca182a02cc089011a124c02c41c594423ff450f407d80fa27920e0cb49167610f4573409391621b04457407d8d82279a026cfbf1ab100be01785a9009a01f40178d73038a35b401485af0aea0fa2026cc9f00fa00bc6b981c51ada00a41108bfc805300a41298b9d1fbe0702014c093193e3dcc681850700522e747ef8cd10aea35742d78d65071a1c2414440298126327c02183bf009a33441118d65005234ea111cf731a060efc1ec8d5d022608ac6dd8c2680530144298855307261ecc3da87b90dba1d9c3778fd7119200a414f8d5d18ba347c1418568809b018c29e8fbb03e615d4613804d1aba3aac464802d0ede1bc403780f30869071601781c517fa35cc1118c9f0a3e22ec2b88514844700bc0e281e397fa08846b941c59ae6264c64f80939ee64012048c52f173a0efc1f08d5d1d56142c042c085119100be1548d6d012200bc1268b9d0cfe15d45fe8d5d1d56024c28582230b6e3592090c52503b203be0048218805f024403e8c9f055235b40908cd1005e309c6d28d0304362ff41ed83e1038a35946ae876d071a1ee4054402f993e0aa46b6812119a207f40488d7500fa0efc7e7871d0de61d9c0e28bfd012600bc07741c58a1a0efc1ed83e11aca357401b81e2824335d41548d6d0a5e327c286809100fa0efc0e28d0304362ff41ed83e11aca357401b838d06ba1d943b687ad0f720fec2a78c270242230a0e2c2a91ada327c0488d751b4a309c5b680a717fa0b0c7fc8541081216dc6b283f1038a247a161cd6d00fa0efc5ce88c301da0a1c1c98eab07ae3592154c5b3012105d628b803703f601441c78dc11f8d02de02780f301a102466ba807d1ae6024405b8d03043e08745fe8c9f0086264c6d48fe31ada15d4273850502ea3fe40e0c2a919a105d66ae83511ae635d46b68d77077e0704668865702ea014c14441c18212015c7478088816f35cc1df80b71fca3f8c6df85751ada13a4282852919a235745c18d7706a2309c0298239055205d60e0852f0ac23f1c81c871d0f621e8c2e8857c816f35cc64f822115a62ff2048cd751ae601f41df8b9d056a0244681821f17fa264c6b685070aea094c0ba4091973a35cc2b0807d077e36fc66882d31ada141c101817505862ff40138acf184e03b404880b685a701f44c985750b7a0fa2161c3d9058635941cb8c26858701146dd42b59ae6327c10e8d03044226320bacb9d02ea3572154c2011a75048602a84dd02421762050c10300aa028409080890b7a3b9a05bcfcf0dea02da144d0ab184d041602a8104850f009c0488def20aa02da0baceab119205d47e8427982120302129c20b1a7509362928fe283370244078819a844703e41e38dac820b041404441e3871a0d720cdc38d078e142c6d64093812602440cd8d02839f148c77c41c5840e34ea0dcca49140e07844e841b78b060b2416a419b9b4a309a09aca7514f20d6c539407d80fa2514495820d1a0602ac0cd41259d5635b208cca6f14b20c5c510407d923604644a7895b0a4e259c092861d20e63b6c249855d1a7624844ab82d31266))) (q (q (ReplayFast.packedGroup 6 0x15742aa8397048607e4098808d08b60c82019c0a100520e5c46c81a7048607ec1de822b08b219f42d5803284570a240e282a9015a18dc11b86250b563e0a0fdc0a100520e5c11588d8834f00a40d38df9015e15cc2ba88d8834f1a240508243005207ec2fa90af11b20e5c0e58497034e16bc2de8f8304ee0a7c1de41a78052028434481fb0bea42bc55c839711b2090c42288d903961a242f885f3100217042aa855d1d523c9434683cb0946276c0fc808d034e0c820fdc1fb15a207ec17f85bd0d1214a47f190af0aea00a43448a5b09060b0c86c831311a90b0e3448a5b09060b0a17fc02903f615d41e586890a523f8c8578a5b09062b44161c9db21b20ee446f820d11e507ee0508243005223641cb81fb0b5e16f47c18277077a116414fc695046e26dc49588a90c4909de1cb8acf06fa0952115c67d04a907ee01488d903f6211401483cb0142090c25285c1110a24845c680ad17e603f45b141fb8052236442280a10052170446c80a7072e090c0fd837f13b607e450a838906f907ee8098ed88257129c34840af894e3bca050c12b15a21a7414f822b0256072c01480a10f9a19b41cb81fb06920c2a050c4e3053e08ac0958029058602842d585a30782189c13b40a1845604ac14f80af05860c2c002809300520fa42e08f6f05fe02841d1835d070a103a17fc91905fe33040dc42c3962e072c0fdd08507a902be14f822b025600a427182c301260c2c0028a75015e07ec1e58bcb171a1892161cb170396421422482770c560de214fc22b005217841618575053e0912161c22b0bc204ac0148245053e13ac05382c307d6132c2b684eb0b8216767d081f885870e5c16982c3094a02d42d586248adb16ac1ea455389523c52115c12b15a208ac34e44eb8b7a043c1e044a5894a1702115c02909d60014271822b026229d2275c4e3045604c44ad44e38b7a0f52252c3cb171a07ee3328e6f094a07ec64c83c9178112965cb83c916c508ae6fc84b709c504ae01488d9038e09142ba907d025608ac25289b500fa24842b680050b5e0f2c4e744a580522364122812b045615d483e81c70d1242bc29485ef1242126c0028553135d04ae014824511b215d483e840b01d6071c252829f165a13ac84286610a1606a42b685af02563f8c29486468adb112408382e6835324ac0028a09140a15ec0d444eba0fa3dbc18580050aa616bc275455385ce041c275c3cb14e90a7e83e82d3058602d41e58bcb0b7a043c14f44a5805223640e38689215e14a42f785f51fc607641dc84eb0cbe126c3468e21094a3d7c7d644eb860a0c8c1068403800a29721dcccab19c607fc5c04349800a06e217fcbcb16f603e4663422b8bc2210c029c6890bea42ba019c3d5136900a646380331326010c6dd8053005e33446818d6d184e001411580290212090c5ce8253135d00a62ba8d5d132635b46b980c1042e0efc01481130b822e742128f5480a700cc0218da90d1236ec2ba899300a6043408482430c8e0ea47b7807d0dbe190c1fa41e9a0ee25ea029c033018215d410b83b91326010c6dd8da90d12076427384e9048a0bfc0298f390c660d3c12a86df0c9218d41008c49195502166638d310402357a029c1c505520a2417386df0b5e169477b84030c923d5423284790c6a06d40f4818103262792019d009006616bc2d58053020204241e085870c0e26d2029c0330b5e16ac275860b0b0e0214229859d04aa157c02985531e7206644bd40538692014c305861b0c41154e01985ab010a16bc2c385530c71021606083bf21563c7c1e085df008a02122a9c0330b5e13ac2c385ab0c1617340608f5d166e1e6c0c1859d04aa0d3a275c0330b560f5434e424f928237e426784eb1f3612dc2b64033a0121a6c12180c1006616f420d824f03060b9a019c69b048617042a9855d006617a478f8a3510aa1a960fc8c7a8aa71a6c12185530bd2030478f8183008a28d46cc832f2101154e34d858704861a942a986392156177a352c69b1002090c06085cd1eba1e6c0c185e88d43019c210469d924200144e8469b848a040434bc2e706db24ac0028a06849f03042e0842507b20db41278033807200ca33ec8450cf91a1e326848f011919de7ef810b1fed04c61ea81f90b7a2e3409886768cfb2b3c1be4679821200e480f4677a10e34c233acce31a6a087464146658cca2e4a116ccc719f208b46b146739c7209620fcc1f9217632ea0fcc1f903f6422c64141f996ea07e45c346218c520f5481c459d88a60d242ce81fd0c4118e622980f50511137630585c108360f6426e836d08a60e442c189b113aa033444045e98b0e114c17385e88aa703f4144440f812618e42078a9915361b0453b444f889e29ca210cb8108422e620f2c1c703c90216305834906da186c298839101090f561ea85531a6607e464b4665992a07ec66346639936087467f450f89ce07ca078cb9316c603c45b3435d86ba331a0f4cb7b172e2e545c88b67170e2e04287863503d1137602d84dc849f182c1a48663049e0e445cb46639f8217262e48b7486db0db46ac46619ace33ec10f8bf4898f15d41d48a8706e3196c6ab8393172104c61b88d5906e2131a095c1311aaa355c5f88cc517220fd40954131875219043308d5f0262331c5f9850b004e2092330c65b13ad19061d48313150e196c3208d5e8cb7) (ReplayFast.packedGroup 6 0x2fa070c00514ed02fe05f8029049a07941218205005202fc070867f0a4a071c2db81d91f62200400380090c8e16e414f80e308fa0eec2a18e10840b16cc01440898aba02220f2c0e1017e00a412681e5040a16cc2db85750bc210d41d483f5045a196c2274205805202fc07083f91f6107962d985b710020792070c029017e03841268525038e16cc2db82430cfe07642ba83a9042e011c268822d01860af403e830b07ea18ec1d940c3825e0c8c2c480050185038601480bf0b6e200429281c703b2001c00482c3048a0384102832f1f49081605f8029058609142db824d0b6615d41d480bf005214940ec8007001203846bd8047049a0d3c0bc8dc9084208140c9d0d903250b0e01480bf0cfe16dc126829f85ce03c4446429b800a213a11aca73081a29da0fdc0f503f5085e1828f6f10660af20d6cec51c4105c62908518817f05c412180be81f7325c5fa821b19f502fe0d680290b6e085c05f8b43136a134407d8884817f00e44da82e70bb23ba404b80be842f06b401485b7136a0816116842101fa22120fdc0fb175d07e648781b512d506b601485b307a9069e41688431c8202820b8c171000a069c49041a9820209120d3c0290b661a5c1e08103048905c634b80290b66091408183c113a100a601481711b7e013602682b482e305740b8804d033f340c6b980290486067c161417182ba013401481711fbe34ec5ce802f000a16ac2d78d6d1aca082c1c98e85139905c60ae804d1a0601346b982c313260bfa0aec04d201103c60d380f081a3160c2f0404d80520134068802902ba0132068c0d103e50576278821281a3004410840738476222a029c20b1a6901360298029009a23645778d670aea03447ef85af172e35841c9807281a3013401488d90aea102c0298cfd15de359c6b785c101a2090c087842b020e2e5c61183910466280c002892881a300a402688d909aa014c67e8aef0b8235bc2ba840b1ace2fdc122809502162e5c1c880d11846016c37c84df09ce0cac0ec8d21001208c434a80e3083e284a068c23301da21cc44384251111014e014804d11b2014c7ef857515de19840fd840b072201ce2d783cb07d20ea4543405380e600a402688d9048615d4577866120fa102c2e0810f0856041c0fd839100a606a454383cd0a29014e46c8053035a07e410589e4816f05e411a8d3280e7013401488d900e602540fd8661048a135408580b703e6001c0ec8db70a523d6432381ad041618da05bc29b067a23642ba840b0722141c273852d03b2075c0238261119606b40fc817105d21edc2a540959fc6139c7fc4073809a23645778028809b01cc67e80b701d60424080810d172e308c0268029021a04245cb81011846013c075853d03e6358440783bf0b56359c1c984170f0e2e9437688c91ab215d464c802b041201ba026c04f012a35846b7823307e2034437b87890eae105420983fb07160e3c1df804d1acd02de12780291fba01cc05b80c10052067c2e084250cf213745cb40b780522e7c16a85bd18463fd46b08b9701e60812039c029016e01cc12180c1033e057429e824f03e5067e10b8ba90022143a0aec5c1084a19e412184dd0b9101ce01483130a7a1be418985af00523f7c29e80b703920914075878503e207cc003805f101e0e1c1df829f00e615d46d48ba91b6e13a42d28b35092a265c185816b000a05745d18a7e80e711542e4836b0726105c3c386ed064e2cd44cb816b1db601cc1858209000a31b40cf8a5c864f04bc4b9844e86433b6c75081f6862702dc17fc5c1021a091205bc0b700520b561218ff3049f001c4d642058226227205bc993005216ac7fa85df0d3a264c0148b9f088e16f41b5853b0392198c09b83f1040a31b404a8233016e1bdc3ab84e10d263fcc21a824f101d08164c982050ce90b0e10f8bfc853f2cdc12742778d5e1cec7204237872215444644235972a0ecc0b98343117108ae67c8d2917e506b60d68be683f72d8c10f8b8083f318d461b81ad843e338a0d3c1a717e603b460f41a781f203cc5d74113800a21da082c1131ab9028603e8e21108500ce25490ce805300a40198d7317fa088464f821f15a2340a046c05105a902160ff8d34806700cc1a780a0806702142de85af014200cc2ba8243005202341978ad108161984319825505ce039451a841f020a0c4c210839108362a1a046c0a1010a16f42d78033034e090c01481ad0836052c5688575015e071c046873b0c8e16e429488970bd6140c7118542835b00cc56880a1010a16f42d780330aea069c121802908160234323852914b6225c2fd84831fc63bac86c81ac811b0a240e282a9015a1342042c0a1069e00a405080330aea0f2c1f48243010a0cbc568840b13b602342d585a30d5a039412a864912b6031c22e83cb07d219047f1852917462a4a046c9db15a217047f2854d077102160198ad1034e00a405080330aea0f2c1f4895b0486276c5d98327011a16ac3238085098e04c62948fe2811b170428f855d1fca0764023817911be23fc350886e80670284121802911b20e5c01985af0b7a3e0c13b83bd08b207e44db869512561894056888e806700cc050802911b2029c1f584cb07d2090c046813083f308dc11a8f831f861272046c59d07a900ce0508029006623641218131011a0f52098c8850c66310c0ad8718811b)) (q (ReplayFast.packedGroup 6 0x42c43b893b1256032618c818b0192041481740cd81e60484066824301aa263a066c24301e6035406640e5880e027a06ac6cf065e0fcc0ad81a51c3e12ec24c86b30b461b8a066c0f30216195409084c910fa261c056897b041a24dc18b874f0ea21a2c3d78ded0e4e048c11285790af6266c066809f091a05dc1d78ed2819b042c4c384810baa10fc1ac80cd133218f44b840cd92f6261c43e80d5084a267407283e90c0a033446382cf1819048628d82430241049e49b8e491459048632a80f3021617dc0d5888d126e1d3c3a08a2d1109042e367832c81e703cc45e80f30216251208fc13f09120d9a085c0f312ce0484079891b065e2b7c495820d023e042c49d412181e622f412180f3093d042e1a6901c81e7090c090810b077e030436780b511ea031c80e832f11c203cc09388ee821704844378121120602b436788f5018e0cbc80e8f390216238407988ef0306049e106831717a904860da86cf115e2264063832f203a22340798895041a047e168831719c9042e2d183ff01b1041675e8e0281f7170c16382cb124503ce422845881e30d6c0938251088103a632c82f281bf23ac1f440d182d61d8c1668a4a8187037c01740bf8cb20da205bc6131d8d02ce13f82b6814712042ea80a18982110a04ac4c5122902463b1816c80fb0c54488405d83ce1392017c4c11c6900a624080b2800f000c5ce8029005e090c2d485b70b6635d46b28d6d072601f402e8da5012a340c64f821b000e2ff202ecd75184e03cc1f8805c80fb000c01485b31ada094c5ce405d910239a4441402f80062e740148cd1048616a42db85b31aea35946b6820300fa309c6d28d030cae00bc02e8bfc80fb08e4079887e805f000c017821b193e02d42ba810480bb000c01481010cfe36ec0608c9f008a0efc0ba8d5c800f0244060400380ba000c0818245017e000c02e8ff90a823fdc0148fdf020616dc003832b0dc63eac25c8e04800f039483c80a30801000e05f805d173e00a403e80030b5216dc40086f909ce13c405b80bf00ba00a400181a90b6e16a4050807d173e001c06840a1800601f402e80291b4a02fc5cf85a90b6e15fc2c288010df206a42a0822d01f62d0c1c980a112e602de2c181a68007017401480bf00b6000c12185a90b6e1be453084e709e215042c6860d01ca038c0b3832b1b9d000e03e805d0052369405f8b9f048616dc2c48a61018208b407d8b43072602dc07d85830006056205bcf530143160c4eb407d817e01745cf805b005214940ec857509aa3eec37c800909e2150404a8245020e01f42c6860d01d23304097832705a63b6c1b8800511f62e4c0b98d3080fb2e7c2ba8245020e0ea47d8852503b2011c33f86f903920af42b280c3016e2d8c5f9839300f9025637c854109e214940ec80091f76016c04a858d048616dc30680e2812b1354121842d09bd024e1b8829e80bb01741228093017e371c014824d012a017433b80f1038a18dc76c80571fe63f7c05040f19ff214fc02b8ff306421a1a04ac0bf0126015c02e80291fbe09347f985890b6e03042b58b4303f6221404a888c81430d242b88207023d024e0148305024216cc2db809301e205c45b6867f03ca26d44f28635023d024e014805d0142048405f85b3060a07d44428093021613542c141f58c6e0a242db81e50cfe03c2090c0bf00520c1402e80a10b6616dc314812101e205c45b6867f03ca26d421d832306ee07cc273836a83cb17b407e80f516cd0486442888d0b66048421d8571012a082433f8348824304842c1417198422e540798d5e814301740148589018200a405f85b700ba16a42d980f1110a22342c18dbf012901f65448a8d0d7e29ca02ec0bf039200a40fa867f021a04240f28b6d0b6616a4121805d042e0d242b8843b0412028410c8ec500f9017612180290b5202fc0fa810d021207942d98b6d0cfe07243148223035a0f5c78384bb0ace017474c846502e232342c683bf0b0626d42b88237087501760f7833300ba179a111c243005216a40fa81090b662db433f8223086a17841ae8348844700a42d480bf03ea043408485b316da19fc0e48e8906820ea42c189b50ae210ec189839113ad0866121884283eb02fc0e48029060a04dc12185b30b6e0de410c81ad000e085c170807c800f0f5c16e84d91e0e186425384b70ace001c15781711bfa088c6ea858d1e1e3cac148400783ea07c47fb81ef207e139c4b9800709163c3c2c64219860a090c1bc80290b6602fc11a812f086a178404a86e104323b6c2c182f1011508d60148305048616cc05f8235042e0b844214235805215fc2c4830504860de42db85b3026e02fc0e48419061e1e9403b8ed9168605641a1823514e90de601485b7026e02fc0e484d50aea0df40d6905312da0de21bec029017e36fc2d9837d086a02542f0437d805202fc7d88dbf0b660fe410b809510850de629284d50b1a159c829436b89e216321aec571041210ea1a4c34919350b862b580958ae2047c1058207087602541708349980e08cc6364323877e0f8411bc2370627356c60e823319ed08b61168b62861f377c32340bf817e0c162d4802885370a6c41042ff91f60b4452442e994fe0b9e002896685ab074c0c842c3823a095a14fcd5f17260e446aa422d9702086c5ba42058b1203120f2c35506ae0c3a05fc0290f76) (ReplayFast.packedGroup 6 0x4e64b3831d1fa61ff43b0905f1241035601480b3128a0bd44a7829b02aa03c406a8a0a81e325ac1848967063a3f4c1718ddc81d30c7c07440b3816600a436380f10cbe0bd409381391ca6091209cc02905ea001405986c7053617fc53a8245000a00a417a8a7301e2113453c80b3156629fc261854514ee0f3c4e8412788f60ff435840f1816600a417a800514ba062414d8155132e23ec3638dff0bfe0db402c8a75041a049c53c80f114e6179453f81b90c460bfc654412780521b1c17a829b02aa180409f8a4114fe06b42d382ff0a7102ce01482f5000a2a0c059815702722654002802905ea05bc53f8a5d149219641b6812713a104e60ab800500520bd40b78a7f02722a0a0b7c02905ea00142268a7914ba062414d815504be124c3688ec31226038c0918a7514e612c47d44157800a00a417a8a830166292430a8a5d0636265c768836d0cb200140b7909a816700a417a800514ba2a0c0ab8a7f0c2205d42268a79098610bc0af865909a606241b6909b0ea6391c3d087f507623bec53b813912320ce421180b3042e3eac7fc4139800a0db43088a5d0cb2426c72387f5063e1a7c09c824482eb196400289971da20db484d831f02df04e43a6415780520bd40028a5d03120a6c0aa861d0da20bc43ea90c304be29cc53a8a7901e223ea085c0291c4a09fc245843102ce187415c40d58bea1b4406a40e78da211342fa8e9501c6055c73a40af80521b4405740e38aba3a52057c02907da1624267844d092617d474a88f91cea15742ac800d0b9a0dd405740d5899e162421480b91cea12ec09580bb0f010336363865f18b6216a052ccaf0b7a32c2051c185212d016632f84db014e041438c8211014a1a045a94055830a3da2014c029021600a45368a1f041a0334554865912d2426c12188b1015a1d4c0d589a70e0a0c7c0c48c1b121a056c1b987191542130c06a81948053033401481e70052033402a89a91506091c4b54055805203345418055154e090c02c8373154617540ad896b116602b4537886910d628840f587190146046407140a382b60cac30f80b3207612841408bda80b300a40668a83048607e44594055805203344b58a6f048622cc02a81f880530bec02c80cd00521aec15480a3134a090c0d582888147016401486bb14d603341548243051202b4051815b0e320714624831f01c71a2c06ac12302f212841a38bd481471aec0b740298052090c0518a291289028e014824300b200bc30880a31236062c07340a38c221c840f4402f92ce17f44d24029848601640ba8373013e00bc260815b14d6028c014812302fa12448138a62805f0164121817506e6027c32980d512ce184401787e31bf63d2449540d580b2090c0ba8373013e056c32981b10c22035401785d51dc21c840be87ed06020c6c41a85e309221e4c0d28dcf13ea12e40d38a0f097e038c1118a148363056c38c818918922874457831f12de02b43458a5502460cac0bc8dcf1cfe2f520bac175035f23d429a894482eb05d445e89671256184418f90631a8206141688e05127505d60c4816f0c220d940ba416f9f1e242a0acc15b11a1016602c82fa82ab208c002885281e72924002893a80b301640798945048622644e48849108e1c5a064c159127501660798243126a055402c8821104624ec49580c90e2e246a02cc0f3048605542c5809f098210bc49a86d70ca6134c06680ad00aa1c540ac8615035625ec106909b0d1605bc3a88e4702460ec439387f5044a3bec34f85790af626742c7899b046a3b0c80884d706fe106c773805882b317dc4c340558dae379c0ad8055024605640d241558b16027c260842f126a194c2698877111a22540c4909b063e083430a874f0ea6391c0b787050e1a1fd41d88efb0d3e22ac2c7837f114211fc0d7887d02aa380c810845e835f21dc36b8de700aa048c1b18fa9114905c60d8899a81e70bec07988bd048621dc0b881af128a24ec18d892b041a0d1c49082cd03e905c643b88bd02e206be0d7891a8273163c2c8884b14ed03ce17d81390d72090c11b8653018e258c30a8175064a03cc0da889921361d3c3a08557110903ce32988f510de083484d80ad0ea2391c39387f5044a3bec34f85790af624142c7890308360d8c2e08b0d1b0e0d1c0794237848605c4063413985f604e406382370a6a23d211bc1710312258c4b781748273090c17d405590aa379c11b80550272022211bc45d0c8e0a3476142358926126480181788167057c24c80b302f108b60ad84a11dc605e2111c41b1f561be210bc2b3057609fc76140e38296038c02d81a681bb2b3c06e821083eb2b7c67241e7800a25aa0f2c995000a246a0d4c4031289069e6c18e6b057505d67a088e082e318740b3832b034a41b415d8281069a42920acc3010d160952079c8d511de22fc47040cd85f603340798dd9051a056430c8f3d0926090c7694159801a003c3f040f385f603cc0ac80f3068e144c3a28243104211c441441598d9a0cbc1218e970b46052c3a28a2f1e7104fe3658dd4827b1d8482f410b82162a02090cd891c59042e0028968820b211438c847b08e503962e785d501c90356091813d0676027a066c0cd12d20334079886510ce245c4d381ab15fd03360668967019a03cc4318861122e26940d58476819b03cc06689450486208441189171236)))) (q (q (ReplayFast.packedGroup 6 0x38e00180e2831f000c07441758212083a0a6c71502e9037e00780de819305340ad80c9005e0b140c7802f01920b140d381c51289069e0d381ab1e4222620c7c9a912363d6c4c7417584c208bc2ee8175005e0b140644175831a08620b1c2c105b6292a0aac15517d609ac5ee415584c609c45f140378a2e00dc103838d1e663cfa0a9cdd1174e05120a5c14b19e2098c66f414b84e209ac66a4137990604dc2d985b5017e16240608bbf19061a0c6438878826f090c0598c82824729cc002895681c70d2c1a380e302c6327a074c1e3193d038e1a38f0081b303640718d0f04da3522071c0d904e6099469340d998be311c1338c4c81430284615409b813631d2050cc33043e2ec204dcca5043e2f1203dc07b04d209bc63e821d19a901ee385821d187a098c61d401f9c2e2bdc570826515e5006e57c8af504ca2b8a006c29b00f6026c0d08847001e13fc27d81cb003e003400d84ef039a0d1c0ee884104923de4419409b817e01ee41c81cb039a03640e38003014201ec04d833f18f208742da901a8143003c0e684ff09f6071c00f800d0036072427780a10d4e077441e829d0545036641c834b038e07340018c9f1a3e098c2d840a1839607340e48d1519ae32dc1148830813701ec41c81c705d61a9a03dc8390396071c0e68cd718da098c671406580063c02014c0031aa50086518801d800a24ca00bc1751265003e411809b0052003c2668155072a21ac308801710921c8441a400f82aa00a4071801d0736003a00ec01709f213b42c68d2310ce208c42c857b016a1824602400f8296003c1aa801d004202f40a989f8804300a40a5835306ae132c0f5401781c6218c01484fd086614042768065099a005c0d9865f0936115c09b8512802f019410b83ed04863a9c0dd800f0042007427a84ed002e25fc41a8b3903e6076446c81f900aa01d42ed8a4f0aee0b6c328406590ce052c007835709f200841aa801d09da005c335809b0fb201ec06c880b1d4e21642c680b10af621244bf80648137038c4314065948e2f62014c155104603a401480bf000500a6074886701c6218c177809f09fa13b4301800f004200a402a81491076076c73b812d1bda30d404d87e9044219ba014c02901d2038c43182ef09fa13b430186cf1aed00a6074886701c6218c04f848105de13b4007806510d6028409181d9005103a607188631046001407481b503de2cfc074c1e9036a003c00e8155031e02f441180e9101602b436a8bfc83df149c41341b5836a07a60aa81bb9e46144a0dac8230366027c12183ed0efa038c431884903121cbc09c41b385da038e07187df036607bc0da8815000a20320dac1b3036a200c0028804836b06d40d981bb103d06ce0a5835706aa06cc2258fef0b5e10220d9c4f9003a085400780bd03de13b40fa821703b207a402a85770d4620bc60a83a10365085e2db85a9100107d600e800f017a13b40fa81d90b5207e61a381e883eb003c00e80bd09da20040ec83470b6e07a20f7c49302960d4c00b836f16723bfc7fd8de683d7106c1f341e989f2007410a88d880b3417c73c805883cf29d4002895a839f18cc608802e838b3c844b541b385b20b0445b41b182be1a6415941ad997e35141018b8a831b063451d82c114a9069e2ca89a8833b033408d80ca8233046418d831f13e90656248901e831b0b6c827418b800635b20c2c1f103de13cc009825a82eb000c00a40c7818e11c424f88bc818f031c48d416f84b636820abc6cf055904fe01e803b019904de0a58b17033a04da09cc0750005049e46682fe8217026416a40ed81da0a1a07dc0551c7103c602a86e4816f0b4405b40d185be034203ac05500e903a602a818c81cf141c7e840e3800a208a06ec6170619035602a8bb8819f015414a40cd80aa0a62065c055052502fe02a82fc8167015417b40af87c2073a052c0550195028e1018806805300a47e6408b800a03ea02cc2cf0549000e35c800280ab00a417a80b3015e256c02a808b00b225144a7891b060e1b1c32f836d019a049c106858f0b46257c067824103661cb472986e707ee255a02cc02905ea091401482f500aa0db46ff80f3016624840f086c70c462514106808b1566259c057895b0a8a36744af805912ae10342a480a4811702cc01488bd05ea253c50580b30052015417a894506da08344a788bd1bfe03cc16486c71242188c0f0805919510156059802905ea253c02a891b01aa02cc014808b089a258402a894505ea253c4b58309015e256c36880a31242038c0798337058e255c7d18d3c811700a402a82f5132d01560598029015e256c02a8877016203044a282f5129e25ac184836d011608340ad80bf066a03745ea40bf811600a417a80b3129e25144b583090272028e30e825e80ab00a4059896b015e256c4a282f5129e0a6c0aa836d0116056c6ce87fb12ae259c18e8611017e0d9402a895e811700a4059894505ea0db4106894f12d60c2445e80f11242022c07983350aae078439f87431c8e1cac07480a30479022e0598029117a0bd44a7892105be1b444a2836d041a02bc4ad827d02160bc44b089571f460d6c0348b8919ce022c10840af80520bd414d80af0d8e17fa06ac967063a149a057c029016625144b582f5129e0c2406a8ed1015e04e206ac02905ea02cc4a7894512d60c2406a88bd01ce) (q (ReplayFast.packedGroup 6 0xdc444f40d381a625746a1820b1af9004e56880d51fc63f8427385050a523fe40098ce30aea070c6998d351a5a32ec6988d2f1a72158c2988351078a0e3406b835f18960a0c159884d1a11035e3b2876d0f561f043dc857d0ba2152a01acd35043e2f9a009cfe309ce3fe42948fe1002600d46558d010402045a01ac0351986333406b8cce806b08044f289b504520322009c5751a9a357c6ab8cc91ad6359c67d82a104520f144da8a1d19f615d46ab821f17ea158c1728013179e345c29b8c57006a10f43b480c101ca2382009c9f10026237206bc6310462287206acb87172a15d41d48b97171e2e045cc81b5043e08c45088b630c6236a45cd40c99aa2032469640d398062fa41008bcc81a334d41008cca804711bc23584370045014e6b38053172d019629290b680733e7c0d2816503ed00ce451857b113d007605385731b62084200ac0151286007200bc039008205e200ac017004200740758033144e00544f68c1502b628ac38c89eb02720194683401580421ae43678014802f00840198157002d007600e8a7d01fe24c200ac015126503263188d4c8037018c00d40a185ae028203dc02d00f502ee00780be81230244299816d01a223f2030c5b511b1008e0308022815b00045a0821d15f501f60028fd900fa24ba050c005057e24f204fc5cb0cd10276157818480630e34018850b078e104204dc6cb03dd01d62da85b31db500ce02a80750041002e21485750136002c2f3867f0065002e00585750852023c83e409b8aea002c21481c702ca058406f81f9011f0934088400b8016023c1ee83e30b02149425380db0852075c66d8fe300aa011c04e403d800a2a02005c03d0016336c047c4290aea04041f4403d81b6034c06b8429038e008c0fc808f008e012c01e809b076e0fa47d88055013b16a412185b30b6a027466e86ae813b0ea4001809d000a04944aa8959125216446ba409d87520274493894b1292254c2c88baa813b35741d98a73071a3592047c1c7004607e4047409b896e129c021808f80960f9a044c003169901ee2858391014501ae0018d3a809312d425784bb0132370c73f817880773274011401f928a092449d401b835a07fc1058cd28033296c294906e80270acc1f782831bc1003e007834d03420d1c121806b00f6004c159903b0c66031c0e8815f0e923c6415b802f039e3f7c16d8c8b05623212009c243001e031c035824321820d1c00781a10c660744009802f05b61f3c642401380261a0c007806b003e43041a3801b00320844047401b8926004c342867b0d06068400782430c66074403d806b003e43041a380890012064400d803b0092060423a84bd014e023e3e785da803706840509011014e006a044c4930be6090c02a81491d863cf4769401380f601ac12190c1068e003c02a800d069a068413a808f0c8e054c24c8013007607ac0a440138026002c044408f869a06840a6839c80f7090c007805500f60b0c12b808f0026002c0ef80c680f7026c2e384f700d6090c00f8347001e0d340d08055013a06c43a4821300f616cc017863303a20b6c643409d8486003c063409b84860d1c007805504ba2d9412c800b023a031c0d88179032a05f203dc5770c66031c16d8749005d01ae00f805503ae36dc31f806a803f090c007801f008200e40bc80c6803f093c0e98055068e003c00f80c702be174a00fc055001a074c1278023013a003c08580c501aa075486081a104ae18cc06381d1003e006c7d7848d03d63b940648ffb0301006e13a801b0cf612f2007c055001a003c0628347013601ec78f81dc80f7003c4638055001a03141a3809b044607540d08219040a01ec351842701aa00240228039045a3d5c0d781830346069425c846907ca05dc2de809f18f606cc6d98129041a0b0446d409b8176078a007c34715be01541a3821900d6068400786830136052c6348c7504ce31aa04dc055068e08641a6806b0342003c341839d015a036407b8c7f177a18bc04d820d0d060d3412185890b6621cc3238a1681ef086c0aa40d997ba086c63b40ad80aa0d1c10c806b0342003c34180ad0bba0bac1218589026e21d40aa40ad80aa0d1c10c806b0342003c341826304ce328c5e282eb0137090c2c48874801f01541a3821900d6068441b857704c6099c04d8055068e086403588370bb615dc14e81a101423e5c00680d905d603dc0a28149048607d400780ad20760b6c52240f7868e01540068445001e090c0d740d980aa0d1c7cb864f043220dc2bb8263032e003419e8bbb18e231cc06c8439088a1ea4007876b0282092c01d8b7101ee05cc0de40d9868e3e5c02a8219001a05140a48243001e00ec056903b084e06ca050c2750d0620dc2bb807b04ca0282035c1a100aa15d41458bb51f6236e403584510e1e036404f821f16d204b41b040ad924200ec4e38885031202b4621813b10aa027c39789e48447074c0208ee31e3e050404c89a284333e5c351825682b3000c6b9400f801e056210bc00f04ed083e007841c83f3003c47541f5801e18b20f7c00f05f107ae00790c282ff003c0bf41e9801e42120b4c00f02d1078e0078eb283bb003c2b741db801e1d120e6c00f0fc107160078e108377003c7204023801e008a0dac371172506ce5b88c6103fe31aa0d5c8f7216d069e0d382070785069e63282011905) (ReplayFast.packedGroup 6 0x3c2ef410b801e127207fc00f030d01ce007807281fb003c33a40fb801e182a07cc00f0b0d018600780608113003c04440f7801e0492074c00f01d103d600781a681e3003c2c140ed801e0dea014c00f00510396007900881c7003c46740df801e165a06ec00f02fd036e007904681b3003c22940d7801e2bf206ac00f17e9034e0078bf081a3003c6ae40cd801e33da065c00f183d03160078d62816b003c5fc40a9801e35d2051c00f193d027e0078c9a8117003c6494087801e2362042c00f169d01ee0078c5c80ef003c684406f801e2ca202fc00f1729016e0078cc680af003c65d4053801e33ea027c00f1a5901360078bfc8073003c6684031801e34ea017c00f1739004e00782b4800f004c0018007005e00c4007819e806f003c460403195a200be007804d000f004c3dd800f000600dc5a68b4f000e09840178039021239fc12683e3006202646c281ed029e171404f8f6c806f000c00987bb001e00bc1df8007007209341f083db193e3574058806b006e16cc0c5404b801e236407581090202177c22983931f6d005e7688017123100c61228589001e004c0ae402d801e1f6a015c00f0f76061a013c08b20fe29fa005c0cd048a003c005802d00962e5c0138d590056015c6b0838f1fe60ea401881010a222fda018c00f005a00ac7ee8d6f03e613c4013804b00ae3fcc1d48d67172e35646b0838f01d6308c03b83f1006228345fb82331e8a33f2015c00f00f6003c0258b97004e35646b0838f005a016c611805f01d6090c06586b90b7616b46b383a91ade1f0c1f8803113aa28345388209041608ec0624027801e012c5cb802d001603ac01380531ace15d4080810d1932308c6b0802b04121434027839300de1bc43d3854f0a5a203c0f94027801e015c01380531acd015e007807a804f003c0168027184615d479788d8804f003c0258b971ac20e4c5fb8027005a03ac027857519322364104850d1a8e01bc6b786f10a5e42a2025c00f005a015c08481f31b8e139c7f1821311b100b6007800b199600b45cb804b1ab22e346b381090206043c2ba8c231ac2326446c81fd014e032c2d68d6f080a0fc411c89b28097003c665802d172e002c0298d6704860424081810f17ee308c6b083c70336001406889ce805b003c042800f005a012c0298d670726358403dc5bf02b100b6007802d005635642ba8c988097003c02880eb00de1bc43d380531ace01ec05480a3016a356464c8509009635c41428d1880a7003c2dd81588017003c0058c9900a62e5c01584291ac205641df80eb019a021c5fb88d90b76359c1c982090a1a028c4e88ccb000a3cbc0768c22810f003c0298b97001632642148d6102b216b408085bb1ade0d8c6118d6707e208244ef4053801e002c64c8159002604242dd8d670d3a081c043400b801e002c1df80eb01aa2e5c2ba8d5920fa264c0698d6702d6014c74040d58aea05d2069c997019b004c065c00f02b103262d485b50d5d02c60078d648067003c8048f7301d1006e4bb8ed8801300243234003801e000a004c5bb001e00244c9801b1ba2037430e80fb0161006e00780091326006c02080c90196003c019801b0162432c0a340cb801e032c0668ba70c2e19ca066c00f006640cc00d40c9801e006c01986e92065002600780090b76063a004c51f03b200242dd8211018f003c00188c0817f3c644cb405580aa2ddc05f85a116e502fe1048d7e80c7018c51289b9059e28ca059c4671e35012615e86c70d11003e05f800f0165005e00b80491e3e268a02acb77040e0152062c2270ebe0d1205ac0510e36429a058c03302de0052050c675175200d601a8ce2811b123c3229025038901ce3318d6e80c702840b189d3058a26fa02ac20104162dba021c3910f6a1ee43b386ef119202c404640018aea018c0398283051e11ac23080bb07560934230806300e60a3c14180bb08da192c02a8043016a031410f8b3b16922cac59e8001079a18c46df89dd04022c2a062c06300aa2d0205dc51f01e102d6031805501762b32039c07308c211ac05a4073826201cc05dc04308d611844c98279075501ce230846b00e602d61d385bd075501ce126806300aa010c25984a30d1e01cc0e08431152225942bd8b4080e710c40e08a91016a2b32031c46b08c23f8471583aa808710942358461074e3f941d240398026000c003824d030d00ce00d819d0236368400a402f8f7600bc05d8013049a001a017c0bb018a0184071834e8037033415380148027090c00d88c70036093c0199041012e08b4855802f01820ed4009834d0b7e3eac37c86a480670d341a580130d9e16d42af8715034a3e7c0ad8119035d00be00d801306960d342da85ad0b7616fc36b85cd0306231c33a855f0c16161c229819901ea00bc00b80d303ba081c1a4887a805f031c63d8f9f115e0b3c44a401b80260d2c1a685b50b5a16ec2df806100362b7c319401b919e021c1bd82070b0636543718c9b180e32440fd83f100e5004e1a5834d04861b3c2da85ad0b7616fc36a86d70aea004c03183a915a200cc017801b008e05e40c9401b83b2139c690857500361be401c8714805f071c0218da91b76077438a80c9005d00ce0e380330086034e6dd81dd0c6500ce6908ebb1369006e1f480630752006c06980fd01aa00cc1c9838f1801035603183c901f2))) (q (q (ReplayFast.packedGroup 6 0x44c9802c804b008c0008025005b003c08685bf009e0302012c023004a16ec09240238046009401685bf002d00be0698221011500b601180250002003c2dd8016804b000401240238002008c012c5b7005d008e0008025001e16bc2df800b007e008c0018041005a034408c804d007202a402180e6804b002c01f80230002147c03081d901d6009402385bd0b76000c068804d027600e403d839900a21dbc378806c808b034c10f80cc807f00fc6df800b0046011428f803500a6082c098405380a6087c06a404b8b7e031a022c023007e36fc02281310142082c57785bf023101160008aef001d00fe0008aef0b6e003a017c5b3001d008e01180010b7616fc0074023800600ba000c023000215d4001803f008a005471380e4807f04c42ba8023000603a42dd80f0807b02d4110809e804701642db85b5000216cc01f8023007a3c0c03740238b6e16cc2da804b0006046404280b1005e0e4c09180b30912008c1d6405980b216dc2d98c8c80b302bc1c18381073e16d40f9804a80af0384002895e809f10940348122809704c4020c003023200bc1018038807b03bc391402d871601a40008dbc804300b448140158042005201dc15b003d005601d80150236056c25040158262005401d803d0082012c0ad811a809702040bd81230926019c06e85490b76017a01ec03b0236018c0ad80bd0022025c00f403b8272008609881090b7e16ec010402d82e200b2010c00f0aea03c200fc77b0075003e1d4800f024500560898098801b00840a3801f0096062402781410122018c1808073001a367402c814901ba022405b873f1c8e0054817803c802b1b1c035400d82620054006818d0492015c04e807680b31574365851d0c32123c85c81370bf20234278820e803f04d4027801f060204c4163800500c6051c4958d9d041a07840018345117a1d640a887290e7a08fc05b82ab0b1e037430789f70aba1b2c24790b90cce023200fc04f002a003406e8301000a24ac00f800300b204c2027c05d000a018c04d80dd026a013c4a2405d826a018c04d80dd0c26012c03f81ef0d721b1c01e84c903c636740a48127090e398c0a3805d02421f942e7811f002901fe031842b0ab601fc0f1409b801a14742fc809a80e304240434007800e01c2013c007004d0266003889c8123001c5244089800e0242039c0070371018600382448097001c4a74033800e1b6200ec007066900260038336800315d400080090132011405e801d0b76002408480f102610076004804b0249002602580330002154c21285bf002e001c06f84af096a12a42b486fb001204bc00e803680970f842c085b50aea3b640374033800e0a6c00084bb0066148c2c081bb019100ce00084bb095e12d425480330aa616fc2d7801d010e14ac10b4033809616b42ba80030065012e0038001097627dc03083d90d260efc2ba824501f201cc08080d902620374001800b002615842dd80fb0a8e012c2c987ad0f05018600084af01b5005e00180e88003001c00084290489000600080170aea01842da85bb01c63b6410884f1026200440f980f4802f005c2ba80010262028c052800301d202241e840a3802a074400180a2802f15d4000812b0b6a005c037c00301fd005e00087bb025500061ef804507b20f840008017017215d425684b31b3e01bc2dd80ad80060392037c00701f20424087813100aa03ec1c98123016601bc2348491022901be0e4903f02d21972011c4790cb9005e00383df002d0006003824500de000423783d307be118c2f38022800310c400086fa8047001c1ef83e1017212ac235846d08de011405681330212072c01180bf0dc101be1e983df097a029400a85690262074406b4069800603da031c007053500c600381e4805b001c53a4021800e00b40a38123214204c40108005006218a42428549061603cc1818e91027a1f72010c00702624284091829b0006008406e81450d9623ec0dc80688043001c00190a1149204c409184850a92184c74882cf0fa2008447d806f02a2390c768859901c100860038147005a000c01e894f0992195409184852142292409885491d221f4c6f982cf018629e430986710b9e00846da84cb1b36079a010c007214200b401e8131028e048c010800d00c6000c06e85490bae09ec4a74135800e03ca093c007024d037600382e881b712a425a801c809f0c0c165804e805b001c091802d0d8e0a6c06e80db029a04d4068414d800e0a6c06e802d03ce1b1c002896106b6034600180d081c3001c070894a8293001c47d4147800e06a2018c00505ce00c42cf800702621b2c14d892b000605240f88147127500c600382e70d96330414d8003028a0a5c018406980d200e47fb802e8297001c1b64149801a0cc40ed4123800e048a0a3c1e1007105160e6800c8283001c503403d800e00f44a8413b81a200bc1c780b08273001c768400d801a04e4365861903d2193209cc0070272124c3658997203a06dc0354139800e124c24586cb002a0514188800300f504de28e859f0b360712098c0070d3904b600381e6825316fc08b40d981b203e41f88072824b000c46380e4823b001c293411b800e2462049c007132d00262fd8008801f003c0494049801e012201ac00f0069028600780a080d7003c0354119801e062a08bc00f045502b600780ac821f) (ReplayFast.packedGroup 4 0x54001c009002200140038093000606fc15e80490032004a004c011001a001c0044011801a0042002c00d000a004600080031fee01cc01c4005801a001c0028009801201f40144005800a003409880070002000c0088ff70126072c01c814502960ca40f0809501b900460008003021200dc12680fe801b00340af80110c3a01d42498e070356049400b4011800e0374001811d0061003604980078022006c00385b5001a01ba00dc0070b6e00346d28b6d00460442003c00d0262006c00e85ad0b7616fc425801f000e03b402a800b020600f4085802587e2015a003c01b003e00742dd800d0262001c02a401f81561b8200ec01b020a1c6456f81670039006e00680ad001a01c408781310b7603ec10580fc801b0034008c007000100360068fe10001003600681030001003600685b7011d003600684e900210036006852900233f8c000400d801a071c067801f03b2147c008801a803f04fc000401b8ef6007c01d846908f6059c325801b011200d2008c575002100362ba8db900ca0a0c0238a5b03b202ec2748027001a004600882150002002c025807900a6011408b838d024500363bd8a5b008e15d40e3801f007611a423d8167028606ac0068e1300660092013c1070206003a012c02700d5008e08485b5000600aa000c0250046)) (q (ReplayFast.packedGroup 2 0x10140068dbf000a16d4004907d0106048c0a580110196031411c805a802304b42068056801b001400185b5001216fc2dd800701da038c00080930106048c1c6802f0015002600280030b7616d42ba80870012040c79780550261002600185ad0b7e16d40028575010e029c202810b01da002c012803c800b) (ReplayFast.packedGroup 1 0xc2000400280030b6a16ec2df8009001e04a483e80070016014c02283c5071a048c04180208003001c04980030b5a16fc05380010206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25793 : (runProg 6 (evenMask 217) (s25793,get4 s25793 0) p25793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h48 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s25793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R (R Z5541 u87 87) u93 93),Z998,Z998⟩,⟨Z2043,Z7017,Z2043,Z2043⟩,Z2991⟩,⟨⟨Z182,(R Z4790 u84 84),Z182,Z182⟩,⟨Z1340,(R (R Z5781 u48 48) u112 112),Z1340,Z1340⟩,⟨(R u43 Z2245 43),Z7443,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3200⟩,⟨⟨(R u88 Z382 88),(R (R Z5024 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1572,Z6322,Z1572,Z1572⟩,⟨(R u113 Z2520 113),(R Z7603 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3452⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5242 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),(R Z6809 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2763 120),Z7831,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2082,(R Z7140 u30 30),Z2082,Z2082⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z4871 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1365,(R (R Z5855 u48 48) u112 112),Z1365,Z1365⟩,⟨(R u109 Z2313 109),Z7464,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3238⟩,⟨⟨Z455,(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),Z455,Z455⟩,⟨Z1588,Z6434,Z1588,Z1588⟩,⟨(R u113 Z2553 113),Z7723,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R Z773 u80 80),Z5300,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1876,Z6863,Z1876,Z1876⟩,(R u120 Z2819 120),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4494 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),(R Z5653 u93 93),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2177,Z7225,Z2177,Z2177⟩,Z3078⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4921 u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1415,Z6014,Z1415,Z1415⟩,⟨(R u45 Z2335 45),(R Z7526 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3277⟩,⟨⟨(R Z506 u78 78),(R (R Z5138 u78 78) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u16 Z1635 16),(R Z6586 u30 30),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2617 113),(R Z7747 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5358 u48 48) u84 84) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,(R Z6937 u30 30),Z1950,Z1950⟩,(R u120 Z2887 120),Z3816⟩⟩,⟨⟨⟨Z139,(R (R Z4698 u48 48) u112 112),Z139,Z139⟩,⟨Z1307,(R Z5716 u93 93),Z1307,Z1307⟩,⟨(R u107 Z2226 107),Z7398,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4974 u48 48) u87 87) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1431,Z6174,Z1431,Z1431⟩,⟨(R u49 Z2495 49),Z7587,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3322⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1756,Z6670,Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R Z7783 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩,⟨⟨Z941,(R (R (R Z5403 u48 48) u84 84) u112 112),Z941,Z941⟩,⟨Z1988,Z6988,Z1988,Z1988⟩,Z2968,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5549 u87 87),Z1005,Z1005⟩,⟨Z2048,(R Z7086 u30 30),Z2048,Z2048⟩,Z2996⟩,⟨⟨(R Z190 u84 84),(R Z4818 u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1350,(R (R Z5808 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u107 Z2270 107),(R Z7449 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3206⟩,⟨⟨(R u88 Z391 88),Z5044,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1576,Z6350,Z1576,Z1576⟩,⟨(R u49 Z2524 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u45 Z628 45),Z5257,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1833,(R Z6841 u92 92),Z1833,Z1833⟩,(R u120 Z2774 120),Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4234 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1159,Z5595,Z1159,Z1159⟩,⟨(R u120 Z2091 120),Z7150,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3052⟩,⟨⟨Z244,Z4882,Z244,Z244⟩,⟨Z1383,(R (R Z5868 u48 48) u112 112),Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z7491 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3250⟩,⟨⟨Z475,(R (R Z5106 u78 78) u87 87),Z475,Z475⟩,⟨Z1592,(R (R Z6533 u30 30) u92 92),Z1592,Z1592⟩,⟨(R u113 Z2557 113),Z7729,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3536⟩,⟨⟨(R u16 Z778 16),(R (R Z5306 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1886,Z6873,Z1886,Z1886⟩,(R u120 (R u88 Z2870 88) 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1255,(R (R Z5667 u48 48) u112 112),Z1255,Z1255⟩,⟨Z2202,Z7246,Z2202,Z2202⟩,(R Z3101 u92 92)⟩,⟨⟨Z308,(R (R Z4938 u84 84) u87 87),Z308,Z308⟩,⟨Z1419,Z6050,Z1419,Z1419⟩,⟨(R u45 Z2339 45),(R Z7534 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3294⟩,⟨⟨(R Z510 u78 78),(R Z5148 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1655,(R Z6594 u30 30),Z1655,Z1655⟩,⟨Z2648,(R Z7764 u92 92),Z2648,Z2648⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5370 u84 84) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1959,(R Z6949 u92 92),Z1959,Z1959⟩,(R u113 Z2934 113),Z3830⟩⟩,⟨⟨⟨Z161,(R (R Z4706 u48 48) u112 112),Z161,Z161⟩,⟨Z1315,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z7412,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3153 u93 93)⟩,⟨⟨(R Z352 u87 87),Z4988,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1436,Z6204,Z1436,Z1436⟩,⟨(R u113 Z2507 113),(R Z7591 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5185 u48 48) u78 78) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1773,Z6742,Z1773,Z1773⟩,⟨(R u113 Z2713 113),(R Z7788 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩,⟨⟨Z959,(R (R (R Z5411 u48 48) u84 84) u112 112),Z959,Z959⟩,⟨Z1992,(R Z6997 u92 92),Z1992,Z1992⟩,Z2975,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4066 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5556 u87 87),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R Z2072 u56 56),(R Z7118 u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z195 1),(R (R Z4833 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1354 u92 92),(R (R Z5823 u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7453 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3210⟩,⟨⟨(R Z401 u80 80),(R (R Z5059 u78 78) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1580,(R Z6410 u92 92),Z1580,Z1580⟩,⟨(R u49 Z2529 49),(R Z7695 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5265 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,(R Z6849 u30 30),Z1853,Z1853⟩,Z2807,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4378 u87 87) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1163,(R (R Z5612 u48 48) u112 112),Z1163,Z1163⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7193 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3067⟩,⟨⟨(R u22 Z263 22),(R (R Z4896 u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1404,Z5972,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z7496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3260⟩,⟨⟨Z483,(R Z5117 u78 78),Z483,Z483⟩,⟨Z1617,(R Z6540 u92 92),Z1617,Z1617⟩,⟨(R u49 Z2579 49),(R (R Z7735 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3559⟩,⟨⟨(R u16 Z783 16),(R (R Z5331 u84 84) u87 87),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1890,Z6902,Z1890,Z1890⟩,(R u120 Z2877 120),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4571 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1279,(R (R Z5682 u48 48) u112 112),Z1279,Z1279⟩,⟨Z2206,(R Z7256 u92 92),Z2206,Z2206⟩,Z3105⟩,⟨⟨Z323,(R Z4945 u84 84),Z323,Z323⟩,⟨Z1423,Z6070,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7538 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u43 Z522 43),(R Z5155 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6616,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2653 u56 56),(R Z7774 u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3594⟩,⟨⟨(R u22 Z894 22),(R (R (R Z5377 u48 48) u84 84) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1975,(R Z6961 u92 92),Z1975,Z1975⟩,Z2947,Z3858⟩⟩,⟨⟨⟨Z165,Z4748,Z165,Z165⟩,⟨Z1322,Z5754,Z1322,Z1322⟩,⟨(R u107 Z2235 107),Z7416,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3181 u30 30)⟩,⟨⟨Z357,Z4999,Z357,Z357⟩,⟨(R Z1489 u30 30),Z6298,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2511 113),(R Z7595 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨Z579,(R (R (R Z5203 u48 48) u84 84) u112 112),Z579,Z579⟩,⟨Z1779,Z6780,Z1779,Z1779⟩,⟨(R u113 Z2720 113),(R Z7792 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3652⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5521 u87 87) u93 93),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2006,(R Z7002 u30 30),Z2006,Z2006⟩,Z2983,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4102 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5567 u48 48) u87 87) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2076,(R Z7132 u92 92),Z2076,Z2076⟩,(R u107 Z3031 107)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u92 92),(R (R Z5844 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2307 45),(R Z7457 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3234⟩,⟨⟨(R u65 Z437 65),(R Z5063 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1584,Z6418,Z1584,Z1584⟩,⟨(R u113 Z2549 113),(R Z7701 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R u16 Z732 16),(R (R Z5280 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1861,(R Z6853 u30 30),Z1861,Z1861⟩,(R Z2812 u56 56),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4450 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z5638 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2155,(R Z7206 u30 30),Z2155,Z2155⟩,Z3074⟩,⟨⟨Z277,(R Z4911 u78 78),Z277,Z277⟩,⟨(R Z1410 u92 92),Z6000,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2326 109),Z7514,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3264⟩,⟨⟨Z499,(R Z5128 u78 78),Z499,Z499⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6572 u30 30),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2602 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3569⟩,⟨⟨(R u16 Z791 16),(R Z5342 u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u109 Z1925 109),Z6915,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2883 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4632 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1302 u93 93),(R (R Z5701 u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2216 43),(R Z7261 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z333,(R Z4966 u87 87),Z333,Z333⟩,⟨Z1427,Z6082,Z1427,Z1427⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7580,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u107 Z542 107),(R Z5164 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1731,Z6638,Z1731,Z1731⟩,⟨(R u120 Z2665 120),(R Z7778 u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3614⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5387 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1982,Z6967,Z1982,Z1982⟩,Z2960,Z3862⟩⟩,⟨⟨⟨Z174,(R Z4765 u78 78),Z174,Z174⟩,⟨(R Z1330 u30 30),(R (R Z5774 u48 48) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2239 107),(R Z7435 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3189⟩,⟨⟨Z366,Z5015,Z366,Z366⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6312 u92 92),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7599 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3412⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5225 u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1784,(R Z6796 u92 92),Z1784,Z1784⟩,⟨Z2734,Z7818,Z2734,Z2734⟩,Z3672⟩,⟨⟨Z991,(R Z5531 u87 87),Z991,Z991⟩,⟨Z2021,(R Z7006 u30 30),Z2021,Z2021⟩,Z2987,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3980 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,(R Z5542 u87 87),Z999,Z999⟩,⟨Z2044,Z7027,Z2044,Z2044⟩,Z2993⟩,⟨⟨Z185,(R Z4792 u84 84),Z185,Z185⟩,⟨Z1341,(R (R Z5782 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u43 Z2246 43),(R (R Z7444 u30 30) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3202⟩,⟨⟨(R u88 Z385 88),(R (R Z5031 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1573,Z6326,Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R Z7604 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5247 u93 93),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1819 107),Z6812,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2768,Z7847,Z2768,Z2768⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),(R Z5587 u93 93),(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨(R u120 Z2085 120),(R Z7141 u30 30),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z233 65),Z4874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,(R (R Z5856 u48 48) u112 112),Z1371,Z1371⟩,⟨(R u109 Z2314 109),Z7466,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3239⟩,⟨⟨Z459,(R (R Z5085 u78 78) u84 84),Z459,Z459⟩,⟨Z1589,Z6438,Z1589,Z1589⟩,⟨(R u113 Z2554 113),Z7725,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩,⟨⟨(R Z774 u80 80),Z5301,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1879,Z6869,Z1879,Z1879⟩,(R u120 Z2821 120),Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4496 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2178,(R Z7238 u92 92),Z2178,Z2178⟩,Z3092⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4926 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1416,Z6026,Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z7531 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R Z507 u78 78),(R (R Z5140 u78 78) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u16 Z1644 16),(R Z6588 u30 30),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2626,(R Z7750 u92 92),Z2626,Z2626⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5360 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1953,Z6938,Z1953,Z1953⟩,(R u49 Z2902 49),Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4700 u48 48) u112 112),Z141,Z141⟩,⟨Z1309,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1309,Z1309⟩,⟨(R u107 Z2227 107),(R Z7401 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z349 u87 87),(R Z4976 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1432,Z6176,Z1432,Z1432⟩,⟨(R u49 Z2496 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3324⟩,⟨⟨(R u107 Z554 107),(R Z5180 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1768,(R Z6722 u30 30),Z1768,Z1768⟩,⟨(R u49 Z2688 49),(R Z7784 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3620⟩,⟨⟨Z954,(R Z5405 u84 84),Z954,Z954⟩,⟨Z1989,Z6990,Z1989,Z1989⟩,Z2970,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4032 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R Z5550 u87 87),Z1009,Z1009⟩,⟨Z2049,Z7092,Z2049,Z2049⟩,Z2997⟩,⟨⟨(R Z191 u84 84),(R Z4819 u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1351,(R (R Z5809 u48 48) u112 112),Z1351,Z1351⟩,⟨(R u107 Z2271 107),(R Z7450 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3207⟩,⟨⟨Z392,(R (R Z5048 u48 48) u112 112),Z392,Z392⟩,⟨Z1577,(R Z6366 u30 30),Z1577,Z1577⟩,⟨(R u49 Z2525 49),(R Z7689 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨(R u45 Z634 45),(R Z5258 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,(R Z6842 u92 92),Z1837,Z1837⟩,Z2777,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4236 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1160,Z1160⟩,⟨(R u120 Z2094 120),Z7189,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3056⟩,⟨⟨Z247,(R (R Z4884 u48 48) u112 112),Z247,Z247⟩,⟨Z1385,Z5903,Z1385,Z1385⟩,⟨(R u109 Z2318 109),(R Z7492 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3252⟩,⟨⟨Z476,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),Z476,Z476⟩,⟨Z1604,(R (R Z6534 u30 30) u92 92),Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z7732,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3540⟩,⟨⟨(R u16 Z779 16),Z5310,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1887,Z6882,Z1887,Z1887⟩,(R u120 (R u88 Z2873 88) 120),Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4544 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1275,Z5669,Z1275,Z1275⟩,⟨Z2203,(R (R Z7248 u30 30) u92 92),Z2203,Z2203⟩,(R Z3102 u92 92)⟩,⟨⟨Z309,(R Z4939 u84 84),Z309,Z309⟩,⟨Z1420,(R Z6064 u92 92),Z1420,Z1420⟩,⟨(R u109 Z2360 109),(R Z7535 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z511 u78 78),(R Z5150 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u88 Z1660 88),(R Z6595 u30 30),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R Z2649 u56 56),(R Z7768 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5372 u84 84) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1961,(R Z6950 u30 30),Z1961,Z1961⟩,(R u113 Z2937 113),Z3842⟩⟩,⟨⟨⟨Z162,(R (R Z4708 u48 48) u112 112),Z162,Z162⟩,⟨Z1316,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R Z7413 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158⟩,⟨⟨Z353,(R Z4991 u93 93),Z353,Z353⟩,⟨Z1477,Z6206,Z1477,Z1477⟩,⟨(R u113 Z2508 113),(R Z7592 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨Z565,(R (R (R Z5186 u48 48) u78 78) u112 112),Z565,Z565⟩,⟨Z1774,(R Z6755 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2714 113),(R Z7789 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3637⟩,⟨⟨Z960,(R Z5509 u87 87),Z960,Z960⟩,⟨Z1993,(R Z6999 u92 92),Z1993,Z1993⟩,Z2976,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5558 u87 87),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R (R Z2073 u48 48) u56 56),(R Z7119 u30 30),(R (R Z2073 u48 48) u56 56),(R (R Z2073 u48 48) u56 56)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u1 Z200 1),(R Z4838 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1355 u92 92),(R (R Z5829 u48 48) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2278 107),(R Z7454 u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3211⟩,⟨⟨(R u1 Z414 1),(R Z5060 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1581,(R Z6414 u30 30),Z1581,Z1581⟩,⟨(R u49 Z2530 49),(R Z7696 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R u16 Z682 16),(R Z5267 u93 93),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1856,(R Z6850 u30 30),Z1856,Z1856⟩,(R Z2808 u56 56),Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1164,Z5614,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7198,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3068⟩,⟨⟨(R u22 Z264 22),(R (R Z4897 u48 48) u112 112),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1407 u92 92),Z5976,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2323 109),Z7500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3261⟩,⟨⟨Z485,(R (R (R Z5122 u48 48) u78 78) u112 112),Z485,Z485⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6542 u92 92),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2588 49),(R (R Z7736 u30 30) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3563⟩,⟨⟨(R u16 Z785 16),(R (R Z5333 u84 84) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u45 Z1892 45),Z6906,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 (R u88 Z2879 88) 120),Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4572 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1283,(R (R Z5693 u48 48) u112 112),Z1283,Z1283⟩,⟨(R u43 Z2210 43),(R Z7257 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z328,(R Z4946 u84 84),Z328,Z328⟩,⟨Z1424,Z6072,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7552,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3303⟩,⟨⟨(R u43 Z528 43),(R Z5156 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6628,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u56 56),(R Z7775 u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3595⟩,⟨⟨Z907,(R Z5379 u84 84),Z907,Z907⟩,⟨Z1976,(R Z6962 u30 30),Z1976,Z1976⟩,Z2949,Z3859⟩⟩,⟨⟨⟨Z166,(R (R Z4754 u78 78) u87 87),Z166,Z166⟩,⟨Z1323,(R (R Z5756 u48 48) u112 112),Z1323,Z1323⟩,⟨(R u107 Z2236 107),Z7419,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3182 u30 30)⟩,⟨⟨Z360,(R Z5004 u93 93),Z360,Z360⟩,⟨(R Z1490 u30 30),Z6306,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2512 113),(R Z7596 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u16 Z582 16),(R Z5207 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1780,(R Z6783 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2725 113),(R Z7793 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3653⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5522 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2009,(R Z7003 u30 30),Z2009,Z2009⟩,Z2984,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4103 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1101 22),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u120 Z2078 120),(R Z7134 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z226 65),Z4860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R Z5845 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2310 45),(R Z7458 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3235⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1585,Z6422,Z1585,Z1585⟩,⟨(R u113 Z2550 113),(R Z7702 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨Z750,(R (R Z5287 u48 48) u112 112),Z750,Z750⟩,⟨Z1862,(R Z6854 u30 30),Z1862,Z1862⟩,(R u120 Z2815 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4452 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,(R (R Z5644 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2169,Z7216,Z2169,Z2169⟩,Z3075⟩,⟨⟨Z286,(R Z4912 u78 78),Z286,Z286⟩,⟨(R Z1411 u92 92),Z6002,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z7522 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3265⟩,⟨⟨Z500,(R (R (R Z5133 u48 48) u78 78) u112 112),Z500,Z500⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z6574 u30 30),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2605 113),(R (R Z7740 u30 30) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3570⟩,⟨⟨(R u16 Z794 16),(R (R (R Z5347 u48 48) u84 84) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u109 Z1930 109),Z6933,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 (R u88 Z2884 88) 120),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4656 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,Z5706,Z1304,Z1304⟩,⟨(R u43 Z2218 43),(R Z7263 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3124 45)⟩,⟨⟨Z335,(R Z4967 u87 87),Z335,Z335⟩,⟨Z1428,Z6086,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7583,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3317⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1742,Z6650,Z1742,Z1742⟩,⟨(R u120 Z2666 120),(R Z7779 u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3615⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5392 u48 48) u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1985,Z6969,Z1985,Z1985⟩,Z2961,Z3863⟩⟩,⟨⟨⟨Z176,(R Z4770 u87 87),Z176,Z176⟩,⟨(R Z1333 u30 30),Z5776,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2240 107),Z7439,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3191⟩,⟨⟨(R u16 Z368 16),(R (R Z5016 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z6314 u30 30),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2517 113),(R Z7600 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3413⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5230 u48 48) u87 87) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u43 Z1789 43),(R Z6797 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u22 Z2754 22),Z7822,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3680⟩,⟨⟨Z992,(R (R Z5532 u87 87) u93 93),Z992,Z992⟩,⟨Z2022,(R Z7007 u30 30),Z2022,Z2022⟩,Z2988,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z5543 u87 87),Z1003,Z1003⟩,⟨Z2046,Z7033,Z2046,Z2046⟩,Z2994⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4794 u48 48) u84 84) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1342,Z5786,Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R Z7445 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3203⟩,⟨⟨Z386,(R (R Z5037 u48 48) u112 112),Z386,Z386⟩,⟨Z1574,Z6334,Z1574,Z1574⟩,⟨Z2522,Z7608,Z2522,Z2522⟩,Z3456⟩,⟨⟨Z618,Z5248,Z618,Z618⟩,⟨(R u107 Z1827 107),Z6833,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 Z2771 120),Z3690⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨(R (R (R u22 Z1119 22) u24 24) u30 30),Z5588,(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨(R u120 Z2087 120),(R Z7142 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z237 65),(R (R Z4878 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1381,(R (R Z5866 u48 48) u112 112),Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z7484,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3241⟩,⟨⟨Z471,(R (R Z5086 u78 78) u84 84),Z471,Z471⟩,⟨Z1590,Z6442,Z1590,Z1590⟩,⟨(R u113 Z2555 113),Z7726,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩,⟨⟨(R Z775 u80 80),(R (R Z5304 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1884,Z6870,Z1884,Z1884⟩,(R Z2839 u87 87),Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4504,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88),(R Z5660 u93 93),(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88)⟩,⟨Z2197,(R Z7239 u30 30),Z2197,Z2197⟩,Z3099⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4932 u48 48) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1417,Z6034,Z1417,Z1417⟩,⟨(R u45 Z2337 45),(R Z7532 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3291⟩,⟨⟨(R Z508 u78 78),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1647 u24 24) u30 30),(R Z6592 u30 30),(R (R Z1647 u24 24) u30 30),(R (R Z1647 u24 24) u30 30)⟩,⟨Z2628,(R Z7754 u92 92),Z2628,Z2628⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5362 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,Z6944,Z1955,Z1955⟩,(R u113 Z2924 113),Z3823⟩⟩,⟨⟨⟨Z159,(R (R Z4702 u48 48) u112 112),Z159,Z159⟩,⟨Z1310,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1310,Z1310⟩,⟨(R u107 Z2228 107),(R Z7402 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z350 u87 87),(R Z4980 u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1433,Z6182,Z1433,Z1433⟩,⟨(R u49 Z2505 49),(R Z7589 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨(R u107 Z556 107),(R Z5181 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,⟨(R u49 Z2694 49),(R Z7786 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3632⟩,⟨⟨Z957,(R (R (R Z5409 u48 48) u84 84) u112 112),Z957,Z957⟩,⟨Z1990,Z6991,Z1990,Z1990⟩,Z2971,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1044 22),(R Z5552 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2050,(R Z7097 u92 92),Z2050,Z2050⟩,Z2998⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4821 u48 48) u87 87) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1352,(R (R Z5810 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u107 Z2272 107),(R Z7451 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3208⟩,⟨⟨(R u88 Z395 88),(R (R Z5049 u48 48) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1578,(R Z6368 u30 30),Z1578,Z1578⟩,⟨(R u49 Z2526 49),(R Z7692 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩,⟨⟨(R u109 Z657 109),(R Z5262 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,(R Z6843 u92 92),Z1849,Z1849⟩,(R Z2785 u86 86),Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4294 u48 48) u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R Z5605 u93 93),Z1161,Z1161⟩,⟨Z2102,Z7191,Z2102,Z2102⟩,Z3063⟩,⟨⟨(R u22 Z261 22),(R (R Z4889 u48 48) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1386,Z5954,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z7493,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3255⟩,⟨⟨Z478,(R (R Z5113 u78 78) u87 87),Z478,Z478⟩,⟨Z1605,(R (R Z6536 u30 30) u92 92),Z1605,Z1605⟩,⟨Z2575,(R (R Z7733 u30 30) u92 92),Z2575,Z2575⟩,Z3542⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5329 u84 84) u87 87) u93 93),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1888,(R Z6891 u92 92),Z1888,Z1888⟩,(R u120 (R u88 Z2875 88) 120),Z3767⟩⟩,⟨⟨⟨Z88,(R (R Z4569 u48 48) u112 112),Z88,Z88⟩,⟨Z1276,Z5670,Z1276,Z1276⟩,⟨Z2204,(R Z7253 u92 92),Z2204,Z2204⟩,(R Z3103 u92 92)⟩,⟨⟨Z310,(R Z4940 u84 84),Z310,Z310⟩,⟨Z1421,(R Z6066 u30 30),Z1421,Z1421⟩,⟨(R u109 Z2361 109),(R Z7536 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3297⟩,⟨⟨Z512,(R Z5151 u78 78),Z512,Z512⟩,⟨(R u88 Z1666 88),(R Z6598 u30 30),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2650 u56 56),(R Z7771 u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z6955,Z1962,Z1962⟩,Z2942,Z3847⟩⟩,⟨⟨⟨Z163,(R Z4733 u78 78),Z163,Z163⟩,⟨Z1317,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R Z7414 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3169⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨(R Z1487 u30 30),Z6210,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2509 113),(R Z7593 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3353⟩,⟨⟨(R u16 Z576 16),(R (R Z5194 u84 84) u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1775,Z6758,Z1775,Z1775⟩,⟨(R u113 Z2718 113),(R Z7790 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3639⟩,⟨⟨Z982,(R (R (R Z5516 u48 48) u87 87) u112 112),Z982,Z982⟩,⟨Z1994,(R Z7000 u92 92),Z1994,Z1994⟩,Z2978,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5561 u48 48) u87 87) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R Z2074 u48 48) u56 56),Z7125,(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u1 Z206 1),(R (R Z4844 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1356 u92 92),(R (R Z5830 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7455 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3220⟩,⟨⟨(R u1 Z420 1),(R Z5061 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1582,(R Z6415 u30 30),Z1582,Z1582⟩,⟨(R u49 Z2531 49),(R Z7697 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨(R Z696 u30 30),(R (R Z5272 u48 48) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1858,(R Z6851 u30 30),Z1858,Z1858⟩,(R Z2810 u56 56),Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1165,Z5615,Z1165,Z1165⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7200,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3070⟩,⟨⟨(R u22 Z267 22),(R (R Z4905 u78 78) u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1408 u92 92),Z5978,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7512 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3262⟩,⟨⟨Z488,(R Z5124 u78 78),Z488,Z488⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6556 u92 92),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2590 49),(R (R Z7737 u30 30) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3564⟩,⟨⟨(R u16 Z788 16),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z1918 109),(R Z6907 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 (R u88 Z2881 88) 120),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4604 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1284,(R (R Z5699 u48 48) u112 112),Z1284,Z1284⟩,⟨(R u43 Z2213 43),(R Z7258 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z330,(R (R (R Z4947 u48 48) u84 84) u112 112),Z330,Z330⟩,⟨Z1425,Z6074,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7578 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u43 Z531 43),(R Z5158 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6630,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2659 120),(R Z7776 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3596⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5383 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1979,Z6963,Z1979,Z1979⟩,Z2958,Z3860⟩⟩,⟨⟨⟨Z167,(R (R Z4757 u78 78) u93 93),Z167,Z167⟩,⟨Z1327,(R (R Z5763 u48 48) u112 112),Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z7421,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u16 Z362 16),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1558,Z6308,Z1558,Z1558⟩,⟨(R u113 Z2513 113),(R Z7597 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨Z593,(R Z5223 u87 87),Z593,Z593⟩,⟨Z1781,(R Z6784 u30 30),Z1781,Z1781⟩,⟨(R u113 Z2726 113),(R Z7795 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3654⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5527 u48 48) u87 87) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2012,(R Z7004 u30 30),Z2012,Z2012⟩,Z2985,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4104 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1102 22),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2079,(R Z7138 u30 30),Z2079,Z2079⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z227 65),(R (R Z4863 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1361,(R (R Z5846 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u45 Z2311 45),(R Z7459 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3236⟩,⟨⟨(R u65 Z446 65),(R (R Z5076 u78 78) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1586,Z6426,Z1586,Z1586⟩,⟨(R u113 Z2551 113),(R Z7703 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨Z764,(R (R Z5293 u48 48) u112 112),Z764,Z764⟩,⟨Z1863,(R Z6855 u30 30),Z1863,Z1863⟩,(R u120 Z2816 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4470 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1169 u24 24),(R (R Z5645 u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2175,(R Z7217 u92 92),Z2175,Z2175⟩,Z3076⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4916 u48 48) u78 78) u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1412,Z6006,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z7523 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3268⟩,⟨⟨Z501,(R Z5135 u78 78),Z501,Z501⟩,⟨Z1625,(R Z6582 u30 30),Z1625,Z1625⟩,⟨(R u113 Z2614 113),(R Z7741 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩,⟨⟨(R (R u16 Z802 16) u48 48),(R (R Z5352 u84 84) u93 93),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u109 Z1931 109),Z6935,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 (R u88 Z2885 88) 120),Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4674 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1305 u93 93),(R (R (R Z5712 u48 48) u93 93) u112 112),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2224 43),(R Z7264 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3125 45)⟩,⟨⟨Z341,(R (R Z4968 u87 87) u93 93),Z341,Z341⟩,⟨Z1429,Z6118,Z1429,Z1429⟩,⟨(R u49 Z2490 49),Z7584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨(R u107 Z547 107),(R Z5169 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,Z6654,Z1754,Z1754⟩,⟨(R u120 Z2671 120),(R Z7781 u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3616⟩,⟨⟨(R Z934 u86 86),(R Z5394 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1986,(R Z6982 u92 92),Z1986,Z1986⟩,Z2962,Z3864⟩⟩,⟨⟨⟨Z178,(R (R Z4779 u48 48) u112 112),Z178,Z178⟩,⟨Z1338,Z5777,Z1338,Z1338⟩,⟨(R u107 Z2241 107),Z7440,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3195⟩,⟨⟨(R u16 Z371 16),Z5018,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z6316 u30 30),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2518 113),(R Z7601 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5232 u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u43 Z1792 43),Z6800,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2755 u56 56),Z7823,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3683⟩,⟨⟨Z993,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z993,Z993⟩,⟨Z2026,(R Z7008 u30 30),Z2026,Z2026⟩,Z2989,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R (R (R Z5546 u48 48) u87 87) u112 112),Z1004,Z1004⟩,⟨Z2047,(R Z7073 u30 30),Z2047,Z2047⟩,Z2995⟩,⟨⟨Z189,(R Z4817 u87 87),Z189,Z189⟩,⟨Z1343,(R (R Z5791 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u43 Z2252 43),(R Z7448 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3205⟩,⟨⟨(R u88 Z389 88),(R (R Z5042 u48 48) u112 112),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1575,Z6338,Z1575,Z1575⟩,⟨(R u49 Z2523 49),Z7611,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨(R u45 Z622 45),(R (R Z5253 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1828 107),(R (R Z6839 u30 30) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2772 120),Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R Z5593 u48 48) u112 112),(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨Z2088,(R Z7144 u30 30),Z2088,Z2088⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z239 65),Z4880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R (R Z5867 u48 48) u112 112),Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z7488,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3246⟩,⟨⟨Z472,(R (R Z5105 u78 78) u87 87),Z472,Z472⟩,⟨Z1591,Z6446,Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z7728,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3531⟩,⟨⟨Z776,(R (R Z5305 u48 48) u112 112),Z776,Z776⟩,⟨Z1885,Z6872,Z1885,Z1885⟩,(R u120 Z2867 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4534 u48 48) u93 93) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R Z5662 u93 93),Z1254,Z1254⟩,⟨Z2201,Z7244,Z2201,Z2201⟩,(R Z3100 u92 92)⟩,⟨⟨Z300,Z4936,Z300,Z300⟩,⟨Z1418,Z6042,Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R Z7533 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3292 120)⟩,⟨⟨Z509,(R (R Z5145 u78 78) u93 93),Z509,Z509⟩,⟨(R u88 Z1653 88),(R Z6593 u30 30),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2637,(R Z7762 u92 92),Z2637,Z2637⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,Z6945,Z1956,Z1956⟩,(R u113 Z2928 113),Z3825⟩⟩,⟨⟨⟨Z160,(R (R Z4704 u48 48) u112 112),Z160,Z160⟩,⟨Z1311,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1311,Z1311⟩,⟨(R u107 Z2229 107),Z7406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z351 u87 87),(R (R Z4986 u48 48) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1434,(R Z6198 u30 30),Z1434,Z1434⟩,⟨(R u113 Z2506 113),(R Z7590 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5184 u48 48) u78 78) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1772,(R Z6739 u30 30),Z1772,Z1772⟩,⟨(R u113 Z2712 113),(R Z7787 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3633⟩,⟨⟨Z958,(R (R (R Z5410 u48 48) u84 84) u112 112),Z958,Z958⟩,⟨Z1991,(R (R Z6992 u30 30) u92 92),Z1991,Z1991⟩,Z2973,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1056,Z1056⟩,⟨Z2056,(R Z7098 u30 30),Z2056,Z2056⟩,Z2999⟩,⟨⟨(R Z193 u84 84),(R Z4825 u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1353,(R (R Z5818 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u107 Z2276 107),(R Z7452 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3209⟩,⟨⟨(R u88 Z398 88),(R (R Z5050 u48 48) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1579,Z6406,Z1579,Z1579⟩,⟨(R u49 Z2528 49),(R Z7693 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3472⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5263 u48 48) u93 93) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R Z6848 u30 30),Z1850,Z1850⟩,Z2787,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4296 u48 48) u84 84) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1162,Z5611,Z1162,Z1162⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7192 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3065⟩,⟨⟨Z262,(R (R Z4895 u48 48) u112 112),Z262,Z262⟩,⟨Z1397,Z5970,Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z7495,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨Z480,(R (R Z5114 u78 78) u87 87),Z480,Z480⟩,⟨Z1608,(R Z6538 u92 92),Z1608,Z1608⟩,⟨(R u49 Z2576 49),(R (R Z7734 u30 30) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3553⟩,⟨⟨(R u16 Z782 16),(R (R Z5330 u84 84) u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1889,(R Z6892 u30 30),Z1889,Z1889⟩,(R u120 (R u88 Z2876 88) 120),Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4570 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,Z5671,Z1278,Z1278⟩,⟨Z2205,(R Z7255 u92 92),Z2205,Z2205⟩,(R Z3104 u92 92)⟩,⟨⟨Z320,(R Z4942 u84 84),Z320,Z320⟩,⟨Z1422,(R Z6068 u30 30),Z1422,Z1422⟩,⟨(R u109 Z2363 109),(R Z7537 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z6600 u30 30),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R Z2651 u56 56),(R Z7772 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3593⟩,⟨⟨Z883,(R Z5374 u84 84),Z883,Z883⟩,⟨Z1965,Z6960,Z1965,Z1965⟩,Z2946,Z3854⟩⟩,⟨⟨⟨Z164,(R (R Z4746 u48 48) u112 112),Z164,Z164⟩,⟨Z1321,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1321,Z1321⟩,⟨(R u107 Z2234 107),Z7415,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u16 Z355 16),(R (R Z4997 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1488 u30 30),Z6296,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2510 113),(R Z7594 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R u16 Z577 16),(R (R Z5197 u84 84) u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1778,Z6779,Z1778,Z1778⟩,⟨(R u113 Z2719 113),(R Z7791 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5518 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1995,(R Z7001 u30 30),Z1995,Z1995⟩,Z2979,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4101 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5563 u87 87),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R Z2075 u48 48) u56 56),(R (R Z7128 u30 30) u92 92),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z221 65),(R Z4851 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1357 u92 92),(R (R Z5831 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7456 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3232⟩,⟨⟨(R u1 Z423 1),(R (R Z5062 u78 78) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1583,(R Z6416 u30 30),Z1583,Z1583⟩,⟨(R u49 Z2532 49),(R Z7700 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨Z724,Z5276,Z724,Z724⟩,⟨Z1859,(R Z6852 u30 30),Z1859,Z1859⟩,(R Z2811 u56 56),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4412 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1166,(R (R Z5620 u48 48) u112 112),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7205 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3073⟩,⟨⟨Z269,(R Z4909 u78 78),Z269,Z269⟩,⟨(R Z1409 u92 92),(R Z5996 u30 30),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7513 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩,⟨⟨Z489,(R (R Z5127 u78 78) u93 93),Z489,Z489⟩,⟨(R Z1621 u93 93),(R Z6568 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2591 49),(R (R Z7738 u30 30) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩,⟨⟨(R u16 Z789 16),(R (R Z5339 u84 84) u87 87),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 Z1924 109),(R Z6908 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 (R u88 Z2882 88) 120),Z3797⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4630 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1301 u93 93),(R (R Z5700 u48 48) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2214 43),(R Z7260 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z331,(R Z4949 u84 84),Z331,Z331⟩,⟨Z1426,Z6078,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7579 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6634,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2660 120),(R Z7777 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3613⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z5385 u48 48) u84 84) u112 112),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1981,Z6964,Z1981,Z1981⟩,Z2959,Z3861⟩⟩,⟨⟨⟨Z172,(R (R (R Z4763 u48 48) u78 78) u112 112),Z172,Z172⟩,⟨(R Z1328 u30 30),(R (R Z5769 u48 48) u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2238 107),(R Z7434 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u16 Z364 16),(R Z5009 u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z6310 u92 92),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7598 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3390⟩,⟨⟨Z606,(R (R Z5224 u87 87) u93 93),Z606,Z606⟩,⟨Z1782,Z6788,Z1782,Z1782⟩,⟨Z2731,(R Z7796 u30 30),Z2731,Z2731⟩,Z3656⟩,⟨⟨(R Z988 u87 87),(R Z5529 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2017,(R Z7005 u30 30),Z2017,Z2017⟩,Z2986,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4152 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u120 Z2081 120),(R Z7139 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z231 65),Z4868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1362,(R (R Z5854 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u45 Z2312 45),(R Z7460 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨(R u65 Z449 65),(R (R Z5081 u78 78) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1587,Z6430,Z1587,Z1587⟩,⟨(R u113 Z2552 113),(R Z7704 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R Z772 u80 80),(R (R Z5298 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1866,Z6857,Z1866,Z1866⟩,(R u120 Z2818 120),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4474,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1170 u24 24),(R (R Z5646 u48 48) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2176,(R Z7218 u30 30),Z2176,Z2176⟩,Z3077⟩,⟨⟨(R Z296 u86 86),(R Z4918 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1414,Z6010,Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R Z7525 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3271⟩,⟨⟨Z505,(R Z5136 u78 78),Z505,Z505⟩,⟨(R u16 Z1631 16),(R Z6584 u30 30),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2616 113),(R Z7746 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R Z6936 u92 92),Z1943,Z1943⟩,(R u120 (R u88 Z2886 88) 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4676 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1306 u93 93),(R Z5715 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2225 43),Z7288,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z344,(R Z4971 u87 87),Z344,Z344⟩,⟨Z1430,(R Z6136 u30 30),Z1430,Z1430⟩,⟨(R u49 Z2493 49),Z7586,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3320⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1755,Z6658,Z1755,Z1755⟩,⟨(R Z2678 u84 84),(R Z7782 u30 30),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3617⟩,⟨⟨Z936,(R (R (R Z5398 u48 48) u84 84) u112 112),Z936,Z936⟩,⟨Z1987,(R Z6983 u30 30),Z1987,Z1987⟩,Z2965,Z3866⟩⟩,⟨⟨⟨Z180,(R (R Z4785 u84 84) u87 87),Z180,Z180⟩,⟨Z1339,(R (R Z5780 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u43 Z2244 43),Z7442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3199⟩,⟨⟨Z380,Z5021,Z380,Z380⟩,⟨(R (R Z1571 u78 78) u86 86),Z6320,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2519 113),(R Z7602 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3451⟩,⟨⟨(R Z615 u92 92),(R Z5234 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1815 107),Z6801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2762 120),Z7826,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3684⟩,⟨⟨Z997,(R (R Z5539 u87 87) u93 93),Z997,Z997⟩,⟨Z2032,Z7012,Z2032,Z2032⟩,Z2990,Z3889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25793 ok25793)
