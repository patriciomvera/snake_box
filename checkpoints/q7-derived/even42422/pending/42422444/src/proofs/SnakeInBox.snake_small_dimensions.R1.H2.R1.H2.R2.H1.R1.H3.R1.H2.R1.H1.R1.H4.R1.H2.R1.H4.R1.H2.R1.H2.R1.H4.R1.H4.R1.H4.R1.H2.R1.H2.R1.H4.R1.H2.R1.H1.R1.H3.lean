import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s23386 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8855419025868775440412) (lf 1138821) (lf 1138821)) (node (lf 131404458746023) (lf 88520618557460) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 9224317869750525509644) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7748542329347709157414) (lf 3326217) (lf 3326217))) (node (node (lf 43433863553039) (lf 7896125292435443646508) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 1157536166049300518) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 7748380189865518874644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375425) (lf 115455969345586) (lf 3375425) (lf 3375425))) (node (node (lf 12282224793) (lf 9298113876334496874550) (lf 12282224793) (lf 12282224793)) (node (lf 1515697) (lf 1126008766681628705) (lf 1515697) (lf 1515697)) (node (lf 1974473) (lf 747682207786909722) (lf 1974473) (lf 1974473)) (lf 3424633)) (node (node (lf 122606218076303) (lf 9372081016405773746266) (lf 122606218076303) (lf 122606218076303)) (node (lf 52232104534031) (lf 9076689871766028861448) (lf 52232104534031) (lf 52232104534031)) (node (lf 136356019486902) (lf 115454224187428) (lf 136356019486902) (lf 136356019486902)) (lf 9372080975723843518480))) (node (node (node (lf 92919001391241) (lf 7379517371482252951582) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 88521021095962) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 7748380186566983991310) (lf 16577716439) (lf 16577716439)) (node (lf 3408153) (lf 4563812394) (lf 3408153) (lf 3408153))) (node (node (lf 927837191354310794) (lf 9371909854331165917228) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126004373065261210) (lf 141301337702442) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353237) (lf 945837291111596052) (lf 16980353237) (lf 16980353237)) (node (lf 3457353) (lf 1071965570347876420) (lf 3457353) (lf 3457353))) (node (node (lf 14563877013) (lf 9371873833230728282170) (lf 14563877013) (lf 14563877013)) (node (lf 13826064583) (lf 17247928428) (lf 13826064583) (lf 13826064583)) (node (lf 1639378441399271468) (lf 909811792090644506) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506557)) (node (node (lf 1368103) (lf 88519813251080) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 7305604284502109274124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204713140443) (lf 135247849619492) (lf 140204713140443) (lf 140204713140443)) (lf 7379517368183718068248))) (node (node (node (lf 1155085) (lf 9371927861033094037534) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1071941381091762202) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 945833992576860174) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 1107994367903711274) (lf 3227941) (lf 3227941))) (node (node (lf 7674566190327676371080) (lf 7822239241346715402292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 115459526115378) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 8781541973183208931348) (lf 14967038159) (lf 14967038159)) (node (lf 3539285) (lf 8781560015069509140550) (lf 3539285) (lf 3539285))) (node (node (lf 837756402579759242) (lf 9298276015816687157320) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1663051) (lf 693629112761401352) (lf 1663051) (lf 1663051)) (node (lf 139654084812974) (lf 8781541976481743814682) (lf 139654084812974) (lf 139654084812974)) (lf 6862900443329807499280)) (node (node (lf 12416524455) (lf 88520081833996) (lf 12416524455) (lf 12416524455)) (node (lf 14027432081) (lf 9224119711366920847372) (lf 14027432081) (lf 14027432081)) (node (lf 1153060609606779068) (lf 130849266565156) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6862900449926877265948))) (node (node (node (lf 112709673787525) (lf 6862999537914772619308) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974287311014) (lf 115459526115364) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439179) (lf 693635714260353044) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359023) (lf 130849266237490) (lf 3359023) (lf 3359023))) (node (node (lf 29139004497941) (lf 8855392017465150701620) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 17247928388) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 747682203089272858) (lf 1810649) (lf 1810649)) (node (lf 3342701) (lf 9224480033421971603530) (lf 3342701) (lf 3342701))) (node (node (lf 121506572230797) (lf 9298113889528636407886) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 945830694041763848) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675405039931916340) (lf 9076870025646728658970) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7822230214356251344912)) (node (node (lf 11812577420) (lf 78068681285646) (lf 11812577420) (lf 11812577420)) (node (lf 48933972369477) (lf 945832893065232396) (lf 48933972369477) (lf 48933972369477)) (node (lf 1056889) (lf 91267250143270) (lf 1056889) (lf 1056889)) (lf 9297969746852769595420)))) (node (node (node (node (lf 10000375941) (lf 9150666010240467468316) (lf 10000375941) (lf 10000375941)) (node (lf 1071953480082833550) (lf 891801246838079508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441748167) (lf 666610813532012558) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 945847188461338662) (lf 3260685) (lf 3260685))) (node (node (lf 1216014783430770703) (lf 9298077842039919706156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67624193450035) (lf 91268123033638) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869909) (lf 9224119715764967358484) (lf 6241869909) (lf 6241869909)) (node (lf 3506497) (lf 1126015363751493682) (lf 3506497) (lf 3506497))) (node (node (lf 12215107736) (lf 9372062982216054931510) (lf 12215107736) (lf 12215107736)) (node (lf 2105521) (lf 141300801044554) (lf 2105521) (lf 2105521)) (node (lf 1646761) (lf 9224119719063502241818) (lf 1646761) (lf 1646761)) (lf 3539321)) (node (node (lf 270367) (lf 9372081032898448162936) (lf 270367) (lf 270367)) (node (lf 114912858300615) (lf 8781596009781667708936) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872528070710259286072) (lf 4563812388) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043483061248158040088))) (node (node (node (lf 756688309946753156) (lf 8043618172535514284062) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686289) (lf 141297579278362) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 9224119712466432475150) (lf 5973401673) (lf 5973401673)) (node (lf 3391773) (lf 7248166954) (lf 3391773) (lf 3391773))) (node (node (lf 44531361898509) (lf 9372062976718496792620) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548349) (lf 17247928362) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 1107966880112853012) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 945866977925742660) (lf 3195211) (lf 3195211))) (node (node (lf 32437673631771) (lf 8855419042361449857082) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535120453701) (lf 1157560360137310318) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 84670180376602) (lf 7584210991) (lf 7584210991)) (lf 3539327)) (node (node (lf 11678318759) (lf 1157540562082611208) (lf 11678318759) (lf 11678318759)) (node (lf 5436465225) (lf 747674506507878412) (lf 5436465225) (lf 5436465225)) (node (lf 139654890217658) (lf 1071965570347876388) (lf 139654890217658) (lf 139654890217658)) (lf 8855274908481676066840))) (node (node (node (lf 42334217805837) (lf 9372080983420424912926) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442524820) (lf 141297579884570) (lf 103366442524820) (lf 103366442524820)) (node (lf 16711884953) (lf 891790798793261070) (lf 16711884953) (lf 16711884953)) (node (lf 3162407) (lf 1071972167417741354) (lf 3162407) (lf 3162407))) (node (node (lf 221205) (lf 7822257255745224917044) (lf 221205) (lf 221205)) (node (lf 9298010295745849426076) (lf 141303216980018) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14966972575) (lf 7748542319452104507412) (lf 14966972575) (lf 14966972575)) (node (lf 3539291) (lf 945864780647383110) (lf 3539291) (lf 3539291))) (node (node (lf 981886983952621706) (lf 8855392030659290234956) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 181425459019851) (lf 8781343808202534502408) (lf 181425459019851) (lf 181425459019851)) (node (lf 1974385) (lf 7748542322750639390746) (lf 1974385) (lf 1974385)) (lf 7379454313390888255504)) (node (node (lf 1342104577880981547) (lf 1157540562351046668) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1728595) (lf 909804095509184524) (lf 1728595) (lf 1728595)) (node (lf 115457138711704186634616894) (lf 135247850012708) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9371657643955939688476))) (node (node (node (lf 112710479093893) (lf 9371765739143089799212) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825639465) (lf 141303216980004) (lf 3825639465) (lf 3825639465)) (node (lf 121510733373595) (lf 81367216193556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277107) (lf 945864778902454322) (lf 3277107) (lf 3277107))) (node (node (lf 86321931657349) (lf 9150548929844295155764) (lf 86321931657349) (lf 86321931657349)) (node (lf 516153) (lf 1157536168196784198) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 891797393312612378) (lf 1777873) (lf 1777873)) (node (lf 3441009) (lf 9076870056433054236754) (lf 3441009) (lf 3441009))) (node (node (lf 8117414157133615939732) (lf 9372062995410194464846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912724082829) (lf 945830694041829384) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827109511255) (lf 91262283989028) (lf 69827109511255) (lf 69827109511255)) (lf 7379517363785671557136)) (node (node (lf 1433647) (lf 1157533965415399438) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 7748524300655548481548) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105593) (lf 909818389160558630) (lf 2105593) (lf 2105593)) (lf 7600896313666168111132)))) (node (node (node (node (lf 40133852274697) (lf 7379454321087469649950) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719401) (lf 1157555956050935828) (lf 3288719401) (lf 3288719401)) (node (lf 14564384967) (lf 945833992576598030) (lf 14564384967) (lf 14564384967)) (node (lf 3293455) (lf 9224317884044176670758) (lf 3293455) (lf 3293455))) (node (node (lf 113811198713999) (lf 9298086849239174463532) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949035) (lf 91268123099174) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 909808493555695636) (lf 6241820701) (lf 6241820701)) (node (lf 3195205) (lf 137447141638194) (lf 3195205) (lf 3195205))) (node (node (lf 14362787998) (lf 9371846811632964010042) (lf 14362787998) (lf 14362787998)) (node (lf 178125984563269) (lf 1157562556744679498) (lf 178125984563269) (lf 178125984563269)) (node (lf 16711753897) (lf 945840589646413850) (lf 16711753897) (lf 16711753897)) (lf 3277179)) (node (node (lf 1319071) (lf 17247862817) (lf 1319071) (lf 1319071)) (node (lf 122609439695047) (lf 639588116256112652) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056315) (lf 7248166948) (lf 2056315) (lf 2056315)) (lf 7379409281792660979736))) (node (node (node (lf 900812294652559497) (lf 9371783745845017919518) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3959857203) (lf 141297579491354) (lf 3959857203) (lf 3959857203)) (node (lf 5973385241) (lf 891790796242960398) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 137447141163050) (lf 3522845) (lf 3522845))) (node (node (lf 82209907429036952849072136) (lf 8043618181331607306286) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 17247535154) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 945837291111743508) (lf 6376054863) (lf 6376054863)) (node (lf 3342667) (lf 115456506216516) (lf 3342667) (lf 3342667))) (node (node (lf 50031738724379) (lf 9372026955618059157562) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 630578717978099720) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735119) (lf 945840589646626842) (lf 8523735119) (lf 8523735119)) (lf 6346382602065745772560)) (node (node (lf 22542605918217) (lf 725157614727577612) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 945832893064970252) (lf 7583965257) (lf 7583965257)) (node (lf 2072701) (lf 945866977925742628) (lf 2072701) (lf 2072701)) (lf 8855337958876459368472))) (node (node (node (lf 86321394720907) (lf 8043618178033072422952) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512784544570728498) (lf 1157562553523453978) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 67626206978075) (lf 9076743918260092289038) (lf 67626206978075) (lf 67626206978075)) (node (lf 3506473) (lf 7785513002) (lf 3506473) (lf 3506473))) (node (node (lf 679963) (lf 9150485879449511854132) (lf 679963) (lf 679963)) (node (lf 4228309023) (lf 108862456250436) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 945837292856688660) (lf 761937) (lf 761937)) (node (lf 3440993) (lf 9224317901636362715206) (lf 3440993) (lf 3440993))) (node (node (lf 85837127537679366701088780) (lf 9150666036628746534988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 119860593524939) (lf 945830694041714696) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175194321) (lf 945840591928442906) (lf 16175194321) (lf 16175194321)) (lf 7527046280379342618640)) (node (node (lf 1417261) (lf 1107974028415385612) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 891789696731332620) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204578824383) (lf 91267250077734) (lf 140204578824383) (lf 140204578824383)) (lf 7527046286976412385308))) (node (node (node (lf 7526974222789667537028) (lf 7822257251347178405932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639529) (lf 141304022384676) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 945837291111481364) (lf 138003676356811) (lf 138003676356811)) (node (lf 3359031) (lf 1107994367903711282) (lf 3359031) (lf 3359031))) (node (node (lf 117110136316053) (lf 9372026952319524274228) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 1157540566243360838) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1107970178647621658) (lf 1712289) (lf 1712289)) (lf 3539313)) (node (node (lf 34636696870927) (lf 9150666041026793046100) (lf 34636696870927) (lf 34636696870927)) (node (lf 114362968260748) (lf 1107960283043086344) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523800663) (lf 909818389160312868) (lf 8523800663) (lf 8523800663)) (lf 8043681215233716191248)) (node (node (lf 34637770743823) (lf 1157555955648282638) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726248130400632852) (lf 9076689873965052117004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3350935) (lf 91267250290726) (lf 3350935) (lf 3350935)) (lf 9297996768450533867548)))) (node (node (node (node (lf 1188989886728962057) (lf 8043564129339985739806) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703085) (lf 1107974028952256532) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164807) (lf 747675606824828942) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 1071947978564812838) (lf 3457297) (lf 3457297))) (node (node (lf 783713206245908618) (lf 9150539918246993887276) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001394393243) (lf 17247535146) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853205) (lf 1107966880112787476) (lf 14832853205) (lf 14832853205)) (node (lf 3342661) (lf 1126035154961088562) (lf 3342661) (lf 3342661))) (node (node (lf 10330573028833030774804) (lf 9298077849736501100602) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5302198343) (lf 141301337981010) (lf 5302198343) (lf 5302198343)) (node (lf 62129722466349) (lf 1107970178647670810) (lf 62129722466349) (lf 62129722466349)) (lf 3391869)) (node (node (lf 29140078370853) (lf 725164211529007112) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405532717199) (lf 666609718449569804) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827243499579) (lf 137447141163044) (lf 69827243499579) (lf 69827243499579)) (lf 7527046284777389129752))) (node (node (node (lf 10403045515) (lf 9298086841542593069086) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 945840589646340122) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384981) (lf 1071934784022134798) (lf 14564384981) (lf 14564384981)) (node (lf 3490079) (lf 137447141310506) (lf 3490079) (lf 3490079))) (node (node (lf 114908697059465) (lf 9298086850338686091310) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 111055640870945) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 1107966880113000468) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 1108016358136594500) (lf 3391829) (lf 3391829))) (node (node (lf 6107389979) (lf 9298077857433082495048) (lf 6107389979) (lf 6107389979)) (node (lf 14564270279) (lf 666607514997129224) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735727) (lf 1125984577425801242) (lf 140203907735727) (lf 140203907735727)) (lf 8043483056850111528976)) (node (node (lf 10920724719606218145800) (lf 141296639705100) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027448521) (lf 7748380185467472363532) (lf 14027448521) (lf 14027448521)) (node (lf 68727329366077) (lf 1071972167417741348) (lf 68727329366077) (lf 68727329366077)) (lf 9298077831044803428376))) (node (node (node (lf 112710479093899) (lf 9372080988917983051816) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 17247535140) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 7305604288900155785236) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244331) (lf 108856349327410) (lf 3244331) (lf 3244331))) (node (node (lf 5704458261) (lf 9371864822732938641460) (lf 5704458261) (lf 5704458261)) (node (lf 12819325103) (lf 17247862852) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 9224317874148572020756) (lf 1827033) (lf 1827033)) (node (lf 3539297) (lf 945866980207509578) (lf 3539297) (lf 3539297))) (node (node (lf 86322065875085) (lf 9372062994310682837068) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860593516682) (lf 7453232278088559411208) (lf 119860593516682) (lf 119860593516682)) (node (lf 66528305913909) (lf 84670180851738) (lf 66528305913909) (lf 66528305913909)) (lf 9297933711458680799248)) (node (node (lf 59926403964941) (lf 725164211931660302) (lf 59926403964941) (lf 59926403964941)) (node (lf 14363033811) (lf 1071933684510507020) (lf 14363033811) (lf 14363033811)) (node (lf 9445881518900173848766) (lf 909818389160411174) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7379508363183486566428))) (node (node (node (lf 7527046286980976582788) (lf 9150422824656682041388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 91270270189606) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 1107966880112738324) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309881) (lf 1071967769371164722) (lf 3309881) (lf 3309881))) (node (node (lf 954848893111279748) (lf 9371846809433940754486) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1548473) (lf 1071965571623272518) (lf 1548473) (lf 1548473)) (node (lf 909351) (lf 747682205102555162) (lf 909351) (lf 909351)) (lf 3252619)) (node (node (lf 10551960982613844549658) (lf 9298239994716249522262) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1695823) (lf 1107960283043233800) (lf 1695823) (lf 1695823)) (node (lf 136905775308983) (lf 91267250044964) (lf 136905775308983) (lf 136905775308983)) (lf 9150539902853831098384)) (node (node (lf 97318524477583) (lf 141297176576020) (lf 97318524477583) (lf 97318524477583)) (node (lf 990910679573217428) (lf 945832894810177548) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3514795) (lf 891803992932794406) (lf 3514795) (lf 3514795)) (lf 9298077833243826683932))))) (node (node (node (node (node (lf 1130628) (lf 9150566931048665137180) (lf 1130628) (lf 1130628)) (node (lf 131403384938639) (lf 81368424128532) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641470535) (lf 1107962482066817036) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 909818391442309158) (lf 3178765) (lf 3178765))) (node (node (lf 1215997190170869775) (lf 8043699245025388494892) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1531963) (lf 945847186716147745) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 747678909252026388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408193) (lf 1071972167417741362) (lf 3408193) (lf 3408193))) (node (node (lf 14429708441) (lf 9371900852629469298742) (lf 14429708441) (lf 14429708441)) (node (lf 1515681) (lf 1126008769299300422) (lf 1515681) (lf 1515681)) (node (lf 1974441) (lf 8781397861293667696666) (lf 1974441) (lf 1974441)) (lf 3449251)) (node (node (lf 14966579343) (lf 9298276037806919712880) (lf 14966579343) (lf 14966579343)) (node (lf 61028197556239) (lf 7748542312855034740744) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144050661371592886) (lf 130849266024484) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6641530511643681980440))) (node (node (node (lf 110511187435657) (lf 9297978755151535980574) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 747682203089248282) (lf 11879702697) (lf 11879702697)) (node (lf 16577650887) (lf 747675610717143054) (lf 16577650887) (lf 16577650887)) (node (lf 3424537) (lf 108856349179946) (lf 3424537) (lf 3424537))) (node (node (lf 1187857) (lf 9298239971626505338924) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 10805411882) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832803997) (lf 81371108622356) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 108859436351556) (lf 3490121) (lf 3490121))) (node (node (lf 7969822190145161560200) (lf 8855392020763685584954) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14362935495) (lf 141303753916524) (lf 14362935495) (lf 14362935495)) (node (lf 1957999) (lf 945840589646479386) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 3154452519) (lf 74775448141832) (lf 3154452519) (lf 3154452519)) (node (lf 8191291231262545068174) (lf 7748326142271943819276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139105067032763) (lf 909835981346619428) (lf 139105067032763) (lf 139105067032763)) (lf 9297978751853001097240))) (node (node (node (lf 24740957921293) (lf 9298239963929923944478) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 1071941382367461402) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885013) (lf 78073110757390) (lf 16711885013) (lf 16711885013)) (node (lf 3260709) (lf 1126008766681628714) (lf 3260709) (lf 3260709))) (node (node (lf 7674638256168252850316) (lf 9150404814656219037748) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 17247862834) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 891794097865015316) (lf 17114587351) (lf 17114587351)) (node (lf 3359063) (lf 909835984165224518) (lf 3359063) (lf 3359063))) (node (node (lf 981871590655615114) (lf 9372081006510169096264) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 50033081294923) (lf 7305604282303086018568) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436039342) (lf 891797396399898650) (lf 131957436039342) (lf 131957436039342)) (lf 7379409277394614468624)) (node (node (lf 11342766217) (lf 141296639967244) (lf 11342766217) (lf 11342766217)) (node (lf 16174948553) (lf 76969169731596) (lf 16174948553) (lf 16174948553)) (node (lf 140754468700348) (lf 135247849947172) (lf 140754468700348) (lf 140754468700348)) (lf 7379409283991684235292))) (node (node (node (lf 112710479126669) (lf 7527082324569524437036) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 141301337702436) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 9076491719979493965844) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162419) (lf 135247849619506) (lf 3162419) (lf 3162419))) (node (node (lf 46731190542357) (lf 9150539922645040398388) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 141303753916484) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 84665214205978) (lf 1810641) (lf 1810641)) (node (lf 3285391) (lf 1071972167417954386) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 9150666037728258162766) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710733) (lf 74771354501128) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407238955171892) (lf 9224443978236673507354) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8855247882485865283600)) (node (node (lf 103365905588364) (lf 88520215904270) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132995625029) (lf 76973599129612) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056881) (lf 1107976775717503014) (lf 1056881) (lf 1056881)) (lf 9150404801462079504412)))) (node (node (node (node (lf 81373256810629) (lf 9298239962830412316700) (lf 81373256810629) (lf 81373256810629)) (node (lf 1071961176731410574) (lf 945837291111456788) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804250415315) (lf 7748326143371455447054) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293453) (lf 8781596026274342125606) (lf 3293453) (lf 3293453))) (node (node (lf 87420906365067) (lf 9371864818334892130348) (lf 87420906365067) (lf 87420906365067)) (node (lf 67624193450027) (lf 141298385125414) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869853) (lf 81367216242708) (lf 6241869853) (lf 6241869853)) (node (lf 3522881) (lf 130849266565170) (lf 3522881) (lf 3522881))) (node (node (lf 14362591384) (lf 9372080996614564446262) (lf 14362591384) (lf 14362591384)) (node (lf 2105505) (lf 1157555959674814538) (lf 2105505) (lf 2105505)) (node (lf 16712081609) (lf 84665751126042) (lf 16712081609) (lf 16712081609)) (lf 3187075)) (node (node (lf 270365) (lf 88520619204628) (lf 270365) (lf 270365)) (node (lf 131405666967755) (lf 9076743914961557405704) (lf 131405666967755) (lf 131405666967755)) (node (lf 13872528070710125068344) (lf 108856349179940) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9150287705672744402968))) (node (node (node (lf 900803498022609028) (lf 8855274911780210950174) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879653521) (lf 88521021210650) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 78068681359374) (lf 8120901719) (lf 8120901719)) (node (lf 3440925) (lf 130849266090026) (lf 3440925) (lf 3440925))) (node (node (lf 44531361898505) (lf 9372080991117006307372) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124085) (lf 141303753916458) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 1125981278890770452) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 1107996566926999620) (lf 3244363) (lf 3244363))) (node (node (lf 50029859676187) (lf 9150566947541339553850) (lf 50029859676187) (lf 50029859676187)) (node (lf 48933166964805) (lf 1157562559160598638) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 1107970178647736346) (lf 69826572574799) (lf 69826572574799)) (lf 6346364587667236257808)) (node (node (lf 12215189671) (lf 141296371859464) (lf 12215189671) (lf 12215189671)) (node (lf 7583965263) (lf 76969169682444) (lf 7583965263) (lf 7583965263)) (node (lf 1144052860663316666) (lf 108859436351524) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9297996766251510611992))) (node (node (node (lf 1206988891270283277) (lf 7379508369780556333096) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 103366442524820) (lf 1107970178647597082) (lf 103366442524820) (lf 103366442524820)) (node (lf 1794139) (lf 7748542316153569624078) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 115456506216490) (lf 3211559) (lf 3211559))) (node (node (lf 417813) (lf 8855274923874838855732) (lf 417813) (lf 417813)) (node (lf 4228341815) (lf 10805477426) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 909808496374530068) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 8781596043866528170054) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9298113888429124780108) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 693629117190586376) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242032) (lf 9076707896060143026202) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 6641602564839673528336)) (node (node (lf 163830319906859) (lf 141296640294924) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033618231379) (lf 945832893065019404) (lf 50033618231379) (lf 50033618231379)) (node (lf 115457138711704186097745982) (lf 91262820892710) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7379454319987958022172))) (node (node (node (lf 112711552835717) (lf 7379535393577343860780) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639449) (lf 17247928356) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139035) (lf 81368424153108) (lf 138003542139035) (lf 138003542139035)) (node (lf 3309875) (lf 108858899480626) (lf 3309875) (lf 3309875))) (node (node (lf 117108525703317) (lf 9298122882434240004148) (lf 117108525703317) (lf 117108525703317)) (node (lf 499769) (lf 945864778902454305) (lf 499769) (lf 499769)) (node (lf 2105561) (lf 945840589646364698) (lf 2105561) (lf 2105561)) (node (lf 3457393) (lf 9224444009022999085138) (lf 3457393) (lf 3457393))) (node (node (lf 8117414157133615939724) (lf 9372081009808703979598) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 121509793849485) (lf 74774038855688) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 91262820859940) (lf 8121147479) (lf 8121147479)) (lf 9371765723749927010320)) (node (node (lf 26941189349391) (lf 1157536164438687758) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327403610181) (lf 891789699281633292) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105585) (lf 945847186716393510) (lf 2105585) (lf 2105585)) (lf 8043618171436002656284)))) (node (node (node (node (lf 40134926016521) (lf 6862963501421172195358) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 81371645354004) (lf 3288719377) (lf 3288719377)) (node (lf 16577667287) (lf 1071934784022020110) (lf 16577667287) (lf 16577667287)) (node (lf 3375377) (lf 91267250618406) (lf 3375377) (lf 3375377))) (node (node (lf 96217938911371) (lf 9371873825534146887724) (lf 96217938911371) (lf 96217938911371)) (node (lf 67623924949019) (lf 141298385190950) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 945837291111530516) (lf 8389369933) (lf 8389369933)) (node (lf 3227973) (lf 130849669234738) (lf 3227973) (lf 3227973))) (node (node (lf 1253401) (lf 7896125300132025040954) (lf 1253401) (lf 1253401)) (node (lf 178126521434181) (lf 141301337915474) (lf 178126521434181) (lf 178126521434181)) (node (lf 136355549610152) (lf 84669643440154) (lf 136355549610152) (lf 136355549610152)) (lf 3309947)) (node (node (lf 1319069) (lf 725156514947497992) (lf 1319069) (lf 1319069)) (node (lf 131405532717255) (lf 666609713080860684) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827377979483) (lf 130849266090020) (lf 69827377979483) (lf 69827377979483)) (lf 8043492068447412797464))) (node (node (node (lf 9597722763) (lf 7822320294045380313118) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 891801247240732698) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 909805195020877838) (lf 8120901705) (lf 8120901705)) (node (lf 3359007) (lf 108856349327402) (lf 3359007) (lf 3359007))) (node (node (lf 82209907429036952849055752) (lf 8855274920576303972398) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 108856349179937) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 81371108769812) (lf 6376054815) (lf 6376054815)) (node (lf 3490125) (lf 1108000964973576260) (lf 3490125) (lf 3490125))) (node (node (lf 3959676955) (lf 9298276008120105762874) (lf 3959676955) (lf 3959676955)) (node (lf 12101460473106039095304) (lf 6124958618387998687240) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8523735087) (lf 84669643653146) (lf 8523735087) (lf 8523735087)) (lf 6862891436130552741904)) (node (node (lf 26940786647049) (lf 725160913262510092) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416017) (lf 1107962482066227212) (lf 5436416017) (lf 5436416017)) (node (lf 68727732084845) (lf 1071967769371164708) (lf 68727732084845) (lf 68727732084845)) (lf 9298059816646293913624))) (node (node (node (lf 95117487743115) (lf 7822320299542938452008) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544570728486) (lf 17247322148) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 52232909905995) (lf 6125012668180596998164) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522857) (lf 135247849947178) (lf 3522857) (lf 3522857))) (node (node (lf 679987) (lf 8855355988668131672116) (lf 679987) (lf 679987)) (node (lf 4228243487) (lf 141300532297796) (lf 4228243487) (lf 4228243487)) (node (lf 729169) (lf 8781596016378737475604) (lf 729169) (lf 729169)) (node (lf 3473761) (lf 1107994367904022598) (lf 3473761) (lf 3473761))) (node (node (lf 85837127663781805736280084) (lf 9298239989218691383372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 981897982156300426) (lf 74774575611912) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1153054011731607728) (lf 9076743924857162055706) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7600833256674315042832)) (node (node (lf 26941055131685) (lf 1157560353560641548) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410953392339) (lf 909804095509250060) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445881521099734106334) (lf 1125991174495354918) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 9371720694350722990108))) (node (node (node (lf 7527046280383705464964) (lf 7896044227642150830124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639513) (lf 91262820859937) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 81371108507668) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 1126008766681628722) (lf 3424567) (lf 3424567))) (node (node (lf 117108525670533) (lf 9298276004821570879540) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564849) (lf 108862456561734) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 1125984577425539098) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277173)) (node (node (lf 52228882915343) (lf 9298239993616737894484) (lf 52228882915343) (lf 52228882915343)) (node (lf 990906280989769868) (lf 1125974681821003784) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13798732086666477617206) (lf 945847186716147748) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 9371846788543219826704)) (node (node (lf 61026049810447) (lf 1157560353694859278) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307530389) (lf 9224263826554996965388) (lf 119311307530389) (lf 119311307530389)) (node (lf 3416479) (lf 1107976775717650470) (lf 3416479) (lf 3416479)) (lf 9371783744745506291740)))) (node (node (node (node (lf 92918464454789) (lf 9297942726354516951070) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670225) (lf 1157560354097512468) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 747675608032788494) (lf 14430134471) (lf 14430134471)) (node (lf 3490065) (lf 1107976775718043686) (lf 3490065) (lf 3490065))) (node (node (lf 927828394321764490) (lf 8043744281021662281772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610971) (lf 108862456250410) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853197) (lf 81368424267796) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 909835981346619460) (lf 3162439) (lf 3162439))) (node (node (lf 10330573028833030774792) (lf 8043708259921224646714) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 1157560358258262098) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792233005) (lf 1125984577425588250) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)) (node (node (lf 160531650773029) (lf 88519813136392) (lf 160531650773029) (lf 160531650773029)) (node (lf 131406606491847) (lf 6125012663782550487052) (lf 131406606491847) (lf 131406606491847)) (node (lf 1702429936701104218) (lf 108856349327396) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 7379508360984463310872))) (node (node (node (lf 13624270987) (lf 8855419026968287068190) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 945840592800858138) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 78073110609934) (lf 14564384969) (lf 14564384969)) (node (lf 3522847) (lf 945864778902454314) (lf 3522847) (lf 3522847))) (node (node (lf 97316510998665) (lf 9298239972726016966702) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107381) (lf 111061479538738) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 7453376399873705295892) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 135247850012740) (lf 3424597) (lf 3424597))) (node (node (lf 87421711769739) (lf 9298086864632337252424) (lf 87421711769739) (lf 87421711769739)) (node (lf 13490512009) (lf 666607519426314248) (lf 13490512009) (lf 13490512009)) (node (lf 132507191861423) (lf 7453376403172240179226) (lf 132507191861423) (lf 132507191861423)) (lf 9150287701274697891856)) (node (node (lf 97318121824393) (lf 747686058225090572) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 747674511205515276) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672658288700) (lf 115456506216484) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9298239960631389061144))) (node (node (node (lf 112711552835723) (lf 6862972516317008347180) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819292327) (lf 108862456250404) (lf 12819292327) (lf 12819292327)) (node (lf 67626072629275) (lf 7748326146669990330388) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260715) (lf 111055641018418) (lf 3260715) (lf 3260715))) (node (node (lf 3557007381) (lf 7822347327737772490804) (lf 3557007381) (lf 3557007381)) (node (lf 17114325179) (lf 130852689133636) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 1107966880113328148) (lf 1827025) (lf 1827025)) (node (lf 3178861) (lf 9076743951245441122378) (lf 3178861) (lf 3178861))) (node (node (lf 103914386186389) (lf 9372081008709192351820) (lf 103914386186389) (lf 103914386186389)) (node (lf 1679437) (lf 7748380183268449107976) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 1107970178648211482) (lf 68727329169461) (lf 68727329169461)) (lf 9371720687753653223440)) (node (node (lf 59926403915789) (lf 88520215789582) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631469267) (lf 76973598982156) (lf 14631469267) (lf 14631469267)) (node (lf 2105473) (lf 945847186716246054) (lf 2105473) (lf 2105473)) (lf 7600869292068403839004))) (node (node (node (lf 1171471) (lf 9297996777246626889772) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 141298384797734) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 747678905359712276) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359035) (lf 111058459639858) (lf 3359035) (lf 3359035))) (node (node (lf 954862087519273109) (lf 9371864823832450269238) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548465) (lf 1157555959406379078) (lf 1548465) (lf 1548465)) (node (lf 974919) (lf 7305658335394219212826) (lf 974919) (lf 974919)) (lf 3277175)) (node (node (lf 86441664369572614550798350) (lf 9372026971011221946454) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535523139599) (lf 7748524298456525225992) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204310192311) (lf 1107976775717404708) (lf 140204310192311) (lf 140204310192311)) (lf 9298113855443775946768)) (node (node (lf 131403519221927) (lf 747686058761961492) (lf 131403519221927) (lf 131403519221927)) (node (lf 118761551708308) (lf 8781596011980690964492) (lf 118761551708308) (lf 118761551708308)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567)) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 9463472261) (lf 9298140883638609985564) (lf 9463472261) (lf 9463472261)) (node (lf 855780697969049742) (lf 88520618704916) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65426781003847) (lf 9076870017950147264524) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195149) (lf 909818391979180070) (lf 3195149) (lf 3195149))) (node (node (lf 1216014782356914191) (lf 8855355984270085161004) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67624059232299) (lf 1157540564095877158) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224362949183415074970) (lf 747678909788897300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440961) (lf 115456506216498) (lf 3440961) (lf 3440961))) (node (node (lf 14429905049) (lf 9372026953419035902006) (lf 14429905049) (lf 14429905049)) (node (lf 2105529) (lf 1157562556476244038) (lf 2105529) (lf 2105529)) (node (lf 2040009) (lf 747682208323780634) (lf 2040009) (lf 2040009)) (lf 3473785)) (node (node (lf 8191210140627843104910) (lf 9372063014101892137072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 61029271330887) (lf 9076707886164538376200) (lf 61029271330887) (lf 61029271330887)) (node (lf 139654554370230) (lf 135247849406500) (lf 139654554370230) (lf 139654554370230)) (lf 6862891440528599253016))) (node (node (node (lf 110512261177481) (lf 9371765731446508404766) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 747682209196195866) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 747675611254013966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 111055640870954) (lf 3490073) (lf 3490073))) (node (node (lf 9346855575561) (lf 9372026947921477763116) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571470490) (lf 17247862826) (lf 137451571470490) (lf 137451571470490)) (node (lf 16980353229) (lf 1071938082557018132) (lf 16980353229) (lf 16980353229)) (node (lf 3539273) (lf 1107994367903711300) (lf 3539273) (lf 3539273))) (node (node (lf 1269787) (lf 9150539925943575281722) (lf 1269787) (lf 1269787)) (node (lf 14362984647) (lf 141304022384748) (lf 14362984647) (lf 14362984647)) (node (lf 8523751535) (lf 84669643505690) (lf 8523751535) (lf 8523751535)) (lf 3383707)) (node (node (lf 1324087980348211239) (lf 141296371531784) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8781650092566125297806) (lf 693631315676971020) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204578660539) (lf 945864778902454308) (lf 140204578660539) (lf 140204578660539)) (lf 9371765728147973521432))) (node (node (node (lf 42333143965709) (lf 9372026940224896368670) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366442524820) (lf 1157555956453589018) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368537) (lf 1107963581578117134) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 945866977925742634) (lf 3309861) (lf 3309861))) (node (node (lf 7674638256168252850312) (lf 9297978767246163886132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 130849266090017) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 9076689878363098628116) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 9076707920249398837318) (lf 3359067) (lf 3359067))) (node (node (lf 981886983952629915) (lf 8855365009061525962828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 181424653697099) (lf 7748326140072920563720) (lf 181424653697099) (lf 181424653697099)) (node (lf 1144046262788145326) (lf 9076689881661633511450) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043492064049366286352)) (node (node (lf 828759099802173576) (lf 891801246301208588) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399313) (lf 76970377691148) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 1108016358136594468) (lf 2089087) (lf 2089087)) (lf 8043492070646436053020))) (node (node (node (lf 112711552868493) (lf 9297969755648862617644) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 17247862820) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 9224065672569438814228) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195187) (lf 137447141310514) (lf 3195187) (lf 3195187))) (node (node (lf 46732801155093) (lf 9298113875234985246772) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 141304022384708) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 84665751076890) (lf 2105565) (lf 2105565)) (node (lf 3375473) (lf 1108000964973789266) (lf 3375473) (lf 3375473))) (node (node (lf 121506572181645) (lf 9298239990318203011150) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551661581) (lf 891787497708077064) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1107970178648277018) (lf 2023543) (lf 2023543)) (lf 9150395787665754980368)) (node (node (lf 12617883788) (lf 78073983025166) (lf 12617883788) (lf 12617883788)) (node (lf 64327135158341) (lf 1107962482066489356) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105599) (lf 1125991174495420454) (lf 2105599) (lf 2105599)) (lf 9297978754052024352796)))) (node (node (node (node (lf 1122313) (lf 9372026939125384740892) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 945844442366623764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384979) (lf 78068144439310) (lf 14564384979) (lf 14564384979)) (node (lf 3326221) (lf 945847188998209574) (lf 3326221) (lf 3326221))) (node (node (lf 96216999387275) (lf 7822347323339725979692) (lf 96216999387275) (lf 96216999387275)) (node (lf 67624193450011) (lf 1157555957258895398) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820749) (lf 81368424202260) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7785513010) (lf 3547567) (lf 3547567))) (node (node (lf 117659959279768) (lf 7600959380553625829434) (lf 117659959279768) (lf 117659959279768)) (node (lf 9445588753034933305504) (lf 141300801110090) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081577) (lf 84666959085594) (lf 16712081577) (lf 16712081577)) (lf 3219847)) (node (node (lf 270361) (lf 88521021857818) (lf 270361) (lf 270361)) (node (lf 131405666967751) (lf 9076870015751124008968) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130777) (lf 111055640870948) (lf 16712130777) (lf 16712130777)) (lf 9297861658262689251352))) (node (node (node (lf 900812294115631236) (lf 9150422816960100646942) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 141297579343898) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 945833992576647182) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 7785037866) (lf 3473693) (lf 3473693))) (node (node (lf 26939175837705) (lf 7379508373079091216430) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124077) (lf 141304022384682) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 891794094777991188) (lf 8523604059) (lf 8523604059)) (node (lf 3260747) (lf 115455969345604) (lf 3260747) (lf 3260747))) (node (node (lf 3959660571) (lf 9298140900131284402234) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 141303753916532) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 1125984577425653786) (lf 69826572574767) (lf 69826572574767)) (lf 7379382255796850196496)) (node (node (lf 12215238823) (lf 141296371925000) (lf 12215238823) (lf 12215238823)) (node (lf 5436465169) (lf 76970377641996) (lf 5436465169) (lf 5436465169)) (node (lf 138555311210682) (lf 1107994367903711268) (lf 138555311210682) (lf 138555311210682)) (lf 7822320290746845429784))) (node (node (node (lf 1207006484530069517) (lf 7379517376979811090472) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1499191) (lf 1107970179386490906) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 945833994321805326) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309863) (lf 1108000964973576234) (lf 3309863) (lf 3309863))) (node (node (lf 679957) (lf 9297996781644673400884) (lf 679957) (lf 679957)) (node (lf 4228341807) (lf 135250735710258) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 9076707892761608142868) (lf 778329) (lf 778329)) (node (lf 3375457) (lf 945864781184254022) (lf 3375457) (lf 3375457))) (node (node (lf 15944730714125) (lf 8855401037858544992332) (lf 15944730714125) (lf 15944730714125)) (node (lf 113813212455051) (lf 9076491713382424199176) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323012656) (lf 945840591391571994) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6862963493724590800912)) (node (node (lf 163831125213227) (lf 1157555955514064908) (lf 163831125213227) (lf 163831125213227)) (node (lf 6107603027) (lf 1107962482066276364) (lf 6107603027) (lf 6107603027)) (node (lf 115457138711701987074490430) (lf 891803990382428198) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 6420241642551826022428))) (node (node (node (lf 112711552966797) (lf 7527109346167288709164) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 141303753916452) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 891794094777729044) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326259) (lf 1071965570347876402) (lf 3326259) (lf 3326259))) (node (node (lf 99516071190661) (lf 9150666023434607001652) (lf 99516071190661) (lf 99516071190661)) (node (lf 96718788214909369626001440) (lf 945864784204152902) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 84669643391002) (lf 1777825) (lf 1777825)) (node (lf 3482023) (lf 1108000964973854802) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615890572) (lf 9298122900026426048596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120960239378634) (lf 1071931485487251464) (lf 120960239378634) (lf 120960239378634)) (node (lf 8121147447) (lf 91264028819492) (lf 8121147447) (lf 8121147447)) (lf 8043618164838932889616)) (node (node (lf 25841409253391) (lf 1157540562485264398) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 8781541968785162420236) (lf 64327672045637) (lf 64327672045637)) (node (lf 3187075) (lf 91266713419814) (lf 3187075) (lf 3187075)) (lf 8855274910680699322396)))) (node (node (node (node (lf 1188972293469110281) (lf 7822194193255813709854) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7583703087) (lf 88520619098132) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631495) (lf 1107963581577854990) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408145) (lf 1107976775717978150) (lf 3408145) (lf 3408145))) (node (node (lf 113810124955787) (lf 7896161321232462676012) (lf 113810124955787) (lf 113810124955787)) (node (lf 67623924883483) (lf 10804936746) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241755165) (lf 1071938082556952596) (lf 6241755165) (lf 6241755165)) (node (lf 3260741) (lf 1108016358136594482) (lf 3260741) (lf 3260741))) (node (node (lf 48932092846101) (lf 8043699252721969889338) (lf 48932092846101) (lf 48932092846101)) (node (lf 178126521466949) (lf 1157555960211685458) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727060930637) (lf 1071941381091835930) (lf 68727060930637) (lf 68727060930637)) (lf 3342715)) (node (node (lf 1319065) (lf 725160912994074632) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 666609714020384780) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827377979451) (lf 7785037860) (lf 69827377979451) (lf 69827377979451)) (lf 9297870665461944008728))) (node (node (node (lf 10403029131) (lf 8043681222930297585694) (lf 10403029131) (lf 10403029131)) (node (lf 1378133375436881971) (lf 909815645750247450) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973286937) (lf 945833992576712718) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 115454224400426) (lf 3408159) (lf 3408159))) (node (node (lf 79724190736521) (lf 9371783754641110941742) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 108862456250418) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 1071938082557165588) (lf 6375989279) (lf 6375989279)) (node (lf 3359055) (lf 1126015363751493700) (lf 3359055) (lf 3359055))) (node (node (lf 6107160603) (lf 9372080998813587701818) (lf 6107160603) (lf 6107160603)) (node (lf 12101460473106039078920) (lf 639585917232857096) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438094895) (lf 84670180524058) (lf 69826438094895) (lf 69826438094895)) (lf 7379400270195359711248)) (node (node (lf 31338833158153) (lf 725164211797442572) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965201) (lf 747674507313201164) (lf 7583965201) (lf 7583965201)) (node (lf 68727732019293) (lf 1107996566926999588) (lf 68727732019293) (lf 68727732019293)) (lf 9371846792941266337816))) (node (node (node (lf 112709673787531) (lf 8855355982071061905448) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578662) (lf 10804936740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 67626341195851) (lf 693635709294297108) (lf 67626341195851) (lf 67626341195851)) (node (lf 3162411) (lf 137447141638186) (lf 3162411) (lf 3162411))) (node (node (lf 1220629) (lf 9150503893848021368884) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 115454224400417) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 945837293393559572) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490145) (lf 945866979670638666) (lf 3490145) (lf 3490145))) (node (node (lf 85837127663781805736280076) (lf 9372026965513663807564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113263389532298) (lf 1107960283042971656) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727597867093) (lf 9224317877447106904090) (lf 68727597867093) (lf 68727597867093)) (lf 7822194185559232315408)) (node (node (lf 24741897609229) (lf 1157562552583929868) (lf 24741897609229) (lf 24741897609229)) (node (lf 119861130461395) (lf 945832893065084940) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445881521099733975230) (lf 91264028917798) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6715398554930970476572))) (node (node (node (lf 7527046286980976582794) (lf 8043618180232095678508) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 94300641405253634983526424) (lf 91268122558502) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003407855819) (lf 1071938082556903444) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522871) (lf 945866977925742642) (lf 3522871) (lf 3522871))) (node (node (lf 117110136283269) (lf 9372080995515052818484) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564833) (lf 141300532609094) (lf 1564833) (lf 1564833)) (node (lf 974959) (lf 747682203357724698) (lf 974959) (lf 974959)) (lf 3309941)) (node (node (lf 52231030431771) (lf 9372026969911710318676) (lf 52231030431771) (lf 52231030431771)) (node (lf 120960038027404) (lf 945830694041976840) (lf 120960038027404) (lf 120960038027404)) (node (lf 140204444672215) (lf 91266713174052) (lf 140204444672215) (lf 140204444672215)) (lf 8855355968876922372112)) (node (node (lf 61026049777679) (lf 725164212334313492) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785941) (lf 7748542315054057996300) (lf 121510330785941) (lf 121510330785941)) (node (lf 3449251) (lf 1125991174495567910) (lf 3449251) (lf 3449251)) (lf 9150485866255372320796)))) (node (node (node (node (lf 110510650499205) (lf 7379508364282998194206) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703081) (lf 1125988427461771284) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 7305658328797149446158) (lf 16577650899) (lf 16577650899)) (node (lf 3522833) (lf 1125991174495961126) (lf 3522833) (lf 3522833))) (node (node (lf 927837190414786698) (lf 8855401020266358947884) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104466222637210) (lf 141300532297770) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853149) (lf 891794094777843732) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 945864778902454340) (lf 3211591) (lf 3211591))) (node (node (lf 84628054252200188107194376) (lf 8855364999165921312826) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118211393167559) (lf 1157562557281550418) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868396) (lf 84666959151130) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3441021)) (node (node (lf 160532187643941) (lf 141296371318792) (lf 160532187643941) (lf 160532187643941)) (node (lf 131405532684431) (lf 693631311247785996) (lf 131405532684431) (lf 131405532684431)) (node (lf 1702428837122097210) (lf 115454224400420) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9150395792063801491480))) (node (node (node (lf 13624369291) (lf 9150566932148176764958) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 88521021685786) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 1107963581577969678) (lf 16711885015) (lf 16711885015)) (node (lf 3178789) (lf 108858899480618) (lf 3178789) (lf 3178789))) (node (node (lf 114910844559497) (lf 9372062977818008420398) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107373) (lf 111059332055090) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 7748524305053594992660) (lf 17114587355) (lf 17114587355)) (node (lf 3473749) (lf 7748542346939895201862) (lf 3473749) (lf 3473749))) (node (node (lf 120407194837147) (lf 9150539933640156676168) (lf 120407194837147) (lf 120407194837147)) (node (lf 14027399305) (lf 693629111821877256) (lf 14027399305) (lf 14027399305)) (node (lf 140203773255855) (lf 7748524308352129875994) (lf 140203773255855) (lf 140203773255855)) (lf 9297861653864642740240)) (node (node (lf 11879653543) (lf 141296639754252) (lf 11879653543) (lf 11879653543)) (node (lf 14027448465) (lf 747674511742386188) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792889672121417788) (lf 1108000964973576228) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9372026936926361485336))) (node (node (node (lf 86321394720901) (lf 8855220876281263800364) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802505322663) (lf 141300532297764) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 693635713723482132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 115454224400434) (lf 3309867) (lf 3309867))) (node (node (lf 5704491029) (lf 9150512901047276126260) (lf 5704491029) (lf 5704491029)) (node (lf 12819292335) (lf 141303216980036) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 9076870022348193775636) (lf 2105567) (lf 2105567)) (node (lf 3244397) (lf 1107996566927278154) (lf 3244397) (lf 3244397))) (node (node (lf 121506572230805) (lf 8855392031758801862734) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388921925) (lf 9224119709167897591816) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675407239156768852) (lf 1125984577426128922) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 9371729694952907980816)) (node (node (lf 103365905588364) (lf 141296773922830) (lf 103365905588364) (lf 103365905588364)) (node (lf 14631485651) (lf 1107962482066341900) (lf 14631485651) (lf 14631485651)) (node (lf 1056895) (lf 91266713272358) (lf 1056895) (lf 1056895)) (lf 7896017197248293535772))) (node (node (node (lf 25840603766799) (lf 9371783753541599313964) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 891803990382395425) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 747678906567671828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 1107996566926999602) (lf 3391803) (lf 3391803))) (node (node (lf 954862087250813060) (lf 9371873831031705026614) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548449) (lf 141300532674630) (lf 1548449) (lf 1548449)) (node (lf 974887) (lf 7453232287984164061210) (lf 974887) (lf 974887)) (lf 3375481)) (node (node (lf 10551960982613844549646) (lf 9372081014206750490710) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 61028197556295) (lf 891787500258377736) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654621749462) (lf 3355787300) (lf 139654621749462) (lf 139654621749462)) (lf 9298275985030361579536)) (node (node (lf 131403519221903) (lf 1157516373631746068) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960574963860) (lf 945832895347048460) (lf 120960574963860) (lf 120960574963860)) (node (lf 3383707) (lf 891803993469665318) (lf 3383707) (lf 3383707)) (lf 9298113862040845713436))))) (node (node (node (node (node (lf 10000343173) (lf 9371927859933582409756) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731410598) (lf 141297176838164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12617996333166656897094) (lf 1107962482066882572) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3244301) (lf 9224281855247157641254) (lf 3244301) (lf 3244301))) (node (node (lf 1216014783430656015) (lf 9150503889449974857772) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 91266713174049) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956382669815962) (lf 9076545763175022510100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473729) (lf 1108000964973576242) (lf 3473729) (lf 3473729))) (node (node (lf 14429905055) (lf 9298276005921082507318) (lf 14429905055) (lf 14429905055)) (node (lf 1450145) (lf 1157540566511796298) (lf 1450145) (lf 1450145)) (node (lf 2039977) (lf 9076545766473557393434) (lf 2039977) (lf 2039977)) (lf 3506553)) (node (node (lf 1318945) (lf 9372081028500401651824) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 945830695786921992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710259515480) (lf 137447141097508) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 7379400274593406222360))) (node (node (node (lf 110512261243017) (lf 7600896314765679738910) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 88521021145114) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 9076545759876487626766) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 115454224252970) (lf 3375389) (lf 3375389))) (node (node (lf 26939175854093) (lf 9298276000423524368428) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705688218) (lf 141303216980010) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832738461) (lf 81371645493268) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 1126008766681628740) (lf 3162443) (lf 3162443))) (node (node (lf 2080612379) (lf 9298113878533520130106) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 141303217029230) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1071941381091901466) (lf 7584211023) (lf 7584211023)) (lf 3506559)) (node (node (lf 100617059377319) (lf 891801246032773128) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125265038) (lf 9076491715581447454732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654890217690) (lf 108858899480612) (lf 139654890217690) (lf 139654890217690)) (lf 8043618169236979400728))) (node (node (node (lf 42334217707533) (lf 9298275992726942973982) (lf 42334217707533) (lf 42334217707533)) (node (lf 12617973941) (lf 88521021751322) (lf 12617973941) (lf 12617973941)) (node (lf 14564270233) (lf 7748524301755060109326) (lf 14564270233) (lf 14564270233)) (node (lf 3326245) (lf 115455969345578) (lf 3326245) (lf 3326245))) (node (node (lf 7674638256168252833928) (lf 9371765743541136310324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 130850541649970) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 9224263830953043476500) (lf 17114587343) (lf 17114587343)) (node (lf 3391835) (lf 9224281872839343685702) (lf 3391835) (lf 3391835))) (node (node (lf 981886983818403978) (lf 9298086866831360507980) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 181425459003467) (lf 693629116653715464) (lf 181425459003467) (lf 181425459003467)) (node (lf 139654017433774) (lf 9224263834251578359834) (lf 139654017433774) (lf 139654017433774)) (lf 9297870661063897497616)) (node (node (lf 1342104577880981547) (lf 945844441829752844) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8855378520966094717072) (lf 891789696731267084) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243729007) (lf 1126030756914511908) (lf 69827243729007) (lf 69827243729007)) (lf 9297870667660967264284))) (node (node (node (lf 95118293049477) (lf 7527091331768779194412) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639543) (lf 130852689133604) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 747678904554389524) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227955) (lf 909835981346619442) (lf 3227955) (lf 3227955))) (node (node (lf 46732801187861) (lf 9371900851529957670964) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 909835987185123398) (lf 516157) (lf 516157)) (node (lf 1810593) (lf 84666959036442) (lf 1810593) (lf 1810593)) (node (lf 3408241) (lf 1071972167820623954) (lf 3408241) (lf 3408241))) (node (node (lf 121508719730837) (lf 9298276019115222040654) (lf 121508719730837) (lf 121508719730837)) (node (lf 100344827939109294114897932) (lf 909801896485994504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 9224480007033692536858) (lf 8523817079) (lf 8523817079)) (lf 9297969740255699828752)) (node (node (lf 103365905588364) (lf 891801246435426318) (lf 103365905588364) (lf 103365905588364)) (node (lf 46734814781461) (lf 7453376395475658784780) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105597) (lf 891803990382641190) (lf 2105597) (lf 2105597)) (lf 9371765730346996776988)))) (node (node (node (node (lf 22541666230281) (lf 9372080982320913285148) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 141297177165844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 78068681310222) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 9076743931454231822374) (lf 3211535) (lf 3211535))) (node (node (lf 113809185431691) (lf 8855364991469339918380) (lf 113809185431691) (lf 113809185431691)) (node (lf 32439015923739) (lf 91267250044961) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 891794094777778196) (lf 8389369941) (lf 8389369941)) (node (lf 3178821) (lf 135247849947186) (lf 3178821) (lf 3178821))) (node (node (lf 14362787992) (lf 8043681238323460374586) (lf 14362787992) (lf 14362787992)) (node (lf 46734412161093) (lf 1157560357721391178) (lf 46734412161093) (lf 46734412161093)) (node (lf 16174882985) (lf 891797393312661530) (lf 16174882985) (lf 16174882985)) (lf 3244411)) (node (node (lf 270353) (lf 141298384551969) (lf 270353) (lf 270353)) (node (lf 131405666967695) (lf 6124958620587021942796) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153058410315055288) (lf 115454224252964) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6862900447727854010392))) (node (node (node (lf 900812294652502148) (lf 9297996769550045495326) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3691421747) (lf 88521021358106) (lf 3691421747) (lf 3691421747)) (node (lf 8120901717) (lf 78069889384462) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 135247849472042) (lf 3490077) (lf 3490077))) (node (node (lf 82209907429036952849072140) (lf 7600896323561772761134) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 10805084210) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 909808493555908628) (lf 6376087583) (lf 6376087583)) (node (lf 3293515) (lf 1071972167417741380) (lf 3293515) (lf 3293515))) (node (node (lf 6107144219) (lf 9371927876426256826426) (lf 6107144219) (lf 6107144219)) (node (lf 44535120437257) (lf 1157562559697469558) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856700463) (lf 891797393312874522) (lf 62129856700463) (lf 62129856700463)) (lf 9297843639466133225488)) (node (node (lf 1384489) (lf 1157560353292206088) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 891789696731217932) (lf 7583965261) (lf 7583965261)) (node (lf 139654822838458) (lf 1126008766681628708) (lf 139654822838458) (lf 139654822838458)) (lf 8043681219631762702360))) (node (node (node (lf 1207006484530167821) (lf 9371765736944066543656) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11437260579666835947558) (lf 1125988427864424474) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 67626206978123) (lf 8781596013080202592270) (lf 67626206978123) (lf 67626206978123)) (node (lf 3424553) (lf 1126015363751493674) (lf 3424553) (lf 3424553))) (node (node (lf 417819) (lf 8855337974269622157364) (lf 417819) (lf 417819)) (node (lf 4228341791) (lf 141304022384690) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 9224281845351552991252) (lf 761945) (lf 761945)) (node (lf 3408225) (lf 9076743949046417866822) (lf 3408225) (lf 3408225))) (node (node (lf 85835946946058649289785356) (lf 9298140910026889052236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416439435) (lf 74770146426888) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132188794928) (lf 8781596019677272358938) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7379472327789397770256)) (node (node (lf 163831125229611) (lf 141296640360460) (lf 163831125229611) (lf 163831125229611)) (node (lf 6107619411) (lf 76970377756684) (lf 6107619411) (lf 6107619411)) (node (lf 140204578889967) (lf 945847186716180518) (lf 140204578889967) (lf 140204578889967)) (lf 6862963500321660567580))) (node (node (node (lf 6346382602072256233604) (lf 7600896322462261133356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825541145) (lf 137449758998564) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356819) (lf 909808493555646484) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375413) (lf 108859436351538) (lf 3375413) (lf 3375413))) (node (node (lf 117108257235077) (lf 9298239976024551850036) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 945864782056669254) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 1071941381091786778) (lf 2105553) (lf 2105553)) (lf 3506545)) (node (node (lf 1302559) (lf 9298140914424935563348) (lf 1302559) (lf 1302559)) (node (lf 990906280989769868) (lf 74774575726600) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528440148023) (lf 891803990382395428) (lf 66528440148023) (lf 66528440148023)) (lf 7822320286348798918672)) (node (node (lf 61026049810471) (lf 141296774512654) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 891789699818504204) (lf 64327135043605) (lf 64327135043605)) (node (lf 3252619) (lf 1071947978161815590) (lf 3252619) (lf 3252619)) (lf 9150422815860589019164)))) (node (node (node (node (lf 1188989886728896521) (lf 7379481342685233922078) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288702993) (lf 141297177231380) (lf 3288702993) (lf 3288702993)) (node (lf 14967038163) (lf 747675606287958030) (lf 14967038163) (lf 14967038163)) (node (lf 3440913) (lf 1125991174495895590) (lf 3440913) (lf 3440913))) (node (node (lf 113811198828687) (lf 8855392013067104190508) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124558541550665754) (lf 17247387690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 81371645427732) (lf 8389369885) (lf 8389369885)) (node (lf 3293509) (lf 135247850012722) (lf 3293509) (lf 3293509))) (node (node (lf 48932092846089) (lf 9150503897146556252218) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630279) (lf 115456506216481) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 84670180311066) (lf 68727060930605) (lf 68727060930605)) (lf 3375485)) (node (node (lf 1319057) (lf 1157506477221642248) (lf 1319057) (lf 1319057)) (node (lf 122609439694991) (lf 7748299120674179547148) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727731871803) (lf 135247849472036) (lf 68727731871803) (lf 68727731871803)) (lf 6862963498122637312024))) (node (node (node (lf 13624254603) (lf 8043708244528061857822) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1157536165243994138) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 78072573739022) (lf 8120901657) (lf 8120901657)) (node (lf 3440927) (lf 7785185322) (lf 3440927) (lf 3440927))) (node (node (lf 97316511015053) (lf 9298077843139431333934) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094009373) (lf 108860308766770) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 81371645640724) (lf 8523603999) (lf 8523603999)) (node (lf 3277139) (lf 135247849947204) (lf 3277139) (lf 3277139))) (node (node (lf 50031738740763) (lf 8855355999663247949896) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027399367) (lf 666607514057605128) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735759) (lf 1107970178647883802) (lf 140203907735759) (lf 140203907735759)) (lf 7822122127965194256400)) (node (node (lf 10920688686960707141640) (lf 88520081571852) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027448525) (lf 7453232280287582666764) (lf 14027448525) (lf 14027448525)) (node (lf 68727329366109) (lf 115455969345572) (lf 68727329366109) (lf 68727329366109)) (lf 8855355973274968883224))) (node (node (node (lf 95118293049483) (lf 9298077839840896450600) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639143) (lf 10805084196) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195803) (lf 693635709831168020) (lf 67626341195803) (lf 67626341195803)) (node (lf 3195179) (lf 1108016358136594474) (lf 3195179) (lf 3195179))) (node (node (lf 1946361877) (lf 9298077846437966217268) (lf 1946361877) (lf 1946361877)) (node (lf 12819325111) (lf 141301337702468) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 9076743921558627172372) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 8781596046065551425610) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 9298276018015710412876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119860459298954) (lf 747672308289945608) (lf 119860459298954) (lf 119860459298954)) (node (lf 68727597867061) (lf 1071941381092376602) (lf 68727597867061) (lf 68727597867061)) (lf 8043555114444149587984)) (node (node (lf 59926403964965) (lf 725160913396727822) (lf 59926403964965) (lf 59926403964965)) (node (lf 119861130461395) (lf 76973062111244) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445881521099197104318) (lf 891803990382493734) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 7379481341585722294300))) (node (node (node (lf 7527046286980775231620) (lf 8855274919476792344620) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639157) (lf 141298384650278) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 81371645378580) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277113) (lf 111057922768946) (lf 3277113) (lf 3277113))) (node (node (lf 810733705035423876) (lf 8043618185729653817398) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2105535) (lf 1071965570347876385) (lf 2105535) (lf 2105535)) (node (lf 909383) (lf 747682203894595610) (lf 909383) (lf 909383)) (lf 3228023)) (node (node (lf 10551960966121102983182) (lf 9372081013107238862932) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 120960239378572) (lf 74774575874056) (lf 120960239378572) (lf 120960239378572)) (node (lf 140204444672183) (lf 1071947978161569828) (lf 140204444672183) (lf 140204444672183)) (lf 9298077826646756917264)) (node (node (lf 91277957943850287122137102) (lf 88520618442772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120960776315090) (lf 9076707888363561631756) (lf 120960776315090) (lf 120960776315090)) (node (lf 3482023) (lf 7748524314949199642662) (lf 3482023) (lf 3482023)) (lf 7822338307344378200092)))) (node (node (node (node (lf 92919001325701) (lf 9297969747952281223198) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703057) (lf 1157562553120800788) (lf 7583703057) (lf 7583703057)) (node (lf 14967038151) (lf 7453232281387094294542) (lf 14967038151) (lf 14967038151)) (node (lf 3375385) (lf 9224480013630762303526) (lf 3375385) (lf 3375385))) (node (node (lf 927837191354318991) (lf 9298122878036193493036) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 141300800765994) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804045) (lf 909808493555761172) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 108858899480644) (lf 3260743) (lf 3260743))) (node (node (lf 10268876937) (lf 9298086856935755857978) (lf 10268876937) (lf 10268876937)) (node (lf 117661570236615) (lf 141303216980076) (lf 117661570236615) (lf 117661570236615)) (node (lf 1639371844329504812) (lf 891797393312727066) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473789)) (node (node (lf 160532187676709) (lf 74770146402312) (lf 160532187676709) (lf 160532187676709)) (node (lf 131406606491791) (lf 693631311784656908) (lf 131406606491791) (lf 131406606491791)) (node (lf 1702429936633724986) (lf 7785185316) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9297969744653746339864))) (node (node (node (lf 909811796654784651) (lf 9298140884738121613342) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64325524299813) (lf 141297579819034) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384921) (lf 1125977980355887118) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 1071965570347876394) (lf 3195173) (lf 3195173))) (node (node (lf 6493974569610265067656) (lf 9372080992216517935150) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107357) (lf 141300800766002) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 891794097328144404) (lf 14967070879) (lf 14967070879)) (node (lf 3490133) (lf 909835983628353606) (lf 3490133) (lf 3490133))) (node (node (lf 120407194820747) (lf 9371900862525073948744) (lf 120407194820747) (lf 120407194820747)) (node (lf 972891882211819656) (lf 6125012661583527231496) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139654084813006) (lf 891797395863027738) (lf 139654084813006) (lf 139654084813006)) (lf 9371648630159615164432)) (node (node (lf 101716168335497) (lf 88520081686540) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432137) (lf 9076545758776975998988) (lf 14027432137) (lf 14027432137)) (node (lf 114852675792886373586534460) (lf 1126015363751493668) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9372080980121890029592))) (node (node (node (lf 95117487743109) (lf 9297942734051098345516) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577388711) (lf 141300800765988) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357895706) (lf 8781343814799604269076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326251) (lf 7248314418) (lf 3326251) (lf 3326251))) (node (node (lf 5704687637) (lf 9298086853637220974644) (lf 5704687637) (lf 5704687637)) (node (lf 12819292319) (lf 7785185313) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 1107966880113393684) (lf 1826977) (lf 1826977)) (node (lf 3309933) (lf 1107996566927343690) (lf 3309933) (lf 3309933))) (node (node (lf 103914386186381) (lf 9150539936938691559502) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551710789) (lf 74770146476040) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675407239156768820) (lf 1071941381495046170) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7379508356586416799760)) (node (node (lf 12617908397) (lf 141296773971982) (lf 12617908397) (lf 12617908397)) (node (lf 1744981) (lf 891789696731480076) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 1071947978161668134) (lf 1056893) (lf 1056893)) (lf 9150395794262824747036))) (node (node (node (lf 43432789811215) (lf 7600977387255553949740) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 891803994342080550) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 7305658332095684329492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 1126010965704917042) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248516) (lf 9150539923744552026166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2105533) (lf 1157560357452955718) (lf 2105533) (lf 2105533)) (node (lf 581671) (lf 7748380193164053757978) (lf 581671) (lf 581671)) (lf 3408249)) (node (node (lf 10671579279) (lf 9372026973210245202010) (lf 10671579279) (lf 10671579279)) (node (lf 43435743043599) (lf 8781541966586139164680) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654621749430) (lf 108856349114404) (lf 139654621749430) (lf 139654621749430)) (lf 9372062961325334003728)) (node (node (lf 105015105872015) (lf 88520618491924) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776315028) (lf 9076743917160580661260) (lf 120960776315028) (lf 120960776315028)) (node (lf 3211529) (lf 9224263840848648126502) (lf 3211529) (lf 3211529)) (lf 8043744272225569259548))))))
set_option maxRecDepth 524288 in
private def p23386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c56b49039eda0c4a47ecae306be2c3a47dc5e90bce17944c4856f12f923e628c88aa91b3179c2f285eb130e13bc185830905fe031c0f387811156011c28c89ca911717ac2f285150a362292350c5e50bd625542f3895b0d42145c2a5888a918f189408c48698aae3c62350c5e90bca25642f3895b060a0bfc12386a11641209618a87e79eda06723d2c5fb0c391dae382858a8d43155c46c4653862218a67b6819a8c4318a438d86208be717dc37545bf80a6000a05ac6ed0d4101b62f285eb120a01b447c83b10bd224242f3890b0a9621a428b85db0432153c37485f50c462c842ab88c7016a1e94139818d08660c1417f824b01aa04622a5c30905fe077a076c5fb0ca502d605a85e50bd2242418482ff0a9616fc2f980f101d6231c3f3826d01da079a2f9c0b509d613941ff45bf816a17942f489090bce242c18282ff0aae231c07882488a9702d42f285eb120a17a448485e7121613ac27288690a2e2c842ab88c701e20ffa076c0410bca17ac48285e9121201b447c84330bce242c2ed85bf01da14543b5806511f502d62f385e5121617a448489030aaa17ac482806d11f213bc27280b511f60db41bb80371642145c2a58868816b14541878ad880db17942f489090bd624142f3890b0be623ec28a8f710bca17cc47d806d001a13bc1858309104a031c05a876a904b23f4036800d09d613bc19f88251ecd23f6036800d09d613bc19f84e506160c1409183f90836043a412c5e50bd624142f3890b0be623ec28a806d001a13bc1858309006a00cc7a880c513de20943b5807f11fa0c740884f719206213e2aa8b208be717cc4278b209ecf0024001484f8bca17a448485e7121613bc27584e50aaa240c1ff836d06ee1c060048615806e000a2f9c5e50bd624142f3890b09de139428b886906da0ddc01b854b80d6000a076c5e70bca242c15c84970bd624141da821f031e17a448485db0616162c37f87010be617d431486170da2055405784d5024a05cc03d8f51104902d62f285eb120a179c485851506120bfc4e580471ecd01b62f285eb120a179c48584ef09ca02d428b851510d223ec076884f06ee0104032806d0ed61f9c0c7821f092e0ae42a586150be618a47b9815681db17942f589050bce242c28a88fb0a2e21a42f4890909d60c2c184830505fe09cc1368f770f4a231c09180ed03ce016e02d8002909f17942f489091206179c4858555135a17942f48909120610bc2f3890b0aaa176c2c587010bea185c2f58905016a145447d851710d213bc2728f7506ee152e02080650ed6063c7b840b58bca17a448485eb120a179c48585db13560cec7ba80b50dd217d43808f770a96240c2aa842f0b15152e2f285e9121226ac7bb833b0bd624147ba80b50dd217d43278af50a9610dc3d28027109e13fc0dc4f7784e209cc42780270f49152e4d5833b0bca17ac4828f75016a1ba42fa87010c4626442f489090bce242c2ed84eb09ca162c2ab83ff118e046c07887a4816b17942f589050bb613bc27284dd0a9e152c1d783ab076a148c47d88fd0ed60ddc05a83a69eeb087410f884f004a1daa7b9c4eb09ca03541ff4f71876a02ca2dfc2b9092e162c2df86ff0e331c6c38c463d8bda18f40cf4f6f8d323c940cf4f6d8c8a3cb636586968c8f191c79683149ed71c0c38e4f69954a272c0ea8a649ecf078c4344a8b954a2c7c0f78a8a9ecb2c141be8b2a9ec700e40a44ac39626034c5614f6182fe050a7afc5eb0bca14fa787c3611e1d3d761b081d5014a1d427adc5e70bca169c23c8f269eb3106c1924f578072000a7aac241033d3d4e7a181569e9713742f28f4a9ea30bdc26e81848b9313542e487230d993d3e0c982bf05ae0c32110c22103c53d3601a800293f327044e1830c93ef27e44fb830c8d071a0c1764f4b8a820e9a7a4c03500dd3d1e2fd86d89e8b17d43804f4389aa18a438d86ce9e8327f40a746b98e361ae236ac5f90daa1352359c6d70d651c8e39287229e7f296452b830c94e30a4c71049b7937226dc1864a6f94de29c418649fd8c5e0bb42fc868893f727ec4fe830c9e7b2a5c54a830c9e770b5c14e4f0d868a3c340e647138d961c4a2c2c5cf0b0919ee392867a8b9b17742e64f398e3618a279bc5e30a9a0bb437586ed0d0d14762ef85e30a391c3e37c870e9e6b135436287250d991ad637287250d691c2e32a86db8e161b6a799cf0d068d3cc632a85ed0db6148245bc5eb0bce17944b5852d12c921762f3885d116d196627784e5000600141bb45ef8bde19622f8c5f10cbd3cbe32f83111e5b17c434c4f2b86923c340e7460f8e1a183a794c41b02213c9e17b85e70bca0bfc14e85a88d571be43554f258be2191a791c19f1e433c5c32a4f1f87ca0c5207ac0f500051ade37186b69e3b07bc0e54f1b965a0f945714f1981ca285a78bc70b0c79291652280cf15913c5638586028cd31b8c3344f138066027277fcf0b069121762f585e71dfe2172788c35f1e1f0d1c781cf0306213c3632e8f0b8d961aba784c35f1e0f0d1c782c3151e071a9c347c70b0d1d3c062f485e5083215f277fc5eb0bce146428d88ba90bb217c28a885c9dfb05340274efb83ae29a277cc03300053bde1af83149deb075c0cf469d8e1a1a7232cc65903993bce37c86589de313d4587464b8e1a192a542c25f15093bbe1d8821d0a99) (q (ReplayFast.packedGroup 6 0x63c10f80a5002201443df83230642106c08181051092242c1fb826705a225dc02c89c3139e0f944e4405980da179c2f283b109de139426e82ff05ee00247a680030a9600dc45583a508fe148c2d38f3705460ab449a4057934a26b42f385e509d613944d483f707ca25da028c5e50bce0c2c18284eb02461efc2f4898900da004402c89ad041a265a023c051008e015627785e70bca13941bb88d912b5014602385e70bca014442486171ece0152028c051001218542f385e509de0c241858047018a1e042f584dd074625ac03f89eb13d20df429f89f080a3179c2f28051101e13bc184830b008e031402b878080b310dc1da821f031e004405983350c3a1a3435240578bca179c185830509d6048c3df84ef09ca0cfc1ff894312ee0044071899680ab179c2f284ef09d60cfc44586bf128501462f385e509d6139402b884900a2000c004805480af179c2f2830b09d6139426e82f7030a185c7a68f6700ab01a403383ff00ca22aa028c5e50bce13bc184830b008e03143c0806d09ba00dc02b8059074622ac4ad896b0a321ef2023c055074e018c2f285e700a21e040c7800d02361b5c30d80b30082179c2f284ef09ca0c2417f837703ce256c02388aa823717942f380510f02015403183a7001a17a44c4806d0bb61944377854d0a46046c0d081c310b209c40dc405180aa00342f385e50bd2262418584ef061200740618025004621643df827110d2014403285bf115501962f285e712b601b428c8b2115b20c3c1068a0e80a317942f3886912b617a44c48437008213ac27283ff01aa000c0288053101e22ac24a82b71089018e00685e70bca17a44c4806d061613bc27584e50612134c26883b5075e1e044ad80c3004a008c0328063008221643df88ab101e09c415b884501c624c21d3c06d0bce179410e821f10b200943c0420d8bce179427584e507de0e9a02ac5e50bce01543df811f0bd226244a1843300da0ec42f585db060a0bfc28981c30042092c3c088f5043e09b408d85230a9a1bac376888b0ed5046e27784dd06120bdc10640558bce17942f48989128610cc00685eb0bb6044c0c682730236189436b87070b16144c0e180551117179c2f285e9131213ac272830505fe092c1ff88f50ab225da02ac007005601540014545964229941208a0e80ab13bc184830b018617ac2f385e509ba0bdc02a8053006e256c1d18205111622fc2a28a8a92b327742f385e50a9622ac4f781d713bd24c606a83a787fe25da106c3a7041a179c2f2896b00da22fc29785e70bca25ac2f588bf0a8a02044f8492f8dde23c636b861a918f087c1da80ae914b063408d486980aa000a418c0070005201e20d810a8fe70634139843702323e042c547d38e4218be36b862e8f931f4c40387f3026e1f223e9c7d3106204ac4974841908221a41498295152d21a6556828f159d21065148a51052228b2024c6a1111601223e9c1310252210239fc295039901262f2830905fe272c0f187d30e7e01243ad47d3808a011c3e9484f8316047431081528f7b01fc4f7467587a60fe22fec2ff06120774350888b1ed101b603685eb0bca0c2418282ff05ee079c45285fd0cea26dc0eb89bc8ceb17f42f285eb00da0bfc18481e7114a07640ed8a528bfb17942f5806d05fe0c240f38f69114901b62f385e50bd6261c2f48985008201b43de818d086e09cc42788f10cea17f400185e70bca17ac4c385e9130a213c478855700ae01644528f830d41213e18282ff048d21160c68ad68c471c0c311480d89de0c2c184809101891afe7be8afc8ceb203424b80e11eea188408c46338d0a0bb230bc30b006625622fec5e50bd601b43de85e7130e17a44c284eb09ca0c1417f800907fe092c4ba886911e117ee0c6811d0166188c38186168bf3063438385f9118d03c62fc86be80db3e142f585e5000601b40198035109e203452485e70bca17ac4c385e9130a15542ab897501e223c2129c70904a617ec33a406d9f0a01042f585e506160bfc17b8003006600d401b884f1ea220344228f871f1601b4082897b09663e242f385e50bd6261c15c84970316176c17f82f702aa189c31785fd0bf218cc39081790b760b3c2c882a312613e2e2f385e50bd6261c15c84970316176c27284dd05a23e2c0aa86270c5e17f42fc86330e4205e42dd84af0b22120c4bf4f8b8bca17ac17f82f71f1119c63928670949317942f5830b1ea2211417f82f714923e26094829d12613e1e2f285eb0bce261c2f48985060a0bfc2ab824911e13e16275830b060a00240028122909f179c2f285eb130e17a44c284e506160bfc01a805900ae05a435088a501d6146c42789749f07146c5904f818e0e3dfe36b86249efb26b41968ae09ef700ec0014f798bd6179410185409eef097c2bf4f758572055a7b9c26d0b153dc62f585e9035e144a366cf190d99186631187030da117de2fb86189ed717ec3644f198e4a18ca301c13f000517d67b586ba8bdb1a9c2f68603009d0c3e2f385e50bd226244bb842f075e264406a85db09de13ac56c830f12860cfc006850910b20874138854f0dd217d4311811d023e1efa56bc11d0c42055a047c4ef06160c24190802b00a2023c06149558bd217944aa4959806a3d424aac4230af9242608f810e91f32bd458984051645222e2f585e70bca222c47c8986920b) (ReplayFast.packedGroup 6 0x23624f8c0cd194927be1a2837906421b3e193887e866706540c8810a8537034c72c429985320a6a05ac6cf016a0cca4f5c3c101890a6e14d830c93d30ed479b49df8dfe1c642dd49dd86c6274e052804c9387034c6c949af81a636224d6c0cd18d126a60698d8a87970d7c18a83cb068d26960d481af0335265e18889898d261a6477989879e4a1c924c2c1d706c625dc320819e9303182c32e497d840606a24bdc35f121625dc1bc869306420c9c18849779de61aac368897583960d1428f81e9117d25ae0d681ab03d206bc4ac495b864e0de419049598396250e790819a926b080c10746fb8a8614fc0f485c5039615cc37d865a9263191432e8724924310041928379079e1fcc1a4491d86be245678183449217075c1af88fb8fe60d1247ac6930da214823f9c6a70d623c5c3b5c5f10e4b066c38dc1cb0e1b06bc381c1e903511be60ec83630a411bce01a8159028d1b8e1b183448dbb151c22585828db3056436bc00901fd1b2e2f986ce80c70624031468d83163d0202ac18d00a919fe01e876a8bbb17843f940eb8bbe03aa2c5c5e10b1516262f085888b0f17842c34155831605520a9c18b02a5053e0c5814e82a3062c0a841578316055a2e5c5dd0b9502ce0c780b2815f063c057454f8bc6153a08ec18d023904660c681188b77177c2dd45bd8bbe16f2318c68d0c6118e636b86388cdb19fc336460d8cfe1832300c67f0c01182e365860a8d771c0c35d46738e0619ca363c71b0d8d19f638d867c8d8b1c9436242758dc609d2369c6e30de51b4637c86dc8c0f1be430345ff8e1a17fa26ac6d909a91b3e36984d48d131b4426a46878d9e1352176c68905d919de34382ec84eb19dc13a46798cf209d20bbc18902ed05e60c4817882f706240bd40b1831e02c20bec18902f90c3e2f2830e8237065c08d48c7831e231a033c48b00cd22de20388b6818f065c06340c1832e030205fc197017d03160cb80c482d3064c0b440c3832e030a0b5c19302d5154e2f585528d0b178c7774123832a048a2e1c5e70b8517662f285d88b1f17a42c74185832206122ebc5e50bad17562f285d48ba717942e945c18bce1702327c1b905da1a14381864e91b316c42d648bf8a920de42a1468b85da13547a3868a9157034c6b5468185da0a5c33d868091170bb4346868a8b7f05fc04d42f3873a0c92107c0390b7d082610482f3041d21fe1af831090d3179c5958a69163e2b745938a110b660fbc12088e48e2713ec59446a58d4a2bd2357c6e50cc31c94330459f8692167c38986ae90b3179c2f285a8908b2c1c0698abe901f05fc7b147bf800a3d32366c5e70bca1b323dec3e50625184636586108d2f1b2c34b83148f0317ac2f484ef09d6144c32c833e82db05b4084430b861613bc18480c5000a030a3b5c47706b11c462f385e508ea169a37dc6e30df51bb637187108dd7000c077810a8cbf197c59446cd88f6169a351cb050d462cba361c0d314ed1afe0eb81cc8d4b16cc57e46a3880a2c7232fcafb080a2c52328c01f021d18ee2e3859e8c531454350462588b60d220b6cf850616139417f816c8c3f034c564461d82fe04420b6c0e902d9186e20385eb0bca247429689208c33197c2cf867f0e29185e56780d3163917f62ca85931e5516fe0bf80a08b070de41a4454d8b32165c0234535963e0df457a44d18bce1a8448c8593122912a61af8a3088ff3ccc0e644078a6a14bc03643a78d4217ac2f38945066b14ac43f8517128d0c3e25e85d8855b130c2124271877e126c279420d8bc6153208dc3c5018504060c9816c81d70ae42de408f89aa1b340be406783160abc098815280c705e422e8f6b0c75010e0c582b70086055a02bc23b0482327202ac273086e135430c8118808f015402b8ef9008d015e002800900ad01562f385e506120bfc02a8063000e077444588ab14d6273c0ea8aa880c71394277806306de3dec02340638bce179418482ff03c617f4455405989de13941bb4047808e2562028c6290625011e02385e70bca17a418584ef09ba0c2417b8051067603143c0805700b2018c0c281030202242c2c188fb135e02944e9806580123d32031c04700a20cec18585e50bce13bc18480c50f020bdc424807d117e08142f385e51092014402384ef06120c2c19d80c50f0201fc4b5831d12fa12cc2f489890856015c18284eb00b2044403e88bf01aa01b41da818f0bb6139417f81a7048e216447a806301de03ac1fb80030a96203c1ee88ab05660d3c0218f5306da12544ad40638bca179c2f4898912ee156453581990a9622aa02cc30500c60bfc27284eb07ee091c02c40638bce17942f489890f7e10dc139804700a20cec02b80d500da13bc184830b018a1e041da821f031e0c5c2ed84dd05ee0f2420d8f59023225f4085861f0c4a061439286d70d861bbc203854d0952148c4c08477074901662f285e711ea011c028833b00ae13bc184830b018a1e042f4898912ee15644d680a5139e002407e40578bce179418584eb09ca0c1417f824b0246222c1ff88f50f7e285c072897680a3014403685e70bca250c1d885e9131210cc023831706661a8c36b87070bb60c1417f80570496222c7b988f480af011c19184eb09ca106c02b83f7000e047c07c808f000501462f385e51286011c2f4898900da0c2c27784eb09ca0c2400680c50f02))) (q (ReplayFast.packedGroup 6 0xbf42e1495b871a295c52c841b12430c8c1ee833908dd01e6490806680eb01e400080748ae7019c1ea857309f6075c4ad8ea106be1fcc1a3844b07b60f7c4c4831492b7256c1ef89870d8a2b7456d8337067229e24c3c1d706be0c5451689870d31261623784f3082a0f724adc1d70fe60f641ed840908960d1c1a4835f06f22b6c56e8321066e11ba2b9c06707aa256c27d857307be29dc4c28ea294ff16bc2d382c10b85261672c823b130a033c0658bdf1a5e01946564a7783ae0d7c53b831494c3069c28945738aca13ec2b981d70fe60f640eb83db08960d1c1a4835f06f210345698ad108de154422985430b1e144c0d3896a8ae7075c19385090ae606a475181e90396195478b8ad71cb1256e03383d503ae1fcc490895b12ef112c1e9834906f20c924adca1700cd09ee13d858e9243106c1ec438d871a1b3e19b83208ae7075c545406787aa019c4ad8db900ce36741af8a6114c613ec6d28dbb0ae607645d88977068a0d1c1bc844b06420c9419b83390d9e1a4c77989ef03d2073c141813919d600d40a48147098a24824f7c1a90a1e150a4bbc6a70d1e0d7c18a83ef18e2019467586f7819e363a2b9c4fb1b4a0d7c4bb86930dee27bc1af86a70d621b6c2f885210a3e072c2a481e90a8206b42e2824d10fe0c541938555064610042b9495b83ae256c757835f09f63b2c516890b03960de40f48321035225ee19381af0ca5256e53f84fb034225ec0eb8aef15d63a741af8a8b12ee1904349819f03360c544ad855b1e6125ee0eb87f312f6075c54186551e2e067c11d8e5c9507075c0e681cb03d206a40d7819b0c821b443658be11cba0a3c0658d3100ca32c253fc4fb1d9a075c4bd8eb08bdf17bc32043d589fa0f524bacd8b019631b2365c1d906c625d21eac6cb07aa35ba53ec347089629f2365c4fd0d9529f61ed8a7b87be0c5253cc46f142f106c1ee46cb87aa019c6b986cb1ad9263e23c83da8d970d7c365834506f23d62365c6a70d1e1b3c362c41b064512261fa83da87ab019c0eb83d506be13ec27e86c5160e29fc53e897715161904349819f03360c54216895b0cba195478586db068a0d1c28f83a909561224365868492b710b4134835f03ae07340e582ab059a3d4410886a70c9e0d141a3832f0956122434546c58b22075c1af895b0c8a19047968f0b1de61b441888315068a0d1c0e681cb0a3e0ea42558489042a083437286c5027211724adc1d706be067c0cd895b0cba19547968f0b0db60c4418a83470a42147c21680df0912156c34283f101e21bba4adc1d7039a067c4ad898f0462377a4c7c1d7039607341af8a8b064e0c841918379071a10241a286a70db63d4450b8187131e11ba4adc1d7039607341af8e0b15063d4454586a712b528b632e89c39e5a3c2c188895b92b60d121eac4fd07aa26be27d8de68df713ec27e8df688df118c23784f287ab0f54033841b09fa37aa1f1c5ad0b860bbc2ec43d583ae019c192832306f20ee419c83e307aa1974785834909fa112c1ee8dea87ab07340e5828307a90f8e27e8dee87ab0e6c1ce83e309fa29e453d84f308c60f5425085ac87c737ac0f68c4080cf13d403343cb838206a2033c3cb07c6019c27d80d10df623ee0698ce48df726a406686fb06f20c8419383110d263bcc35586d101a6270c634806512ea07645d546fb868a1a9c34780d3062a0f946ca44538382095c0d543e386be0f2e03389ae8663057c0a0429b819e362a033c4f5159e075c27d88fb0fe6034414d8ea115f22bdc6a0835f019a242c78683e3068e330414181cb0896114c22686f303d22fb40d481af0386066c5bf86450c163cb4027804d0622019c1d683311e850a6e56781d7079613ec47d87f305360d1c22686fa85370d7c14d499783f606f60de81a891f72b3c1e581d711f61fcc1a38345089a0de419083270df6265c51646fb83ae1fcc1a2837912d609342c889770c82066c0cf81af035207a40e586550db6147c2908549043a0eac15a86fb041a155c77748fb86be0d8c06888fa934b050c0c9892182c213ca47dc0d3019a326c5e780651a390f2e202892111f6075c7c08ea115f22bdc1f187f303960f2c0f486991e4a26927c0c1d712ee190434987f3033e0f2c72c823b1d4523ee490840103ae23ec192492186be10140eb892105353df6308865c9eeb14240d54f7381a639b247dc37911f53dae0688f6381a6347a1f1c35f0cba19547968f0b1e2e1b6c18a831107c60d12786c35f03ae0734786865d0caa3cb47858f170db60c5418883e3868e066c28f83e107c60ea434284530d953d4e188804d0c1b183434c4f51859a3c5c34786db033e066c188851f055609a410883b11e6d3d1e192832306f20c9c48a4acf89fa2b3a7a0c5f103953cce0d8819a9bf707cc0e54acf959e37ea357c6af03ed2c1e27d8b069bf713d40698dde960f13d46fd4acf89fa2c1c5674d6f89f635ba567c4fb159d3c0e21e858e960f22ac2c881d7160e0c841bc8b0506be3c0c7864b0783ae2c1a781c1d70a460d7c4bb83451516190434986a7033e066c18a86db05560f941f1851f0a421a14777c5bb0e321b9a583c32715162c160698dd495af08ec0cf4acf81a6375a55fc11f152f001c0174a8b86be0c4453bc9770d2529461af8a49862a0f341a34a3183da072a516c0d31cc1285e0e685210506) (q (ReplayFast.packedGroup 6 0x13ec536434b90b20ebc0b4871309ba13ac0228859075e10940f4834d061617ac2f2853f07320de430d8405080627cc0e586570c1e02241a585cd00d90d2e02288f90bce179428a85cd0d420d2c2d386a30b662cb22e6c30b02d20b542e687270c7203440bc461b8bca17ac29f85e7113a22842fd851511020d2c2d3889b0b263e322fdc4fb16450d360b485eb0bca17ec30d834d0a81186e2f382ff05ee1b34564829f16560a4443d434d8bce17ac2fd88a30bd2229c0238169008a179427584dd03d221641d78425113e197c2b4853f073227cc1bc834c8bf705a42f585e50bf61504308cefb163d17ee27284eb008a0fdc18585e709ba21642fd8ad916420f941d7842511f225b22fdc4e509d601141fb830b02d217ac2f385e506120c1417f82f703ae29a45358f3f0a7e0f944b9851912960d2c2d3896f137a153414f8926861701142f585e716262a84185854b0c2217ec4514611861601140b48b151f0e2bc42f285eb0a7e0e644f68b13154215040f48379069a17ee0eb8a62869b011c0e586570c1e022404384fb05aa12dc10f83b50e460832185c0451632011458985b30d9a2c720b4c04502d20c2c1a685fb0b662c622fdc30b0b2201141a680470bf622ca1a6c30b069a05a430885b314d6185e0eb8aa88c231394275804507ee0c2c2f585e90bce179402385c709ee13e429985250a6222ec4b989651e3615f42bf861115fa2a4c18e8a608c23179c2f485eb13060c1417f8559048e23ba256c0470bd6179c78688b8869b0d3425685fb808a17a42f2857f09f22a12256c34d075e13e436144298da2147a1d7c5e90bca3dda1a6c30b02d201142c8834d069e22cc2e385eb0bce13ac2728b2d0b662b8c1fb83e50a4a25ca1a7c06d0a2a011a1a6c4f516362cb42d985210dbe3cb478f8ae286170114366861682d30114561406b89ea2c8a031c6110c89016601e847706ad01267be8088808b1c4418482ff05ee01147af867f1eb20a8c024884100b2082c522861b00d501667af85e90bce179427784eb09ca0c2418282ff05ee00ec1aa80030cb20ddc7c2800900c20cfc1228f13040e1e041ff81a710d215fc2fd80590126145c023852b123d0166486852b1221012638880450cfe3d7c17f830903be0bdc15185eb0bd2179c2f283051082091c437887d10ee21e443d88610a560eba022c711079217ac2f384ef09ca137418482ff05ee011420d829f00b2000c01e803b006e0d341a788411e960614061822102d601244dc886d10f61f3c43a8813092612b42c9812b05aa018a02cc0450836107427584e5000205a41e9835700b200241ff416985fe0bdc388829f0bd617a42f38309060a0f6c23b834b1082091c0ef816910e2218443b887910da21ec2ac8515164105a617f830903be179c27289b91f0a00240b4807506160e6443485fb08521e5e27b8af48bf717ac03689230f52232c0728a1a8853146428b891881272bd456c832d135501161ee834f0bd2000c1a5847707b21c442f584ef09d6139426e830905fe0bdc1ff80d501ea1bac7c4800901de03cc0c2809303ce031c1ca833f054626e442088610f9e21cc3cb887710f221b43a6886b10b609b421482150762011400885fa926f17ac2f389370a2e24e24dec309060a0bfc17b8b2514de075c55649b99ed226f452981d9137126f60eb81db13792b96588835f15c928de0aa8f950c4d12a62548a369f2b3c640bc4f938522073a7c8c5e70bca169c2d4844b05063caa7c7c24103393e3627d8b2e9f17194c529407980f20d1242cc5eb0bca0c2417b8207040a0e6429f46cd85fe0bdc42c86cd05393e2627584e5000e0ffc1ec4f6f9ede0c427c3c5eb0bca0e4c29f46198c32073a32dc6ed0cb53e0e1f283d09287250c0e64ab18336191455886409f0300740634f518e321a1a7a0c5f30c593cd601c814100ba0262798c0d315413bfe77f865c9e1b14ac45d4ab19e163bcc1a4854d039914ce299852900d924167808905156122be1a5847c80d701ac45748b588460c92035c5eb0bca01ac45a4a1f88460c8a459cb1b0b8e2c72035c52b1165016e035805a9437287c2e38a1a8e471b9439185cc8bb713dc5744455880e17ac2f2888f0a5a224a1d7c557164d0d9e24985db0b26115403683af06ce1b54219842f06253c1629e85d89ddf000406180c1045600ba6f7c4990905024e583809701260d526b7c097160d31ee7bd8184966b089c2a94b0785c20612013c02704fe048a57cc44108720c7a57bc0a101362b6e11280c695a31c643414acf945a0732545c47907b929f61af8a7c95070aec14e4a79997a032c73449c983b2072a35ac9c9138e0c321c3c3870d6a083253bc0d314cf033464e4a5786c60d7c5e749ef887e10924c4cc2f065a2cd24c3c11f01f9117679a845c930b03246694977819e2f524adc37f06892486353868f1ded1b2e0698de08d2f034c0668c7a8ae70764026450383b2274a03ccf410d61019e27a80790ae6019c27d8da914ce29a414dc41b1eb20c8c1dc892080f301e4033857305350f562818542853713ec6cd83d507be0d7c14d86970cb90a6e1af8f05062a1a4c36886cb05362ebc674806512e90f561ed8479053633a203cc3d500ce15cc1c6807907be256c1af8315145a1a4c3558977068a0f741bc84091ebe0c844f781e9039e0a0c2d684a1130a) (ReplayFast.packedGroup 6 0x150429f8207000a3e14406899d066a0d2c28b87b70eea004400789370a1221521a5c5e50bd601ac29f8541101a13bc02284e506da179c3dc87770022003c49b850910ad0cd64ce82ff0612077c3a887990022003c7c5420780da3d340e4804509de139426e82ff05ee3c9c5148aad09060a8c22d836d03a7179c350894f0b2a13420e4caa506be2a62036c2f70bca17ac035853f06f215040f4806d1f220bfc18283090bce3c9c79e85a708f23cc2036c06d05fe0c240f3804509de13941b985e50bd601ac29f83790bd2179c18282f70392074c5928a6f13aa076c1a28889110e100c35341d3808a13bc27283730d4217ac2f2806b0a8207a429f837903a616cc2fe8aa483a7011427784e506e60bfc18481e70bce26e444441c98bca17ac035853f06f22c845358ae1139e076c1a286a71e2e1a3c0cd8311064e3dc20b4c1d900f101b6184830505fe0bdc036836313f20d7c036cad906c2272a035c06d0a1201aa049c1a7021101b6022806d153e01140368b0914be075c585806b035e066c3208ef30a66072a036c06b035e011427784e506da01b404982ff0612077c2f485e7164e29a456e8aa706be075c4448569110d024e17f830903be01b4277804509ca0db403581af03920d7c0e9832106f2024c5358169033605b61a28f0b0c89024e1af82ff0612077c277804509ca0db42a584ef008a13741d284e506da1a8417f830903be01ac17b89b90066024c296851710ba081c04b8091034e01d40b6807283a71a842f585e709de13741d083a7066a1154202851883930bfc18481df00da13bc02284e506da0c1417b8f3f1532075c2a581c909ee2b4a0e4c9050bb5024e277804509ca0db42f585e7060a0bfc0e48953069603d4125406d86120bfc0ef806b03a62c7c02285e709de137418482f7154a01b41ae83a1127622dc04984ad0386081a1aec04715b22c8402285e709d6139426e8407164a171c5918f0107ee2c4c23e83e508b225ba0e9c379064214d2036c045163e01ac0d784ef09ca0db45908ad9075e01b45328525008214cc58f8aa50a560d744c8806b035e3e445928ab103a6153c37788f10d6614c42ab819d0c8a3cb47858367069114c62f485e506120bdc45e8969041601ec04888c70efd14ae296852b0bfa15c2036cb1f154a01b42988533080e17f459245258bd617a42f386a10a4a254c2b489508ae33e4459245698aae1554412454b8d4217ac2928884875f29942f485e71372272c0cd83610c8a22244438f2d0aaa0c520e4c5eb0bd2179c4a989510aae234a0b4c617164101ae0b4854b008e14942a583af039217ac2f485e70bca2594035857d063a144a035c5e70bd6152c1d78965039201ac2f585e70ae2254c2f385e90bd6260c023804511fa144c2b4831d12f115c602284ef09ca0db22a5c3af039201ac0b480450bd617a427784e506da152c289857100da17342ed8951128a0c744a68569165a16cc59784071555176e02284f511f917362f585e90bca13ac272857d1e020c741fb8963128a25741af855515c115c628a84ef008a13941b685250d41152e0e4854b02d20114778454b808a3c0442244078a663e42202c1d711090ebe277804509ca0db40358169080e10141d7451b9e8a1a22203c531008d10162958628875f14c403641c980d601140b485e70bca0ebc2d385a908960a0c202840708aa14640eb81c90cba3c2c2ed83470a620d3a28cca9f06fa2a7222aca5f06fa2972202c2ff0612077c02284ef09ba0e8403585eb0bce1394202889112ca14641b68946880b0bfc18481df008a13bc26e83a100d605a4272851b05fe0c240ef804509de13741d0806b02d217ac272888f0a2a10121d7c2ff0612077c02284ef09ba0e8403585e70bca0bdc1d78a5f153e2c440eb84551122224c2ca829f10dd11560358045075e2a7c52f81d716220bfc18481df02d211542d98b0c88ab17ac2f38454875f0bfc18481df00d605a42f585e7075e0df47b28a9d14ba075c3528455808e14ac45143af85fe0c240ef804509de13741d0806b02d213941d78455116e146e28d840586da0e9a1d7c2ff0612077c02284ef09ba0e8403585eb0bce0ebc4de8aad1122223c28a8078875f011427784dd074201ac0b482ff0612077c27b8a5d0bce13dc54e86a503ae2242035c1690f2e05a44aa806a869b3cb4189434b8bd617a44a8855512910c2e01a815900ed05a656e85eb0bd2144c1938a69008a2c2c58f835f06221a4c779816912aa2bec55384ff03ae2a3438181ca82d317ac2f484ef008a13941b68b0b163e2b741af86a10bce0c2417f8b290ace255c4a8851703be221a022c54b008a05a47c38a9d0bca17ac2a08859075e13ec5554169808a05a455340458ae20d2c7c3816915ba01142028b29163e0c2c4e683650ace1a82185c16906963e1c1a6830a8ae30d2c7c38169061613bc2728377069b033401b8f67142101161a5834d1f0e0c2c0b480450bd213ac2728add07ee2c9c1f28898880b25541a544038aae18f21a6c1691f0e18421a5c1690bd617a42f2834b15f6150442c83af15fe0d3420185710ad622a2201caf503ae29721a6c4dd09d601142f585e502d20d2c57d854110b20ebc2128af50616139456983f715fa29741f281d711290d2e18581690bd617941a585410c3d0d2e42c83af0bf60d2c42c83af03ae)))) (q (q (ReplayFast.packedGroup 6 0x9143cd41998332032c557419981ae000407a8009000a0adc00781990606064c17e826113410dd60e8819e856f0664181819103260c1c0ca86170f960714049819303221f0c0cc8303032e0bf404c87d700fa278c130c24504721f620ccc303032e06440c98307032a266c007810903321f0c3e581c5034e026413087d6833306540c8899b0212003c1818197060e03840cc884b103a07140d38099115a098603e89da83330c0c17e824481eb0c0c0cb819103260bf418382f5138218cc07a87430f8619343008197032203d43a181930f86098430888210c66193440881a7102e000404c89b1010227044d985fd0d3a0bd4183830305fa06440ca819881eb03d4319819703260adc06b8734856f03d431989c106060bf418382f50c36193415b89bb0bd609340d286590c910ade319864d01ea2704181819705fa0c1c17a8195056e264c01889b70c2e17a40d385ea856f03d432f863281eb19cc181819105fa0c1c17a81951366001c4c985fb0c5203d431e8199821626fc200831b138a106c06986b481eb26cc00389930bf618443198001032e06643af80f50ede124421889bf05ea0c1c18182fd136e08d433286630bfe3c5c00b819f04de0adc0eec3a502ad066600389931382064c0ca823701f60f7c0cc83750625066617a830706060bf44db8197033207743a746738c6627040cb8193032a1a6c34f868f0cd219cc32687350c2218a406b89b306260f7c07d8237046a26fa339c69d0d3618cc4e0830305fa0c1c17a85fd1366196632c89b68cbf035c2fd46598d1e3c5c18980e5033917f618182fd060e0bd42fe89b68c9b065c0ca81af001e00c44c94633832606543c382610c221e8412f86328c7b00040cb819106f201fc04d89b08c6706540c889bf13a2042c06989c7083613ec4e24629800206440c98283025205044da461f85aa1ed230bc0e301c20a2a2fec193032a18fc348861e84c32704181819703220bf418382f5032a26ec2fe8031132609844d989b703621d24408861b0c52185c0d246298326065432686491e5a3c5c30fc313033a0f7c11b80fa8c3700040cb81910c35098631486330bfa065c0ca803113260354308861f13820c0c0c882f5021618e43d683e7138e1014130463989da139c33a4633832a06443c880010326050c3d7812b136918a62fe8197032a00c44c989bb01aa184430f84ed0322139c071810b0c52003c42984ff07f2106c4e2462989da0c0c0cb84e705ea1dbc1fc8621883a098230fc197032a21343d0800f0ed118460c881950c2d17f64dd8191032a17f44d986110c2f09340844611835e00040cb8191032a184439687910c2e186e0f4807d013226c230bc9c106060bf418382f5136e069432686491e5a3c5c18980e7033918460d789c106060bf418382f50c03038c070828b136d17f61818307000e07122fdc00d0606065c0c98307032a1cd43c3800f0f9617a42f581a7038917ae0ca8191021117a60c981910f86065c39a800101321f5c03e89b08ae30ef42b845e784fa09dc0d541e586760c820f0c1e105f607922f2c3611ea5176e017802908760f1418645cd843e0ed4106417d80fa0b4c0be4441888210e419145c980760e541aa45bf87320d522d4c25b035915e617284cb030915c61128091018515a625e85a50ba91496171852484e30c8419284b904e1153e2d985628a9b129c080454b840606b21bac533002d0dc61ba84e306e1151601081228a6b131c2eb45338c021a62298c6730c6514b60528baa8a570cb41884525898e3c1228cc27f021113ce23a83dc89df070c0d44271887609c2275c3ef0625139614f814089bb10e4268c4c1061912b62e7857c895311d41ab446f86be0d1222ac03b06ad101e2bc827a880b10741ec44038596098c34143af88920a0409143a782c6002407b414f85d20b9c0a783a58c4204621b3c1d90ae626040e5435d88ea0f6a14dc49b093e0f6a114c07700e208a406241c1838209640d54045808a0a6a1a7c04513490d2e022846e8533011414c4271808a09c219ac0451e9d0c3602284f2854f011418642a5854a0bbc1534309808e20fa182c12b0fe10bfe2f7819e85ef3cb437a428b8fce0c4a0c6c3790319081e25b82d50b91074e23c8142839301fc03e8078831b07a403c406d83ae25aa035c0390b7d011e4968129100901160368045008e2c3c4aa804500da17ac2f2806b0a7e13bc26e81c90745011e022806d153e17942f3818d0b522c4458485e906120bfc5868a5f03be16cc0eb80470ace229a0c6c06d008a06347ad884483933de457484ff1501063617f82f7053d01b602284ef09ca0db40e485e50bd601ac29f83790a8207a47c8806d0a4617a42f3830500f20d1435089bd0d6217f42f8895312ae073c10c82850516074c10380051f0a20343dc8777031a09cc4f44305839217942f5806b0a7e0de42a081e91f22011419a85e50bd601ac29f83790a8207a40e4834b00da179c27584e5060a0bfc1a78ad9164228fc032854507fe283c12583ef11ca17f4473434f8bca17ac035853f06f215040f481c906960bfc18481df00da01142f3830506be0d3c2548a5915c217f403281d7140e092c12088648697116c14a8f2a866b2b9459241d3850615340e94207808a139426e8f4d090507260368a9909de0114272836d03922a942f585e500d6) (q (ReplayFast.packedGroup 6 0x13c41838553032e1db40c88829030e04b429b88b11236084c25a83ad0d1504664ef858a81d70bf427385c280ab065409587a7001e24ac05981930fd6065c3b681911052061c17e84e70436087c21b8273057201540ba817305da23c47bf811880ab0ae424b83b5043e10dc139868b09aa05c43d288c7029a0152007c0b3025606543d381930fd6065c3b68191105204a42768303030e0bf4273800f04de099442888f70a1a04c449487c9076a170c2c78511008e15944878497086a081a059c12b032220a40c982fd09ce177c10d400f825609ec1288133032a1e9c0c987eb032e1db40c888290252061c17e84e7060e0bb434188f1023a1c64487813710a2003c2e180470a16125c0758929076a145c05988750082079a09bc12b04f60944099813684f70644414819305aa0b443e4813111ed09460c9812b0fd6064441482fd09ce0ae410dc5c3008d04de0ca87a703261fac0cb876d030e0bb408e8511121d04767bf88f1086a0472099c1970eda086c10f88510a1a24a2098c4ed0aee09ea096c4f1060e14e42a9411d80220ecc08e814d016504ae0968191032604cc3e2412989be064417a81950b220ba42ea81290aee15d4086412985d2139c17e85910b8206440c98129025604dc09885970f8d04ae2c884df05ea17542b285d7032e064c1758251051a04ac39983b5075a1fb429b87e884a3094414342eb8322064c416812b0fdd0a360cb81910e820ed41d6882b0a6e209a143c191032606543c2812b0f1d094622b8451030e0c1208cc8c7029a0462094c59109be0bd417485d50aca175c27382fd0b8206440c982eb05260a1c14683e104a2200c094883c84a30c242b28197030e064c2f08273086e162437e87050e1219c42f9888b099a0c142678129096a12cc39c87fb0ffe0944109853d0af61f52267c523032e06443a285cd042620ec29c8818899b148c0cb8191099a04a43a285cd075a20ec29b8836899b148c0cb81930e7217341d688010a6e1fea1f0c29509ce0bf42c885c10322064c1f088050b6a2a8a1f0c129092e20fa184c191032606543c981290f110c162f08273086e146c2c442eb8a46065c0c8818703260654414876d125a1fac3d3892b0bbe125c13984370b121c1438385f30b9a24a429b891b096a0eb436a42e98322064c3e484e705fa16442e082eb05d206444148193024e1faa175c191032616642ca830885d306440c98593060a20ba173ca35136a0d8c51e42b788820c3214dc29b18ee0f9c6cf429b87ca0fa4635426b83aa066a130c18b031e012a125c49d02d5091612f854a842f0c8c1dc832483bb0d5c1db8358838b07641b1847e834b00047b0417d899617520bcc3b705360f7426e83da82af001477c415183b6066a0a7c5cf0a7d02be0578aec822f065c0c880f5872a026a073c5b307de09042b140af88ee28ca055ca33065a2662049c191032a201a021c4ed032e064c273819501ea002402187350e5a024c07183ff0edd024e0cb819100861d0c0ca872d03261cd407a800900020bd419980930c721dbc2488431021202ac073811702f227d425b8141015e1dca08bc19703221d0c0c981270e69039e31a86371e72188c0ab82eb023102be2bd856881570b9c17481dc8127065c0c8874303261cd40a18771025627d2021c0f5000a0024000830305fa0c1c17a80e7132a262c50289f70156003c0498043099e122c248828b00a209ac1598217015e049c0a7868c815f06440ca8835049620ca021c00101ea002400280e70156024c0218151032213b4273843107fe20ca021c00101ea002400280e70156024c4ca800f140a0bf4181830705ea27dc4c58191030e064c0ca81c5099a134c218811706260a2c02886910566085c021810b0212192c313862d0c5e093478c85f705da05f405782d502e206944fa89fb0286050412f86390ad224fa0e2c00101ea002400280e70156024c4ca800f056d024e4ca800f060606440c98307032a1f2c0e28093032606443e18197013209843eb415181ea002400280e7132a02ac00782fd06060c1c4c58191030e0adc40881c50bd6069c40b821314020914067881d02a2053c13582b313f90ade17e8303060e0bd44fb8191032a049c0a8814f0c4e18ac0858f190c4610040bc8119096a09ac0ce863f0d3a0c6c504841b141a034c50040ab8322064c0ca87870f22049c055426180fa275a055c19301ea00240738001032227d40a180ab032a06443d6824b8c72042a055c1910326000407a800901ce27d40a180ab08f20c0c17e84e7032a098412585c10f36156c3d9426181ce03d40048a14815700040c9819101ea002407389f50282050c0ca8787140a13b426f84e7141a0fe43d6849107ca0544317872104c211f405589fe84c316442d187b303330ae42dd40ab81ce06540c9878701ea002427684e707f21eb424881511e72283450283e1000206444fa81410506050c2258791131600144ca818708f628740cc807d0156186425b8686833306440c9800101ea002407389f5028611ec0a081950f22137c0cb82f513ae026c04c839904c2175c30f40e781ea06640734261832a06443c882f50c4e18b478c85f702f6231c25b87b10f6a14ec2d2853481cf0004004819503221e440c9878701ce050c3d7812b019628aa073c19503261e1c181819105fa042c31c87ad01ce) (ReplayFast.packedGroup 6 0x147a2e4c5af09a9170e0eb81ca8b83248423745b587de324a2d7c35f1385168e31886c08b3315a40cf4595833e164e4e1864487370e6c192457f88f60d5a07dc19505fa064c181824701f515ee0eb8724829b076c0a6457786ca2f9a0a6c365029a14f418a435988520c52137c07708e2119c0bb4227844e086a03bc35900ee0d5a08bc11704dd15d61498e42881f0ce4207832284df17241ca826e8ad3182c32245659de627222a9c1d9039914f6306804e8a6f0d940ed804e8a6b173c2d7451b83aa25aa28cc25f12d50476115811c8a2f00a408d802e8a1b0f9c286451183aa1c6c13541b98d0a06e407686f08a1b0f9464b450b852236fa25bc58d096d13ae23d835889bb028c01644d583ae24c2269ce391a720a3c73244d184720722267c2391de9133614781cc896f104c25643d584060f544be44b3805625ec01444af8b7612c47a843fb87f6147a254c3e500a1121e19684ea890b135c27183a0885310a4349445f88720fe222bc4bb1bdd11560628074844f07940e181a9035604a41134177806e05dc186838906a901de1c8817680df01bc4f5807688a3064c0cb806e8813097c036440785ee039a201c5b30b390ff60cf852107f71b44320436986320d12160c57b0b5e169c1608f3a82ef0da40bb433f867e04d21c1c2d707050f861ac81dd09a10e2e12b851903550e0e16c81ac869f135c26c83fe867f138c27483fe858f173c2d34073837e06aa038c071058e01ca18ec3d9067e0f7207bc195032603da113c31d044e0d3a1b9c25f03550d3e18e8513077614ec2a9433f89320ffa18fc40906720c8a185c69906290c2627d8c3c844f089c289430584be06ac283841d0b010bae50f825f1ee90ba60e1802e85cf097c2e781ab0a0e15fa0b8c5cf02e10b56196831285a707bc61642d18672104419142cf8932127c1ab42b787b2126415b417b82f63082146c3390a020c3425e853e851300dc1c5836906a90a1e27d8c2684f70e4c1aa826f84e20d62128c475095205e41ac4249819e30d20d1c1cb0346066a10dc33b0645081e1fe84e107f5079e369864283930a440c34199852207320c3c1d71e461afa0bec393116905c601b817106ad05ee0698c1882ef0dac18641758902003a0b8c36b14fd051621f831e826f1b443494135806a0d3a099c2ab080502ce21b80b28263125c0cc40f5807603d2096c0090615045e01d811682570b940be4129887a101a013c447004d04761de80c2822b121c26b848481d7097c0d640b384e61622055c03706ad02a620e83dc814f10641ee407d87320d62023c0cb13e9003e0c88193028a003c51e8a2701d60bf418381df014e010403e800f0326011c0cb874d0eae1cc416784af09160abc51b40a780fa003c0c88193028a289c51e819705fa13c42738307136a078c0ec80a706e60b9c3a840a78322064c0a2800f00fa0c1c17e81e3147a289c4da81d9032e1d343ab80a70b221cc4157848b008e12bc0ca872b06060d0422f86c90c62054c06a80e104921d2a053c19705fa139c2e08a4f0b2e1d6203ec00f0322064c0a28a3d00fa029c51a80a9006e26d41b28a2e81530d6c1ab40a7947a0d7c517407d8322064c0a2800f147a289c075800f0322064c0a28a27008e28f427884e7014e01f451a8373039201044ec8033144e07244ec8197032202a41a386b10be204740e540a9944e02ac0e484af0152147a055c6df0dc23c2c2f883450166072a054c8c70c263c640bb407d860e0bf40ef80a70322064c0a2800f144e011c27884e706ee065c0c88193008200dc517806f0012001451089f5008603d44ec807d0396197432a8f2d1e2e0c5406f819e808728bc27684f101560cfc02140a7801e06440c98145144e011c4c6818705fa0c1c0ca8129136a078c3e88799110621b424584af059e0abc0958a35025a164422a845f13b21b2436380a7015218c44458687022a054a096c2fd09ce17045278597111104ae0e4817b0c6a3ce406b81528253065c0c982fd060e077c03a40eb83ae288204fc38303e601e202acf4102a5011e02382fd09ce0152023c191032605140078a4f147a04ac0c88193028a003c52784e705fa170404f804709be0bd441f882f0b320abc42485d70a4603ac0948289145504a60c881970e8e0ed410f81871e6d03ae0ca81910f2a099413988230262211a059c1e9032e06441bc80b2813f003c0c88193028a065c17e84f109ce0c1c04f85c1149e04a42a98133107e20bc3a38599109204b429b80eb0166206a099c191013e003c0c98145149e28f4095c5b3148d04a6415883b0b2e210a04fc5af013e064417e84e70256236409480eb832214dc0758838825723640c884f1060e154c095409f801e06440c9814511b216bc1bc8197032204cc096809f13b203ac3a38081103504ce0c8812b85fa139c094c5c3108502ce04f80b2823b07a404c40478326064402380eb0f8d02ce04089d8808f06440c987c50f82051400785b10b2e16b4527400f808e04e400740558b8616b2023c00f0322064c023812f0f81011e09a800f8322064c095882900aa24a400782d505a61f2409688b0801f064c09587eb032220a4278830700aa24a42a980eb008e0ae424b8523032a1e9c007892b086e09cc05981970eda04a40c3811d0f9212dc2e587270e521b5444583ad0426246c29d88b0823b))) (q (ReplayFast.packedGroup 6 0x185e0668e268b6b16d471a83e9191914362868e368bdf034c65345db893e03fa2dfc1cd0caa3c5c56b45898d963832294c7d3026113c672f83611ced0bb6176862f02a513b60bf814089cf139c0ed81d51a25139e5d281d7173902c610f80b089cb097c20e8405021e04441ee80ef0c05137e34c8f250d263bcc288448b89760c920e9c10b022211140e944519c2611441b0834100820dc42458d75008207540f0886304763772259c1d515ad122e1b08a87151208dc6ba81d5033e1914320860b1e5a3c2c779804d009e0c541a28659039a0eb4157812f0922120e0a9845787d612ac7a1445181963772200c1d5033d0f4627d8e1487473d6450b841b008a0b4425d83a3042e119417e4241823e042a0dfc1bb037e0a9a11ec241169e2d4c11e8b3684830f445b7824116710f4611d823916750e8e1ec845707b90dbe19d802c8697034c685434381a634720a7c3b90786053a174c28908ce0bf2167c2e9142d003e00782ce8667003c32f4177801e05da137c00f04dd01de007807684a3003c128428d801e0a32186c00f0c7109ee007827a84e3003c1384307801e176a0bcc00f02f1011600780448607003c1a54299801e0a6217ec00f06190a9e00782a685eb0f9478342e988360a8a15bc11f05d10a8e00783250976085c15b427989f613fc6c283051ad101f601d807c830300e40c08af683c705fc30e81df8216074e13c8122832f067c0cac56913a5064e20c8a8a83230df4312417588b20d1a09ac03b0b7d03ee0ea85ef04d503de1ef8f06815f197436f89c90a52147a049c6b1068901d62d983fc808f11dc01e81428087124424583d0801f010c023800f026a26fa007c047001e0bf417a8075053a06440c984e480eb139c278807500820dbc0ef8047001e010c0cb819103260bf417a8a95053a2aec5578a5513c6050c7ae836103aa0004057407b8642109203ac047001e06440c982fd05ea0a743528142808f010c023807b00ea2aba03dc47708f605d203ac043008e01d44df8a95032e13c427381df15760dbc1b0807b012600e44f18a5503aa3d74057c4b31341024e03a8abb137e2a54225819103260504141861114a901ee021844b1576011c03a89bf06c20d1c35686b700020ccc0e9840115823e0c56540758896065c0c8819305fa0bd401a814103a601ec14f8ac1001211ec50081df15760f9c03a835b1e0d011e0218a2b008e1a3203dc1df08a1011e0218093156a06440ca810b083a13ec56640438906024c021804701ee11e405740478086120c04983c905fa0bd414f800f008e01ec1518001060501ee0218483012603ec0678a3300f60a0c007847916060a4454d407b819e28cc03d89a709be065c2788a9b03a600f40ef803515ce0e8c4e280a503c6296c0ea81cd0ea619741a1860b13a5078e0e28af281f7279c057803903a502be0678a32808f033c057404381ee120c276800106660f4c0238043000e1a8c15140438906024c07b84ed0d420ccc20e83d3008e00042c480fb019e0a8c27384f106de065c17e830708f2010c4ec8999146a289c5108a2f03c63d7207dc0090c2d011e23b804700121a2a023c47701f6001c02340fb81f6002a276c0f7090606440c98195021610741e980f90c2d0c0e2418303032e064417a8195021200a408581c30c4103de17e82f5001e0a740c881930906050c18183db000213b417e84e7048e03dc1ff46a585fa0bd401e829c8d4711e434546178196185a350c4830606064417a819506661884084461789f62862241c0d30c2e032c506417582ea06440c982fd05ea120c14f803d028105d626f81748d3f0d8c0f6816889cb00e40a142a38546074c24142a389be0bf427382f50545120e26f82fd09ce0bd414f847d001d074e0c8819305fa0bd40e984e485470a8c241800e8d373bfc0e546479eaa0fbc323468d81a22b02345c68b008f033c023468b9402032451541df85fa0c1c0ef458989be065c0c884f10132026c10183a0826b13b426f819105fa13c417a800f026a0a72259c197032a12ca129c2530b111a261b08f06821b111408646858356088c0d6443f887e11141ec46838456031a33ac2950522339216fc2df021d090e131822d048519ce3398ad514160fbc58b46738ce6280c1f48ade8ce70f941f38a128ccb107454545cb806e20c2100c2010b5114ee2e581ca87c3380c6f48365176d0b3e16783e087770eec29d8b3480bf017c00143e188720f8232fc499087212e4186465986c20d1a326cdcf01a6372a325c1ed03e6382a2dac3e50b6919260ed819e8aff0774253837682ef00d40bb435387720d4a03bc03700ed13ae01e857e88e700f4275417782ee11cc03b4145888e051231ec159028105de03b846902ed18e601b827a8c6f0e4c190463587260c92319c1c30355137600384dc8ae3079419d81c3000e15c2318c3950649045e01d81168c5309740ff81ac8ae306a42b8802c8c3f08ac062461b8986174a30cc5c70c31176617285d88c2f13b427383f701f5184e1498e548c230d840ea847e85430cec5a2417585ea139c17e82a102e90fee1fd819a8c03180427c84f51a0d18066b084fd1a0517f611d81c886a7138c26d83bf09020d4a2fdc45b068d17de1ce81e485b70b6c2ec45eb894a0dda2f4c39d0406150a2ebc23d1b55095e21182f280e7095c03945cb8e16) (q (ReplayFast.packedGroup 6 0xd8406580d3060333440328bf8832f01bc06580d3032e3b24668806506020de41bf837d189a3b8c1ea8720860313fc70480bd170e0cb448a40bd838602f20cbc19709fe05a403780cb01a6033c18043a583b63dbc0cf83fd075219142dc85b70c163cb4785804f1dee120c1a3419782d201bc06580d3019e065c180ccbd15de2bac0ae8ecd00ca2fa40ed819f07fa19142dc85b70c163cb4785804f009a3bdc371834702a60eb422b419780de05a406580d3032e32041b484d51925065e0b480d309f60c0411d8eed032e3832180c4fb09ee05a403780d302da076c1d2806506010e960328bb886d33cb47858369062105b67b7819f063205b20cbc4fb09ee01bc0b480d304be0194383830082d305dc03780cb01a6065c6d8850b1b4a31c46dc8db706be13ec27f8dbd1ae60e94075824503d230446c0837f02d1142e06980cb0aca01bc1b0850a8acb0e94638450b81a601bc6db8f47145a108c6de8d8103b2019c28581cc8a9f3bbc015419781a6065c27b8da4832f034c0cb84f91ae5065e06984f505d636f20bbc0d30aca05dc6d2871b09ea13e46de82eb1ae505de2b2803d00de032c06986fb08a605dc2cc84f50e12153c41886eb032e3b347648ecb06ca076c4cb83fd0b6216cc768847b053216b22ccc1770df601bc0698723022e089c1758c511dca3bb45c580a506ca076c11d859900991c8e0bb86fb0aca034c767825f0a3638ea0bbc6fb0aca032c069872309ea05dc65e806517d105de16882eb02ee2ffa391c565007a01bc06580d30e4d1bee2b2803d00de032c06986fb0e4613e4393c7090a9e20c403286eb032e2fa2391cc811ece2ee237dc56500de034c37d84f509f237dc7048e0d1c1e0d940ed823b143e0c9c7b746fb8aca00f403780cb01a61c242a788310dd6065c7668ec90df63b2c1b281db1d9e0ff42d885b31da211ec1634565807a01bc06580d309f613fc2b2872319023824706883100ca08ec5ad8bb90e4b0cb4389c3650e251c8e06980cb00de13ec27b84ff0aca00f4391830100ca33546688cd719a608ec1738cd90392324a180c0d317f22fec5ff82e706011c8e06580d30e0e097c66b8ee51dda20c41b281db04762e2c1968f6e8e0f06ac31981af0a36391c1b281db0ca60cb45b04565807a31c46db8dbd1ae620c4383825f035a2d44295806503d21a4c6c0856517611c8627f8e08832f045c13d8f67189e2fec771836503b6065a38dc03d1b4a09ec6dc471383b63dba384ccbd04f6334a375cb7b04f62e222cbc35b09d5153e0ae827b0a4f3b9c11d8db882bb369411d8ecc80df149c0698ead0a4e034c6ce852701a601bc0658cb11d6208ec0328be103b6067c322860b02ba153c75a415d97c200f44188b7508f613ac0ee835b06ee274c0ae81a51881153e0698eb10476072471a406f8a4e01bc0698ea88a4f01bc0618527019632bc27d84ff1d5613946f44527859e3a6a061c4770e120f72037c06f01a63ab4061806f019632cc27d84ff1d6e13946f640bd8352001c08f80bc818701bc29382cf1d3d02f67ab80290a2e02f4061452780de034c756430181a630045fe85fd179501be180806f0c8a3c2c06580d30a4e153c1bf83490dc6112c2cb8cb100ca2f822cbc3dd083a13ec65c806517c9153e065854f09f613dc27f85971be631f460d8683883a101401c817f0dd5165e1828c450e2632e475c803902fe003403283d512fa080c1c786830131153e0698c4109f613dc27f8eb31d5e09146f54527860201bc32086d10c8a3c2c30580cb01a61c6c2a78cb100ca2f840ed8363009a1b8c28f8347043e12ac29383868a9f0c0403786430da60d0406583a3195a3a8c11d854f1bce01942728bdf1d4a38cc1b180670b2e3a9a38dc30100de190477986451e16182c1a080cb01a61c6c1d18cad0e4201945ef454f847613f4752841d080a2a2c1ef854f1d4d1c860ed8363009a1b8c04081cb1c651c6e6588e9d00ca2f840ed83630dc6274c1bc81e516e91c4e65c8b79188a176e01c883086030d0406580d318d636741d18d9b09f613fc6d084e51ad901be06580d300de08ec1a08cb71d620e8c75184fb09fe3aec2728df080df0d04065819f03a2076c0eb8c8d178a002401a87bf02b204b47ab8f4900de0f0417d830106da091c2ed4711883a106c762470b9e1629f2384c477007a003c1ed470786ca0e960328bb085470a8c1ee40e381c612441d245418b9e15021c3c3ab070d1c0e24b82b902a91bf601a8033030910d60088265086a229237cc2ef05f6082a061c2250185175617185d48dab13fc69f46cd89fa39c22cbc1d9033e19143208f0b1de61b442cb83468d9710ec17e46c98b9a24bc05846c78f7e06122c5c26d0b15111e10f8f36874b0e940a9402385f20bec2238023018e048c06286c380123be235fc41b07ad023e0c483ad00fe12d404741a5834a3d5a224c3bf05f90a0622482810b1d02c61da80b08d6b1afc35a8e3d03b62f1a35fcda7175e07646bf46b583ae07545f5464b9842192c6e746b381a60344690441581a60344694439b871a0c7c17e84150735165e0ec86f90b2e07321dec3bd0d0510f621e810e8d4b038c42746a389fe39c2350c33705f91a36481819e85bf0b7c0c2468b9b1e0344672465f935a363a14dc29b1b3a36ec1f78c708c731f4c0a9462586ca2f4a310c0d118a9) (ReplayFast.packedGroup 6 0x65c27f84fd1a89065e167806f019e33ec27d8d0681730b3c0bb806f019e0f641f980b9000e002411781971a0a340459f8cfb173608ec392422f859e01bc067827881730f641f983dd09320b3c03780cf017208bc13ccce1046313fc674422f87b20fcc1ee8499059e05dc03780cf045e34146808b3f19f608ec05e832d19fa1c4c27b846d1736340c14482fc845f0f641f98197859e01bc0678197047613fc6a1419787b20f7c1ee8499059e05dc03780cf09fe34fc5a180bd036234ec41284f908da0d946a082fd05122e8205cc11f048212fc16f82fd01720cf4015417780de034c0678d31059e34bc27d84ff1a6e0c1467c416d823e001c1ed83d901fa03e420b82c5093a091c13e830682d30b3c67d83051a8904ee1b281db07f902f61ee83d908960f7c784406f819605a4061816d00de0b3c65d8197019605b40378169018631bc1678cbb02ee02f466781c9192102f6545841d09f63332037c169018601bc0b682cf019608c46d1406f845e20c4003811f0f7e05b40bb8169059e030c037813b07be09e405e8375064e00bc0d78825060215da1bac7130d1a075c5e44301904a13fc1f04279845e1efc0b68169059e030c05e8ebf09fe380a0ccc1d5033108be0b68169018608bc20e8279060213ec5c2430184f205a40b680cb046209e40b68169032e01bc13c832d02d208bc20e816d02ee030c38984fb00ca2fda13cc169045e05b40bb82cf018601bc38882791d8e263c03283df17ce3afc1b283150d32368c792830084f30b3c0618ec304f20f7c1ed844b1b463afc2d983010c82190c38786d30b36159c2af4301833e076c0328be6845f05b40bb8169059e030c0378a8b07b20f7c1178ec31d8e09e675f85b30ac61b4c3218695062a0d6c1b28be7025a0dd46d1422f82d205b454583d907be05dc03780c309f613fc13c8197045e0cb418986950da6158c2d98ee1060a381a117cb85060a2d620cbc0c309f613fc76e83051c05063609f824082db06340bb816900de032c27d84ff045e0d7c1ea8197190e35ec0b681db00ca2efa0cbc06f02d2032c0bb818d045e08cc32e864507aa13ec1808065032e15ec64c4301874a13ec27b83010af62f321d2c35f09f613dc020830103b605b2180c45306be31e46e280bd0402265c5aa82a70a56056c34986ab068e0d142258300845f13ec1d2822f06c20acc6e1816d03aa394a1d2c4fb074a019466d43a589fe0c140328c82845f13fc27d8bbb060a300a0c6c17702d20b3c037822f031a0e9427e8bf107aa2faa1d2c361059e13f41d28ed3056710741598404874b0b3c1ea82331b5a1914324418d845e05a4167817700de032c1d28beb197e37e46d38361017a2df435a819f0c8a182c02689d30146312401c817f013602640c68e3c874b08bc0b482cf02ee01bc1ea82330c8a0e946d686b5033d0e96037816904661b7c322835f045e05dc16786b5033e14846d58169059e01bc1d286a70d1e3bdc1ef898f0b6636ba1d2c06f02d208cc37a866b06be0b3c11781770196033c1a3834508960f6c1ef85610ac617842b685b10b6608d414185ad17e636bc58083a484673cb4385422f819605a4167817708a208cc22b822f030e120a1eac41d07aa1012241c065191d115e0b482cf0196115a228c169059e032c22b8169059e05dc01a822f08a201bc1af817702d20b3c0658a7d068e1a642258f250cda067c11a81d705061bcc647445181961a9c78b819f03ae3d9c647422f82d20b3c0658065197d05de0b482cf019608bc0bb8451090608ec0328cc289070b3c22bc06518d911465d7823b17dd0f561af82b387be0f742258f0682ef08bc0b480cb056608ec1ea806502ed0f565cc84fb09fe301c2728bbc856708bc0b480cb05662e4c27d84ff176613945d442b380ca065a118c0c307a908be1178169059e030c065823105660f5663784fb09fe36d42728d70856705a406182cf045e08c4065823b199609e627d84ff1dbe139470242319d8608ec6d1422f846205a403780cb01a6033c11782b304f2076402082cf0d6a31cc27d84ff1b8613942284279859e09e46bf42b386c20f541b082cf05660f7c18a8f070d26112c30386ab009e0d140a581a51afe0dfc60642b386c20f6c4c7844b1e0e0d1c35386ad1e2a1a3c376804f06220acc248842d02a618ac35d83f10ab616746c343d5890611fa117c06f06c208bc11881690186032c11d83d508ae39440ea83610c22120e0e6844b0cba0f6c7968a7a88af01040ed81e106e2219c0948105110e17743cc43d586c20f7407bc3d9089603da180c37f034a30520cbc4fb09fe31e41828c6682ef13ec27f8cdf060a32120b4c06f0196034c0bb8169032e0c04118823b19aa3b640328bfd1c960d840ea8ace8603065c0b4806f0196034c1ea8457060216bc322819f03ae2f2c0328c9288af0d842208593033e076c723444186c207542ca43d5832e05a40bb806f0196034c664806517ea0f545c1811f000e20c47ab8e4503aa067c3228f2d02760f7c22083f70626138c193854e8277001c08f80f901fa056c09d824704ee04221eaced503b60d94389819f064e19141908a1f0c163b6c4e984f518960e7476b419782d205dc03780cb01a6065c76c8cc91d7a08ec76a83d517060cb4389806517e90f563df80bd09fe38021bec25f0a35065e037819706be))))) (q (q (q (ReplayFast.packedGroup 6 0xc842af810304a615bc47542438b1e0a0421e40e581ca090a2afc10913de0442258c5e30bbe17844c143ad87560ea41d688cf004a1d8a21bc8e311d2153447988ed11aa19cc25883a9086d043621c810c8997132c46d88dd0aaa237a265c55f0996257a2afc5590ab6259a265c55712c10cde265833704062c1a2a8c03b026a01f41cc849b041e02840c184808a9f075c4a1454d927a23442ad89408a570af4153448b883e122a08dc06f17ad02360038986805f00040178029011a089408d4529807a094228dc32d0f79094e13382528a2f177c2f0855c8a23191432e85108a2b1c340b4451386c2164c135450d800a1852285c1af0a2d0cc634c8a7c84ff09fc2a242598072028202fc05f017d00d601a80eb04b205fc198415186ca076c0ca8150898b06fc0d44457806a18f2178c46105f90b7e21188b50482047c26482de84b307e412c82f08863097c08842e585ca1b1a116c2cb0459038e21880e28303136c0c043f58572115a174c47105d10b0e1fa828a85770b0c15d44c3873a0c82145c49b05150cde26585d8851b0cdc1464025878a009430f449583ae191432e819b033e07340e58269042208ec11f82cd0d0111361af81d71e0e3bdc22686930d323bcc3688f25039a072c290819b033e0b3410882b10b7609a4568424f878a0302116c22d049d124e26084c30a7d1116010810887d3034c6dc42db81360e7c16d434d858a0fa41f78e5c84e711140874057869a39bc02b8d8a823309cc08c4483873211ca059c2730165090e15582cb048608b4337867b052d04ce165813288af04c424b8638886f124c2f185151ea216f21a6c34d047208ec661434d8bae31b214ec32d069909e616c827905390b6e1c782fc8543130c16d425d891e0a82059c0b3086e17e212cc25d04b20a9a228c03b04f511061b082f48827121c7b68f8e8057047c015440b83b627721fac4d909c222ba015c0010055099613286a487c3063c0c586730e6d0eee1dd83e1091e12443fc43e187761fdc24b894a8777123424984950ff90ee62da850d1c950b166508ca707ca326a15dc2bb058a1f3a1d7c5290e0503be12f8581021e03bc1d7433386a20ccc192435585760e0c3428354874b0d940ed88f506290dd601d825086ab179c153433d87720f1404d4101834a203c15f81008603043c1d7858085e318a434282a683ff07fc2d442e18212104c0914097897e07f424081150076025c24d835483fb12fc58340b7806605fc05b82a705320cc205bc03303fa02dc04c4133855608b4099867d052d0a862dd85f507e109be01b826e851712ec1db82fc80470f14011427d806e094213cc2ef05f6081213bc36503b214820c2c3db07b2118420582fc82ef05240a182bf0a9905b61b2852a82d307540e540bd845602fa05cc3611229022e20e84f280df01bc065808b019e034c62d82cf18b202e4631830509fe314a05cc0cf00de022c06580d318b60b3c27d8c58811705dc03780cf0172022c1678305017a05a4004816d04ee13ec6788d65030a2e9a13bcd4319d22e840c2c23b0e2505b6067806f0172022c18282cf02d905a603780b901160c1416780cf02d205b60b68d3e82d302e4037808b02ee02f40b483110006033c18282cf06be0d940c284fb1a7600dc5d041859a9600dc5d3416d89f6356a0b4c08b059e02e403780cf0d261a647798f2502d233a469f857b1a1d05a634c8f250d263bcc03780b901160c1406784fb19e2356c2bd8d18817b02e41938277011605a405c8305059e05dc03780cf030a09e41458177011602f4167806f019e33a469d82e109e6351a0b4c08b059e02e40bb806f019e05a41ed816d030a09e41508ce905c2351c23a827d1a750b8603780cf0392343a150c0cf00de05dc045816902da02e4182828a84fb08cc26a8d0e82d302e40bb845301160c14781840d082e0c9c16781a100de033c1ef83f507a60bf413e81ab0a2604142a88a97054205a415bc4f51a810a860bb806f019e0cb427b8b4884fb06bc0e1818504f209f4145c32d09f62d3213ecce9104a0d6c1b2835f174202ac69d427984f20cb46a1823b19d109e659e823b1695096e04c83bd0141091e2d4825b05c204220c2cd3f065a2d1a045c0b902ee01bc06980cf1aa233ac11d808b1a7a06146758d4d048e0cb45a28277800e0ada123c713174600240018d11006e075c6a4835f1edd061669e85090356097c27d8d52811733ac04581af035606a40c283271a9a1c4c5d18f67006e3524117c5c91a2106160d78321064604a41dd8512811733ac0ce864501160c9c50f8d531a9a16bc27a8d490c6e353a045cceb033a1914796863f0bfe0a2c18883df011606145a240b982ee01bc06980cf017235446758cff047608bc1ef833d1a7a0a840ce863f0c8a17fc796808b168a091c1938311030b005c00c8113030a00245d18361014a352408b8c0a848f01bc06980cf04f106160018ceb01fa03e4162824705e209dc084810f098a31ec37e8d4917461104688408b800e20c408f80fd01f20b1412382f104fa09dc01489090212107c0458184854306c41508300867b034c03780cf017213fc67f4301835e06c455f8b44845f034c03780cf1aa208ec0bb822f05160c9c13cc4ff09fa34f450f8d52845f06bc0d88b45000e047c017833b032f13fc69e40b981721074167806f019e) (q (ReplayFast.packedGroup 6 0x148c32581f505a5054620b818303a5053e0ef8110829b39fc2d98e7680c3126c24f83d6803708ac1e080610036031a0a2c1451c4615d46874145829a051414a8e72829b347c1488d46828b0a4c1478e4281ff03fc5fc81d51b6d03fe0ec80fd176101de26b84db09b212e4260807701fd04fe53f82a107c504ce0088132827b39942e38e608267106415041238b46054a090cf570072083c04d82251f01046635886991491043e358833081ef106407b80a680a7085c0298322821b06c40a84103819e0324650407b86ca01ea013c365004d00461c9832102fa140400840fd83b6075c5e5402788520c42008c0110726150c29f80270ba903860ec84cc811f11b4178405b89a6016c14a82911a39016e5388d0c802311441c9847300220c3431a808f06ba0c8421d838d01fe119c1a8835b094a016a05ec0cf1c4d016e0f28321049e0c9c29183170a02169c2d6854303c215e414181e901fa03841888103039e02f402d865d0caa0a6c3058f170db6067c290855b17c6310c4e98b768207040c71a405b817a016c29d821f0ea9040e0668c8c81c31a4c77981cf07720384066862081c303845e540fd81fa35340648cd081ff0bf41bb84b906a103f606680d118b903e629e831081cb033406980d118ad038671a8e471b0234440a68c9280ff0334651407b9e5e2722008c39300220d442388467064218d421d86a080bf388461781ed1ba90046008839308e6017c228832508220384186827100f6129c25280f9020a01fc2d5854706aa09e203fc07f0b59038e0688342818b034447d407f8ba22a0a02dc8150eaa225c44684b500fe0e1a008c05f0726016c17782fb05f2031407e80ff028a059c00880e186420c9420f844880230e4c0a2845106a211c4190863505fa0f0c0a785430a7e041410280110355016e02f805b018b0e4c57c826f011d02f60ec81d7175901ee19083bf00f5023e1c9838d066601ee24f837680bf000413d405b872611cc07e80ff028a09bc0b5824b094e0d42029c33905f9009e2498634804b0754792876a804707541b0801302d100861af85208027197432a860b1e5a3c5c02683110026066a008c02500a6009400882e3061e14e410185230b4a16840d3859104460a9c15481a10042009c0fe8281024a04fc09e80030592141c258802300be023c03d810f003e048c0f084270082016c2c583bb0dfe1c1479c85f302aa1cf42e6880a80f7040c03d87fd0f1a1fc407287e480f7062c03d80e10bde335203dc7ab0f761e8c397821f0265017e171830f040607f409f8507027a049429c8223054e0aa429281a700be040c25e850903c201ec020805b084e0ebc1dd85bb0e3a3d14311858b0e761fd43c584350fc5017e001852304460a9c15481a7021e007c09181e1084e010402d83af077616ec38e871f1e8a17cc2c5873b0b9a2022011c0250b420b8c1878027040607f409f85070a7212c411182a70b4a04f41648525024a0a0401080110b22008c05e81e100820ebc3ed83ad00bd02f615382a9020612f428481e100f6010402d8427075e0eec3c181190fbd017e0018223054e0aa40d3810f003e048c0f083e1084e010402d83af077612bc3ee4023804a16842928022804f12f40d385250abe142419040238046237a012c2e3061e080c2d284bd0b42088c1538525034e12640128027022204342af828d00f5009e24c81a705020fe422f827280230b8c18782030b4a168411182a7034e004401280270502081a013c499021a0fda010c2e3061e080c010805e804b11e41e98337022100860d3801b00420424001813f03f900460d3824305c60c3c29c82030b4a12f42d08223054e0aa429281a100a6004401380250642157c02f81fd0036180a02fc1a7097a1494171830f04060094190855f0b4a168411182a7018a13a4156828104fe043a013c4b100be023c2ad892511fe25c40138778811f12c4483898312661df4013c263004d017e2ac855704da1dec493890112e6009e116818f043e0b2c298401180a614940d382430b42132c171830f0a72080c29185a5097a164411182a705520eb4011808f0022009c190855f03fa040c239813f027a11ac00182c9003e048c02f84e9084e0db41f080e3086d0046171830f040614e429281a70486168426583ad0a46169425e8223054e0aa4084810f03fa049409f813d059202f402f850903c20f8403d805b084e0eec07188e311861f7c2a687650f3a004413240e38aaa230446488e10ec20b2c1338446817b12f417281e0811f0b8c18782030b4a168411182a7034e023c1408108811f069c29285a100a60b8c18782030b4a12f411182a702420a04088850900f5014e171830f0a72080c2d285a104460a9c29281a708f20f64206835d066e0c0c0848053023e142404783c7017a058c36b408f86e2058c02d82c880a718cc091402385c60c3c1018539075a168425885230b4a088c15382a9034e239447788f3119a231413382cb01c6008c23c843f066e207c0c480530a8a111c3b3405384460a9c154811f088e3cdc3b38219017a2194029805e8047069c11182e3054e0aa42d0830f0406231413380e30b4a2334165842f097a14941298121050204442af881f00f609c401188d70ece1234047428183fa04f403281e10591038e084879f03fa04f43f0812501c5094e46281a1004e) (ReplayFast.packedGroup 6 0x4ca01fc0cf01a230d406780d1024a0124086803f04c501de1b2865280c703440648cbc809301dc0318251007a0124118822300c713fc02480631b4a012403182788093065c23d847309d605e402483950906018c27f84f91d9506ee72484f71c75065e024837500ee018c0248117032d0126024827d00c601dc0378c351cba389c0f68591037613ac1ad8e8103ae170c32e86551e5a3c5c36d83150622067c29080df085a0ad42ad825c83770a840cb418789fa3a1a0aac0cb1925012627f807700c616440d082df08e613ac23d803d06f20edc0bc82e305d203fc0f081bb06ee129c0a38143050605bc0248c47189a00440c38c4f041208ec11c815510be0fd43e6404983da01240e342e988f611cc27581791c76004427c8e4885c711ec23984eb02f239a400884f91d050b7e03782de8543004415042df80ee018c6918d1f044711d450b406389fe018a0b8c4eb08f601a67ab80690349018e031822309fa13e40698e6d02e239c2165cd1f0022349a031c4ff00c6034c6c582a9802209ee27c8d9280c713fc031417788f605dc275406380c609ec2398395090613e47b94177807605fc0bb427b89fe018c03b81171ec5018e27f80d3059601dc171807705d20b7c23984eb06f20d6c031827b05de13e415442ef85de13e45ec42ef83aa13e45b681951e65018e5b28c3117a206c405281ed04d6018c04342e99c4609ec172c4f91c550b7e68f827b05bd0b2e03b82cb05c700f468f801105bf13e469342d38cba3c72165c831019a13e464e827b19490aa6618827b18710a4e1ad80aa84f3004427c8db884e72d7c0d8841282e305c425b82e884e313ec6284263819e03440648831194101de27f80d100ed094e0f685c2821b2f547408e5d021a2da2111c2d104dd01de27c807684330754139819e80ef01dc05380110267033c74140a7819e39a203bc47509e60d7410c801100ee029c09f84a10b5a04cc2d3421989e613f4067841d1ce1044627d8d2a81ef03ac12f88b5022213246b740618432088c03080f701a6342c2048d2482330d7c08c424389ee349a111c061045e088a0dec1f9037908be27d82628447018410c8f6300c20d0c03080f70446034c129422b898617a4287897c843323ec030c061043234c407b8ceb0596088c688822b1a7a0b9c27b8d4e845b13dc69e422b8b92353210cc061060a03da0d6c4630911059611984d480c30184121827902ca09c20b3c4fb056d05960b2816709f6347c1548d3e82cf13ec687416589f6351a030c27901ee088c030822f1a61018607b824304f201846b38d651a5608ec68c829102ca093411a86630cce3c5c779819d0e1a3e4a0b2c1ab035a06bc0f4819d1e423e4a030c24304f2018469c8d331a6a34742fe8d0c80c303dc1218279044613d4113825305260e344cb839b09ae01840b285c91ab2059c11d82351eb21b143358379064e08620b2c24d035a08b479440619a36344c68b85b306be08ec127813b07fa0fbc5ce81d1045600240b2841b1df2018422a42939aae358c6af85fd1a29094e69285c91a1508667968f0b062608641a442438b2209e41118253149629341214253844601bc129428d89ee3582117c22f1a9909e66788ceb04f203dc673822319da0a346798cf119c613d4677839b06be0c7c229841b054a19d42c78061122e15ac489428d99e2011413cc4fb19d1099e2c188b484cb073432d8402849f3bdc17b856281ef03dc670826501ee33e407b824f01ee33842c88a251446088c6808d05053633d2115cc6518c2315c62a85fd18b903de07b834301ee0a3411582230526099c22c88b5143e0de419383490d4e1a3c3de841481ef03dc69883a304f103de14680f719d60b2e6aa8d4d1a2235442fe8d2281ef0a3411580f7074613fc6a38d3f1a1e347c154c5fd1a8503de07b8222851b0a341a1828d11f60aa414942c987ca0b22154c22b044613e42c882d3054613e415483e505950b4e1518d148597355c5208a4305933bdc156cf2d09290aa627c8d5e852713fc7b1428d851a34c46758d51032e088c1498d4c8547108c50f850509590a8627c8d4e85370d7c24a8f2d1e163bdc188846f068e0fac1f683a909561172149ca3b1472164468885af09290a3611580450daa09e41ea8222850307b4795427f83ae07b413f40f799da03dc118427f8b863c84799427989fe34ba139cf211e39099e0698d2c845708ac1338cf104e334646b38d5b1a5617f46b2426d86be256a133c22b09fa3384132cd0919ea340467b85fd1a09094e69280671a1508ae115825304c7034c6954253845613f4127c0d319ed092e0698b9e84571644111822b1496293467882439a6e354c6b28d5b1a3208cc24a422b89fa01bc67b4095812a20c2111c22301a63482111c22304560c146a44241897e0902116c54b160d088e6a5822309f634ea115ccfd044613fc69d42239a92106c1518d4884330f7c22586be812b108c45a82df012a09020eec25f0c6503de1af80f683770d5c0ee85ea81770f4c22f4029817606ec014421781a6382a103c2911bc1081625c86ca83eb131c2e941df89fe39620d3c1d703aa2f5a0c2c4ff1b95060e27c8e6c82fb376c0688cf682d713ec74c400f87b6003c1ee416782ce05ac3098d1282d70a441478d5c82cf38a474882951a490446211811082c7061423683da82ab))) (q (ReplayFast.packedGroup 6 0x82a187c25f06e6007c084428b87820a2c035430d889602a2180c4e506010c2e27d8dc4860713dc6c984f707d10c0612f841d06010be614a859e85ef033c67742f384be1872177c65f0196034c63842c589f6365a0f7c03d1061023e04783f302c5079656d806a821b203c0bf848b021905a60328060821b11f424e8140817f287c16288b481730de405c409584b606a203cc997017d00c6018806f00560cec27e8a1f1cf9017e0ea802509aa0d9434c86e10c161484027831507ce0fd2018c06f0056089c6ec402b812a01bc03080310f7e01e40b4833b00be07bc08680cd005631a2086c1e506f20d841a286a71e2a0cec0ea8513021a01340d784dc83df13f450f8bdc80bf07941bc81a11b122f3c01f81d51cca116434d805f03de17dc730416980de00c404a806100f205a4710836105dd0436167803f019a32ac22c810d0d110bbe177845905e30bd471642ef9afa00fc71841698f7e2f0a03cc7bf059e39746c78bd506c2389c0ea81e513860de432e8079146217dc61a4031812a01840b4803910620bbc018869682d30bc404a80610f7e01bc00682271baa29d45398c191ad62ed40ea851306c2270c322865d033e05a40e6826903d607c4155864e813f07541b0809e85e301bc1138dca85df01bc1678ddb1cba01bc04a82cf1a460bbc3df8bd485df0b3c0378d8f0412389a015c0071eae00aa176c0d319fd0ba60ea81cc8437144478586e28063086c19d81e5006218ca0c3ce4909ea393204ac0cf044e03441678ddb030e049416780c9012a32820c3c2cf030d00161238005054d07d674784f51d15074e6f7817f03a503ee14a80fa820b075c39f4031838613bc08280308123186c0fa83248063024401841e787121b3a073c1e701cd0b960328bd285c713d46cb42df89ea38ba16dcdb309ea36d2169ce7909ea39f2168cf0b0bf50b161bc832701710a6e27e8d96843b033c14d40218b6600820fdc2a703f613120dcc40b178502ee10e81b88053126405d4005800a00a20c5c18b05d9093e2d9824e8493092473042b59b0613d46c242799b8613d46e0425d852207542df424989ea398a11cc4f51879086627a8bdc84130d842898a2d0a29071e0678060834707541478942832f032464d418388f2263c0b0c0f3032d047627f8182821b0b141a683e71d0901264f88e82808b071c73a403f821a00fc0248479131e0114079cf5701e60692022c4ff02c20124065810d1516011427e811c82c3012427f803f021a2a2c4c7843908f200e40bf80451eae06940cb816100ba0b6c0c14197834a128c0804193819a2ce2024c06f0412012401f810d09fe396436184f904323982024c209032e068c02484ff036200fc11c82491e66250c322864105063c2c77981cb03d2064c36185af13860d845eb419384ba064c0c142538a262f72124c6c3034d08e671184fd09f238bc12b8e2a809313fc086803f0092399c36184f91cf208661ce84c3071a04860bf81208347086427f803f16be2d943618b3106c207544e186450cba068a10cc04916cd08260378209032e043401f84ff1cd20b440f18423030d082627f8197007e043406980cd193a0b440f1842309fa32a20cbc197007e176c086419789fe082401f8249043200fc0cb80cb02ae2f5210cc04104a609e474e8e35196217dc11c82191d5d09e60aa80cb03aa0d8465e85f713860b4c66942539cba39a471385f703ca0de403c4249841200fc12480d3007e03340ab8b948493092412980cd195a17dc27c8cb484a7034c066836103aa32742fb89c305a63292124c0cd191e17dc27c8c948413012412480490411092666480cb1ce9082606680d3193d065e0ab8b96821b13fc0cb8045032e00fc124804900c204340678257030d065e0248061032e094c067820884a7092402480a700c101e67418bd503de0d840ea8078832f012403080cf007e01241248e67032e13f4179871104ae3b6a0cbc049049213e40cb8ed684930124111c0d100c1047620e8cc4805720c40f2833b0056047455f403f80de00fa0cac361032a066a0c9c5cf0dba14d201fc4ff0446012401f80610b2209244f089e5186230ac61b8c3b00ce30f40c98c35059230ba124c223009200fc030827905c60ad4124825303ae0b7c32e86551e2e3ccc5b48a8b083208cc0338e628493389c545841904910b8e7358e231cd2094c32e82331cb109e613c8223009200fc03082e305ca0ba412981d700ce195478b8f3305be0a8c5b842e989fa0a8c71742e589fa0a8c74742e39cd6388c129865d1cb23cb47858a5084f313fc13c42a194ce39a213cc22304f230e46188c2b186e07bc2e1865d0b5e30ba13cc223009200fc030827903060a8415a825303ae19542f88f171e660b7c5b4810f16c50b7e129865d03ca1efc1bc85af0d3e2f3a15ac3a31d010a861d18e2684f300fc2c882e509f2098e5628ac71d1639841648e9284bb39ac71180671ce1092627e8e2e846313f427c8e94844713fc02484f91cf2399c27e82a31cf9071e0668c9e807f13fc01f8049019e071c1d182099cb239ac1af82b30d99071e06783a31ccd065e1d18ec082f30d84185403f89fe0344124804901a200fc0538133017a07b40678e8104a6075c32a8f1703363ccc0d78b69000a07941b783790146021c30786570d52073c09c83488267033c73a410d89f2) (q (ReplayFast.packedGroup 6 0x66c7928118827b36440338d96821b25f46c68e251cce39dc0eb8e7b1cb606bc254832d03862d9a083c0d30036000c2c88107021a04f47118e6b1cde088c5598ab7024a0b2472c413d822a000c1118591024a13dc1314133834e25aa08ac4f71c5504361818d8a820f399c27b8e78820306f40bf84530532115a07dc4f709f6395a07acc0500462e3205bc2030796080405b401b81ea01bc7348f7b0036050207ac0f51ef6006c07d80d31c4639b40808bd10012299a080c1d512d613d412f8e7081f7034407a80d3000603ec7bd801b02e2090a07dcf7b01f6001c00d84f71c56349c5b68e6117b213ac196802506b61a6418840fb82ee039207acf7b00360402071c4fb1c5d031e27b8e94814f059c0af401d827a398a005c4d51d1d000e00e80e3014e08ac001800a813b3b5c27a8eda8017018408a807701ee002a03bc06f1c4d002e0488077026601bc741800b1d0d01de0378e888007029c00186c301c600747bd803b072a18c40038321064e0d4c0de80c701ea027408381e9035604340d781871796391c71a80fd00ed029e0fc801d01c606ec03080a7000502f627b8e48814f029c361897d035e064405e80fb12ed06467278c0103463a22053c6c303fe02f40538977052a0ba432e8f0b019e3a0c0c88e7483ff033c74441f9803a038c0dd86f700c106ee071801d00063dec00d80951ef6006c36181ba837f3b2c27a8ece837706ec05e81bb014e0b641be8976837708b46a740e3803a088c0dd80030d86038c00e8f7b00760e54318800706420c9c1a981bd018e03d408381ab035e03140df80d1173a139c03b8d12837f0344273896a837706ec00e822282cf059c14641bb9ef6006c001801d020206ec7bd800901a20d2c1be824a83770344117815f856e3512080c3031351038e00e80e280bb006c7bd401d80ba000c08086c3003a050c0378e271cea39741048bd4828701bc6c7401d803a0402086cd811b3a2ec403d8db6820304042ed80028203000c0bf8101021a080c49a82010796007c16181bd08ae14ac096410d820204340af82d7028606fa0adce69028313dc741410d800600e44188101089601940bf805d1ef6006c04a838b03fe007c0fc82a702b60504141810d04be06ec0c3c0ff12d504360868187048e0b645f44247804a0b6438a8ecb0c763b3a086c2d91da102561818da480bb000c01c8247106208ac36182eb02fe040404a805d0896122c0f4810d08fa0a0c27181e506f2034c1698f2b04df0b7c71542478006176c0018065048e034c137824517b2364c1be8e2a84df091c06984f71c46362c1be8bd0848f034c001829f048e09bc10183cb037a05fc08081ff126a115c15382c3057a04b216bc06500050a7e0698181048e09be17c8e6c848f034c27b820589ea39c20dfc47d09c607920c0c20302c305fc00f415f890a08120a1c4bb030101c67628bf11c82008c5c0401f8072096404c83bd0351002e22d82950b8e091c30c83790a5e07a419082e112fd000e005822b00e2000c17b8db88007000c00580f700e201bc04d4003801600e4001822b003e002c038806f0456040e741809b89ea3a1a038c0e5001608ac01c8003003e0334005822b01a63294031c4f5195100761ca83211ef601ac00e805d872a0c8402e86308017026c53c80e5001601c404d8a790136002c031810302be050a031c06300c1040e04d80cd198213d4662409b8016058404d810300c10586005809b044501c61228070829f13ec64c409b8136053c0afc20309dd053e04d82450285026e04d800b00e20b62080c17f00720a7c407409b80160c3c038c629007205fc16b825f06e6007c21881bf088a108404d83a1090a0edc23e80710201050e0bf80390016053c0b0880f0202050c0af826e861f0334069830b89f632a2005c00b061e0c7c185429d853a135218fc00b01c90c3e0058f7b00360c3c27b89851a9d0c3e7bd801b001613dc06680d118bd0c2e0318d3c85c3143c0d440e781ce3d5216cc4fb09ee3ba200fc01f05ad002e16c800b02ae0b5a005cf7b05b20774005401b80760e64101801b02690b6616c82e106163dcc765430b85b20b8407782f701a60be627d8e9485ef334c7418e491dc6134477542e1873224d216cc4f714ee29e215fcbd5004a389a00dc09d003606a214fc143057e09be1c1829e841f052419a814283c7120401d84db072e2bda0b0c16108fa13640f1414f89ae1384212814e827f148c1074053872209bc1b5840f027e014a16bc17f04be10c41c582e0841f03bc17782cf12e9081625d847c80bb00e40bf805d067a11a410241e583ca083a140c4430af903a6074802c834b11dc0074161897211f42708424821305bc04240ef89ee364c07784f706060c2c08480cf0cca0182077c4f71b8e360c1818d9301de304c0b08db306fe0a4427d8dc5019e032c0308c750152139422582811aed058627d8dc50213033c6778477015103be27b8d93060603bc08480cf019601843418c74821313dc18540ef85ee01a6034816081d3107412f83730ca203ba02ecf5702fe203c0d2805d057e0a7c00582d701d20422123c5c708b60be20fec41d01d602a40fe843080bb05fc019880f034a0afc02e829f05b20262034c47700d103be20e80ef0809058623b816107b501a60348058803f097c0758373061e1a1400f824702fe) (ReplayFast.packedGroup 6 0x1c04031409180220244175801102022f640538e8b0c160282080c219013613d41b28e8e81232db427a82eb16e1007600e80cd0e02326a00ec011044e079c0608b63179e39840ea80a503e60bac048801d0eba1d6c37c822081f7033406881691935017e008805e80e301bc167807101f638947138459019a0344645806100ca38845e1836105e1018e4f880cd05d6018a034c0691d0503ee008806f1c560bac16f40f5991607bc685407180de014c718401f859e007a029c07100de014c6c58c0f01ea0bac09e40f5859e363c0088d93027e07cc3808bab0ae22d3c05280d119ca13ac1ad83671b21014e037807100a6396407a8e6701f639a40b28e6a81f701c4029806f1cb203d47338e6b15662adc2c8835f1cde0f9406880f7855a0c5207ac0f51cd203dc73540f59cde2acc55b859107ca03d406884951cd503d679680f5062903de1ae827d07be2f441b284df062903d62cb8f6a80cf30bc1048b91019a03440b48c0880a7014c03882cf00de019c00d80c78b923a02033c2eb00a60d040378071019a034403080671cc632a4104806517b9019e0668067018e03ce0328ca2818f019c72f820917ad02de1a0803116c608245984053859e01bc0298e7505d60b3c008810280a701bc0388053002239dc0088e7b1cb60f9426a86b3019a3cb464f831500ca189202fc2eb047230e2029c06f00a639e427a82eb1cf9014e175806f00e2164412480a71e5a034405b84eb00a60d6c18a83e517b6017c74640b781a20b2c27a8d2a814f13540fa40a186ca140a04dc1d5002637ea029c4eb08e611ec008805280ff11ec275803d0afe051a038c06f1c4601bc615807100622d7c7128d7d1c420b3c7138e2d07ca03440308e29019a3bdc645869300ca181c0dc407180e200440c3407185d638ba034c2eb0135017606981428067033c69e4005823e01cc002401f81a601da00ac003060a002e001801512fa06bc10182cf0016007c7118d8b00ba396408c8e6a803f002c071805d00160b1400a820312fa06bc27d8e6302323a3a00ac003059e0274005c00b00ba0d040e380690005002e00a8003059e002c6c58e23003e080c4be84ef035e39ac0eb8943050605147ab817f1e6a060200fc2cf020d002e02e8341002a007c101897d035e01c403f806102d6116c053803300160de4050812b0a8d029e0718099852a069c4a1407f803e152c1018071079606f402e8015007205fc107825908960de4005c34909f63c2c0058e2e80e30054162401f802a029c001401580e2000c167807f1c86007c4be81af0406005402e834109de38f40658c8f0d861ad45e3816103360d8c03082d10c8901fe02e8341038e007c03880cb040613bc0c086c3029d01c603f805d0682032c0e3801f040613bc00a8003059e060402086c3198601c42fe8cbe80ff01741a081c7003e080c277897d035e00547ab817f03021b0c79a82830196153c27d8cda80e30b3c03f401f80060b3c00f816700ba0d040e3801f00ba005400182cf00e23a840658cc10d86176c0b08bed16fe07a40114071802a01741a08003059e13d475280cb198a1b0c2ed816103d201c203fcbf30d86331a00fc0fb00ba0d040e3805d002a13dc00f86c30bb605840f484fb01ea02da00fc4fb0196337200ac05d0682071c00182cf00ba01fc4be81af0a96093410183cb09de06f401c8f5702fe028404c801f041e3cd41bc838f073e028c361844b08ca0a0c17e840d0216044c1a486a90d5a17fc3348235002a08f202ec05d00060b3c03780f680d32a2c4c7847902fe060c20b840d01e60cfa02ec05d00d1027604e80c681ef04347334069800601a4053c2cf014e031e0638e70814f0b3c04ec4fb09ea39b2034c069059e033c053407f81de040200dc06f1cb9000e00d800301ee108c1794003800601fc0378e8080ff000c03b807f0006006c1158117013a01bc2e48e5c80ff050c001c00300de38a4001801b02ee05e40378e5f04122f5c361807e8007006c037822b000609ba0c3c4f51c55000e00d817702f201bc00180670b92398a0bcc01b022e08ac06982d282ef006c1158279003608ac15a80030036045c11582db00ce37146d0813f06be1b0c5d981d90062368400d822b1b8a04fc361811705b6006c08b80d1145a01840e581e902c104f66be813d1b19059e71f84f51c81057e0eb8520820336b427a8da8816f13dc27d8eb88037040400d8e6902be00d627d8e868037006c01a897d0406000c0678061007205fc05b84ef04b5057e122803482b70d841b4411983ae242c1af88bf07f502f627d8eda812b13ec75940358202056c0808095006a006c74e8ebd1c762bac57780030b223b3410e8ec8806b040405e815f0202025400d803502cd024e0128361012500d60bb811909ee149c075837303d206bc0ce86411de6073c141828f038200d4030411989ee2fec08c836106d219120bbc4f71d5d05c6012817882cf006c08084f71dad057e08081bf02020b6208cc1d5033e13dc293410d89f639f2083c2051cd90406069801b0006041c101897d035e04340808e231b1639ac03381d71ce2150472c854906be0fea080c10d02020914071410192fa080c0af8119019a03446518d25038604040b0411992fa06bc122811882bf364409e8d950b9e151c1bc8d8907ca17020a0c4fb1d1d046603381d71cc6)))) (q (q (ReplayFast.packedGroup 6 0x14345ea8365038613bc15f84d503d21a64305807b06ce0c5429b8327014603740168007194100be28680d1019a03d40d3802f007a20c40ee830a805f034428c8110803b006c00c801d01a600bc1bf803509f6012c48581dd1dc9012e0ee8e4c806b3ab471a81d7009500be0348e44803b006400d80d3005e00f441884fb01961efc6498cd7003a1462017c0d30032033c06580350a1a316c0e184ef023e00ba01ac0cf019620c462d401d81fa03fc723401980de00d400d801d003213ec02c4019803200d4037801d003630d44c48c2f00ba30fc22c8f0f17220334031c065181101764f089e5024a16446158c3710fe3c4479683cd092a113202cc3011879015e27b8e60806b006c037801d003200d402b84fb00f1015e00e806f0036006401a805700b20c0402e405789f601d201ac37f006a015c72f8e81065a03346518e290126245427d8bd706b63a3c09681d10a31015e02c808e806b2d8c5b58b6906be256c353868f1dee0f945b7401980de007400d80830032030c73d8e5b1cee00d473f814d00c6327c712805705c900d655e8ab9024a16444c78e2507be0ab416a4019803600740378073010600d400c8e7b1cb639dc73a8e7f029a0f9403183a505ca327a00cc09100323a147408e891c4e018c2d98ca100ae1c045ea401989f600647148e8f019a097c65187010265006627d832d012a02641f287bd00c616cc34886951e5a17fc369855d016600640d7837309aa38ba04cce2d08123a5a04ace3108123a62047c08f1c4100d6092801b0b22025473d8ab9157a39dc01a82ad1c49025600d84eb06b6024419684fb012a02641738e8e81330c4479684d4812b0b9c71740919c42397c047c4fb03ae1464731408396ce00f40d28b6b16de2d8c5b483e5011e2dcc2d983a516620334041408f933e268c092859109d62d7c1ad80f681071c0459c4073803601bc039407986023a3a03ac30116e101ce27d84f71d163a542048e2a80e3146408640699daa102405e4067858e128453f4063880e121a025c96b04be0252012c29504c9007600d801d00c201bc5a0804b1a5234740128d2309f607f4695405b8512023c007405782da04dc13b40258a3613ec07286991a563c941b98701035e09ac5cf401d80de006c034801d00de006c012805700ce018c27d805900b501b627d805b860a3a3a02cc37f065a2472012c06f003a006c0688b691cea39741bf832d122a0d7c01240359cf639d428d8e5a803b01bc00d8035003a07f4184401d803601bc01a801d00a707f40a0401d803601bc01a80c9003a07f4380830a803b01bc02580350036014c27b81d703c201b400e81fd00b10076052805b02da183400e405b854a398402d80790e9901b6279847506ba0f7c03682c1053a0172029c1fd00a500d6037804b00360344740806d04be00d2025c06f0096342a034c0d1186a0c141844067860a0432031c30500bb13ec731405989f62f7202bc30500a713ec5b8404b80de006c0688e2703fa038a012c0d11d01006e00d8025008f01bc6c540258036014c16780251b32303c6c7804b006236345a784591afa011c1778065175602946c483610cb21a9c78a85731b21011e012801b008d012e00d80250022364c17582e2808f0b3c3454025859e017400dc01b00de014c02b80250e02399c72c804700ca39cc7118d1f028a116c23f835f1cd5011e00d806f1c46075c735402580a6006c0378e731c4630c45598ab717a2012c0238e6700b239641b081710126009426f837b07021ac41888347085a113c05a40598a46075455980a51cb20d842f28023032a004c4e9832f03d607c40da82e90c160a1436f8e6b1e6e147a023c04b00de006c7118bd103aa015c0298e73008e2d944188007007a347c39f8655023e08040398f1700cd011e037801b1c462f440ea8c3100c602940238477007a016433f8e5906b60de400989d305d21814141860f02120522023c01b00de2f4461880a51c4607540298e7300c6347c39f86570cba183c305804703d206a40d78098809701bc00d8e2317a230c4736804b1cce027c72c404b80de006c7118bd103aa30c47368dfb0cba182c32b860f03e6015c0318047014a2d94418803d03fa0812023c04b0106052c0b78127008e347a02bc053003601bc7398e2300c632740648d1f00d201c47338e59193a39bc02b83ef049e39aa038c477015639ac1ad8e6f00ae075c03a4069803601bc5e8806f0036388c0ea8c9d0192347c03180711cce11dc01e83571cb20d6c0344071993a075472c836100d3191c737406783f60bec285819a80c7006c0378c3100a639cc7348f6b019a327471180671cce3964031806517a1019e71180cd193a3dac01e8701106239645e88b6500ce0d94735406783aa274c30584d51cd5018e22c865903aa1fca02fc19903aa3c8a00ec1db06ca013200dc2cf00de01c400d8c3500be019c619401b80e201bc167801d0036018c03480c71ce901a60378071003a006c03180cd01a201840328c9f0b92328a031c2cf01f6397200dc01d00e201bc00d8063041217245eb406380c60bac0188bd31cfa075405284f51cf20e340608bd306e2078473b83650ea1018e01880b716cd006e037801d00e2014c167801b1cca396c5e7845903aa1fcc1a38a5709e1007603782cf002201a4038805300de0044113801d0122) (q (ReplayFast.packedGroup 6 0xd04041800106fe01c2041c6c301063222038c0711229020e0658de480eb17b41a3402b80563842039cd09019e3792038c05d06be385a035c2cf00d301bc6ed406380d60c841e2812080c3034c5dc4039807213b2021c4fb190d00be27d8e1e8047001c6eb402189f6378a009c2cf0c99002609280d507ca0c5406986930d321a543038ef31e4a1adc369851700120f3c6e58d6b03aa0ba4135819f0396013c1088269047e0b34021818a80130f9406982f500ba00f441883150d26181c0208dcb1bae2d5c6b584f703aa377c4e9802f000100166bc80051bfa0b3c70680211ba201c470c80051bfa004402e8e1303ae2a3c6f8835f00122ef40308013039a16bc01186450556067a011c02303ae0d7c00981cd059a16bc28986df036a06cc28f8f3707620eac48a406180122ef40388e19000a37f4008805d1c2637c41af8dd103ae2a4454785af145a144c32281cb039a067c10882cd055609a43274009800a37f41678e0d00123d3403140059bc201846f08005018601a2002cde100d213ec70d805d00e238640398e1d000a1622039c4fb1c36384c0398de11ba207240eb81cd0cba3c2c03a8bbd06c607140ba844b0152383203ac2371ba2075c0e686551e2e133c642865d1e5a1b641ef8ef71be101ce1038dd0800b11e400240719bc2018416784f71bf901a60678d0480c70344682406181a6383202ec06f1bb101660ec8359062a1a4c3038ef30ae6274c0e58553015a173416686ae800305ec1678c1d050e305c60d8c19000230a414880a9089610141ef82cf183a0164599832d18460c4c349870f0806309202ccc23182e01645c781d9000230a40548c1908963094148826480b300042868405015201743df834f1bdd000600080591836018402c80630116307a031c05900c20f546114061859e01641438c1c80b300fc00b405181923402024c0cf1a1101164188b5a8077034c6fb403181a62d5a015c0d31bc900860668c84803705f406782ec800f001c167801b09f200841188e8301a201246938a1f00ae398403283271d262db45ec83e503620754028402189fa006c00382cf002200840d8802b1d0e39f406880cd00c232a403282531cc500ae00d80210362001c00882cf005603440308257006230cc02281ed01060b92018c0070036008401582570022034403080cd0062018c13f80f28063006c01081b10056001c12b8031003600fc00381d50106066c0f68645187e3c2c22c826680632e4413f811a8057006c0108007059e095c61a827f1d0100860038011006213f4167831700b22da45b8806901a22d0401580bf00ca2cc200dc007002e13f427c8d9704ae364a003c1df09fe01ec01f801b00420f2408e8e6f07ca00ec61881ed01a2347c01e82a110622d940d8808317a20a240ac800904520d6c18a8e6b000e1a4a01dc3c900760a8441886c300e1008600d84ff00f600fc7398e6900ea39bc0618e6b028a075c1868264803713fc03d803f03be399c0108e7308b239bc00d8e6a804313fc7348e6700f600fc73981df1cde39ac0eb80730041020e0ea895880f713fc6c5407982460fc202dc03700b501de202841d015205440e9407589fa1a8a039c2330dbd00ae72c802b16c501c6017807d026a154424d809703c500a6014828107fd00be1cc813500fa00bc0f2406981a6064a033c0670c2e322a033c0d302a901762e58831015210740c680a9080a10741208dee8097012c71d4047808e388a02cc03116cd015e0f7803080a70a442a9404b80223922023ce25002238aa01ac2cf00ed00be274828a805b000c6b94015802a0002005c00b000100ae1a0802a8007000c000401d83b202ba00dc3e51e11005e00b801b0285005e00b80011155005e00b89a9003a034c13d401d803a034c14d401d8546005c4d4801d003613f41a080d101a601846cc8459005a0194177402d81a600b450f88b5064e362405c8baa805b2ecc6d084411b91007600b80d31b160aa46c6401b859e005c023401988ea001200bc00109fe00360378d6a800f3bcc2e1400180360004037800709f60c146cb400780de00046c7800d1b32001c6c684590036303c1bf8349019a31a4354860f09f6365c0688ce501d607740f48b4f00ca14b4043400d80de000400d80ef05ce0b12003c00100de363c6c48c0f0036001c6c78b4f065a0bbc3808bab014a13ec6cb8373035e365400b85330f79001e06281ef05dd00162e7806707b500060028305000201bc184801a800b000400280190036077418440058032000400d80d303ba09c2000c0190036001c03780011cbe38a40028e7706fe024c5eb87bf00a50016714850d034e13ec28c8e8e800301bc00c801b000200b47108e5b03ae13541bf8f0b04360d245e787bf00c200740978139023e001415d83a6800301bc003801b003200bc04780010a1a075c291800d034213bc0f485c30caa3c5c0cf819b09f609a401a851917b900d61b2807b017614ea000c0011c6238b42868bc306ca076c2d98647074a04ec64583df046e0232000c52904a213cc68580010192322c20b81ad023e070c183402f8a1a015c18b811509ee2f640e1863309de07a416e820b00f6089404e832701d100760cb8d1c800f007400c801b000e024401684fb03ba3a3a016c02d03ae1354785826d00e100b60ee80e2800f00bc72e8e811c4e) (ReplayFast.packedGroup 5 0x1460288c8280e7001c00582cf011a01ec7168c8b04e63882029c05902ae1b0c03b841d0b0a014c256400b860a002a02cc055009e01bc16784f7013a0c146ef405589fe013a029c1290b1a0c72027c093060a002c049402780de375200ec097003a013427b805907da0fbc02789c9004e154a027c1d906ca197432a860b0db615cc02782770a3e17342dc8054804f13dc04b81d9003a0d9402682cd004e181c30586930dbe0c4413b851f065216cc2dc821500a60832013c2cd03d2007402c83ef07da13dc27f809703b20d940268573009e084c15781530c4e18b433085f303ee1734281851f0dbe01bc1b4807309de0174061802680e72d9c0618b4080b313dc04b81d9003a0d94026831506b21a4c3038ef30da215cc02789c90aa609dc2e682b9059a16cc029c0830dc9009e0038cf6803b00740378e2c803b0d941e481d900b2009c07c804f065a0cac19486050c12182c307865d0dbe27242a982770a3e147415882cd091e085400e820d0dca1bbc37886e70dd217cc330867101e203b438c8f4507e216ec02984fb000e161c0fb831901be01cc06c81b704aa09d433b8189031e0212013c05906ca01341e4802704ee1b7c3708f2d0be20c442a9832b055e01e2013c2b903b20d94045857301020224013408b85720d9430386930115020615c83650102022e1888089865601e606e849100f1020615c849106ca3cb400e85cd0dde18bc06e815280b307641b2804d062a0d6434886930d323cb434e86071de61b44792857304c2013c4e4855304ee087c1da82b9092e0b3427d808900a6007400385cd00b23cdc37286ef0de21ba436486710c5e03b47a2808102a6036c06b8255080206dc33c8587085610cc18d4089857204c438b80838cf601bc14b404d89f60132036c06f1bb9013600a809701060134017806d00ba022c0378de280db025c1b082b31c2a378c08785f101c101361e48097052a01b40ec83650aa6195c32e86550c1e182c79686db04c201340278efd02da0c4418a82770a3a147c1d98491065616cc10f83f10d821af435c87a50be61a1c058820d070a05cc0f9808880db025c037800700da377204bc06f002a061204ac06f1b95024e037808c812301bc003408f80ba0dd40174043808631fa046c2cf010f008c711407383b6037c06e819f0ad214da038c06500350126683860109f6004467d402f9bca01c40178bc10f7e0122017cdf500560b3c6ff807300ba0d84159802e80e300ac039805d059e37fc5ae80711be901ce0398de501a638441678dff08ee02a40174083819e001a038c07117820d8427b8dd3065a3c3c22583db1c2e0f7c02c4071865a))) (q (ReplayFast.packedGroup 4 0x14016800b1b9e01040ea80cf0476097467f82ff00560a0c03f4009960a034c00580170036001400483651bb9005e005801700e22ed200bc00b00c2002c038400f9b9a008c01d800b80aa01bc010800b00da002c007805d07aa002c013400f80f2016400b800b000a007400c802f005217f46ea8079002e002c02c801d003200bc00280290bfa075c073807700f2005c01481d70016016400e8019005e030c002803700b6003c629844b004900a6005801d01860134028401d80a601cc0058029000a010c0178529003a033c0274043802e01e42fe804e805301e400b81d70016001413e802f0b66010c01480650092041414a865504ca1b6c225829302bd010e03c801703ae039c039402980160b3c02140178052005a026c05900b6030c026407980160252014c02909fe01e4167806f1c4501e60488029801601b4014806f00ed007600582cf173633e400e8cfa809b002c1678df9177637b40268d0080ef002c03b40218016008404640779baa013e0058bb5003a0232014c02900aa013c037800b004101ce00582cf135e37ca029c00b059e0f446fc402980160164029834100fa04d4144805b0896118423b835b02c60f7c01485c500e60014047800b00ee01bc18a8dd480e7014c02c805b02ae01bc039407780161a4c387859b0b66) (q (ReplayFast.packedGroup 3 0x41b2806c8003006c007803d000a0044004800d002e015c00e80010032377c04d8b568033002c069801901360112007c0050012003400b801b00ae0074000805d00d600c41b081d5001e274a00ec1d5003a01741b08a2d05d20a0c01c880f0296112c03a401d80820e54031401b8016006a007c3610c0e3c5434986a7001d00660058216801f0c541e686588013009c00480071c410026069800b1bd6024471a40058012001427f80d3010d0026005800509fe39a46d2800917d201940194009801638ec005803f1da2057402f40058016003c00b80091b9e37ac6ed801900ba056c322802d0966001200cc00b1bb6) (ReplayFast.packedGroup 2 0x6f0006001c0004003802a000a000c00b0002019a001c003001601a2001c6970003002c00180010122002c0028317000213e400483410096034c0234009800200240028035001a034c27e84f9062e011c05f8e2e801b001401a800d17860194111400d803e0012000c00100260012000c009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23386 : (runProg 6 (evenMask 217) (s23386,get4 s23386 0) p23386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h75 h85 h89 h114 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s23386 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5183,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1192,(R Z6190 u89 89),Z1192,Z1192⟩,⟨Z2189,Z7021,Z2189,Z2189⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨Z310,Z5475,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6420,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,Z7220,Z2344,Z2344⟩,⟨Z3614,(R (R Z7713 u89 89) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u75 Z544 75),Z5691,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1652 96),Z6597,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u114 Z2666 114) 116),(R Z7418 u118 118),(R u116 (R u114 Z2666 114) 116),(R u116 (R u114 Z2666 114) 116)⟩,Z3860⟩,⟨⟨Z765,Z5868,Z765,Z765⟩,⟨Z1992,Z6854,Z1992,Z1992⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7505 u82 82) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4903⟩⟩,⟨⟨⟨Z184,Z5248,Z184,Z184⟩,⟨(R u96 Z1229 96),(R Z6294 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u75 Z2234 75),Z7100,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3433,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R Z352 u67 67),Z5498,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1515 u89 89),(R Z6468 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2386 112),(R Z7241 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3656,(R Z7737 u98 98),Z3656,Z3656⟩⟩,⟨⟨(R u75 Z595 75),Z5731,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6680 u118 118) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7436 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3878⟩,⟨⟨Z936,(R Z5986 u89 89),Z936,Z936⟩,⟨Z2024,Z6937,Z2024,Z2024⟩,⟨Z3134,(R (R Z7529 u82 82) u98 98),Z3134,Z3134⟩,Z4992⟩⟩,⟨⟨⟨Z247,Z5306,Z247,Z247⟩,⟨Z1327,Z6333,Z1327,Z1327⟩,⟨(R u112 Z2279 112),(R Z7130 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3491,(R Z7658 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z401,Z5591,Z401,Z401⟩,⟨(R u96 Z1549 96),(R Z6506 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),Z7261,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3715,Z7772,Z3715,Z3715⟩⟩,⟨⟨(R Z665 u73 73),Z5786,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1871,(R Z6782 u89 89),Z1871,Z1871⟩,⟨(R (R Z2835 u115 115) u117 117),Z7457,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4773⟩,⟨⟨(R u116 Z1024 116),(R Z6062 u98 98),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u112 Z2071 112),Z6970,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3207 u122 122),(R (R Z7557 u82 82) u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5062⟩⟩,⟨⟨⟨Z286,Z5432,Z286,Z286⟩,⟨(R Z1408 u89 89),(R Z6374 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2326,(R Z7199 u122 122),Z2326,Z2326⟩,⟨Z3536,(R (R Z7693 u89 89) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z471,Z5634,Z471,Z471⟩,⟨(R u96 Z1606 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),(R Z7398 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3817,Z7817,Z3817,Z3817⟩⟩,⟨⟨Z706,Z5821,Z706,Z706⟩,⟨Z1931,(R Z6822 u85 85),Z1931,Z1931⟩,⟨(R (R Z2970 u50 50) u57 57),Z7484,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4831⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6125 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2138,(R Z6994 u98 98),Z2138,Z2138⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7585 u89 89) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5187,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u85 85),Z6198,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2217,(R Z7042 u89 89),Z2217,Z2217⟩,⟨Z3376,(R Z7613 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5479,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1479,(R Z6431 u118 118),Z1479,Z1479⟩,⟨(R u48 Z2349 48),Z7226,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3618,(R Z7717 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5706,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1656 96),(R Z6612 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R u114 Z2670 114) 116),Z7422,(R u116 (R u114 Z2670 114) 116),(R u116 (R u114 Z2670 114) 116)⟩,Z3864⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5872,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2004,Z6865,Z2004,Z2004⟩,⟨(R Z3077 u52 52),(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4916⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5263,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),(R Z6304 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2247 48),Z7106,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3452,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z357,Z5507,Z357,Z357⟩,⟨Z1519,(R (R Z6484 u85 85) u122 122),Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R Z7246 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3663,(R Z7741 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z621,Z5743,Z621,Z621⟩,⟨Z1819,Z6696,Z1819,Z1819⟩,⟨(R u51 Z2794 51),(R (R Z7441 u89 89) u122 122),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3886⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6004,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2035 48),(R Z6946 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7535 u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5008⟩⟩,⟨⟨⟨Z267,Z5312,Z267,Z267⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6340 u122 122),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2287 112),(R Z7140 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3498,(R Z7669 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5601,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1570,(R Z6520 u89 89),Z1570,Z1570⟩,⟨(R u112 Z2436 112),Z7265,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3741,(R Z7777 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R Z670 u73 73),Z5798,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6789,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2840,Z7461,Z2840,Z2840⟩,Z4789⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6076,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2083,(R Z6974 u85 85),Z2083,Z2083⟩,⟨Z3234,(R (R Z7564 u82 82) u122 122),Z3234,Z3234⟩,Z5072⟩⟩,⟨⟨⟨Z291,Z5453,Z291,Z291⟩,⟨(R u32 Z1424 32),(R Z6388 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2330,(R (R Z7204 u82 82) u89 89),Z2330,Z2330⟩,⟨Z3559,(R Z7698 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z496,Z5640,Z496,Z496⟩,⟨(R u32 Z1628 32),Z6572,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),(R Z7402 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3828,Z7828,Z3828,Z3828⟩⟩,⟨⟨Z720,Z5836,Z720,Z720⟩,⟨Z1954,(R Z6832 u89 89),Z1954,Z1954⟩,⟨Z3005,(R (R Z7489 u82 82) u85 85),Z3005,Z3005⟩,Z4839⟩,⟨⟨Z1148,Z6136,Z1148,Z1148⟩,⟨Z2146,Z7002,Z2146,Z2146⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7589 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5140⟩⟩⟩,⟨⟨⟨⟨Z159,Z5198,Z159,Z159⟩,⟨(R u32 Z1206 32),Z6220,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u75 Z2224 75),(R Z7088 u82 82),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩,⟨⟨Z336,Z5486,Z336,Z336⟩,⟨Z1484,(R Z6439 u122 122),Z1484,Z1484⟩,⟨(R u48 Z2361 48),(R Z7230 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3633,(R (R Z7726 u89 89) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5716,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6628,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2674 116),(R Z7427 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3870⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5934 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2014,(R Z6890 u89 89),Z2014,Z2014⟩,⟨Z3105,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3105,Z3105⟩,Z4927⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5267,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u9 Z1260 9),(R Z6312 u98 98),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2255 48),(R Z7119 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3458,(R (R Z7642 u85 85) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z378,Z5537,Z378,Z378⟩,⟨(R u32 Z1523 32),(R (R Z6496 u89 89) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R Z7250 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3670,(R (R Z7751 u98 98) u122 122),Z3670,Z3670⟩⟩,⟨⟨Z628,Z5749,Z628,Z628⟩,⟨Z1833,(R Z6720 u89 89),Z1833,Z1833⟩,⟨(R u51 Z2804 51),(R Z7446 u98 98),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z4753⟩,⟨⟨Z992,Z6030,Z992,Z992⟩,⟨(R u48 Z2047 48),(R Z6952 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3158,(R Z7539 u82 82),Z3158,Z3158⟩,Z5017⟩⟩,⟨⟨⟨Z275,Z5368,Z275,Z275⟩,⟨(R Z1383 u11 11),Z6348,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2305,Z7156,Z2305,Z2305⟩,⟨Z3514,(R (R (R Z7679 u85 85) u118 118) u122 122),Z3514,Z3514⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5614,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1578 32),(R Z6534 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R Z7273 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3760,Z7781,Z3760,Z3760⟩⟩,⟨⟨Z693,Z5811,Z693,Z693⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6799 u82 82),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u116 Z2872 116),(R Z7471 u122 122),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z4804⟩,⟨⟨Z1095,Z6094,Z1095,Z1095⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6983 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3252,(R (R Z7575 u85 85) u122 122),Z3252,Z3252⟩,Z5093⟩⟩,⟨⟨⟨Z295,Z5457,Z295,Z295⟩,⟨(R u32 Z1431 32),(R Z6400 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R Z7208 u82 82),Z2335,Z2335⟩,⟨Z3572,(R Z7703 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z501,Z5649,Z501,Z501⟩,⟨(R u96 Z1644 96),Z6576,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7409 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3832⟩,⟨⟨Z738,Z5847,Z738,Z738⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6837 u89 89),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u51 Z3016 51),(R Z7493 u82 82),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4863⟩,⟨⟨Z1162,Z6156,Z1162,Z1162⟩,⟨Z2159,Z7007,Z2159,Z2159⟩,⟨Z3328,(R (R Z7594 u98 98) u122 122),Z3328,Z3328⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5230,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z6226,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2229,(R Z7096 u89 89),Z2229,Z2229⟩,⟨Z3395,(R Z7627 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R Z347 u67 67),Z5491,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1502,(R (R Z6456 u85 85) u98 98),Z1502,Z1502⟩,⟨(R u112 Z2375 112),(R Z7236 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3641,(R Z7732 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R Z588 u11 11),Z5723,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u51 Z1771 51),(R Z6644 u122 122),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2750,(R Z7432 u85 85),Z2750,Z2750⟩,Z3874⟩,⟨⟨Z894,Z5970,Z894,Z894⟩,⟨Z2019,(R Z6914 u122 122),Z2019,Z2019⟩,⟨Z3121,(R (R Z7521 u82 82) u89 89),Z3121,Z3121⟩,Z4957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5290,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,Z6321,Z1315,Z1315⟩,⟨(R u112 Z2269 112),(R Z7124 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3465,(R (R Z7651 u85 85) u98 98),Z3465,Z3465⟩⟩,⟨⟨Z386,Z5564,Z386,Z386⟩,⟨(R u32 Z1535 32),(R Z6501 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z7255 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3708,(R Z7764 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u9 Z637 9),Z5759,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u116 Z1852 116),(R Z6753 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2822,(R Z7452 u98 98),Z2822,Z2822⟩,Z4763⟩,⟨⟨(R Z1014 u52 52),(R Z6048 u82 82),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2061 112),Z6964,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3176,(R Z7548 u82 82),Z3176,Z3176⟩,Z5027⟩⟩,⟨⟨⟨Z282,Z5417,Z282,Z282⟩,⟨Z1395,(R (R Z6364 u82 82) u98 98),Z1395,Z1395⟩,⟨Z2312,Z7193,Z2312,Z2312⟩,⟨Z3521,(R (R Z7688 u89 89) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u9 Z463 9),Z5624,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1600 96),(R (R Z6552 u98 98) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),Z7277,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3764,(R Z7800 u122 122),Z3764,Z3764⟩⟩,⟨⟨Z702,Z5815,Z702,Z702⟩,⟨(R (R Z1923 u97 97) u117 117),Z6810,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2962,(R (R Z7480 u118 118) u122 122),Z2962,Z2962⟩,Z4811⟩,⟨⟨Z1105,Z6110,Z1105,Z1105⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6988 u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3262,(R Z7580 u89 89),Z3262,Z3262⟩,Z5117⟩⟩,⟨⟨⟨Z299,Z5461,Z299,Z299⟩,⟨(R u96 Z1445 96),(R Z6410 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,(R Z7213 u82 82),Z2340,Z2340⟩,⟨Z3586,(R Z7708 u89 89),Z3586,Z3586⟩⟩,⟨⟨(R Z507 u73 73),Z5671,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1648 96),Z6587,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7413 u98 98),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3854⟩,⟨⟨(R Z747 u11 11),Z5858,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1977,(R Z6846 u98 98),Z1977,Z1977⟩,⟨Z3035,(R (R Z7498 u82 82) u122 122),Z3035,Z3035⟩,Z4886⟩,⟨⟨Z1180,(R Z6180 u82 82),Z1180,Z1180⟩,⟨(R Z2184 u98 98),(R Z7017 u118 118),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3337,(R Z7600 u118 118),Z3337,Z3337⟩,Z5163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5184,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1193,(R Z6193 u98 98),Z1193,Z1193⟩,⟨Z2200,(R Z7029 u118 118),Z2200,Z2200⟩,⟨Z3372,(R Z7607 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5476,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1466,Z6421,Z1466,Z1466⟩,⟨Z2345,(R Z7222 u118 118),Z2345,Z2345⟩,⟨Z3615,(R Z7714 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u75 Z545 75),Z5692,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1653 96),Z6598,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u114 Z2667 114) 116),Z7419,(R u116 (R u114 Z2667 114) 116),(R u116 (R u114 Z2667 114) 116)⟩,Z3861⟩,⟨⟨(R u75 Z768 75),Z5869,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1993,Z6856,Z1993,Z1993⟩,⟨(R Z3050 u115 115),(R (R Z7508 u82 82) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4908⟩⟩,⟨⟨⟨Z185,Z5256,Z185,Z185⟩,⟨(R u96 Z1232 96),Z6297,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2235 75),(R Z7102 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3434,(R (R Z7634 u85 85) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z353,Z5504,Z353,Z353⟩,⟨(R Z1516 u85 85),(R (R Z6474 u85 85) u118 118),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2387 112),(R (R Z7243 u89 89) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3658,(R (R Z7738 u98 98) u122 122),Z3658,Z3658⟩⟩,⟨⟨Z617,Z5734,Z617,Z617⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6684 u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2787,(R Z7437 u89 89),Z2787,Z2787⟩,Z3880⟩,⟨⟨(R u51 Z943 51),(R Z5987 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z2025,Z6939,Z2025,Z2025⟩,⟨Z3141,(R Z7531 u82 82),Z3141,Z3141⟩,Z5000⟩⟩,⟨⟨⟨Z261,Z5308,Z261,Z261⟩,⟨Z1330,Z6335,Z1330,Z1330⟩,⟨(R u112 Z2280 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3493,(R Z7659 u85 85),Z3493,Z3493⟩⟩,⟨⟨Z403,Z5595,Z403,Z403⟩,⟨(R u96 Z1556 96),(R (R Z6516 u89 89) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z7262 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3716,(R Z7773 u122 122),Z3716,Z3716⟩⟩,⟨⟨(R Z666 u73 73),Z5788,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1873,Z6784,Z1873,Z1873⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7458 u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4774⟩,⟨⟨(R u116 Z1025 116),(R Z6064 u98 98),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u112 Z2073 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7559 u82 82) u118 118),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,Z5063⟩⟩,⟨⟨⟨Z288,Z5434,Z288,Z288⟩,⟨(R u32 Z1414 32),(R Z6376 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2327,Z7200,Z2327,Z2327⟩,⟨Z3553,(R (R Z7695 u89 89) u98 98),Z3553,Z3553⟩⟩,⟨⟨Z472,Z5635,Z472,Z472⟩,⟨(R u96 Z1607 96),(R Z6564 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R (R Z7399 u82 82) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3823,(R Z7823 u118 118),Z3823,Z3823⟩⟩,⟨⟨Z714,Z5832,Z714,Z714⟩,⟨Z1934,(R (R Z6829 u89 89) u98 98),Z1934,Z1934⟩,⟨(R (R Z2971 u50 50) u57 57),Z7485,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4834⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6126 u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2141,(R (R Z6998 u98 98) u122 122),Z2141,Z2141⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7586 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5135⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),Z5188,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1198 u85 85),Z6205,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2218,Z7075,Z2218,Z2218⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨Z328,Z5480,Z328,Z328⟩,⟨Z1481,(R Z6432 u118 118),Z1481,Z1481⟩,⟨(R u48 Z2352 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3619,(R (R Z7723 u89 89) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5707,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1657 96),Z6616,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2671 116),(R (R Z7423 u85 85) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3866⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5887,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2006,Z6867,Z2006,Z2006⟩,⟨(R Z3078 u52 52),(R (R Z7513 u82 82) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4918⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5264,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1244 96),(R Z6306 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3454,(R (R Z7639 u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z360,Z5508,Z360,Z360⟩,⟨(R u32 Z1520 32),(R Z6488 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),(R Z7247 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3665,(R Z7746 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z622,Z5744,Z622,Z622⟩,⟨Z1820,Z6700,Z1820,Z1820⟩,⟨Z2795,(R Z7442 u89 89),Z2795,Z2795⟩,Z4736⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6012 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2038 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3155 u117 117),(R (R Z7536 u82 82) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5010⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5342,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1359 u82 82) u122 122),Z6341,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨Z2295,Z7145,Z2295,Z2295⟩,⟨Z3500,(R (R Z7670 u85 85) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5604,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1573 32),(R (R Z6522 u89 89) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R Z7269 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3756,Z7778,Z3756,Z3756⟩⟩,⟨⟨Z671,Z5800,Z671,Z671⟩,⟨Z1899,(R Z6790 u122 122),Z1899,Z1899⟩,⟨(R Z2862 u52 52),Z7466,(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z4800⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6084 u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2084,(R Z6975 u85 85),Z2084,Z2084⟩,⟨Z3235,(R (R Z7567 u85 85) u89 89),Z3235,Z3235⟩,Z5078⟩⟩,⟨⟨⟨Z292,Z5454,Z292,Z292⟩,⟨(R u32 Z1425 32),(R (R Z6392 u82 82) u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2331,(R (R Z7205 u82 82) u98 98),Z2331,Z2331⟩,⟨Z3560,(R (R Z7700 u89 89) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z498,Z5641,Z498,Z498⟩,⟨(R u32 Z1632 32),Z6573,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2482 112),(R Z7404 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3829,Z7829,Z3829,Z3829⟩⟩,⟨⟨Z721,Z5837,Z721,Z721⟩,⟨Z1959,(R (R Z6834 u89 89) u118 118),Z1959,Z1959⟩,⟨(R u51 Z3007 51),(R (R Z7490 u82 82) u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4848⟩,⟨⟨Z1151,Z6140,Z1151,Z1151⟩,⟨Z2150,(R Z7004 u118 118),Z2150,Z2150⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7590 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5143⟩⟩⟩,⟨⟨⟨⟨Z160,Z5211,Z160,Z160⟩,⟨(R u32 Z1209 32),(R Z6221 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u75 Z2225 75),(R Z7091 u82 82),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3392,(R (R Z7624 u118 118) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z340,Z5487,Z340,Z340⟩,⟨Z1485,(R Z6440 u122 122),Z1485,Z1485⟩,⟨(R u48 Z2362 48),(R Z7231 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3635,(R (R Z7727 u89 89) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z565,Z5719,Z565,Z565⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6636 u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7429 u85 85) u118 118),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3871⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5954,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2015,(R Z6903 u82 82),Z2015,Z2015⟩,⟨Z3108,(R (R Z7518 u82 82) u89 89),Z3108,Z3108⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5270,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u9 Z1266 9),Z6314,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2259 48),(R Z7120 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3460,(R (R Z7643 u85 85) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z379,Z5538,Z379,Z379⟩,⟨(R u32 Z1531 32),(R Z6497 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R (R Z7252 u98 98) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3677,(R Z7752 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u9 Z630 9),Z5750,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R Z1843 u52 52),Z6735,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 Z2805 51),(R (R Z7448 u98 98) u118 118),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4757⟩,⟨⟨Z1001,Z6034,Z1001,Z1001⟩,⟨(R u48 Z2048 48),(R Z6957 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3163,(R Z7542 u82 82),Z3163,Z3163⟩,Z5019⟩⟩,⟨⟨⟨Z276,Z5375,Z276,Z276⟩,⟨(R Z1385 u11 11),(R (R Z6356 u82 82) u85 85),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2306,Z7189,Z2306,Z2306⟩,⟨Z3515,(R (R Z7680 u85 85) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5621,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1580 32),(R Z6536 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2465 48),Z7274,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3761,(R Z7789 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z694,Z5812,Z694,Z694⟩,⟨(R Z1919 u97 97),(R (R Z6803 u82 82) u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2890 u118 118),Z7472,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4805⟩,⟨⟨Z1096,Z6096,Z1096,Z1096⟩,⟨Z2110,(R Z6984 u89 89),Z2110,Z2110⟩,⟨Z3258,(R Z7577 u85 85),Z3258,Z3258⟩,Z5101⟩⟩,⟨⟨⟨Z296,Z5458,Z296,Z296⟩,⟨(R u32 Z1432 32),(R Z6405 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2336,(R (R Z7210 u82 82) u118 118),Z2336,Z2336⟩,⟨Z3575,(R Z7704 u89 89),Z3575,Z3575⟩⟩,⟨⟨Z503,Z5650,Z503,Z503⟩,⟨(R u96 Z1645 96),(R Z6582 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R Z7410 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3847⟩,⟨⟨Z739,Z5848,Z739,Z739⟩,⟨(R Z1974 u118 118),(R Z6838 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3022 u57 57),(R Z7494 u82 82),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z4867⟩,⟨⟨Z1164,Z6164,Z1164,Z1164⟩,⟨Z2166,Z7008,Z2166,Z2166⟩,⟨Z3331,(R Z7595 u98 98),Z3331,Z3331⟩,Z5147⟩⟩⟩,⟨⟨⟨⟨Z179,Z5233,Z179,Z179⟩,⟨(R u32 Z1218 32),Z6228,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2230 75),(R Z7097 u98 98),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3397,(R Z7630 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R Z348 u67 67),Z5494,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1508,(R Z6458 u85 85),Z1508,Z1508⟩,⟨(R u112 Z2376 112),(R (R Z7238 u89 89) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3642,(R Z7733 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R Z590 u11 11),Z5727,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6648,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2754,(R Z7433 u85 85),Z2754,Z2754⟩,Z3875⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5974 u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2020,Z6933,Z2020,Z2020⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7522 u82 82) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4981⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5303,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z6323,Z1316,Z1316⟩,⟨(R u112 Z2273 112),(R (R Z7125 u89 89) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3467,(R Z7653 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z391,Z5582,Z391,Z391⟩,⟨(R u96 Z1546 96),(R Z6502 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),Z7257,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3710,(R (R Z7766 u98 98) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z646,Z5766,Z646,Z646⟩,⟨(R u116 Z1854 116),(R Z6761 u122 122),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2823,Z7453,Z2823,Z2823⟩,Z4765⟩,⟨⟨Z1021,Z6050,Z1021,Z1021⟩,⟨(R u112 Z2064 112),(R Z6966 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3181,(R (R Z7549 u82 82) u122 122),Z3181,Z3181⟩,Z5052⟩⟩,⟨⟨⟨Z283,Z5420,Z283,Z283⟩,⟨(R u75 Z1403 75),(R Z6366 u82 82),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2315,Z7195,Z2315,Z2315⟩,⟨Z3522,(R (R Z7689 u89 89) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u9 Z465 9),Z5625,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1602 96),(R Z6554 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R Z7285 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3810,Z7801,Z3810,Z3810⟩⟩,⟨⟨Z703,Z5816,Z703,Z703⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,⟨Z2965,(R Z7481 u118 118),Z2965,Z2965⟩,Z4812⟩,⟨⟨Z1114,(R Z6114 u82 82),Z1114,Z1114⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6989 u89 89) u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3264,(R Z7581 u89 89),Z3264,Z3264⟩,Z5119⟩⟩,⟨⟨⟨Z300,Z5462,Z300,Z300⟩,⟨(R u96 Z1446 96),(R Z6412 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,(R Z7216 u89 89),Z2341,Z2341⟩,⟨Z3589,(R (R Z7709 u89 89) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R Z508 u73 73),Z5679,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1649 96),Z6588,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7414,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3855⟩,⟨⟨Z748,Z5859,Z748,Z748⟩,⟨Z1981,Z6849,Z1981,Z1981⟩,⟨Z3044,(R Z7499 u82 82),Z3044,Z3044⟩,Z4887⟩,⟨⟨Z1181,Z6182,Z1181,Z1181⟩,⟨(R (R Z2186 u98 98) u122 122),Z7018,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3339,Z7601,Z3339,Z3339⟩,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5185,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u85 85),(R Z6194 u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2203,Z7032,Z2203,Z2203⟩,⟨Z3373,(R Z7609 u122 122),Z3373,Z3373⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5477,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1475,Z6424,Z1475,Z1475⟩,⟨Z2346,(R Z7224 u122 122),Z2346,Z2346⟩,⟨Z3616,(R (R Z7715 u89 89) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u75 Z548 75),Z5704,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1654 96),Z6600,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u114 Z2668 114) 116),(R Z7420 u122 122),(R u116 (R u114 Z2668 114) 116),(R u116 (R u114 Z2668 114) 116)⟩,Z3862⟩,⟨⟨Z774,Z5870,Z774,Z774⟩,⟨Z1994,Z6861,Z1994,Z1994⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7510 u82 82) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4910⟩⟩,⟨⟨⟨Z186,Z5257,Z186,Z186⟩,⟨(R u96 Z1235 96),Z6299,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R Z7104 u122 122),Z2236,Z2236⟩,⟨Z3437,(R (R Z7635 u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z354,Z5505,Z354,Z354⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6476 u85 85) u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2388 112),(R Z7244 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3660,(R Z7739 u98 98),Z3660,Z3660⟩⟩,⟨⟨Z618,Z5735,Z618,Z618⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6688 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u51 Z2792 51),(R (R Z7439 u89 89) u118 118),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3881⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z5992 u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2027,(R Z6941 u118 118),Z2027,Z2027⟩,⟨Z3147,(R Z7532 u82 82),Z3147,Z3147⟩,Z5001⟩⟩,⟨⟨⟨Z262,Z5309,Z262,Z262⟩,⟨(R (R Z1354 u82 82) u89 89),Z6336,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2281 112),(R Z7135 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3495,(R Z7660 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z404,Z5596,Z404,Z404⟩,⟨(R u96 Z1557 96),(R Z6517 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),Z7263,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3733,Z7774,Z3733,Z3733⟩⟩,⟨⟨(R Z667 u73 73),Z5792,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6786,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2838 u115 115),Z7459,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4779⟩,⟨⟨(R Z1036 u82 82),Z6066,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 Z2074 112),(R (R Z6972 u85 85) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3211,(R Z7562 u82 82),Z3211,Z3211⟩,Z5068⟩⟩,⟨⟨⟨Z289,Z5441,Z289,Z289⟩,⟨(R u32 Z1419 32),(R (R Z6384 u82 82) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,Z7201,Z2328,Z2328⟩,⟨Z3555,(R (R Z7696 u89 89) u98 98),Z3555,Z3555⟩⟩,⟨⟨Z475,Z5636,Z475,Z475⟩,⟨(R u96 Z1608 96),(R Z6568 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R (R Z7400 u82 82) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3826,(R Z7825 u118 118),Z3826,Z3826⟩⟩,⟨⟨Z715,Z5833,Z715,Z715⟩,⟨Z1943,(R Z6830 u89 89),Z1943,Z1943⟩,⟨Z2999,(R Z7486 u122 122),Z2999,Z2999⟩,Z4835⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6127 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2144,(R Z6999 u98 98),Z2144,Z2144⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7587 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5136⟩⟩⟩,⟨⟨⟨⟨Z141,Z5189,Z141,Z141⟩,⟨Z1199,Z6206,Z1199,Z1199⟩,⟨(R u75 Z2219 75),(R (R Z7083 u82 82) u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3380,(R Z7615 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z329,Z5481,Z329,Z329⟩,⟨Z1482,Z6436,Z1482,Z1482⟩,⟨(R u48 Z2359 48),(R (R Z7228 u85 85) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3620,(R (R (R Z7724 u89 89) u118 118) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5709,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1658 96),(R Z6620 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2672 116),(R (R Z7424 u85 85) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3868⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5895,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2009,Z6879,Z2009,Z2009⟩,⟨(R u116 Z3086 116),(R (R Z7514 u82 82) u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4919⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5265,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,(R Z6308 u89 89),Z1255,Z1255⟩,⟨(R u48 Z2253 48),(R Z7111 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3455,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z365,Z5511,Z365,Z365⟩,⟨(R u32 Z1521 32),(R Z6492 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R Z7248 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3666,(R (R Z7749 u98 98) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u9 Z624 9),Z5745,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1822,(R Z6704 u122 122),Z1822,Z1822⟩,⟨Z2796,(R Z7443 u89 89),Z2796,Z2796⟩,Z4741⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6020 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),(R (R Z6949 u82 82) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7537 u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5014⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5353,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1360,Z6343,Z1360,Z1360⟩,⟨Z2300,(R Z7153 u118 118),Z2300,Z2300⟩,⟨Z3505,(R Z7671 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5606,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1574 32),(R Z6526 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),Z7270,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3758,(R Z7779 u122 122),Z3758,Z3758⟩⟩,⟨⟨Z676,Z5803,Z676,Z676⟩,⟨Z1901,Z6791,Z1901,Z1901⟩,⟨(R Z2865 u52 52),(R Z7469 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4802⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6088,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u9 Z2090 9),(R Z6980 u85 85),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3236,(R Z7569 u85 85),Z3236,Z3236⟩,Z5088⟩⟩,⟨⟨⟨Z293,Z5455,Z293,Z293⟩,⟨(R u32 Z1426 32),(R Z6396 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,(R Z7206 u82 82),Z2332,Z2332⟩,⟨Z3561,(R Z7701 u89 89),Z3561,Z3561⟩⟩,⟨⟨Z499,Z5647,Z499,Z499⟩,⟨(R u32 Z1642 32),Z6574,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z7406 u82 82) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3830,(R Z7830 u122 122),Z3830,Z3830⟩⟩,⟨⟨Z723,Z5841,Z723,Z723⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6835 u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u51 Z3008 51),(R (R Z7491 u82 82) u98 98),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4854⟩,⟨⟨Z1160,Z6144,Z1160,Z1160⟩,⟨Z2153,Z7005,Z2153,Z2153⟩,⟨Z3318,(R (R Z7592 u98 98) u118 118),Z3318,Z3318⟩,Z5144⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5215,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),(R Z6222 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2226,(R Z7093 u82 82),Z2226,Z2226⟩,⟨Z3393,(R Z7625 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z341,Z5488,Z341,Z341⟩,⟨Z1486,(R (R Z6450 u85 85) u89 89),Z1486,Z1486⟩,⟨(R u48 Z2363 48),(R Z7234 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3637,(R Z7728 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z581,Z5720,Z581,Z581⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6640,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2748,(R Z7430 u85 85),Z2748,Z2748⟩,Z3872⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5962,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2016,(R Z6906 u89 89),Z2016,Z2016⟩,⟨Z3109,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3109,Z3109⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5272,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1276 u17 17) u57 57),Z6318,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R Z7121 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3462,(R (R Z7645 u85 85) u98 98),Z3462,Z3462⟩⟩,⟨⟨Z380,Z5541,Z380,Z380⟩,⟨(R u32 Z1532 32),(R Z6498 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R Z7253 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3680,(R Z7753 u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u9 Z631 9),Z5752,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R Z1844 u52 52),(R Z6737 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2807,(R (R Z7450 u98 98) u122 122),Z2807,Z2807⟩,Z4758⟩,⟨⟨Z1003,Z6042,Z1003,Z1003⟩,⟨(R u48 Z2050 48),(R Z6960 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3166,(R Z7544 u82 82),Z3166,Z3166⟩,Z5020⟩⟩,⟨⟨⟨Z277,Z5386,Z277,Z277⟩,⟨(R Z1386 u11 11),(R (R Z6358 u82 82) u89 89),(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2309,(R Z7190 u85 85),Z2309,Z2309⟩,⟨Z3517,(R (R Z7681 u85 85) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z459,Z5622,Z459,Z459⟩,⟨(R u32 Z1582 32),(R Z6541 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7275 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3762,(R Z7798 u118 118),Z3762,Z3762⟩⟩,⟨⟨Z695,Z5813,Z695,Z695⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6804 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2958,Z7473,Z2958,Z2958⟩,Z4806⟩,⟨⟨Z1101,Z6100,Z1101,Z1101⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6985 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3260,(R (R Z7578 u89 89) u98 98),Z3260,Z3260⟩,Z5103⟩⟩,⟨⟨⟨Z297,Z5459,Z297,Z297⟩,⟨Z1437,(R Z6407 u89 89),Z1437,Z1437⟩,⟨Z2338,(R Z7211 u82 82),Z2338,Z2338⟩,⟨Z3579,(R Z7705 u89 89),Z3579,Z3579⟩⟩,⟨⟨Z505,Z5652,Z505,Z505⟩,⟨(R u96 Z1646 96),(R Z6584 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7411 u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3848⟩,⟨⟨Z740,Z5849,Z740,Z740⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6841 u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z3031,(R (R Z7496 u82 82) u118 118),Z3031,Z3031⟩,Z4872⟩,⟨⟨Z1167,Z6174,Z1167,Z1167⟩,⟨Z2169,Z7009,Z2169,Z2169⟩,⟨Z3333,(R Z7596 u98 98),Z3333,Z3333⟩,Z5154⟩⟩⟩,⟨⟨⟨⟨Z180,Z5237,Z180,Z180⟩,⟨(R u32 Z1219 32),Z6230,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2231 75),Z7098,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3399,(R Z7631 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R Z349 u67 67),Z5495,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6460 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2378 112),(R Z7239 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3644,(R Z7734 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z591,Z5728,Z591,Z591⟩,⟨Z1796,Z6652,Z1796,Z1796⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7434 u89 89) u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3876⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5984 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2022,(R Z6934 u85 85),Z2022,Z2022⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7524 u82 82) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5304,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1317,(R Z6330 u118 118),Z1317,Z1317⟩,⟨(R u112 Z2274 112),(R Z7126 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3488,(R (R Z7655 u85 85) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z398,Z5585,Z398,Z398⟩,⟨(R u96 Z1547 96),(R Z6503 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),Z7258,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3712,Z7769,Z3712,Z3712⟩⟩,⟨⟨Z648,Z5771,Z648,Z648⟩,⟨(R u116 Z1863 116),(R Z6779 u82 82),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2833,Z7454,Z2833,Z2833⟩,Z4766⟩,⟨⟨(R u116 Z1022 116),(R Z6056 u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2065 112),(R Z6968 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3182,(R Z7550 u82 82),Z3182,Z3182⟩,Z5053⟩⟩,⟨⟨⟨Z284,Z5427,Z284,Z284⟩,⟨Z1404,(R Z6368 u82 82),Z1404,Z1404⟩,⟨Z2318,(R Z7197 u118 118),Z2318,Z2318⟩,⟨Z3524,(R (R Z7690 u89 89) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u9 Z466 9),Z5629,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1603 96),(R Z6556 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z7288,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3813,(R Z7810 u118 118),Z3813,Z3813⟩⟩,⟨⟨Z704,Z5819,Z704,Z704⟩,⟨Z1925,Z6817,Z1925,Z1925⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7482 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4825⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6116 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6990 u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7583 u89 89) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5121⟩⟩,⟨⟨⟨Z308,Z5463,Z308,Z308⟩,⟨(R u96 Z1450 96),Z6413,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,(R Z7217 u98 98),Z2342,Z2342⟩,⟨Z3591,(R Z7710 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R Z509 u73 73),Z5686,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1650 96),(R Z6592 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7415,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3858⟩,⟨⟨(R Z749 u11 11),Z5862,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1989,(R Z6851 u118 118),Z1989,Z1989⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4901⟩,⟨⟨Z1184,Z6184,Z1184,Z1184⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7019 u122 122),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3341,(R Z7602 u122 122),Z3341,Z3341⟩,Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z5186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u85 85),(R Z6196 u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2211 u11 11),(R Z7034 u122 122),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5478,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,(R Z6429 u118 118),Z1476,Z1476⟩,⟨Z2347,Z7225,Z2347,Z2347⟩,⟨Z3617,(R Z7716 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u75 Z557 75),Z5705,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1655 96),Z6604,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u114 Z2669 114) 116),Z7421,(R u116 (R u114 Z2669 114) 116),(R u116 (R u114 Z2669 114) 116)⟩,Z3863⟩,⟨⟨Z777,Z5871,Z777,Z777⟩,⟨Z2002,(R Z6864 u118 118),Z2002,Z2002⟩,⟨(R Z3073 u52 52),(R (R Z7511 u82 82) u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4911⟩⟩,⟨⟨⟨Z187,Z5260,Z187,Z187⟩,⟨(R u96 Z1236 96),(R Z6302 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2242,Z7105,Z2242,Z2242⟩,⟨Z3451,(R (R Z7636 u85 85) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z356,Z5506,Z356,Z356⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6480 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2389 112),(R (R Z7245 u89 89) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3661,(R Z7740 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u9 Z619 9),Z5736,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1818,(R Z6692 u122 122),Z1818,Z1818⟩,⟨(R u51 Z2793 51),(R Z7440 u89 89),(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z3885⟩,⟨⟨Z967,Z5994,Z967,Z967⟩,⟨Z2028,Z6944,Z2028,Z2028⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7534 u82 82) u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5007⟩⟩,⟨⟨⟨Z263,Z5310,Z263,Z263⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z6338 u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2286 112),Z7138,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3496,(R (R Z7668 u85 85) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z405,Z5597,Z405,Z405⟩,⟨(R u96 Z1559 96),(R Z6519 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),Z7264,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3735,Z7775,Z3735,Z3735⟩⟩,⟨⟨(R Z669 u73 73),Z5794,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6788 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7460,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4782⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6074,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2079,(R Z6973 u85 85),Z2079,Z2079⟩,⟨Z3222,(R Z7563 u82 82),Z3222,Z3222⟩,Z5071⟩⟩,⟨⟨⟨Z290,Z5445,Z290,Z290⟩,⟨(R u32 Z1420 32),(R Z6386 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2329,(R Z7202 u82 82),Z2329,Z2329⟩,⟨Z3557,(R Z7697 u89 89),Z3557,Z3557⟩⟩,⟨⟨Z478,Z5637,Z478,Z478⟩,⟨(R u32 Z1627 32),Z6570,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2480 112),(R (R Z7401 u82 82) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3827,(R Z7827 u122 122),Z3827,Z3827⟩⟩,⟨⟨Z716,Z5835,Z716,Z716⟩,⟨Z1950,(R Z6831 u89 89),Z1950,Z1950⟩,⟨(R u51 Z3004 51),Z7488,(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4836⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6134,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2145,Z7001,Z2145,Z2145⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7588 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨Z158,Z5192,Z158,Z158⟩,⟨(R Z1200 u85 85),(R Z6216 u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2223,(R (R Z7084 u82 82) u89 89),Z2223,Z2223⟩,⟨Z3384,Z7616,Z3384,Z3384⟩⟩,⟨⟨Z330,Z5484,Z330,Z330⟩,⟨Z1483,(R Z6437 u122 122),Z1483,Z1483⟩,⟨(R u48 Z2360 48),(R Z7229 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3632,(R (R Z7725 u89 89) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5712,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1723,Z6624,Z1723,Z1723⟩,⟨(R u116 Z2673 116),(R Z7425 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3869⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5902,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2013,Z6888,Z2013,Z2013⟩,⟨(R Z3101 u122 122),(R (R Z7515 u82 82) u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4926⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5266,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u9 Z1257 9),(R Z6310 u98 98),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2254 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,(R (R Z7641 u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z377,Z5534,Z377,Z377⟩,⟨(R u32 Z1522 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R Z7249 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3668,(R Z7750 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R u9 Z625 9),Z5746,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1831,Z6712,Z1831,Z1831⟩,⟨Z2797,(R Z7444 u98 98),Z2797,Z2797⟩,Z4749⟩,⟨⟨Z989,Z6024,Z989,Z989⟩,⟨(R u48 Z2044 48),(R Z6950 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7538 u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5016⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5362,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1381 u11 11),Z6346,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2303,Z7154,Z2303,Z2303⟩,⟨Z3510,(R Z7672 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5613,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1575 32),(R Z6532 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),Z7271,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3759,Z7780,Z3759,Z3759⟩⟩,⟨⟨Z692,Z5809,Z692,Z692⟩,⟨Z1912,(R (R Z6795 u82 82) u89 89),Z1912,Z1912⟩,⟨(R Z2866 u52 52),Z7470,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4803⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6092 u122 122),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u9 Z2096 9),(R (R Z6982 u89 89) u98 98),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3248,(R Z7571 u85 85),Z3248,Z3248⟩,Z5091⟩⟩,⟨⟨⟨Z294,Z5456,Z294,Z294⟩,⟨(R u32 Z1430 32),(R Z6398 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2333,(R Z7207 u82 82),Z2333,Z2333⟩,⟨Z3563,(R (R Z7702 u89 89) u122 122),Z3563,Z3563⟩⟩,⟨⟨Z500,Z5648,Z500,Z500⟩,⟨(R u96 Z1643 96),Z6575,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7407 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3831⟩,⟨⟨Z724,Z5845,Z724,Z724⟩,⟨(R Z1972 u98 98),(R (R Z6836 u89 89) u122 122),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3009,(R Z7492 u82 82),Z3009,Z3009⟩,Z4861⟩,⟨⟨Z1161,(R Z6152 u118 118),Z1161,Z1161⟩,⟨Z2156,(R Z7006 u122 122),Z2156,Z2156⟩,⟨Z3322,(R Z7593 u98 98),Z3322,Z3322⟩,Z5145⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5225,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),(R Z6224 u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2228 75),(R Z7095 u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3394,(R Z7626 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z346,Z5490,Z346,Z346⟩,⟨Z1489,(R (R Z6452 u85 85) u89 89),Z1489,Z1489⟩,⟨(R u48 Z2364 48),(R (R Z7235 u85 85) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3639,(R (R Z7730 u89 89) u122 122),Z3639,Z3639⟩⟩,⟨⟨Z585,Z5722,Z585,Z585⟩,⟨Z1765,(R Z6641 u122 122),Z1765,Z1765⟩,⟨Z2749,(R (R Z7431 u85 85) u122 122),Z2749,Z2749⟩,Z3873⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5964,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2018,Z6910,Z2018,Z2018⟩,⟨Z3115,(R (R Z7520 u82 82) u89 89),Z3115,Z3115⟩,Z4955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5287,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z6320,Z1307,Z1307⟩,⟨(R u48 Z2261 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3463,(R (R (R Z7649 u85 85) u98 98) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z382,Z5557,Z382,Z382⟩,⟨(R u32 Z1533 32),(R Z6499 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R Z7254 u98 98) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3703,(R (R Z7761 u98 98) u118 118),Z3703,Z3703⟩⟩,⟨⟨Z634,Z5757,Z634,Z634⟩,⟨(R u116 Z1850 116),(R Z6750 u82 82),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2821,(R Z7451 u98 98),Z2821,Z2821⟩,Z4761⟩,⟨⟨(R Z1012 u52 52),(R Z6046 u82 82),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u112 Z2058 112),Z6963,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3175,(R (R Z7547 u82 82) u118 118),Z3175,Z3175⟩,Z5025⟩⟩,⟨⟨⟨Z281,Z5388,Z281,Z281⟩,⟨(R u75 Z1394 75),(R (R Z6362 u82 82) u98 98),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2311,(R Z7191 u89 89),Z2311,Z2311⟩,⟨Z3519,(R Z7683 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u9 Z460 9),Z5623,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1599 96),(R Z6544 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),Z7276,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3763,Z7799,Z3763,Z3763⟩⟩,⟨⟨Z697,Z5814,Z697,Z697⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6807 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2959,(R Z7479 u118 118),Z2959,Z2959⟩,Z4808⟩,⟨⟨Z1102,Z6102,Z1102,Z1102⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6987 u89 89) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3261,(R Z7579 u89 89),Z3261,Z3261⟩,Z5105⟩⟩,⟨⟨⟨Z298,Z5460,Z298,Z298⟩,⟨(R u96 Z1440 96),(R Z6408 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2339,(R (R Z7212 u82 82) u122 122),Z2339,Z2339⟩,⟨Z3585,(R (R Z7707 u89 89) u118 118),Z3585,Z3585⟩⟩,⟨⟨(R Z506 u73 73),Z5658,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1647 96),Z6585,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7412 u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3853⟩,⟨⟨(R Z746 u11 11),Z5852,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6845 u98 98) u122 122),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z3032,(R Z7497 u82 82),Z3032,Z3032⟩,Z4874⟩,⟨⟨Z1173,(R Z6178 u82 82),Z1173,Z1173⟩,⟨(R (R Z2183 u98 98) u122 122),Z7014,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3335,Z7598,Z3335,Z3335⟩,Z5158⟩⟩⟩,⟨⟨⟨⟨Z181,Z5245,Z181,Z181⟩,⟨(R u32 Z1221 32),Z6232,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2233 75),Z7099,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3432,Z7632,Z3432,Z3432⟩⟩,⟨⟨(R Z351 u67 67),Z5497,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6464 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2385 112),(R Z7240 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3647,(R (R Z7736 u98 98) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u75 Z593 75),Z5730,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6676 u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7435 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3877⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5985 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2023,(R Z6935 u89 89),Z2023,Z2023⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4989⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5305,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1325,(R Z6332 u118 118),Z1325,Z1325⟩,⟨(R u112 Z2275 112),(R Z7127 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3489,(R Z7656 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z400,Z5586,Z400,Z400⟩,⟨(R u96 Z1548 96),(R Z6504 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7260 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3713,(R Z7771 u118 118),Z3713,Z3713⟩⟩,⟨⟨Z659,Z5773,Z659,Z659⟩,⟨(R Z1866 u98 98),Z6780,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7456 u118 118),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4767⟩,⟨⟨Z1023,(R Z6058 u89 89),Z1023,Z1023⟩,⟨(R u112 Z2067 112),Z6969,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3184,(R Z7551 u82 82),Z3184,Z3184⟩,Z5056⟩⟩,⟨⟨⟨Z285,Z5429,Z285,Z285⟩,⟨(R u75 Z1406 75),(R Z6372 u82 82),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2319,Z7198,Z2319,Z2319⟩,⟨Z3525,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u9 Z469 9),Z5630,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1604 96),(R (R Z6557 u98 98) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z7290 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3816,(R Z7815 u122 122),Z3816,Z3816⟩⟩,⟨⟨Z705,Z5820,Z705,Z705⟩,⟨Z1930,(R (R Z6818 u85 85) u89 89),Z1930,Z1930⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7483 u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4828⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6124 u85 85),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2136,(R Z6992 u98 98),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7584 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5124⟩⟩,⟨⟨⟨Z309,Z5473,Z309,Z309⟩,⟨(R u96 Z1456 96),Z6415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2343,Z7218,Z2343,Z2343⟩,⟨Z3613,(R Z7711 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R Z510 u73 73),Z5690,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1651 96),Z6596,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7416,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3859⟩,⟨⟨(R u75 Z761 75),Z5865,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1990,Z6852,Z1990,Z1990⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7503 u82 82) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4902⟩,⟨⟨Z1191,(R Z6186 u85 85),Z1191,Z1191⟩,⟨(R (R Z2188 u98 98) u122 122),Z7020,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23386 ok23386)
