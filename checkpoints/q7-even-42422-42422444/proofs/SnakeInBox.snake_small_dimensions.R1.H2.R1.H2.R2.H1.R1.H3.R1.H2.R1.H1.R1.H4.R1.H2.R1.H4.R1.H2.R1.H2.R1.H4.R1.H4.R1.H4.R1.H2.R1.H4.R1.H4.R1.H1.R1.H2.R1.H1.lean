import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s41523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727732084797) (lf 6125057705276382412822) (lf 57349)) (node (lf 85231410240267290920763402) (lf 7379517363785671557136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 67624059232283) (lf 7379535391378320605224) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 108862456250394) (lf 8120901705) (lf 8120901705))) (node (node (lf 84122371432581) (lf 3211543) (lf 1099009158747635738) (lf 84122371432581)) (node (lf 100617059377319) (lf 7379481339386699038744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564849) (lf 9372026949020989390894) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 16375513121) (lf 8523604055) (lf 8523604055))) (node (node (lf 81605370723237347941498886) (lf 3260743) (lf 9076870038840868192306) (lf 81605370723237347941498886)) (node (lf 11142328850567662002214) (lf 7600815248872875294748) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027432139) (lf 9372026963314640552008) (lf 14027432139) (lf 14027432139)) (node (lf 136354878521512) (lf 7748371176069194350600) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 954848893111255172) (lf 3187075) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622757) (lf 8855220868584682405918) (lf 12416622757) (lf 12416622757)) (node (lf 133605361377491) (lf 738678858970333196) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 8781596011980690964492) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 2483101701) (lf 115457138711704186097745982) (lf 9224173760060007530518) (lf 2483101701)) (node (lf 1302559) (lf 9371873810140984098832) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9371873823335123632168) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 17248321572) (lf 67626206978075) (lf 67626206978075))) (node (node (lf 1006739467) (lf 3391773) (lf 111061680865316) (lf 1006739467)) (node (lf 97318121824421) (lf 7600878297068635340824) (lf 97318121824421) (lf 97318121824421)) (node (lf 47834057990151) (lf 9150422830154240180278) (lf 47834057990151) (lf 47834057990151)) (node (lf 778329) (lf 1157555959674814538) (lf 778329) (lf 778329))) (node (node (lf 9346855575561) (lf 3227987) (lf 134156391448686) (lf 9346855575561)) (node (lf 3288719401) (lf 9371765730346996776988) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 9372062995410194464846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 111059801817096) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65425170161687) (lf 9297996769550045495326) (lf 65425170161687) (lf 65425170161687)) (node (lf 134705007206611) (lf 141296773840910) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 747675606019424270) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2617434119) (lf 2105597) (lf 9076897045045469675542) (lf 2617434119)) (node (lf 999903581619609750) (lf 6346391613663047041048) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564735) (lf 9298140892434703007788) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1157540564095877158) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 24740957921293) (lf 3326247) (lf 97867675353126) (lf 24740957921293)) (node (lf 11745468555) (lf 7600977376260437671960) (lf 11745468555) (lf 11745468555)) (node (lf 1035945575462789254) (lf 9150548930943806783542) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810593) (lf 1157562559563251828) (lf 1810593) (lf 1810593))) (node (node (lf 6493974569610265067656) (lf 3408225) (lf 9003083080138081812562) (lf 6493974569610265067656)) (node (lf 1466419) (lf 8043744272225569259548) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 9372081016405773746266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200477232) (lf 7305550241306580729868) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7895918115861830975622) (lf 8043483056850111528976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 8855392005370522796062) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1157559254183215118) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 7453232281387094294542) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 22541129293829) (lf 3482023) (lf 11945787418) (lf 22541129293829)) (node (lf 3020201989) (lf 6641584554839210524696) (lf 3020201989) (lf 3020201989)) (node (lf 17114325175) (lf 8855337970971087274030) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1157555958064201778) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049477) (lf 3391797) (lf 9224480013630762303526) (lf 95118293049477)) (node (lf 12684992677) (lf 6346391615862070296604) (lf 12684992677) (lf 12684992677)) (node (lf 12175256455500821782538) (lf 8043735281518988918842) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911015) (lf 9076437670186895654920) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7600815249972386922526) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 801729253485199368) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 9224110704167666089996) (lf 2007157) (lf 2007157))) (node (node (lf 17044376608787) (lf 9371657637358869921808) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120639541) (lf 7895990182247599030312) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 1157533965952270358) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702428837122097210) (lf 137448483930126) (lf 1702428837122097210) (lf 1702428837122097210))))) (node (node (node (node (lf 155655) (lf 14020102025499227422780) (lf 7453223278585886048278) (lf 155655)) (node (lf 1286173) (lf 7600896307069098344464) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 7600959370658021179432) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 115459526115354) (lf 14564384969) (lf 14564384969))) (node (node (lf 110512261111941) (lf 3326231) (lf 7305658340891777351716) (lf 110512261111941)) (node (lf 100617059360903) (lf 7895990173451506008088) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548465) (lf 7379517383576880857140) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 16510099574) (lf 8523603999) (lf 8523603999))) (node (node (lf 113809185431687) (lf 3490121) (lf 134153707094086) (lf 113809185431687)) (node (lf 131403519221927) (lf 9371702679952213475356) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980237) (lf 8855392031758801862734) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 6567788562548890320904) (lf 16174915757) (lf 16174915757))) (node (node (lf 954862087519273092) (lf 3277179) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443154597) (lf 6862999530218191224862) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739747986) (lf 17248124940) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023543) (lf 9224479999337111142412) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 140204578693311) (lf 130851950936086) (lf 11074084997)) (node (lf 34636696870927) (lf 9298239956233342550032) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107757) (lf 9371900844932887904296) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 1107975679092113444) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 5033287691) (lf 3522845) (lf 135250937036836) (lf 5033287691)) (node (lf 97318121824393) (lf 9150404799263056248856) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762355195910) (lf 9371846809433940754486) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1056861) (lf 1157562556744679498) (lf 1056861) (lf 1056861))) (node (node (lf 44531361898505) (lf 3375445) (lf 137455329034356) (lf 44531361898505)) (node (lf 7583703085) (lf 8855274910680699322396) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 9372081013107238862932) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 135249057988616) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 7822320294045380313118) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482325) (lf 1157516373229092878) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421687) (lf 1098956382188814350) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 891802890870751258) (lf 10134560903)) (node (lf 270367) (lf 6862900447727854010392) (lf 270367) (lf 270367)) (node (lf 4228309039) (lf 7379508373079091216430) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 1157559255793827878) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 42334217805837) (lf 3522857) (lf 115459861659686) (lf 42334217805837)) (node (lf 12483674284) (lf 9150512885654113337368) (lf 12483674284) (lf 12483674284)) (node (lf 12101460473106039095304) (lf 9150666024534118629430) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 76974940848136) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1378133375302656018) (lf 9371927859933582409756) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8781650092566125265038) (lf 141303216980001) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974449) (lf 738667307118837772) (lf 1974449) (lf 1974449))) (node (node (lf 7896026205551422750854) (lf 6346391609265000529936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 9298140884738121613342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1157562552718147598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 7305712371992677990414) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 22541666230281) (lf 3178761) (lf 1125997771565187098) (lf 22541666230281)) (node (lf 95119098552453) (lf 7527028270378879615000) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371806279240076607646) (lf 8043708253324154880046) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853149) (lf 1157562555134066738) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046280383705464964) (lf 3506491) (lf 130853829984306) (lf 7527046280383705464964)) (node (lf 1548461) (lf 6862900449926877265948) (lf 1548461) (lf 1548461)) (node (lf 120410416455883) (lf 9371909862027747311674) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081639) (lf 6567716504954852261896) (lf 16712081639) (lf 16712081639))) (node (node (lf 14295441555) (lf 3228023) (lf 14295441555) (lf 14295441555)) (node (lf 11363464596172608782372) (lf 8855193846986918133790) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 945844441561317384) (lf 14027448465) (lf 14027448465)) (node (lf 8121131093) (lf 8781451896792614846476) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437539397651) (lf 7895963147455695224848) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1157555956185153558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067229371) (lf 8781596013080202592270) (lf 139105067229371) (lf 139105067229371))))) (node (node (node (node (lf 1138821) (lf 16980549853) (lf 6567788570245471715350) (lf 1138821)) (node (lf 10478164982626875817996) (lf 7896107262643771342864) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16845889723) (lf 8855337967672552390696) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 141303619682330) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261243017) (lf 3473689) (lf 9224119724561060380708) (lf 110512261243017)) (node (lf 1035923583082487942) (lf 9371729699350954491928) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1515681) (lf 7896107282434980642868) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157536168196784198) (lf 14967070879) (lf 14967070879))) (node (node (lf 113811198828687) (lf 3260747) (lf 130855440597066) (lf 113811198828687)) (node (lf 12819226767) (lf 7600842270470639566876) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 9298122896727891165262) (lf 1695823) (lf 1695823)) (node (lf 16107798700) (lf 9002758780282980319240) (lf 16107798700) (lf 16107798700))) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 7527091324072197799966) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1157540562351046668) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1105927) (lf 9445881521099197104318) (lf 7453376400973216923670) (lf 1105927)) (node (lf 52228882882575) (lf 5829873772398985314328) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107357) (lf 9298122875837170237480) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 1157522971909570598) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 13624254603) (lf 3522847) (lf 9076707901557701165092) (lf 13624254603)) (node (lf 11342766217) (lf 7600896311467144855576) (lf 11342766217) (lf 11342766217)) (node (lf 113812943986823) (lf 9150512902146787754038) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 1108000967859552338) (lf 1827037) (lf 1827037))) (node (node (lf 82209907356971112272592904) (lf 3490133) (lf 9076870049835984470086) (lf 82209907356971112272592904)) (node (lf 11879702701) (lf 8855337961075482624028) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9150666042126304673878) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 9076689871766028861448) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118208171548823) (lf 7895891089861657165840) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 9298059819944828796958) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 891801246435426318) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957968363734) (lf 7305649321597894688782) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 1107975676205760538) (lf 11208351879)) (node (lf 1319071) (lf 7822131139562495524888) (lf 1319071) (lf 1319071)) (node (lf 8523341871) (lf 7896026214343152943150) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1157562554328760358) (lf 6241869901) (lf 6241869901))) (node (node (lf 112709673787531) (lf 3457325) (lf 137450094542886) (lf 112709673787531)) (node (lf 1417261) (lf 8043744270026546003992) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 9372062982216054931510) (lf 14564270279) (lf 14564270279)) (node (lf 1982694) (lf 6051171642093026263048) (lf 1982694) (lf 1982694))) (node (node (lf 5570224147) (lf 3260783) (lf 5570224147) (lf 5570224147)) (node (lf 102816619585683) (lf 9372080982320913285148) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 6125057699778824273932) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653868811560468630) (lf 9372062969021915398174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1157515274254319638) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 9076599803072016171022) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 15972810778) (lf 79790579942186610048679940)) (node (lf 98967322140804) (lf 8043537104443686584344) (lf 98967322140804) (lf 98967322140804)) (node (lf 1056829) (lf 9298113871936450363438) (lf 1056829) (lf 1056829)) (node (lf 16980353229) (lf 17248600134) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3440961) (lf 7453376416366379712562) (lf 1171471)) (node (lf 12684992653) (lf 7822131141761518780444) (lf 12684992653) (lf 12684992653)) (node (lf 981897982156300426) (lf 9371927876426256826426) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15503794345) (lf 8781325793804024987656) (lf 15503794345) (lf 15503794345))) (node (node (lf 12147990681) (lf 3342711) (lf 12147990681) (lf 12147990681)) (node (lf 12416622771) (lf 6862963501421172195358) (lf 12416622771) (lf 12416622771)) (node (lf 14027399313) (lf 1157560353292206088) (lf 14027399313) (lf 14027399313)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 7379481334988652527632) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 7600878305864728363048) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1157562553255018518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578660539) (lf 9076870019049658892302) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 1204363) (lf 69827243729007) (lf 97866601611286) (lf 1204363)) (node (lf 12684861581) (lf 7896134284241535614992) (lf 12684861581) (lf 12684861581)) (node (lf 4094124085) (lf 7896134297435675148328) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 747687708901818404) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454317793297612932) (lf 3277083) (lf 8781451909986754379812) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 7896017195049270280216) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105505) (lf 9372080995515052818484) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1107994370789785670) (lf 17114587343) (lf 17114587343))) (node (node (lf 7600842271574581174410) (lf 3457357) (lf 130855977467986) (lf 7600842271574581174410)) (node (lf 131404458746023) (lf 8043591149838238384156) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534031) (lf 9298140911126400680014) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 7453286321284087955464) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258023) (lf 7600896314765679738910) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531287651155091538) (lf 1125988426924900364) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1684415537855774774) (lf 9002686725987477143566) (lf 1684415537855774774) (lf 1684415537855774774)))) (node (node (node (lf 4764803079) (lf 1056893) (lf 9076707893861119770646) (lf 4764803079)) (node (lf 122606218043535) (lf 7895909108658213191704) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 1157533967026012198) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1155085) (lf 3211559) (lf 9224317882944665042980) (lf 1155085)) (node (lf 11879653513) (lf 7822320290746845429784) (lf 11879653513) (lf 11879653513)) (node (lf 127008023044231) (lf 9298113876334496874550) (lf 127008023044231) (lf 127008023044231)) (node (lf 1826977) (lf 1108016361022341230) (lf 1826977) (lf 1826977))) (node (node (lf 79724190736521) (lf 3539287) (lf 9003083075740035301450) (lf 79724190736521)) (node (lf 11879686289) (lf 8043708243428550230044) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 9372081014206750490710) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788145326) (lf 9076743914961557405704) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118209782145171) (lf 6862891436130552741904) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8043708244528061857822) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907539) (lf 945844441963970574) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957162926262) (lf 9076536752677232869390) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 891803990382395418) (lf 13356032135)) (node (lf 1351717) (lf 9150296712871999160344) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 7600959373956556062766) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 17248436274) (lf 8389369941) (lf 8389369941))) (node (node (lf 95117487743109) (lf 3227955) (lf 8781559997477323096102) (lf 95117487743109)) (node (lf 11068316686594672459788) (lf 9372026936926361485336) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972891882211819656) (lf 8043699252721969889338) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892551) (lf 7453124191697502322696) (lf 1892551) (lf 1892551))) (node (node (lf 1237139) (lf 3375473) (lf 1237139) (lf 1237139)) (node (lf 1089973376620331187) (lf 6715371534432717832222) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965261) (lf 88519813054472) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563877015) (lf 8043492064049366286352) (lf 14563877015) (lf 14563877015)) (node (lf 3825655833) (lf 6715398561528040243240) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1157522970835828758) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 115458251046926) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110510650499207) (lf 3440913) (lf 945864778902454298) (lf 110510650499207)) (node (lf 10846928735012546469894) (lf 6420241640352802766872) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1056817) (lf 8855419035764380090414) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 14094180434) (lf 6376087639) (lf 6376087639))) (node (node (lf 43432789794827) (lf 3547567) (lf 8781596032871411892274) (lf 43432789794827)) (node (lf 34637770711055) (lf 9150296715071022415900) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 16711753897) (lf 6125057697579801018376) (lf 16711753897) (lf 16711753897))) (node (node (lf 14295670937) (lf 3449251) (lf 14295670937) (lf 14295670937)) (node (lf 134702859460787) (lf 7379481342685233922078) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522263958689046546) (lf 725162012774154252) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 139104933028053) (lf 7748542315054057996300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029859659787) (lf 8855220860888101011472) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622825) (lf 8855256902879259574312) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 141299189956634) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 738672804676976662) (lf 1144052860663316666) (lf 1144052860663316666)))))) (node (node (node (node (node (lf 90117) (lf 14020102025499227619420) (lf 6567779563046216957974) (lf 90117)) (node (lf 85232590831888008332066826) (lf 7600878292670588829712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67623924949019) (lf 7600896320263237877800) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 141300532297754) (lf 5973286937) (lf 5973286937))) (node (node (lf 92918464454789) (lf 3227927) (lf 1108019656671526938) (lf 92918464454789)) (node (lf 96218610196615) (lf 7527055291976643887128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564833) (lf 9298276001523035996206) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 16375881844) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370723245044522893318) (lf 3293511) (lf 111063962566726) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 7822176177757792567324) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 9372062992111659581512) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549610152) (lf 8781388844198808289288) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 954862087519273106) (lf 3195259) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16443187381) (lf 9150368773764572102686) (lf 16443187381) (lf 16443187381)) (node (lf 120410953375891) (lf 747686058225090572) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004367540) (lf 9224317869750525509644) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 2483134469) (lf 115457138711701987074490430) (lf 108861718052886) (lf 2483134469)) (node (lf 17044242358287) (lf 8855391997673941401616) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094074909) (lf 7896161319033439420456) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 891802896977936420) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1812045835) (lf 3440925) (lf 115459727441956) (lf 1812045835)) (node (lf 101716168335525) (lf 7822239225953552613400) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 9297996782744185028662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778273) (lf 1157559258209747018) (lf 778273) (lf 778273))) (node (node (lf 26939175854093) (lf 3277139) (lf 135255903092846) (lf 26939175854093)) (node (lf 3288719377) (lf 7527109337371195686940) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 115457848393736) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 738678859104550926) (lf 14832804051) (lf 14832804051)) (node (lf 136905775440087) (lf 801718802353176590) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4764917767) (lf 2105593) (lf 747687700647411738) (lf 4764917767)) (node (lf 999903581619609742) (lf 6420178589958019465240) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228341815) (lf 9372026947921477763116) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 1071947981584711718) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 42333143965709) (lf 3424553) (lf 7748434242956652068902) (lf 42333143965709)) (node (lf 12550774923) (lf 7822347312344609701912) (lf 12550774923) (lf 12550774923)) (node (lf 1035945575865442438) (lf 9298122883533751631926) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777873) (lf 1157562559697469558) (lf 1777873) (lf 1777873))) (node (node (lf 7674566190327676371080) (lf 3440993) (lf 9076870056433054236754) (lf 7674566190327676371080)) (node (lf 32439284441139) (lf 8855419025868775440412) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 9372063014101892137072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974511) (lf 7453124193896525578252) (lf 1974511) (lf 1974511))) (node (node (lf 7896026205551489900690) (lf 8855139796094808195088) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505322647) (lf 8043744273325080887326) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 1107974028549603342) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710259286072) (lf 8781397854696597929998) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 891810587452260378) (lf 40133315338245)) (node (lf 3557072901) (lf 6715371531134182948888) (lf 3557072901) (lf 3557072901)) (node (lf 12819226783) (lf 9150485876150976970798) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1157559256599134258) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552966797) (lf 3424565) (lf 108863597101106) (lf 112711552966797)) (node (lf 11611185293) (lf 6420178592157042720796) (lf 11611185293) (lf 11611185293)) (node (lf 1486230763086635018) (lf 9371900854828492554298) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577781959) (lf 9224011622776840503304) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 3506545) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579237) (lf 7822176178857304195102) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 10805641224) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 91268860657676) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044376608779) (lf 6862945479326081286160) (lf 17044376608779) (lf 17044376608779)) (node (lf 3825541145) (lf 9297942731852075089960) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 1157536164975558678) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702429936633724986) (lf 7748542316153569624078) (lf 1702429936633724986) (lf 1702429936633724986))))) (node (node (node (node (lf 155659) (lf 14020102025498824769596) (lf 8781388851895389683734) (lf 155659)) (node (lf 33537051025421) (lf 8043618164838932889616) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845873339) (lf 7822320299542938452008) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 141301337702426) (lf 16711885015) (lf 16711885015))) (node (node (lf 92919001391241) (lf 3375385) (lf 7453232293481722200100) (lf 92919001391241)) (node (lf 127005875364007) (lf 8043564126041450856472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548449) (lf 9371765743541136310324) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 17248993398) (lf 14967070935) (lf 14967070935))) (node (node (lf 113811198713999) (lf 3539273) (lf 135253218738246) (lf 113811198713999)) (node (lf 12819226791) (lf 6862963500321660567580) (lf 12819226791) (lf 12819226791)) (node (lf 14027432077) (lf 8043744299713359953998) (lf 14027432077) (lf 14027432077)) (node (lf 16980222125) (lf 91268592222216) (lf 16980222125) (lf 16980222125))) (node (node (lf 1237015) (lf 3309947) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7379508364282998194206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771796639890) (lf 891801246301208588) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511255) (lf 6051207674188580175886) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1155205) (lf 140204310388927) (lf 134150485868566) (lf 1155205)) (node (lf 52228882915343) (lf 9372026932528314974224) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107741) (lf 8043744278822639026216) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1125990077601628196) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 5033385995) (lf 3359007) (lf 137449960325156) (lf 5033385995)) (node (lf 11879653543) (lf 9297978751853001097240) (lf 11879653543) (lf 11879653543)) (node (lf 1468220762757849094) (lf 7896134305132256542774) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 729169) (lf 1157555960211685458) (lf 729169) (lf 729169))) (node (node (lf 44531361882121) (lf 3391829) (lf 137455463252086) (lf 44531361882121)) (node (lf 3288670225) (lf 9150422815860589019164) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 9150566962934502342742) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 137448081276936) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118207768879251) (lf 6198790635077291409424) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 7896107270340352737310) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716114) (lf 1157522970298957838) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 909817289648668698) (lf 11208302727)) (node (lf 270365) (lf 7379409281792660979736) (lf 270365) (lf 270365)) (node (lf 4228309023) (lf 7600869301964008489006) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 1107976778603741222) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 81000834017446539126980612) (lf 3375405) (lf 130853024677926) (lf 81000834017446539126980612)) (node (lf 11678351498) (lf 9298086838244058185752) (lf 11678351498) (lf 11678351498)) (node (lf 1477229061658451976) (lf 9298239977124063477814) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1712289) (lf 7305541231908302716936) (lf 1712289) (lf 1712289))) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (node (lf 1378133375436873746) (lf 9298239962830412316700) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781650092016033906830) (lf 141303619682337) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 747674506507796492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 6420178585559972954128) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 9371927861033094037534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 88520752578582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114393) (lf 7453286324582622838798) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 40133852274697) (lf 3211529) (lf 13288128538) (lf 40133852274697)) (node (lf 810742502202318980) (lf 7600815246673852039192) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 516153) (lf 9150512897748741242926) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 13288128545) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 134152364916786) (lf 7527046286980976582794)) (node (lf 1417357) (lf 7379409283991684235292) (lf 1417357) (lf 1417357)) (node (lf 113813212455051) (lf 8855419042361449857082) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175128745) (lf 82472499068936) (lf 16175128745) (lf 16175128745))) (node (node (lf 12147990675) (lf 3252619) (lf 12147990675) (lf 12147990675)) (node (lf 11363716799950966136882) (lf 9150341752166807830558) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 1071945231127920648) (lf 14027432137) (lf 14027432137)) (node (lf 8121131061) (lf 108861046964236) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029725442067) (lf 8043537100045640073232) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639145) (lf 7600869298665473605672) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1157559254720086038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067032763) (lf 9002956941965119864846) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 1204357) (lf 16980549821) (lf 91269531746326) (lf 1204357)) (node (lf 10478164998020239958042) (lf 8043681215233716191248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16845856947) (lf 9150485872852442087464) (lf 16845856947) (lf 16845856947)) (node (lf 14564368537) (lf 135250735710234) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3490073) (lf 97867541135396) (lf 6198790635083801870468)) (node (lf 1035927981128999046) (lf 6715425574329711493144) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2105529) (lf 9371909858729212428340) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 1157540566243360838) (lf 14967038159) (lf 14967038159))) (node (node (lf 6420178585566483398790) (lf 3293515) (lf 134153975529546) (lf 6420178585566483398790)) (node (lf 16040583343) (lf 7822203199355556839452) (lf 16040583343) (lf 16040583343)) (node (lf 44535523106831) (lf 9371909873022863589454) (lf 44535523106831) (lf 44535523106831)) (node (lf 16913105068) (lf 9076545756577952743432) (lf 16913105068) (lf 16913105068))) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 7896026205547059920926) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610195) (lf 1071945231396356108) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537923154006) (lf 7453160223793056235534) (lf 1684415537923154006) (lf 1684415537923154006)))) (node (node (node (lf 1006706695) (lf 9445881518900173848766) (lf 9076689879462610255894) (lf 1006706695)) (node (lf 86441664369572614550798350) (lf 6198808653873847435288) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 9371909852132142661672) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 11141390374) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1171595) (lf 3178789) (lf 9224281854147646013476) (lf 1171595)) (node (lf 11879653541) (lf 7896044216647034552344) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497927) (lf 9298086854736732602422) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 8781596046065551425610) (lf 82209907429036952849072140)) (node (lf 11879702697) (lf 9298059818845317169180) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 9372026971011221946454) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144046262788341966) (lf 8781559980984648679432) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 100615582834823) (lf 5829873768000938803216) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7600977379558972555294) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587159) (lf 1157533965415399438) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968363702) (lf 7453223274187839537166) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 1125990074983677978) (lf 13355835527)) (node (lf 1319069) (lf 7895918115857467949080) (lf 1319069) (lf 1319069)) (node (lf 8523341855) (lf 9150404811357684154414) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 11945787425) (lf 8389369947) (lf 8389369947))) (node (node (lf 95118293049483) (lf 3506477) (lf 7453376409769309945894) (lf 95118293049483)) (node (lf 11068316686594672459788) (lf 9150548914451132366872) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 9372080996614564446262) (lf 119310502125705) (lf 119310502125705)) (node (lf 958501) (lf 6124958618387998687240) (lf 958501) (lf 958501))) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (node (lf 133603213631667) (lf 6346436652957855711262) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 6567779557548658819084) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028833030774792) (lf 7379409277394614468624) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 747686058896179222) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 9224173755661961019406) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 16375513114) (lf 79791760605864921497911300)) (node (lf 98967590576260) (lf 8855193843688383250456) (lf 98967590576260) (lf 98967590576260)) (node (lf 466993) (lf 9371900848231422787630) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 13556596769) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603766799) (lf 3473729) (lf 8781541989675883348018) (lf 25840603766799)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 113263389532298) (lf 9372026955618059157562) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712081609) (lf 738665108095582216) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295474329) (lf 3375481) (lf 14295474329) (lf 14295474329)) (node (lf 134702591025331) (lf 7379472335485979164702) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 1125988426656464904) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673615379) (lf 7600842263873569800208) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622745) (lf 7822239234749645635624) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 90170758299674) (lf 1777753) (lf 1777753)) (node (lf 138005018534075) (lf 9076897040647423164430) (lf 138005018534075) (lf 138005018534075))))) (node (node (node (node (lf 80273610948740) (lf 69827243663423) (lf 7305712376390724501526) (lf 80273610948740)) (node (lf 14832345229) (lf 8043708236831480463376) (lf 14832345229) (lf 14832345229)) (node (lf 4094124077) (lf 8855364989270316662824) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157516374705487908) (lf 1794139) (lf 1794139))) (node (node (lf 7379454317793767399558) (lf 3293467) (lf 9076599815166644076580) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 6863008534118911098904) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 7379535399074901999670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 1157560357452955718) (lf 14966972575) (lf 14966972575))) (node (node (lf 7600842271574581174406) (lf 3490125) (lf 134154512400466) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 9371927887421373104206) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7748434226463977652232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327047) (lf 3539325) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633258007) (lf 8043618172535514284062) (lf 65424633258007) (lf 65424633258007)) (node (lf 1531287651155116117) (lf 1157562552583929868) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672243) (lf 9076473702282449567758) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1543626759) (lf 1056889) (lf 8781596017478249103382) (lf 1543626759)) (node (lf 122608365592719) (lf 8043483061248158040088) (lf 122608365592719) (lf 122608365592719)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 909818394999078950) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 15944059559947) (lf 3227943) (lf 9076870031144286797860) (lf 15944059559947)) (node (lf 12416524425) (lf 9150485864056349065240) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575865450695) (lf 9371900852629469298742) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810649) (lf 1157560360137310318) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015049) (lf 3359067) (lf 9076870052035007725642) (lf 97316511015049)) (node (lf 11879653521) (lf 8855364982673246896156) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 9298239996915272777818) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144045712428351662) (lf 9003083039456151584776) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 118209782210711) (lf 7379400270195359711248) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 8855364983772758523934) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232641470487) (lf 945833995731091470) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372058511608756486326) (lf 9224110705267177717774) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 909818389160312858) (lf 7305658333200028598407)) (node (lf 29139809902597) (lf 9297870665461944008728) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325179) (lf 7822320302841473335342) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1157533967831318578) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3277107) (lf 9224281855247157641254) (lf 95118293082253)) (node (lf 11879686309) (lf 9372062965723380514840) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 7748272096877392019464) (lf 1892519) (lf 1892519))) (node (node (lf 1466515) (lf 3408241) (lf 1466515) (lf 1466515)) (node (lf 1089971177462849682) (lf 6862945487022662680606) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448785) (lf 738678858701897736) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 8781388846397831544844) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416393353) (lf 8855148803294062952464) (lf 12416393353) (lf 12416393353)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 10805755926) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 130851414065166) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 92919001325703) (lf 3457297) (lf 1098987168514752538) (lf 92919001325703)) (node (lf 1324083581899038726) (lf 6641611576436974796824) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 96718788214909369626001440) (lf 9371927869829187059758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 17248698450) (lf 8523604059) (lf 8523604059))) (node (node (lf 43433863667727) (lf 3162439) (lf 9002956961756329164850) (lf 43433863667727)) (node (lf 61027123585063) (lf 9297870667660967264284) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052440094493458444) (lf 9298113886230101524552) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549855944) (lf 6567779555349635563528) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 14295670941) (lf 3473785) (lf 14295670941) (lf 14295670941)) (node (lf 12148170917) (lf 7527055295275178770462) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157712302098) (lf 1157507577001721868) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 139104933028021) (lf 8781559983183671934988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 9150368766067990708240) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 9150404808059149271080) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1318938) (lf 5973385289) (lf 5973385289)) (node (lf 1135045111048782010) (lf 10066542614) (lf 1135045111048782010) (lf 1135045111048782010)))))) (node (node (node (node (node (lf 155653) (lf 14020102025499227619388) (lf 90170020102166) (lf 155653)) (node (lf 85232590957988797898440714) (lf 7896026197850478526480) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 111061479538714) (lf 8120901657) (lf 8120901657))) (node (node (lf 110510650499205) (lf 3277079) (lf 6567788577942053109796) (lf 110510650499205)) (node (lf 100616656707719) (lf 7600842268271616311320) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105535) (lf 9372062977818008420398) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 16375619700) (lf 8523604047) (lf 8523604047))) (node (node (lf 87420906365067) (lf 3342663) (lf 115462009143366) (lf 87420906365067)) (node (lf 11879702671) (lf 8043537106642709839900) (lf 11879702671) (lf 11879702671)) (node (lf 14832738507) (lf 9372081006510169096264) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 9076536749378697986056) (lf 16980517069) (lf 16980517069))) (node (node (lf 954862087250788484) (lf 3219847) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685058213) (lf 9297942726354516951070) (lf 12685058213) (lf 12685058213)) (node (lf 133605092909203) (lf 1157516373094875148) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513849524) (lf 9076870017950147264524) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9463472261) (lf 140204578889967) (lf 111060741341206) (lf 9463472261)) (node (lf 34636696870935) (lf 9298113855443775946768) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107765) (lf 8855392010868080934952) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1157533966891794468) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 5033271307) (lf 3473693) (lf 130852890460196) (lf 5033271307)) (node (lf 92919941079177) (lf 7896026202248525037592) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512367419398) (lf 7822320307239519846454) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 761945) (lf 1107996569813041226) (lf 761945) (lf 761945))) (node (node (lf 44531361898509) (lf 3293523) (lf 137454926381166) (lf 44531361898509)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9298239993616737894484) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541343790) (lf 130851011411976) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 84023517546408279781031942) (lf 3473791) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 7527172388865490616350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416787) (lf 1157515273717448718) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 9529671694) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4765048839) (lf 2105585) (lf 801730896981164058) (lf 4765048839)) (node (lf 8191210140627843072142) (lf 6641539518842936737816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 1157555957258895398) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 42334217707533) (lf 3457321) (lf 108862791794726) (lf 42334217707533)) (node (lf 12550791307) (lf 7896134288639582126104) (lf 12550791307) (lf 12550791307)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 5239505895649074839560) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 9076897093423981297774) (lf 7674638256168252850316)) (node (lf 11289668611578937106450) (lf 9150566931048665137180) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781587041621250719886) (lf 9372081028500401651824) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194321) (lf 6051207673089068548108) (lf 16175194321) (lf 16175194321))) (node (node (lf 7896026202252887867526) (lf 9297861653864642740240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8855419026968287068190) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1157560353694859278) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710125068344) (lf 9076545759876487626766) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 909824986230177818) (lf 40133852209157)) (node (lf 10773132750418941878276) (lf 6862945483724127797272) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325167) (lf 9298059828740921819182) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1107983375673507890) (lf 14832853197) (lf 14832853197))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 111062620389426) (lf 6346382602072256233604)) (node (lf 1417381) (lf 6641539521041959993372) (lf 1417381) (lf 1417381)) (node (lf 1486237360156401674) (lf 8043744288718243676218) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781927) (lf 6051207670890045292552) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537345171) (lf 3539313) (lf 10537345171) (lf 10537345171)) (node (lf 33538661834789) (lf 7895963155152276619294) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 17248092168) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 97865930522636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 7379454313390888255504) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9371729708147047514152) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 945844442500841494) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140467) (lf 8781559984283183562766) (lf 140204713140467) (lf 140204713140467))))) (node (node (node (node (lf 1161938600137375748) (lf 16980599029) (lf 9076536757075279380502) (lf 1161938600137375748)) (node (lf 51129237069837) (lf 7600959357463881646096) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325107) (lf 7896107275837910876200) (lf 12819325107) (lf 12819325107)) (node (lf 14564384921) (lf 130852689133594) (lf 14564384921) (lf 14564384921))) (node (node (lf 110511187435657) (lf 3408153) (lf 7748380198661611896868) (lf 110511187435657)) (node (lf 819750800968704134) (lf 9150368770466037219352) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105533) (lf 8043618184630142189620) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 16778535034) (lf 14967070927) (lf 14967070927))) (node (node (lf 113810124955783) (lf 3195211) (lf 137452242026566) (lf 113810124955783)) (node (lf 11745419407) (lf 8043555121041219354652) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 8855401038958056620110) (lf 14832738445) (lf 14832738445)) (node (lf 16913400012) (lf 7748380183268449107976) (lf 16913400012) (lf 16913400012))) (node (node (lf 17044108140563) (lf 3342715) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 8043591150937750011934) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895442) (lf 909815644810723340) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827109511223) (lf 6124994650483552600078) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11074117765) (lf 9445881521099734106334) (lf 135249997512726) (lf 11074117765)) (node (lf 52231030431771) (lf 9372062961325334003728) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107381) (lf 8855401018067335692328) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 1157562554194542628) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 9597722763) (lf 3408159) (lf 7748542328248197529636) (lf 9597722763)) (node (lf 101716168335497) (lf 9371765728147973521432) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 8043708257722201391158) (lf 118211393167559) (lf 118211393167559)) (node (lf 663585) (lf 1098993768604794962) (lf 663585) (lf 663585))) (node (node (lf 44533509398537) (lf 3424597) (lf 8781560015069509140550) (lf 44533509398537)) (node (lf 7583703081) (lf 9297996768450533867548) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 9298140915524447191126) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452463) (lf 7453376393276635529224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301511) (lf 6715299469142098378768) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 8855337962174994251806) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 10805690382) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 6567779558648170446862) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 945846087204503578) (lf 13355786375)) (node (lf 270361) (lf 7526983234382605828120) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 7379517380278345973806) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1157560355305472038) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3391789) (lf 134151559610406) (lf 86321394720907)) (node (lf 12483657866) (lf 9371873814539030609944) (lf 12483657866) (lf 12483657866)) (node (lf 14027399367) (lf 9372026953419035902006) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 5534662808028219293704) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (node (lf 102816619602099) (lf 9372026939125384740892) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 725156514947497992) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 801717702841548812) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573015638421454856) (lf 6641539514444890226704) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076626847213796245654) (lf 9298239963929923944478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 141297310711830) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114361) (lf 7748434229762512535566) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 40134926016521) (lf 3293449) (lf 13556596762) (lf 40134926016521)) (node (lf 98967590600869) (lf 7822176175558769311768) (lf 98967590600869) (lf 98967590600869)) (node (lf 516145) (lf 9298086850338686091310) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 13288874054) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 135251876560946) (lf 7527046286980775231620)) (node (lf 11879686285) (lf 7526983236581629083676) (lf 11879686285) (lf 11879686285)) (node (lf 120410282221707) (lf 9150566947541339553850) (lf 120410282221707) (lf 120410282221707)) (node (lf 16711999689) (lf 7305586267904576503816) (lf 16711999689) (lf 16711999689))) (node (node (lf 14295474323) (lf 3277175) (lf 14295474323) (lf 14295474323)) (node (lf 11363716799950966136868) (lf 9297915704756752678942) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 1157559253780561928) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 111060070252556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437539397643) (lf 8855193839290336739344) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416639129) (lf 7896017203845363302440) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1107974029086474262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578857179) (lf 9076743918260092289038) (lf 140204578857179) (lf 140204578857179))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 7453232285785140805654) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 8855337954478412857360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004373065261234) (lf 9298059825442386935848) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885001) (lf 141303753916442) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379382255801213173892) (lf 3195163) (lf 7453286336677250744356) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 7379508360984463310872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1450145) (lf 9372026952319524274228) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157555959406379078) (lf 17114587351) (lf 17114587351))) (node (node (lf 7600770206283894702214) (lf 3342667) (lf 135253487173706) (lf 7600770206283894702214)) (node (lf 16040452239) (lf 9297942725255005323292) (lf 16040452239) (lf 16040452239)) (node (lf 61028197556295) (lf 8855419053356566134862) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554572898476) (lf 97865662087176) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531274456747122770) (lf 1157555955514064908) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923153974) (lf 7748308128972945932302) (lf 1684415537923153974) (lf 1684415537923153974)))) (node (node (node (lf 1543577607) (lf 2105473) (lf 8781559988681230073878) (lf 1543577607)) (node (lf 86441664369572614550765582) (lf 6715317487938654404632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 9371927866530652176424) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 17248337958) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 13624270987) (lf 3309861) (lf 9002956954059747770404) (lf 13624270987)) (node (lf 12416524453) (lf 8043618169236979400728) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 7896161326730020814902) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 9002956974950468698186) (lf 82209907429036952849072136)) (node (lf 11879702673) (lf 8043699236229295472668) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 9298276023513268551766) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788341934) (lf 9002920909869565952008) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118207768879239) (lf 6198808649475800924176) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642841255) (lf 8043699237328807100446) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 1157536164438687758) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968232630) (lf 7748371179367729233934) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 801731996492808218) (lf 11208417415)) (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 7600896323561772761134) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 11946696754) (lf 6241869853) (lf 6241869853))) (node (node (lf 112710479093899) (lf 3359023) (lf 8781541983078813581350) (lf 112710479093899)) (node (lf 1351112876781576204) (lf 9371909843336049639448) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 13490512009) (lf 7896107285733515526202) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 78074452492296) (lf 1958119) (lf 1958119))) (node (node (lf 5570256915) (lf 3309935) (lf 5570256915) (lf 5570256915)) (node (lf 133603213598867) (lf 6420223629252828135454) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465169) (lf 725162012505718792) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 90169349013516) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893321) (lf 7526983229984559317008) (lf 10268893321) (lf 10268893321)) (node (lf 3825655861) (lf 7379472340983537303592) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1157516373765963798) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 108861181181966) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 79791760605869319544422404) (lf 3293455) (lf 16509747226) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 1056825) (lf 9150548926545760272430) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 13557309514) (lf 16980353181) (lf 16980353181))) (node (node (lf 43432789811215) (lf 3506497) (lf 7748542335944778924082) (lf 43432789811215)) (node (lf 26941189316623) (lf 8043492070646436053020) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860459298954) (lf 9372062984415078187066) (lf 119860459298954) (lf 119860459298954)) (node (lf 16712081577) (lf 747672307484540936) (lf 16712081577) (lf 16712081577))) (node (node (lf 12147957893) (lf 3408249) (lf 12147957893) (lf 12147957893)) (node (lf 103915996995749) (lf 7527046288075924013086) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 725157614727577612) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 135249326424076) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859659795) (lf 7895990169053459496976) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 91270269943834) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 9224470993237368012814) (lf 1144052860663513306) (lf 1144052860663513306))))) (node (node (node (node (lf 1089541) (lf 69826975227999) (lf 7748434234160559046678) (lf 1089541)) (node (lf 14832607389) (lf 9150512881256066826256) (lf 14832607389) (lf 14832607389)) (node (lf 4094124061) (lf 9150512894450206359592) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278171) (lf 801730904430362660) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 7379454317793767399556) (lf 3326235) (lf 9224173767756588924964) (lf 7379454317793767399556)) (node (lf 10920724719606218145800) (lf 7379517368183718068248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 7896044233139708969014) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1157562556476244038) (lf 17114587295) (lf 17114587295))) (node (node (lf 7600842271574514024582) (lf 3359055) (lf 135254024044626) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 8855256896282189807644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 9298239990318203011150) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 8781451894593591590920) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 8855274911780210950174) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771155) (lf 1157507577135939598) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538359) (lf 9224047654872394416142) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2617368583) (lf 1056881) (lf 9076743922658138800150) (lf 2617368583)) (node (lf 855771900802154638) (lf 8855139800492854706200) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1157536166049300518) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 15944059559941) (lf 3260711) (lf 9224443983734231646244) (lf 15944059559941)) (node (lf 6789194545579406164104) (lf 9298059816646293913624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 8043744286519220420662) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810641) (lf 1157562559160598638) (lf 1810641) (lf 1810641))) (node (node (lf 114908697043081) (lf 3318163) (lf 9224444004624952574026) (lf 114908697043081)) (node (lf 16174686377) (lf 8043735265026314502172) (lf 16174686377) (lf 16174686377)) (node (lf 131405532684431) (lf 9372026973210245202010) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 7600761199080276983824) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 9150512888952648220702) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 1157540562485264398) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 3416479) (lf 945847186716147738) (lf 1122313)) (node (lf 3557105701) (lf 9371657641756916432920) (lf 3557105701) (lf 3557105701)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1157536166854606898) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479126669) (lf 3309875) (lf 9224317884044176670758) (lf 112710479126669)) (node (lf 11879686285) (lf 9372080980121890029592) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 9298086856935755857978) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577847527) (lf 8781289765007005958152) (lf 16577847527) (lf 16577847527))) (node (node (lf 1728659) (lf 3441009) (lf 1728659) (lf 1728659)) (node (lf 1089973376486105234) (lf 7379454321087469649950) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7583965257) (lf 747686057956655112) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563877001) (lf 9150296708473952649232) (lf 14563877001) (lf 14563877001)) (node (lf 3825639465) (lf 7600842277067709333544) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 17248206870) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104218) (lf 134149948997646) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 110511187370119) (lf 3490065) (lf 1098993765584617498) (lf 110511187370119)) (node (lf 1324087979945549830) (lf 6715398552731947221016) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1564861) (lf 9150666020136072118318) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 15973228654) (lf 6376087583) (lf 6376087583))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 9076743938051301589042) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 9371657643955939688476) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458444) (lf 9150548940839411433544) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549855912) (lf 90169080578056) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14295670917) (lf 3506553) (lf 14295670917) (lf 14295670917)) (node (lf 134702322573477) (lf 7600842271570151194654) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846519826) (lf 88520081489932) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104664330421) (lf 9076707888363561631756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738707987) (lf 9297942718657935556624) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9297978760649094119464) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1056794) (lf 8120901717) (lf 8120901717)) (node (lf 1144052310303523002) (lf 945838390623027222) (lf 1144052310303523002) (lf 1144052310303523002)))))) (node (node (node (node (node (lf 90119) (lf 114852675792889672658288700) (lf 7305649325995941199894) (lf 90119)) (node (lf 85232590957989897410068490) (lf 9371765723749927010320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107379) (lf 7527172394363048755240) (lf 12685107379) (lf 12685107379)) (node (lf 14564384981) (lf 141300800765978) (lf 14564384981) (lf 14564384981))) (node (node (lf 92919001325701) (lf 3293463) (lf 91270471270436) (lf 92919001325701)) (node (lf 127004935774343) (lf 7822203197156533583896) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548473) (lf 9372080992216517935150) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 17248977012) (lf 6375989279) (lf 6375989279))) (node (node (lf 113809185431691) (lf 3457353) (lf 130855172161606) (lf 113809185431691)) (node (lf 16040468655) (lf 9297915703657241051164) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 9372081008709192351820) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517037) (lf 9224110701968642834440) (lf 16980517037) (lf 16980517037))) (node (node (lf 954862087519223940) (lf 3244411) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16443220149) (lf 9371729702649489375262) (lf 16443220149) (lf 16443220149)) (node (lf 133605361344659) (lf 10805673996) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982617780) (lf 9224443970540092112908) (lf 1135043461982617780) (lf 1135043461982617780)))) (node (node (node (lf 1122437) (lf 140204578824383) (lf 115458787917846) (lf 1122437)) (node (lf 52228882915351) (lf 8043744265628499492880) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094009373) (lf 9298113868637915480104) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 945846092506480676) (lf 67626341195803) (lf 67626341195803))) (node (node (lf 1812062219) (lf 3490077) (lf 134151425392676) (lf 1812062219)) (node (lf 11342766245) (lf 8043600154838469885976) (lf 11342766245) (lf 11342766245)) (node (lf 1468216364308684806) (lf 9150485880549023481910) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761937) (lf 1157560357721391178) (lf 761937) (lf 761937))) (node (node (lf 26939175854089) (lf 3342675) (lf 135256305746036) (lf 26939175854089)) (node (lf 3288702993) (lf 8043618171436002656284) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 9372026969911710318676) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740299874350) (lf 134149546344456) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 7600959365160463040542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449557) (lf 747686058359308302) (lf 16443449557) (lf 16443449557)) (node (lf 140204310421719) (lf 945833992576516110) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 11006148634) (lf 9597689991)) (node (lf 1318945) (lf 6715326495137909162008) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 1098969579348983846) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 42333143932933) (lf 3506473) (lf 111061815083046) (lf 42333143932933)) (node (lf 102266259734666) (lf 8043708241229526974488) (lf 102266259734666) (lf 102266259734666)) (node (lf 1477229061658452038) (lf 9298140897932261146678) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1777825) (lf 6567671468958578475016) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 9224471046013926146158) (lf 7674638256168252850312)) (node (lf 1378131176279400466) (lf 9298140883638609985564) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8781650092566125297806) (lf 9372081032898448162936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974481) (lf 82472767504396) (lf 1974481) (lf 1974481))) (node (node (lf 7896026205551489900678) (lf 6198817656675055681552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 9150566932148176764958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1125988427059118094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130805) (lf 97866064740366) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 1071954575231434778) (lf 40134925950981)) (node (lf 99517413531813) (lf 7379454317788934766616) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 7896134300734210031662) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1157560356110778418) (lf 16980353243) (lf 16980353243))) (node (node (lf 7526974222789667537028) (lf 3522871) (lf 115460666966066) (lf 7526974222789667537028)) (node (lf 12684992653) (lf 6715326497336932417564) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360290619402) (lf 9298122885732774887482) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147957907) (lf 3211639) (lf 12147957907) (lf 12147957907)) (node (lf 64324987412517) (lf 8043537107742221467678) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 909815644542287880) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 7748434228663000907788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 7600815242275805528080) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 6715425583125804515368) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1157540563022135318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067229403) (lf 9002920913168100835342) (lf 139105067229403) (lf 139105067229403))))) (node (node (node (node (lf 1106053) (lf 139105067245757) (lf 9224110709665224228886) (lf 1106053)) (node (lf 51131384569883) (lf 7822320286348798918672) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001528610995) (lf 8043681228427855724584) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 141303216979994) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3424537) (lf 9076545771971115532324) (lf 110512261177481)) (node (lf 1035927981531660455) (lf 9297942723055982067736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1515697) (lf 7822320306140008218676) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 17249026170) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198697607) (lf 3244363) (lf 115462277578826) (lf 113811198697607)) (node (lf 16040452263) (lf 9297933718055750565916) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989769868) (lf 9150548944137946316878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16913399980) (lf 8781397851398063046664) (lf 16913399980) (lf 16913399980))) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772796967) (lf 7379517371482252951582) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113170) (lf 945844441829752844) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440148023) (lf 6567716508253387145230) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1351813) (lf 9445881521099733975230) (lf 137449020801046) (lf 1351813)) (node (lf 34636696838159) (lf 9372080975723843518480) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 9150548923247225389096) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 801732003941990438) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 1155211) (lf 3490079) (lf 8781559996377811468324) (lf 1155211)) (node (lf 12416524455) (lf 7379535382582227583000) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 8855364996966898057270) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 1157559258746617938) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82208726765350394861289480) (lf 3473749) (lf 9002956972751445442630) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 9371783744745506291740) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717255) (lf 9371927891819419615318) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407143362735) (lf 8781541966586139164680) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100615985504407) (lf 7822104113566684741648) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 9150485867354883948574) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 17248141326) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 90169483231246) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 1071946878649925658) (lf 10134610055)) (node (lf 270353) (lf 7600770210677578252312) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 7600878309163263246382) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1125991177113255974) (lf 6241869909) (lf 6241869909))) (node (node (lf 95117487743115) (lf 3440941) (lf 135251071254566) (lf 95117487743115)) (node (lf 12483674250) (lf 7896161310237346398232) (lf 12483674250) (lf 12483674250)) (node (lf 114912455614601) (lf 9298276005921082507318) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 639585915622244360) (lf 1990887) (lf 1990887))) (node (node (lf 3422740499) (lf 3244399) (lf 3422740499) (lf 3422740499)) (node (lf 133602945179827) (lf 9372062967922403770396) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465229) (lf 1157502079175065608) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 9395453964) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774806) (lf 6715326490739862650896) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9076653869361651826838) (lf 9372026940224896368670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 738678859641421846) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 8781451897892126474254) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 14093533210) (lf 40134926082057)) (node (lf 94569275629700) (lf 7895963151853741735960) (lf 94569275629700) (lf 94569275629700)) (node (lf 516129) (lf 9371873826633658515502) (lf 516129) (lf 516129)) (node (lf 14832803997) (lf 13288611910) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582788) (lf 3408193) (lf 137450899849266) (lf 7527046286980976582788)) (node (lf 11611185293) (lf 7600770212876601507868) (lf 11611185293) (lf 11611185293)) (node (lf 120410416439435) (lf 9298140900131284402234) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711999657) (lf 7453160220494521352200) (lf 16711999657) (lf 16711999657))) (node (node (lf 14295670931) (lf 3309943) (lf 14295670931) (lf 14295670931)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1107974028146950152) (lf 16174948553) (lf 16174948553)) (node (lf 8389566549) (lf 115458116829196) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029725442059) (lf 8043555114444149587984) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1157560354231730198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578857147) (lf 9003083042754686468110) (lf 140204578857147) (lf 140204578857147))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 9224119716864478986262) (lf 1204359)) (node (lf 10478164998020239958028) (lf 9298059812248247402512) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548349) (lf 7822347321140702724136) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 141304022384666) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454313395251101828) (lf 3244315) (lf 7748434241857140441124) (lf 7379454313395251101828)) (node (lf 1384489) (lf 7600869289869380583448) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 9372062981116543303732) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1157559257941311558) (lf 14967038111) (lf 14967038111))) (node (node (lf 7600842263877932630150) (lf 3391821) (lf 137452510462026) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 6862999529118679597084) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 9150566958536455831630) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 7305712368694143107080) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 3473789) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 7527109338470707314718) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230546) (lf 1107974028415385612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 8781325797102559870990) (lf 1684412239320891446) (lf 1684412239320891446)))) (node (node (node (lf 2617319431) (lf 1056895) (lf 9002920917566147346454) (lf 2617319431)) (node (lf 105014031999119) (lf 6862891440528599253016) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 9298239969427482083368) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 891803996489564198) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 1663115) (lf 3162407) (lf 9076743930354720194596) (lf 1663115)) (node (lf 11342749833) (lf 7600959361861928157208) (lf 11342749833) (lf 11342749833)) (node (lf 118211393151111) (lf 8855392018564662329398) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 1157559260625666158) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 3424599) (lf 9076743951245441122378) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 7822347314543632957468) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 9372062999808240975958) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317645164718) (lf 9076707886164538376200) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782161559) (lf 6715317483540607893520) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 7896134291938117009438) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 945833992576573454) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150697582724241866934) (lf 8781388847497343172622) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 11140382746) (lf 13355901063)) (node (lf 1319057) (lf 8855148807692109463576) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 7527172397661583638574) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 11946434610) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835723) (lf 3195187) (lf 7748542329347709157414) (lf 112711552835723)) (node (lf 1351112876580175884) (lf 9298239960631389061144) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14027399305) (lf 8043681238323460374586) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 7305550239107557474312) (lf 2023655) (lf 2023655))) (node (node (lf 5570453523) (lf 3342703) (lf 5570453523) (lf 5570453523)) (node (lf 837769598330101906) (lf 6641584558137745408030) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436448841) (lf 1157507576733286408) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 7453223273088327909388) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393367) (lf 7895918111459421437968) (lf 12416393367) (lf 12416393367)) (node (lf 3825655849) (lf 7600833269868454576168) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 801729254424723478) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 111060204470286) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 92918464454791) (lf 3408145) (lf 16778215450) (lf 92918464454791)) (node (lf 30239724216359) (lf 9297915701458217795608) (lf 30239724216359) (lf 30239724216359)) (node (lf 401441) (lf 9371909855430677545006) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 13557047370) (lf 1826911) (lf 1826911))) (node (node (lf 43433863553039) (lf 3522881) (lf 8781560004074392862770) (lf 43433863553039)) (node (lf 61026184060967) (lf 8855148809891132719132) (lf 61026184060967) (lf 61026184060967)) (node (lf 119860593516682) (lf 9298086864632337252424) (lf 119860593516682) (lf 119860593516682)) (node (lf 16174882985) (lf 9127018504) (lf 16174882985) (lf 16174882985))) (node (node (lf 14295441541) (lf 3424633) (lf 14295441541) (lf 14295441541)) (node (lf 12685058227) (lf 8043555122140730982430) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 1157503178955145228) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 137448349712396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 32437673615371) (lf 8043564121643404345360) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524441) (lf 8043600163634562908200) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 141298384551962) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513274) (lf 9224480000436622770190) (lf 1144052860663513274) (lf 1144052860663513274))))) (node (node (node (node (lf 872488965) (lf 115457138711704186634616894) (lf 9076599807470062682134) (lf 872488965)) (node (lf 990895282853224588) (lf 9298086833846011674640) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107771) (lf 9298086847040151207976) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 11007172644) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1138699) (lf 3375389) (lf 108862657576996) (lf 1138699)) (node (lf 10920724719606218129416) (lf 7527091320773662916632) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 1157540566511796298) (lf 778333) (lf 778333))) (node (node (lf 1187857) (lf 3195219) (lf 137453047332946) (lf 1187857)) (node (lf 1450033) (lf 9297978754052024352796) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 9372026966613175435342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 108860778528776) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 9150422816960100646942) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368595) (lf 88520215707662) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672231) (lf 738668406630465550) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4764852231) (lf 2105599) (lf 9076870023447705403414) (lf 4764852231)) (node (lf 999887088878010510) (lf 6198817661073102192664) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 16980091037) (lf 8043708252224643252268) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 945847192018108454) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 42332338626565) (lf 3309863) (lf 9224480012531250675748) (lf 42332338626565)) (node (lf 12550791341) (lf 9371846792941266337816) (lf 12550791341) (lf 12550791341)) (node (lf 1035941177416278150) (lf 8855401025763917086774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105565) (lf 1157560360539963508) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 3375457) (lf 9076897073632771997770) (lf 114910844559497)) (node (lf 16174686353) (lf 8855392004271011168284) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 9372063002007264231514) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323012656) (lf 78074720927756) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6715326495144419672198) (lf 7822122127965194256400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 9371873817837565493278) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1157555955648282638) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 7305658328797149446158) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 1125991174495322138) (lf 13745036271621)) (node (lf 2751766533) (lf 6420223625954293252120) (lf 2751766533) (lf 2751766533)) (node (lf 12819292319) (lf 8043681231726390607918) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1157540564901183538) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3326259) (lf 9224471006431507546150) (lf 112711552868493)) (node (lf 1450157) (lf 6198817663272125448220) (lf 1450157) (lf 1450157)) (node (lf 1486237360290627659) (lf 9371873833230728282170) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 9002650693891923230728) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 7527028273677414498334) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5436416017) (lf 1157516372826439688) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 9076536751577721241612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822190145161576584) (lf 9297870661063897497616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825639449) (lf 7822203205952626606120) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 891801246972297238) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936701104186) (lf 135249460641806) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 110512261111943) (lf 3522833) (lf 1108000964973576218) (lf 110512261111943)) (node (lf 1324087980348203014) (lf 6862972505321892069400) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1564857) (lf 9298239972726016966702) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 17248927854) (lf 6376054863) (lf 6376054863))) (node (node (lf 81605370651179753903570950) (lf 3227975) (lf 9224317890641246437426) (lf 81605370651179753903570950)) (node (lf 11142112670088899641358) (lf 6715371533333206204444) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1495245659191222284) (lf 9298239987019668127816) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 131956832010408) (lf 7453223270889304653832) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 810733705035399300) (lf 3539321) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16443154611) (lf 8043564129339985739806) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 141296639623180) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 9224281840953506480140) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 50031738707979) (lf 9371729694952907980816) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624059232307) (lf 9371765736944066543656) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 2105370) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1098960780235325462) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p41523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c3fe921706ba11841f483cf0f5e20942c78f8087230e740c5801f004209e41c68391242e103420982c50586366411e8b6e9f07007c0ad806100be0e7413a818b0042017400e8f83082648e490b82f3071a09e27c1cf89247a3e0a2ddc06100be088c1ce801f004249047c3875b082616ec00c80b706ba0dec7ab45bb803e018402f8223073a49047c385bb248b0bcc91c4f879f0e3e24921c757247d16ee11185bb00c2000c00092348b77017c030801f0042144407b8279071a16ea920c06100be007c010800300020bf413d827911760e344278873020614442ddc5bb1eff02dc27b45bb9efe3d5c3ad815b248116ce2dd85b30d5d49061bd835aa47f1b74368523d8eaa006c02d923b8bb6163a1cec00500020e8c1ce523988260b3a91bc6d5104a1eea91ac103246721cc42788bb04f548c617580e4904720dc3428822a3134624103522f906e208a916c8390cc211ec10b88ef13262282915c83d0e7e1aa623d895f12c223ca1c8c42705a62334468885d10c223bc45286a9072148a61cb839ca443082400e811f2441489e0028003040e2264429891109cd48964c9895aa44724844c3c96b130d488617580af01c946268c48894910b02bc17180e4873b067c4428853117a09f21c8c391073a11ea90fc7570da148760ad801aa437267c49a521992b2267c48e521786ae0d7c3ab875b06f642fa90ac8e111c6217442f88ef114611ec354c6a9042d09e6002800104f2067c909c8bd2423254c442520f8c5a47a2906c6c90932125c06f8144a36f1d548db5149908220fc8a4920b8eb6482620987f6a36746cc2535207927a240a42dc8c10afa216c4935205808e0452901c00d2403215c42a5173a2e6129a8ffc85b1181479e46084ab22af216c4825149a29209d44228843108220fc35f86b722ae1d4c36e87f50fee46dc39987350f621ecc30d83fd0c8614442d6838d062a14bc8f3914d069646fc46b8dbd1d26212c01e88fd0955479e6fc8dab1cbe396c01e91e6a3fb05341118207020622548fcc98510e146be8d7827ea39b177402b81c8a2af4524422883f23da45244228841107e455c8e651dd808a211442186fb0dfa131414b84a704f646ce481893d117d455e28891dd04ea121424983c92292186c8fc863f09de14dc297914d2366455c74551fb8daa1bea8abc045108a210c420883f073247ec42588d706960ff43fb86cf0e6a0bcc13f88bf10ae240c8ab84a6a3f701144228843117223f413e84a7052e131438151b3a29a452442288431d263a6c6d98399007a46cc8da88d710961b5437e88b9052e09f28d9c841107e0ff43fb874d059e3a5c17991b304fe214c45e51f9a2921afc35b91ef0c8547de017801aa3eb23f4425890d09cd47ce2be91f1a3ca12aa8eed14923ba397c8f7c75923d71b5436851dd9cce45248f791dd0aea37e435f86b70c3647ac32151ef908a20fc8f6c6d50e6547ae28885370a5e36ac72d803d23d316f48f3c4ab229e479647e91e3930a247a8eed149108a210441f91cd8ff21fd436791d10e69471e4b5890ea293210441f9149238e1fd28e5c6d31c4146d61cc834aa29346d48a486d10eb639628e4c75b0da146d6420883f0d9e1fdc20991b4a387211442091cca36b39648a4d1b50c36210441f914d23921b3c3fb83fd238647748ef8eaf22920e6436b8eb2a2931b3c42088430f020d843bf83412292235c42588b911fa1b5c8e54caf8e3e1c6c65751cb84ea124c24283c92395477e36788431082477c2be857b0b221dfc8f0c6d71d7e16f436c8e96a3bf1b3c4218841124a215c46e834b06920e641b087810dae3afa8eec84310823aac75b877f0f0216441b091d4a3b70e642de91bea3b3012400d51d78ece1d948eac349237a15ea8e9c93d1249474615f870ea39f254c49151cd85ca1c3a8e5c845108620fc36c8e93008a09f413f82970e061314253871d0e3e33328e4c6d1238f1d348e34cc9908a210c41f8cd119921c6465851c79d0e470e36991c2a38b011413e51c3908a210438782e51c4146ce421884111b6248c1a391b30af547060ac801aa29b055c8a651bf8afa0d2c8dec925127a23728ddc03d05fa09fa8dcc98511ad46de421883f092612143d887b30bbe0f1a8dac63f233546ce3b68773199d46c613e91af9172212c46b834aa35b00bc0c351ab91ae261402088b904f946a642288430d921b1436c91a789b21c0a8d2c34504fe468e8aa88d6a34300f40228db2a33f0e5c6f748b3930222ca8cdc84510821c3442288410d921afc8cd519d86ce0d228cdc70f23330bac2875197908621042d2877ea32b254c46d519389ca4646006890f231f25ac426518d80f2051a8c5c139008e02b408b5189a2aa09ea8c3c6d71d7546163c88c84a3071e3c6905181815a45ea8bfc93d122545f605584e6a2f7014c00d51798a2a45de2739175895645ce8b3890ca2e305dc00d4c79908a20fc63c8c7b0e32139a8b7c15f22db013c00d516b86fe1e028b4c0ad008e006a8b3c98511f945967078ea10c563aaa8b1c27f109e22ea625c8431082312c635876718d9458668d871b1a29457e3d883bd0bd145762ee858ea2b701040228de0a2b312a48abc4c50df545564c288b8a2a714542555151908a20fc1878734a29f05542be514d82a6382a8a4d1490689452e022827ea293055c0a985a51c15) (ReplayFast.packedGroup 6 0x7c1278129024e018402f8063044609e42d9823d1496183c10c818b1492115c91e80f7149e159425884d88433088c02f805d0042007c1278129024e018403182790b6608f45188219086e094c5258a3f031603c400e816b02f6294448d8a41119e126c199923d01ee293c93484ff149a19cc939821e89ff195c27f527381aa006c155926ea4e31acc2a1526f8962016a934c05f00c228fc518843704a6126c1998021123629042148a5b0cea087c7a8c0af0595233e420884314b6296432c84290eca17f42cd82d9125a25e4467491b886e0cdc1338e208433088c02f805d0042007c1278129024e018403182790b6608f4518801d1ea210ec10c82731ea9234e2f986090c2a183c5298a5914a20f843b686590b8513fe16c84ff11a6252448d4f51849e049c02f822304f20174010801f0252018403185b3047a29147a88a3104a6292c51f818b023e007424d8337067a0ccc5208a57247a108441e80f7149e498c90a821f0c9a19bc33a8a5114b61dcc16c880b11a225844cb521584a6086c90a5263907a108400f8021000a000c00086770d1a1a643498a5514ba294c228871b24c6067c440884b112a08043ed82d310424934465526387aa1e4492cc47b245e495e476924d933e267290ac565148a1b342f986090c2a183c5298a59030a29441f0801902ba1db42e180e90c9e295427486429ea300840028003000220d441f88411086297452d8a59084a1d9c1f0836d11c22174477847b088e1134100819f112a2ebe4c28880975320d441f88411086297452d8a5908a22bae21283e1058f1d9c5ad423d80ba008400f824f0252049c030805f00c6088c13c85b3031603c4128823d047e116422f846308ce493422086b30d6a1a5c34d8b73171620dc1a18aeb156e0b1c52f80f714d52ade54080f7156d0b1e240805d058e0af43788f510529238e3c6879115a50da685c862b21650b1e02e826709b21bc42618015058d0d0e20c83d5068611ec4718368974b264c4704b8b952203dc5664b7394fa03dc5504aeb94f603dc54b45b3831603c412a92170be61acc35d86c50c26185c30c860d047e2d745d58ba9175e2bac41d817117161db41f085b30b86195c32c8ba5176210fc24d821f0882038c5b9842116b70db423d88e391c2264c47745c39076166c495885d128225d435785c30f8116ce19b8b7308420db4471885f119e0b4a13cc2230316017c0308127049e03c400f802104f21f4c2d983d308fe121c9278b5b147e0fc41f58a45148e108c92b924b082a0d041b488e3242a217c22488cf14860b4c15f8a4096b7121c23f83d307e60fdc1f6925916b62d645ab841508460d041b488e3242a217c22488cf16aa0b4c92dc2bf16a549461038921244325ac44b4f5180b21362710ce211c3e126a13cc2790446062c02f8061024e093c078801f0042007491085b308fe493c92d8f51147e3d8c1518f549ea3005c1f983f707da49645ad8b5924c609ac0ad8f511ea64944149525b8412496c1f983f707da49645ad8b5924c609ac7aa526384e23d847a88413057e3d4c147925187361b947af45b3a44209e4111818b00c6017c030824f003e008402e92510b66498c93445b3803a0174010801f049e04a4030805f00c609e4910818b24a2088c2d99268a4db08240bf45b38412062c90b85f30c26185c30c860d030e2d745d58ba9175e196c41d926d16e6109c2d9526d84ce3d52935c6f914b149a651f8f55054e3d8a2d9c2171142228c42e885f128224b42d98594a4af108c92b526788aa0b3a931d21724c6059c30b8423171538b67158e2d0935499612a92170d8a126a931d21702ce05a430b861917162ea45d783e10cb61db410b836d114625e447152618ea61b42928c0f104a208f492681f124a1497e133925d886a0e2a92dca3f07e205fa92cc41d07a60fcc1fb83ed16ae2d6492bc343088648541b452558dce1b42929c435066e126a928c48301e208fc23186b30d221a6c90b8a8b01ee2b1a927c2510479493624180f1047e116423186b30d36485c55880f714fd492e5ad83f7149149263488642a48f29dc9148c14a4831b6c368523d96f248a452151e3a3c6220291ac613242d48b61bd817ea453095430b81dea42f09540ef4f878a2e44127c2c25108b208f2438c871130a24327bec6e50dc6016c00d485b90b609ea5b7d1e311710e768e38920872324f44c54279a44209e4030805f0446007c7b28005000248a213cd22100c2017c111839d0412062c00f802100ba00741c8815b16de09e47c282fd01ee02dc7c38f7d247e3dea7c4d15512193e1600e805d0042007c0c5820900c2017c111839d24420e4413a80f116de09e417e801b00b63e247c291898dbe1b427c4c6e30da13e1e00280030002139c913890d07fa212c1af8881071a067a13cc01d00ba008400f818b04120e7413c8b6f8eae365c7af837b235a05fc138861307ee077a13cc0050006000413c838d06be0ff48c445bb885648b21c8d22100c2017c111839d0316007c30d83910c5a18bc0ad85bb016e3db22ddc27501e2007c02e801d000600042dd84f70036144402d852f16de0bf491a4f8382063e0645d8f7992d621ca5b7cf85247a3e022ddcf7d247a3de21c8c61b2442018402f8223073a09d40c58127049e03c400f80210b7618ac0ad8f8307220bf47bb815b0eb6)) (q (ReplayFast.packedGroup 6 0x67465343438862115c932430186860c0420c8ca70eda2d6a62dcc9b033a335262bcc89033a3242624c24f156e316c62e8c4918c61db41f0883b0b8609e432b8c5f18ae49ee2748abf957e190a2d9c2090b6549e641d883d14ea1bcc5395269856a411a931c4570935495e3a686d0a49f12b426c4ca58d1a1b3262ccca518b146e634586cc9efb19ac2874cf98d1a159424284830cca13a436684d10a85329607b80f52479232e232845708ba232a62cca4f01e62a125d3c8ef08f52e2e10c811f003e008400e8f4f110a411a5b9c19d154129f652380f314f92afe2c4858b0eb2191a55bcab701ee03d45bc4ab7974e03cc62c47b9903e110e92b847a847f110c128818b00be018407887b908c608fc52f80f7157e29aa11fc251031603c455f823e933b267443389590e7d08fe3dc846708c6117c221821900c6017c5b98ab7171608fc34b86f911c6323e3da9074847f09440c580f1047d2d7e3da8f7d0f661d5400d84b30bd12afe34d823e9197232c55f4b5384a208fa557c4b100351ee60c580f1249d1ed63da86cf0f71290e1e7875706b9252e41b883b15b52466432894a919720dc440489585020f1a440ca9d152a0e845574443831603c402e844308fe493a2cad1b9110113fe3e184fb90be25da238c6af1142264c4a0446997fe11445ec444384a2062c90b86b3047d0c0667c8c8f194a20ec1a142798c9e09e2169c47b05a623bc4c988cc850f1934334866f14aa294413cc6790b2908661278129024e018402f8063044609e410c80f1031611fc9278287147e0fe452c8001000a000c01083f1148a0fac523883b0742080444a884b110206842fc85ad2496292c5188493090e0f4c180823d0ec21db43b38a5114b619bc307816d102a1fa43f5858f0b550e8622183428603093c094812700c2017c031822304f20864078818b08fe493c1438a3f07f229641f88a45149628c4248848707a6017400e80050006000421084250832290452d924b0402166433a8895149a087c42580d3110206842fc830114a21db432b85c2860303c40b6801b057e290c07b8a4f055e49ba143c48707a60084002800300020fcc1fb83ed07f62b7c5ac8b5716d605cc5b1876d0bfa08f4210841916a608042cc889516be212c32b88810b86068211ec83b06da238442e88ef12ea11ec1d087c0843313ec10c848108fa088c02f805d0042007c1278129024e018403182790b6608f45188253147e00740bd8a51123229041438a4d09fe10a41808a5b0cea087a180c11f050e007402e8021003e017c031824f0252049c030822304f216cc11e8a31147e086424084fb123203a4058821b02f6294452686571482062c0028003000211c420d84291492080452d845b08ae225452e923d109603dc4408a4f03421a042ca8a550d1a1fac32342878446017c02e8021003e093c094812700c2018c13c85b3047a00745188a3f043211f424084fb123229040bd8a5102d611041298a4b031603c4339856b043e035400d926324f2293c258926f04ea0a1c1428283247a49a41fe846905a61a64465854910ce1c5c46a8300a4d3001400180011492080422d889514ba212c41b888103421a04934856b0a921bdc39a52798882292c12780f7247a11742328a4714ba1bdc37c8a5714b21c641ed922aa4c70174010801f049e04a4093806100be018c11182790b6608f451884fb02d6007410c847d04a619cc10f80d5003628fc2408919148205ec5288a4b031603c40028003000211c420d8a490402116c22b889514ba48f442580f71102293c0d084b10d02498c934c68d14aa193c2ca52638ad614242a1491982d6088c525818b04ce0af43788f5501a6006c02c8283213e48f407b8a4f0aca13643048a530b7e171436890a30eaa42a22ccc2530ce6038c10f44fb80ba008400f824f0252049c030805f00c6088c13c85b3047a292c0c58219148a49dc91e80f7149e121423e8a3104a628fc08f801d09f6290421086f714ae498c90a821f0cde19cc52884ff149913ee10c847d0446017c02e8021003e093c094812700c2018c13c85b3047a28c4129926914a249f410f864d0cd219cc33a8a55149a296c93c88390ee649ec3ec8807132a265c42f8861125a24642cc862b09f549f6111805f047a0174010801f049e04a4093806100c609e42d9926914a2292c0c5821924ee48f407b8a4f0aca12145188253000a000c000821b01c6293432b927924f60ff493e8a5d08d220dc1c6819f1102212c44a82030cf6165452986090d261b322cac5f50aee1abc2ca927f928224ae4c9892aa4fb1594242844108c21a6452386cd0686185441d8a58a4f71104002800300022924100845508b622545238a5d10960f5441b888108f6068447a85f50d02251e43189470d5d49de22b9277149149e632b8219088208f402e8021003e093c094812700c2017c031822304f216cc0c580050006000423884191492080422a845b08ae22545238a5d247a212c07b8881034217d434087910d5e24fc4a0886710ba267448b881f09f618bc91352698432121423e822300be0174010801f049e04a4093806100c609e42d9823d1462094c5258a3f031603c400e866f0c1e05b410f80d3003649a41fe9277247a03dc527856524de1b34142869908d149de220845d08ca291c52e9275906e0d0a934c05d0042) (q (ReplayFast.packedGroup 6 0x298c53885c308ba196432b8a7714d210fc274849b0a86151c25783090da20f3c3ab83c6860329b42b282870b6629c413c8a6e858f299c3078a670aca094c33786cd0d2629bc0ce8a6308ba0b1c24d833104d50b1e21d826b84d6411a142c18b049e485c914817102e605942f986b30d7618643068b5d17d2302c6098c0d01ea1db441d83e104f230242e18c0f0cae49ec60341a1971608fc10c818b00c6017c03081270252093c00f802100ba0c040d08a4b01e608bc1188a81050a0b1c41a884110862af455d817b082e2ae2163c4370666094c24d845d153a411c1bd9061054e0e5c82b42858666094c54a88cb050a126c41a884110862af45758aba850b10c421d843f157a20e44408a4300320b320d0c01d00ba008400f8129024e018402f8063047e2e2c18082530432062c0d08437058e0d0c35986bb0d8a182430a860f050a0ccc24d846508ba1ed42218aa515aa238c83a444388ca11743da882a850b03cc0c5824f01e231645448a8d150e067441d8a7d04f22a2c0b58284868703d4118822f0316093c078834309fe20d4420884302f6110c4698ac915962b0c20bc5fd082d110e0c58443108620fc3da88cf154a2b544718e14919f210c41f882b833a2ab4554878b20e913fe199843704a6062c24d846508ae117437c894b1056234c5668ab115422b243c683db02f62b0c2fe88cf158e19a434586cd0ad62b0432b86af09fe250a415c43704a60ccc24d846508ae117437c894b148a1594143817b10562a945698ad515662b3c56885fd11c6233a415c19d154609e45534343846203cc0c5824f18b216cc544817b150e17d41a188351082210c5478a8d082f1d9432c836d8d5e49fc2cd43438aca0a1c545827910761be454642c7886e094c12780f106da0ccc2218a47058e1b1430486150936294c52c84650f1e323a163c443148e105c52788d314a61be452c878f06860b1c52944178886291c20b8835107e210c4228a5d14b2295c342844d0f1a1c644ce922e882f110c5238333086e094c24d844108ca115c52e8a490d0a20ac37c8a590f1a05ec52885fd082e233c52a86692371233e41b864f0fb60f5635783d5103d20ae21b82530666126c2328a5d0886291c52987910df2323a20bc685106e15ac2b78a4d14ae195c38c86af245e0f56926893e86db093c08f80f118b20db435986bb0d8a182430a860f14a62964528883b04f229540b5841707aa0a1614284ef157d0f560b58a5914a6291c3c783d5191d105e0b5843704a6126c9298253043e2afc058927301d10f562b2843704a6087c55f80b109d22abc074854904ce20ac828436d8aca16cc52986f914b220ec0bd8a5104f229541438485119e246c5204285955e006c142805a868720fc3da8e14858f296441d8565050e295413c817b14a10a1e1298a788343007402e8021003e04a4093806100be018c11f8b8b060208640c5824f01e20684117823101ea0d0c14385f30d8a182430a860f058e2914221833304a60db45528ad3159e0f5441d876d074208f4559841724c50db61998253033a2aa4551883b07c20db43b682790936170c553865719f22a7a522c18b158a110c5b942c783162912143c3330316296c16385650df2234c2218253050e2a94569883b07422acc2188457093620fc3da8ad50f1a3852143c19d15520db4143883f155a1ed43c58e14850f094c24d846508ae2ab454d878b050e2a9c53cc66919490db61f0883b082e10fc23d8aab11de1d9c42e88e106d90b1e199825308862a841ea8a790df22b2441d83a1156210c424d8841058e2b2a53cc46508ae2b3493a8ab094b7062c54b88d3148b2a640ce8a930887117422148d38d2612b42f485ef10471d543dcc6d70da10d0e079818b049e316453d8565068617cc35d86090c2a183c5448a8d150e20ec1f0876d04f2170c5458657150613a428780e304e6411a1a1c56501e608c4117824f0df22a3441d83e10b662a240ce8a7d0f720d0c4208a8f058f1094163434384a60d0c36647b98cd219bc5458279150d0d0e2fc83e110761a3434c8a8b15221e2c1438a7f18920cdc53c842108f613fc478428787c220ec3dc41a1803a0174010801f0252049c030805f00c608fc5c583010432062c12780f1148a0a1c179833324ee110c523926b1716094c11f805f024e093c01080050006000441d83e107420d0c5248103086221cc24d884f1082220c52d81a1084a1d9c2fc823c88870ccc1408895063a490c1e7434387c220ec12983a1149210c424d883f1082211452e8a5b14ae11343c684250e32110c41142878316093c08f8c59247a29145d482530df229641f082870be61acc35d86090c1e234c5298a5114b61db421f821f0b86485432b859914990a1e1298a4517521be452c883b0aca16cc529834316b60a1c3664b5b87c220ec33b868d0d32295452e878b08a22d6c6248a490f7310643ed87b89893094c218845509352d6e22883e110760cdc19e8a4114ae108438d92588b6715949274343948a094c5d486f914b220ec1f0856514a617e41a18a510eda170c13c864d194a29521a1ca59148e294c3c7856504a619bc3668699191d0c060c5824f242e48a40b8817302ca17cc35986bb0c3218342d980f3045e312419983431486315c18083d507c2329a521c45d0502290c44a430198ae316c180883b19fa) (ReplayFast.packedGroup 6 0x2d3c2158acd0cb2164442088350d7e1adc24684851016266443188a704263a1c53d877f0e9a1d3c20a864519ea07c469f4ad3908620fc24c84ed016a34fc03081e717a12b4674b8843107e05740ac8ac71d5e37ac2df8d3682e3210c41f8aa102e2325c3b98e86959f01ec3814acd908620fc125824d169e2b6c55081711a962b2e3b98c9695932564455c99f11552b1e36286b702ba05642f44ac58daa1cd2561c83f108621146a186c90d6e154c2b08d21145a04242a14ac183a6296c10b4abf8f322aee46b8967930a259a559c2a504e12ac60ab8843108220fc3a587b10f661e042d6838d06c215e48de8346955b210c41f8493090a0f1c1e4874b0dc617943d84aab917a46541a34aa983aa05640e24aa7819e006a163c6c50d921364422884310821c0c37d8a830d9e0b1a53dc843108229ea551c14914552a86421884102e605c43c34a9f8d921b1426c8a6a95371e3c6994a999086210441f8d470f1e34e254bc84310821e040bd877e952b1abc3e284fb12852a4e00b800f071205fc03d82709523125c249848d090a012c02a9264951f2a0c546c84510861b1436491a69517399c8cf8e4c951321144218702950f210c420816d02d61e1a535c8451086210450386fb02f629aa541c84510861b24362849709260af426c86db0df52a0620a82ce94ff1d9c212836b0f8a23844c9897494fb211442186db05621bf253dc75122d529e61cb86a494eb020c042870294db219443f4a6b8d9e1e0216cc32908520b643a09225119929a623d88f110be25dc3e24a67906a25d43e24a63871200bc1394a61908a210c36d82a70df9297e1a08493090a1b6c36b8e491d7e0f2452ec3990d49296e450899311192966430895e94af211442186fd01221bea483c961120d294603b801a949f211442182670e05293643288c89497057c00d4a07908a210c420877f0d9e1bea4c0c5fd0f89212e2e28cc48d4b20fc4218cd1108a33344208cd3106a1b1435f86b70e1e1c3442589810d4a1aac2fc85fd0c0a331465d8aad0b561d840b9817916421e04215874b101617ac4c881d510ba248c4ad8a07065e1d024c0c84b108220fc4218cd119a61b1435f89810ec21d942d58cba948318bc74f4981907e210c6688845199a210466988350d92126424b89811642092c330842b1296202c23983e507ce26444cc8bff155a2174431895b114e1d0410b855d0ac202e46548a07012205224c0c84510821c34387883f10863344666883513021f144ba897712fa217442f8863132225744498a41155a09340e9805d1246281c522c32f0ac21d02520c841107e334c41a817302e232ec6458659133b1094405498187ce0f8455681711915252e21586610f8a202c4ba892b93262642491c6c90932125c06f814892371d942fe86590f8a165c49589749097212c42188450dfa1b3c41f884319a2210466991970ec63a1a425c84b11a71d3c8cb484b907e210c6688845052e21043878cd30926234c645925f0eba058c368835f07fa1d8c36d86d70db2392475f8e9722920114760827d117222f44258853130625b43f1879911c7186c2d6858e91a720fc4218cd11082334c3b38e86919f1bc436840898112006a465c32d0e81230635f8499091a087a45bc159048122061098869914e218c4cc880a905712342429149082917ce05484e28b873a7428a8ebc8b67055c8df44ff8afa13be006892312a62142257c6df098501d600680750842211a221c073116e10864c08868882f23041fdd15709510f4e1cb91ae87431774261434380ae130a180c6290af50b1e1c48780850f2114420870c850b20fc34c86cc84f319a410f426b88b2090a11fc33704ce0af2118c231083e106c5874231961610a459642198ad613620d0c471042d018624286b70485017e031805f00c2049c094824f01e2008402e801d043208fc5c581a107a6124c1189269147e299c07980f514be29ac93c8565050a29b418085f30d76182430a8a6f14ea067413c8a6314e20fa4530876d0b86195c53484e90a1e038c13542858aca124c129818b0cde183c366869314de067453184430cde121c129821f02da08f6057801a8463124c1e9824f07e60fdc1f683fb050a0b1c11880f5050e2fa45f78c1310760e846008173181617f43b6823d08420afc5ea428787f60fb41fb83f309260f4c30b81730686159414384170b662fb46178c23185620ec2fe876d0c9e0db220bc19d17ee2f9c5f98bfb0c9e17f43b685c286870f4c60e8beb17e2305c41d85fd0eda0e8411e8c0308420afc5eb42c787f60fb41fb83f307a62d5c5ac8b6b10760e840b9924b16c617f43b6823d0842496a142c28516ba03cc5ed4285850a093c30b8173058e03cc5ec819d0b662f82163c565050e2dac5b18b670b6620ec13c8b64850b0a1407980f517b90a165aa80f716c106865c5823f0432062c031805f00c2049c094824f023e03c4010805d003a06841428a3f14ce03cc117823101ea297c53582c7068620d44208843248e29d40bd841714d90d0e21b825324f205ec53683010d661aec3048a6f033a09e45318a7108ba05ac24d83310685110e144926e8687094c55f821f09de13a407442c78316298416388351082210c9238aeb14e90b1e5308a670aca094c0c59279058e29b418085f30d66182430a8a6f14ea067413c83e10eda)))) (q (q (ReplayFast.packedGroup 6 0x1e243b084b30e5d12de41f8843108a350c0d08ad907ce181412680b91082351441a86c50d6e1264249848512ea25f442e88631142224c46081cf169a09045e78193032234cc35285e9078e15d41a0891b14fe349c0bd8c948967211441f86c50d6e124c24285ef079e34cc0ca86a482e306ac41f884503422b6436286b7093212141228bcf0b762a840c98d33096617bc3c4883f108621146a181a115b20f9c302824d017221046a2883514f205c402e84b71a4d2a8641f8843108a350c0d08ad907ce181412688411a8a20d435f86b71bc6073c397888d0ec221744c888070fa6191c6e6862f1a7924c643189308b77142414344b783a62b4444687670b7512ce422883f0d92126424b84b7009a12cc68f81471a0228ac03580f51aa51cbe41f8843108a350c0d08ad907ce181412680b9108235146f581cf0eca1d9c4468d270b77325442e81b582f622844608b4c835720fc42188451a86068456c83e70c0a093441a86c90d8a1adc24c8497031601240278057039e051c4478a2b10be23c44a18061179e069c35786870d06347c6998549037a1a94225847b09b20c8c640872f0df5069e41f88450d92125c24c814714561b142af84d91a01068605c8841107e21146a288431a8620d43648499092e2b3c0d381ad009206cc0da804f15422f3c35287b51a66051c5a6824907b6112c2fc86830f1e28ac330842b0b7606840968d70834f02e456781a70056211441f88411a8a20d400d8471169a092c330842b1182229c4318999101606a6420883f108a35144218d430eca1d9c69381791929069e0c58845107e21046a288431a8620d40a581a702ca06ac0d4815f02c22f3c5a68d330d4a1ed42fc878f07b6112c70a8eb31cce079c0f291d719e61f04415897f074e21944734aa1908220fc4228d451086350c0b98aa11a4e1d9456d4acf892e124c2468485159e499256dc83f108621146a181b3036a1a943da8d330f1e3afa238c841108a11c2567c0250172211442180af15b62b3c00d4adb8932210441f88451a8a210c6a188350d7e1adc242815d02d2059c0b282411a4e32543c38b4d179e19643b284251a96230470888a703ce218c69e89990c8a1f4c4034ad5969a11c606a80d30e29085612581e70cfa11c410a44eb908a20fc36486bf0932125c246850f09da02d42758d3d028a087c0308d1f14562d345e780f503ce3682569c8351322202a568c3e70f82074c566c97d158725244494a83864a1d0253cc84510861b2436284d90e0607341728a8294af02d45164a4f8cc21aba516c051003526760db9216918310ac10b487b82ba162a194c767133905c60b8876506520b1c7434329865205c42fe87650b2221ea33cce631c92124c24286791bd521ee02e8843108220fc41a86c50d6e124c2428a7d1d0e29ec3bf86cf0e961d3c52b83c90bce1a9455483db15161f143c7897d15aa218c126889303a50ca60b887650b22211442183290092012c4608a070dae21ec37d4a079c9237ac2498485079e3afc1d186a49183211442188410efe281c367887b80fe1bf233cc3c714f10ca60e686c90d8a13640b8859109260ca45489217036a06cc35283db0bfa1d942c88845108620fc41a8493140e1bec381891b14be478411f8a7f19250ca636286c909b2005c0078845108606143818a4f1505073642288410e1d05c614386590b222114421883f1a862b340b88adb0bfe073400780170302061433c88c10172142407180dd188a28b4194887b108620fc41a86c90d6e1264030854317a2348434380f50d5e04cc4308944951b22ac49f487b908a2104249804700a22a3411f870e8cf320fc42188451a861b2424c84970aa615845618d21145a14240848144839b2b3441f8843108a350c14386590d921adc43d805d004e073428486790aa615846908a2d0272150a0e6c83f10862b6c2ff88451a86164436486bf0d6e1264242850f15a205740ac8ac7039a090469b855317a2064c6908de709d215dc69f4ad18d7e1264246821f03010736421883f106a1adc24c848502b22b1c1208d3717a2064c34181cd0d5e2b2e4478979128521ee41f884315b621146a1859110821b243628499092e13645468d030aba19e40a48a2d00d6281c3878a831ada293c5654679908620fc14380b90a1200ac33c80d5003605ac5438c970ee62b4233cc83f10862b6c2ff8acd0cb2164441a86bf0d6e2d3c0c0842b02ba2b1c0d086431a6e19e469f4171959a210c41f82870cb21b2435f849902e22d3c2158aeb0ee6325c0b381751616006c43d8bd1161e143c452c0ad00c121ee421883f0d921afc24c849716ae017443d850f15a613ac05a8da11a42051407a8a2c90f720fc42188451a8602e406b80d1042e311451688a50652158409b886190c221ea5abc83f108621146a188350d921b1435f86b709b2340c2fd855d161e143c05c80ad0342150c3438d20961f2b4c6ff4b0b908620fc5a788451a8620d436486c5092e124c2468485035a2f4458584d924ca340c0da85fb0aba34dc34181a101722c3a590c04704892c3e36486bf0a1e210c41f81ad17a22c3c69084e91a7e079c6ff4b0f908620fc36486c50932125c249848d090a2c2c26c814924ca340c51681b5009e03d469b849f1b652c2e4218845159f01f456741ad8d6e126424281ad04812bae421883f02e2) (q (ReplayFast.packedGroup 6 0x25d441f8845024632544218d43024e34cc2fc812f11de21046a2842b049620d423d8167035205d43e0878f0d4a06bc0d98bcf0036113c2228c81058a33ca097c473107e210c4228d43106a06a43e24127907e21140918c9512ea210c6a18835036e1a941ed81a902f22604693412391de22b44468841107e21146a2842b049603544218d43106a1b2424c849707c204bc56c816d0d4217e42fe86011a66349c680816902e206c40db8bcf0d4a112c23d823501e205145158123024d05c606a849709261234242926502ee0a1c03e84eb0035048e422883f0d8a124c236832b024630e411a8091179e06c490b4127907e21144218d4302da180468085f91a661a84446812f15b20f8447788ad10823514215824b01aa20d46bd81b1036e2f3c352844b08f608d41958127187202446a7416d907e21144218d4307c221046a2876714cd04be1f0824b0c0a073a06ac841107e21146a288431a8602e40d08ad9049a18141f3812f085204bc420883f108a35144218d4301aa32543b3802b02e211c400d8159150e37aa097c841107e21146a288431a86035464a876705f62f3c0d08ad907ce181405c8835092612140c581910d4a04bc1e587890f8225d442e88a1036a05b45a641b5849a1984460416d907e210c4228d4303422b641f38605106a21046a280d5192a1d9c0c582fb179e06443528493090a04bc1e587890f8225d442e899111c210940158171091a0dac238801b150e05b47088d270cb2201c3e9840305ad04be422883f03422b6417d8bcf032634cc0c5884101aa00ac09781710d8a1adc0d385eb02c6006c9368ad4834f210c41f86e507761d5c3d940d5805604bc0b8883f108621146a181a115b20f9c53080d505ee006c05881b5034e349a0dac841107e21146a288431a8620d435f86b70eca246c7088ea30aea18ac3218d3c834f210c422812f0db61bec53e81a7107e1b2424b8499005605c453080d505ee006c05681471456215c17d8bcf1a86068456c83e70c0a093405c88411a8a20d436286bf02f616ac5a6842b1182228442e888d039e064c69984ad0afe347c69e85550429069e41f88450d92125c24c802b02e204bc53080d505ee006c0568147145602c442b82fb179e210c6a181a115b2181412680b91082351441a86b7034e150c68f868701ea1abc6e089410eca21740da8d2681ab0dfc06a487992c22312431c24d1581215e420883f108a35143308659169a05ec69340d589260354097848d14c20e2a06ac83f108a0bec5e788431a86068456c83e70c0a21046a28835092612143b080d51bba064435283cb0f121d2c3e0897510ba2a5c42b40d5850e1d840158171107e210c4228d4303422b641f38605049a21046a2818b02b2073c00d888d01aa217442bcb4d0cc210ac569484f907e210c4228d430d8a1adc6f785eb15350c8e4bc888e85f70c8c0b8802b05f6006a214cb4d0cc2230452d81ce8647126445242fb8d6e126424288b685af1054679412f825e0b5c0b880af238104be16b8171107e21140d08ad9025e02bc00d8845107e1adc24c8493090a056c12083c7179e064435242f7892612340ad838a85af211442186c90d8a125c249802d004a0af454484d905a71b6437e41318fb234f2097c83f108a068456c88431a8604bc47882d7119a264c169412f825e125c24282f7063a04c442286df1086135437d42d78172211441f88411a8a09641718c4308520b5a17bc1710262068417b80250272135404a42f7a38623c2169c3e70c0a093444681ce825f04c46ea883f108621146a181a115b20f9c12680b91082351441a8c81064637a417e82fb05ee367409788f104b20b8c621842905a50c8e422883f0dbe1cd2098c171107e210c4228d4303422b641f38605049a21046a28835015e04c402e802503a2006c449886312fa1f143b287671a4e05bc64a4131815e20fc42286b7090a12640988245179e36746f08dd50d92125c0a38a6b14560bcc18e80f50daa4772098cdd51bc2456c19182f3026223c401682e3062a09bc6f4829704f622ec427894f0e4104c60788171107e210c4228d4303422b641f38605049a02e402e8025027207445158093012a223c14b84c510be09ec43c88bf0262215c2aa8903094d0c8e056883f108a3204535812f81e220fc42188451a86068456c83e70c0a093405c805d02720744515888f0646217c43c812e94d723c417182ca91e3355c6ea8845107e125c24982bd1ba20a6c61c4077908621143648499092e051c03c80770e05230e422884323f51cbe422883f092e12141418733063916ee1958069107e210c4228d4307ce18141268835111e230c4bb81d1031616ec14e87c304ea1e2425945bb802e00540078845107e1adc24c8485155e014c68f8d53048a03d45e7422f8daa1bf20d5c7890f8505c641f8845108235142468171085610a45a68c430b320a1a0b8c83f108621146a181a115b20f9c30280b91082351441a849902e21a9c3308659169a349c143817b01c6037464a8c4314561d9c19381ab00c22f3c11787c4896f223c4bc8878845f09344bb897d10be218c43c88f1112604cc23d822f039d06ae420883f108a35144218d4302f632543b38ad90d8a014c02382191a0229ac0358d6c82e320fc42188451a86068456c83e70c0a20d40d5817100a6014425b87c30f8a) (ReplayFast.packedGroup 6 0x5f400d410d8d7e123424c821f021a20fc10981b5050e08546ff812382462d2459781fb15f9085636486bf093201840d4850e8247048c5d181e719e1084e420883f0e9a1fda0dac6bf0d6e19140d9c74f035f1b6436841a98a6213da0d0c1610e9e45720c6c865116105c61f2816d8d521d02086c0b70219048e0f881e51795043636486bf01ab143c1434079907e211424c80d50d7e123403c821f169901e6143883f108621146a186c901aa04344208d4500f21d947be8d2680f320fc42188451a86125c242848d092601e40c5812324ca2b641f386051082351441a894a824720fc422805d031a349c0b88ad910823514330842b0246210c6a1860502d905c60918841107e21146a2842b0cc2092c41a81708247043403c818b108a20fc35f86b7093212141208bcf03ca079c6798d3d0c8e190c3f9812315b206a48cb8e86831b043403c818b108220fc4228d45085619844218d43106a1afc35b8499090a1d942fe818d04822f3c0f38d3d0c8e190c3e98575100e049e4ca885f024d063641f8843108a350c4208d450eca10ac330824b106a22020b6c24b07ce074c52d82128257124c24283c70dca0f2a086c4db00f2062c06a8845107e1adc24c848504822f3c0868d3d03ce19f46bf816d15b220fc42188451a860f9c30288411a8a10ac330824b01aa20d43648499092e084c450885d111a25040e986af00ba04ac551416d907e211424286b700f2062c24c8241179e19f40f388411a8a10ac330824b091a06a41098e11113e219c49d86310fa61f646798a7b08290436420883f108a35142158661049620d4086816d15b205c60d4888082db043441f8845090a1adc03c818b093209045e788411a8a210c6a186c50d7e064c0c88d330d4a05b40b88d270afe19142f587ab0fed05c61f38605085619841258843108220d424984850b221d9470882130f0e0dfc4508171079505b603c883f108a121435b818b093209045e78191032606344218d430c0a043430d88411a8a10ac330824b07fa048c69387651c22084c3c3837f114637e442f91bf024f24b42cb410d82da02dc093810d0035048e41f8845090a1adc03c818b093209045e786c50326064469986a50afe048c2f5416d907e211424286b700f2062c24c8241179e079467988411a8a10ac33088431a8620d4362848d02b610543e9863f02da349c0b78169192a2b643b383e10c0a064c4038d33132217ac0b8c85d0f1225d43e0416d908220fc4228d45085619844218d43106a1d942fe880702632654096c85f125a166a093c83f108a121435b8079031612641208bcf044e08940988d27107e210c4228d430bfa01e40c588411a8a10ac330824b01aa20d43648499092e124c2468485004e0524932812714562b6442e83e7111a23bc4a081d308f604b43574131907e211424286b7031612641208bcf1086210436286bf02ee05f456c81931a6615fc32285eb0b561d4c3c0410d907e211424286b700f2062c24c8241179e04c414384db108a20fc274810d1a3d04c603c8223031608243628493026205b490b81a9152637020b6c031108a20fc03c814d03c61b2424b849901aa051451582231aee02f4006885110a6236c00b800f03ca082456c817f03220d841bd83451b5504c60c58845107e125c249848d090a011c029805124ca2b640c98191096634cc35281238dae1eac368410d806220fc42284850d6e01e40c5849904822f3c0f28cf303c60534113822301aa1b2424b8493091a04344c78991132a219c42e885f123a2504091804700a2052493282bd14562b6461c85bb1511048e420883f108a3514330824b01aa210c6a188350d92126424b81451aee369451580230aaa0034357851f10b217e430083fa821b20fc42284850d6e01e40c5849904822f3c03c8841107e21146a2842b0cc2210c6a1883509261234194880b192a1d841c5834d03521a940c88ad880f3210441f88451a8a10ac330824b1086350c41a86c50d7e048c42e899123860a1c194880b101232543b0876505ee349c0d4817d15b218141f381cf1116223c433885f126a250c0b68c430262006c0b885ab0aea0434274857f1a3e34cc33f86af0b8e15542a8849d1456340403c8a78821b0a1c420883f108a3514215812310ba264433088351012470c4218d430652325440587610eca349c12588a1042605c40be82f702da310c098801b093234f427b81e7179e0434030417181aa1b2435f850e82631f4c420883f108a351435f86b7016e0b0c098416d908220fc4228d450cc2092c091885d1142470c41a88431a8626441948c950856202c3b088c10eca349c0be82f701aa1b2424c8497018228ac0a281490253011c094413199e6191c098412f816e006a094c0b30035049e41f8845132221046a2842b0cc2210c6a188350eca202a092c24b042d048e41f88450496210c6a1888d02462b6430283e7039d048e41f8845024632544ba88431a8621042498485024a06a40bc8deb1a4e0dfc2fe812707b61a941e5874b0efd049e24981a91bd6121441f8843108a350c41a87c10f120f2c35288d3109d049606a883f108621143648499092e04945158149011602343814125907e210c4228d43024e34cc2fc8941115a21046a286610496035441a812f08d60f6c35281af03aa2f3c34186af046a04a40928d4e825f))) (q (ReplayFast.packedGroup 6 0x132c43f88f9121501ee420883f1086351c03d821100f60a0c214883f10820214517824f00ba02344a480cf12ca23e446488931086351c03e8c3b01222b7430281d2819f01e441a874080fb0a5c4228843053a09d4117807c811b20fc4208085145e01ec214828300ba210c6a38079106a231c4b1873f0e2e01f413a82b118760f9414e408580f60a0c02e807701ae210441f88431a8e12643648497010a0514047808d017230ec56e83e5049a181406880dd1a520bec62380db019e2d4400d846d03a6108c4498c9912920bdc4638259053d0bee420884505a21c5206ec83f1082034468388431a8e181405c80d70d8a1afc2d5815d003603340678b51188e197c17d40d1908220fc4218d470c0a02e406b86c50d7e034406f80dd0036311c5a8842708da34a40ae85aa88db196c431442980ba210441f88431a8e01e424c86c9092e1aac35385610ab228bc6838145011e023406f80dd017230ec56e8c4716a20f9417dc42710c50a0e03c8841107e0cb41978c3b011e28ba03dc83f108201ec56e8843108a1c0c158808b145e08568fd807d8d921adc24b848505f501ee03d80770396009c04a8215238101ee03e8077108a210c38182b100f6009c04a8215003501ee420883f0d6e121424c824500f62f4a10ac6c9092e12640a280cf039901f6420883f0d6e121424c824517a6092403c8d050aba017403b8845108620d401387030562022c517832f00f6006c03e813510fa25244b18a4480fb210441f86c90d6e03d469180b70a8501ee421883f092612140ae815b158e0f1c3da83fa80ef210441f86b7090a126410a8049048a2f4c124804b009a017403c884300fa34142ae8845106a1b2424b80770e0628bc03d832f15ba0a0c39f871705f7152418e807e8507210441f88431a8e0f9c30080790aba20d436286b712be258c4b0894912f6224448487c303a213243c485c505f50856420883f00fa341424c86c90d8a1adc24b8493090a051c517821500b2015c0ef824515ba2f4c0358d5301e6230c18e8c86842b20fc42086c9092e12640a38a2f00fa211442186b7090a1c0c461854900fe0a0c18e407f908220fc6918079190e1c7428f407d842a12c4275821508da1c5c2588079107e21042388a2f0ac20cbc12788431a8e20d424c86c50d6e121402e804900fe01f41228c3b15ba2f4c1f286050e7e257c4b0897b11221f0c0e88789085113ae36486c509b1085641f884108e228bc4228497090a348c10a84eb00aa147c8f6831c8a3f210441f8d23108a321c39c80f71b7d13ae420883f1a4613ac10a8471145e211424c86c50d6e124c24281df048a2b745e980f51aa636fc034873918761bc439744eb842a01e42a9883f108211c4517832f049e20d424c86b7090a0174024824517a603d439f81350973258c259c94910f911c624c86c9092e463210ac017001e0054420883f00f2210c36286b7092e121438b871d190e0c74548828900aa012c02c8add19a62d7c10a446d8d921adc258854882670cbc2b0813288d7126436484970292011c0a2442983260bee2f78d38858f210c41f86d70f6106b6420883f092612140d642158bde084a108c3e507ce30ec0488adc835b0f2c21440d781ae0732095c2bd042d035e4218841107e126435b848514f6035c09587870efe1b3c3a7874b05f6210441f86c50d6e124c24285e704220fec1e58bd319a606b410a4211908a210c249804900aa08fc37e412b81ae29ec420883f1086169410887810da205e456e846b058e210c420883f0d8a1adc2f4812b19a61ed4109446b908220fc02c80570dc62ab425c84298426334a108c5a501ae29ec420883f09321adc242874b04220bee02b805307f609145e942118eee1d2c2d280d714f6210441f821117a60fec163c049058d084600b800f09321adc24281ad02fe2a7c0248b2081af035c53d8287108220fc42184990d921b1435f86b7090a043423685a50a1e02dc108874b0bce0bec5e9846b1082210c41f80d7050e29ec36486bf08da143c05b8211021a05dc21442fb87f60bec0ac917088db035c4218841107e126436486bf0d6e125c24684850efe1d3c23680b701660b0c1608643043e05141218123190e28bc5e980f31b4111b606b810d108621043bf878714f620fc0ba842988522b720bac16702ea006a214c6b70d8a1d3c3a585e7108220fc24c848503960bec5e9842908d722dc00d4429804e0b1a17dc22107f605640e040d7850e142406b42118f0205bc3bf40e38e961ee206bc83f10820a1c06f8a2f01c62d4406b802b0172210441f84291a82126435b848505f6006c1088bd30486013c12044298d7e1adc32386430e9a465a108c0790ac20cbc1278841107e20d436486b70caa079c1088e07114e22844a4899312c621dc39f81330e2e146c07885471a450bee53d8841107e210c24c86bf0d6e12140ae81590c8609046a08bd303ce0fec7058df90e961b5c17d4345849610ac1a243fb908220fc4218d470d8a1adc24984850bd60f2c69c86a50f1e06746f743db861a04721a2c66110d22302194c5dd0381084e420883f1532084c69c42fb956216443bf42d7849a0f9c30281cf159a1f12169c74b0da1089636c84c2842f211442182d2842b2a6469c8add042706546f7410d891a1214086817d082a06d63a881ae82fb1d340d7416f82de) (q (ReplayFast.packedGroup 6 0x197e40c8726842f210c41f82168c63344c38d8d0c842f085c318878d0f163142318c83f1086085c352878f18ed17f648687270bf326144a645c7a3ce09fa2ddcd2d0fae34ba2acc8410d4a327c3ea8ca28aab1f6c3ec80768a3f132468d87d71a311326420883f19b6337c3ea8cdc8963143c38644ad8e3227e407a8b8088e30e3413f446d987a1f5c62044298e3e1c7403c43fb9c1e18bc75e42c5907e1b3c42082c50fee0b0c0e642c58daa02dc35f86b70c8e12640598061091a02bc10f84970d92051441f84850a8e0fec7038ea91b6a3a8421482c5063a048c37288191d4d10a6422883f085211b471e82fd13f227cc38c89fe88db20fc37386e51d223a9c28e8819144110a6422883f085203d407b8b810e322e1a1fdc0b70d7e1adc32384990166018405784970d92051424283fb08da146c28b8e0f1d7a3a5431786e7063a11c44ec80fb13ed11c607a80f716fd11b641f8497090a36fc6d08dc90a2a18bc6d986e70dc60c746e2881900f21c7463d43fb816e1adc05986c90a8e1afc323849900c21234057821f092e0514420883f07f6383c6ca8dbf1d7a18bc68c8b391a36286c5dc87d7018203cc66d8c3f057e31a21fdc0b70d7e1adc32384990166018424680af043e125c364814507f6372470b81cd05820b0c20b8429141207944de4429882e03cc58881e718d1105e422883f177e2eec38d8b7c87f70fec3178dfe87f72114420883f1a2a346468d871b0fae31a41628cda87b7210c41f80770ec6348217fcab714190bee0a6822300760276081800d231e21ca04dc09d001e026a17bc83d11950b1e19c814485071c8c271917f12a90a063478832845f1a542f3421798a6461463a421583b60612109c3b706be11640df42118ae60cfc0a341df8ad6199436641ad907a1cfa0d5c5710289069e215880883271a742338833106206263a987b882eb0624009818282d3013c089412b8d5e2a3411a40dd805e09c206bc24b1072293a06ac8390cb21dcc40540d18e9e05742d2858c819f1abc56581ce811701245254077907e21040688add00ee033c02380b301ae210c6a384990d6e121401381d502ea006c64c815d02d2056c69482410eda2f4c33c83fb0dca0c34148808b0225034603b80cf008e01740598841107e210c6a3883509321adc242824d07ce18140e98893129225f4013801b02b205740ad824117a606ac1fd40cf908220fc4218d4709321b2424b80cf029228bc12780d50316034456e83e70c0a03744bc888f039d0346364807701aa013c41f8841092e12640678149145e02cc4218d4700f220d40ba81591932006c1f081771a5217f43b687c512ee25e406840d5907e210436484970932033c0a48a2f049e210c6a386c50926077c56e83e70c0a03744bc888f01aa341403581d281ab1b143648843108a136436c86fd107e21043648499019e124c36281df15ba136403b80531086351c41a860507ce03744bc89770f861e2405986b7090a0354530802f079e006c669821302ba17aa06ac0530d92125c24c814901661afc24982bd061a045c29880d481bb20fc42086c9092e12640678149145e01e441a80d192ba2912067c0770166210441f88431a8e20d424c86c90d8a1adc24984850056033c00d815b02b205740ef82411aca2b745e9824d07ce18141fd878901a2341426c87c312fa252444981cf0322064c6698d39078e12b41ed40d1908220fc4218d470c0a0f9c126807701e201e441a8493090a01bc3e18c3b12e625f44cf894911aa224c0e7819119a622541e38c8704ea0c9422782fe819f00ac03b8841107e211442184990d921b1435b84970926014c028804f09b2077c56e8703057a0b8c37d82730dae0dec2f781ac810b210c42286fc80ff105c13e407b861a0b3a03bc07f00ee369406b86d31b8101de24c86b7090a090c03f807b010a1354249849700ee04aa046c02b047901de420883f17a6021403d86c9092e126426a8147145e03d469184ad09261b1404681df02b201dc0e480f3190e0a0410b408d907e21043648497093201ec04284d5028e28bc03f80d70d8a1afc35b8493091a121456e80cf1aca16ac034808d18760e2c15e81a701a209142f58bd3042603cc6698281190d034603f8493092e01ec04284d5107e210456e86c90932051c51780cf1aca01a461d82bd01ae123435f86c50b5602341c582f700ee1adc24283b9048606fa067c841107e2b7403d849900ee1adc242815d019e177412181c0819f20fc42086c9092e126403d808509aa051c51786b7092612141228bd301e603d46438d23095a34e406781930426355c6698069079e0a0461d408d907e210464c8add0932035c4218d47106a1adc2428d290eda0b5c0c5824517a6088c708407f9b5e01dc420883f005e01fc0ac801b01a21b2424b8499011a051c5178121015e362203fc0d1107e21043648497093202340a38a2f049e00bc03d849d00ee1b1435b8493090a077c1228add17a601ac0348d05187603742568d2300fe03d46ce819119a622540ad837b00360b1452140dd908220fc4218d470c0a0f9c24984851a72064c34181cf1116267c49a85cb0f122a646698a61079d03460468d64819f1d54163408d80f61354042c07b108a210c36c86fa80f720fc42086c9092e126403d8147145e211442186c509b22a3c530821480fb) (ReplayFast.packedGroup 6 0x12141e785eb01b637a22acc8091b9107b62ac855510821a942ac87d7198d020e2468ebd1c8a3aec7308399082a383c201855880f3211442080791a761f5c6754081810645246d486d7107e1b3c42087f7082645247188df702a638e43fa861b07fa1b1435b8493090a0f2472681ed0daa020431f85e71c8216f42be85b312421aa44b5804f0392225c45882211b0a028c10340819c8a38c424284930792054c71c82c50d921adc2a08e3d0a2a02ac273890f122225ac4a988d911320d2c10386a90442013c0df81150102006a0f6c83f0d9e21043fb8413229238c47268e390fea186c1fe86d503da18fc72085bd0b66056435441ed9c8a39342428493079238e436486bf0d6e190c2a08e3d02c2160c28a86a90cf23752041c1ed1b5e1b5c04148ad8e361c642e348a59c8a3aac70791651d42011444ac155229e02ac277488d908220fc6888d130faa342a429c0452366452a2ddc841107e16ec2aa8ce90faa339a3c7c88d09551a9e35388fe896325ac4a7446b8c56342a041c15b0105036e1d185c11979020e06d83150d8a1adc04185e7058a20fc35f8497092619142358e951d3a3a6c7498e03103218b469785c11bc2013c00d802f004e22b2235c6b70d7e020c32280db062a1b142f38e8f08d6036c422884123a21b3c42288410d921afc249848506be0f3c02788b10961036e36286b70106179c16286cf1086210441f86bf059e191436a80db1d2a3a7474d8e931c06206431680771a5e34fc3c786a5069a1e043b18e9681b7020c16286d50d6e1afc32282cb0d8a179c74780db08d73a2c39782c50d6e1afc32284f70a2211aa397c83f112a3912235c0451bfe483c73d41719d56483c70740db8d8a1adc2f382c50d9e12643648493090a150444f872f009e011c1e7824110a60d6c10b8119047e11ac06d8171114a39142148630914b09dc1d18c19085237a2397c2c5108a210c24c86c9092e006c458872f022d227e422883f1d763a9c75985150c52227a0e6c1cd0b863aa23c3d19109cd0a1e6ea8e410f0e37da0e6ce511d863ad470b8ea9008a18ac8f44083850e020c15f81cc81071b3c0b180830b160b14249848506be0d741e7804f02dd0a1e36781630106163c45b82c50036229414348b78d9e058c16282cb092612140278047079e0d6c11f91a8914f20643f140839ce21adc36285ef0daa16b474780831c6a058c02788b1108a21048e8804502c60b1400d86cf108a210436486bf0e1a22942c6850f09ee1444255890112a625b473f8163058a1b3c74588190f320e3445348a58d7e1adc32384e91149020e0b1804f058a006c2d686cf108a210416682cf06be0bcc1c681bb0e1a38d416288451086011413f88bf127a240c25584a90a22131408a87030106248a458c2c50036125c2498025005a22b615e91a8914f05bc1ad48a5858a0b2c1628845108613cc08b8a751245228e05588a18c5e139a44fd16118d116ee420883f0b7633920f6c6d703d9020601584990d92125c040487f84fe11460069201117d0f4e20183d283db21fc36a81ed08a1171e02285c69127121424983c910823af47228ebb1cc23aac1cc85bd0d4a330c3eb87d50b65114636286b70bce223c162883f0d7e123424284150c8a0b3c179888b08a2224c44f83991ca2225672088951bed227e35b86bf0c8a20fc7348df91cbe225640c85bd0c5a34ba449c6b70d7e19142468485082a210c4208ec31c9a399c7598e15229a18b42018cef0f8233b2228c2c5091a121420a82cf05e6124c1e4889f10c907b622882f3111e121424983c9058a1b3c44581ed112a224c44fc6cf1086210424b8493091a121435288191ca239a470b804504fe054c45c898511ae0d1c1b087811d820d9c8e18e2c912b121424983c9058a1b3c43288938d52013c0b081c5003622460bb858a911f121424983c91d2a3a7474d8e390fe6396a0f6c6b70d8a17bc0b082c5009e006c2d6848d090a1054166845105e620fc24c86c90d7e222c0708e8b03da14442a081110056087c4478e511bee206409184e9050d223e0228399095639a4446c8ff10ab2064353c96b129e1c9a0f6c48d090a105416286cf1086210441f81ed1ca238c46fb8819080601dc67a8cdf0a2a38f427b857f0efe338c3b28a5e83db0e6472c40e1803a121424983c9108a1a9443288191ca239a470b804504fe054c35388bf127a240c42a84ab001a1c6405181ed1b36038458e48659d8639347338e15008a2192445cebd1c8a3aec7308e0f008a22061cc886582a6100c8d74451890a0b142468a8082e31a944228843108220d46618cab18a2330465f8b9316362fd42a98451064a0924215817090c7214c4328e9a90a7218c429487f8dae21fa318c845107e18c4633487f9b921b54404487d85e646ba43bccab10d31e346874867908a210c698878d197d219674985c11bc1218e2de85c51bcd217e1dc81c890bb16fc42bc0430e291aa63548dd515160e6c71848539d6616fc6f7484f8fc6488c2be4809890a124c1e48dbf1b5237146d587f3903229723e1cec31d3a211436286b70bde37c42e2839b197d1f068eb91de8f0f010c9074777829a1dce02185c50e291d9e0229163129d1cbe53a81488e2b12ac355c00d11fa2614424408181020522354ca8b07320e8c6ec46a79c2e3b0c7348153073246ba33cc5c51955))))) (q (q (q (ReplayFast.packedGroup 6 0x210441f86f101ae03d44ff89fd095a1e2c4fa857f0ec6238206bc84305f22114420883f106a272c5c38b81170a2de45718561065e1a14256860101ae1cfc52c894485f32e0c07a89fa85af0b5c36b8e8a85af022c466808101e21b542428497063a0b5a045c499010203c416286d5090a125c18e82cf00c20b2c35b86c90a9221144218841107e1234045880911e203dc07d842909e60be417a8d491d2a48342cc851313be26cc4ed89e113ba10ac1c9878d139e0d3491583e11399022e04086d501161b5c0c1ce4d05fa3aea045c499010203c416286d5090a125c18e82cf00c20b2c46686b70d9215243978163108620fc35f8493091a1e2420b864709e648342cc808b079e0d343b287bf0f1623542bf81b703051efe5df80f314411d965de80f31439022e162808101e21b542428497063a0b2c35b86c90a92233435f8789082e191c279920d093201843978163042e1b3c362849306b608fc3b285ef0092022c04381be8ecb0fec421883f118e21a468944178daa0b1404080f1090a125c18e82cb0e5e058c10b86cf0d8a1adc249858f0b1a17bc20b81bd003609a401382bc882f126404080f1058a1b542428497063a0184165872f02c6085c367849306b608fc024808b02ee06fa1fdc843107e0fec8c186a487f71e2c3c88cb085af1adc364808101e215244218c6b106a124c2428789073e25b448d83cf07f6319c0c5834d036e312c16b8a8487f7210441f8c6f18da315448d87d71ca2171c74e42178db6085a1f2c84d0019085e04080f1092e12144628216874b24742e342178db2085c20b82c5059e20ac04083fb042e03c44228843108220fc41a84990d921adc1a080610daa152436b870307263a6c70a84c50a3a31bc6358c6d17ba2df4429844d07ca088c1d288e711f21d8c4bf87be87f7085c1fd84178dae39321fdc21701020bf41c9c6d5230d085e36c84170f120204078883f0d921adc2498485042e1b542a48e4511e231bc1cf8819079223347284217858a0b3c415872f2292020401e84170f120b1416780f10d9e2114421884109321b2435f86b7092612140b180610daa1c0c2a484c5042e0e341e7834d04fe1e0445f88d3127a191c48184f3072616b48e184a91c4a1b4c74b43938e5e0b1436786c50b1608640248922842f1adc364808101e215243979149058a1b3c4218841107e085c1c9839f1012147427b8e9d0afe20643bf8077190a31cc3b28e96873f25b46274393842e16b435b86c9010203c42a4872f229200f416286cf1086210441f8d491d2a3af425488fd1206261449e890d117e0fec13f827b09ee0e7c1c9857f0efe3adc4b6851310021e3403b876518e520064228843108231f4641832d100125b6421883f18de1e346354417858a0b3c040884510861b5436c8703098a105c4158e3911e200fc25388fd130a24344a7c0810d9e210441f848d090a10546fb87f5129e029c30d84e71c7924763c58cb0882f1b6435b86c9010203c436a8549058a0b2c41f8499092e2334030896d1c8a23c47288df7082e20640798223144237540a3891d011525b604086d505fa39fa400c80124550fee70780a710123a841fd84e692bb05840e4494f8e5e1b3c420883f0c7e1fd24a6c4ab0f2e240449dc95312d924d64a989889247006c0bb81c0923b1264364849701b20512397c6d90e5d246e421883f18de1e2c635490f903226343f148ef8c5a2f0a397c6db0e5d23565db80f3143121de43b8d12916322c475d47c18d6e1afc32286c50bce2114421883f05e61f0446186791a2e345468d878b0e363aea3e0c63111de3af2397c6d7010203c424284970daa0c7435b86c90a921cbc24983c90d8a179c1628843108220fc16783fd11aa223c484889311b6230c28e82fd042e31bc6358c6d1cce3acc3ea81570f812356162808101e2121424b86d5063a0b3c39788d5121720ac478490981e2121424b831d0d6e1b242a486c50bce223c449851d0c61230e74e88c31d85236e46d8e4c91ab1cbc04086cf108220fc3fa861b105638e446a8e4c8e5f1b5c39748f19c72147472248d38d6e1b2404080f10a920b14420883f09ee20246378c6d18d2312c3ea8ec09013234c4048e948e5f1cbc74d808101e20b1436486bf0d6e125c24288cd1d861b542a4831d0c8a13dc44f48ef8d7e1adc322888c91c31dfc75b48db9c7216f472048d59c8237dc01f91e88e5f470c39748d38a36147474848cd8d9e210441f920891970e8c6f3920f1b99232671c83a31bc1231e50280f317251cbe04080f1092e121439788c58daa0c72461c5bd1d69225e72883a31be11cbe36286b70bce020407882c5108a210c24c86c90d7e125c2498485059e48e43228061112e0e341e78351069a1b542a484f7116e1cbc2628703057a2306024808b010e070245bc6b70d9203c42a48ebd1d2a3a84458851711191cbe35b86bf0c8a0b14364808101e2152427b86cf1082210c3c0872f1c723a4474b82fd0a36312a397c6b70d7e191436285e701021474747872f05fa214a458ce950b7a3aaa44bc6b70d7e0b1491c86450d8a179c0408217112e1c5c17e8e390e5e394244bc6b70d7e0b1491c8645010203c436486d50a923af47228e9509ee00f40b888098a2e3a82040c6db0db2020233cc6791482382a33cc62d0c52381a06dceab1d76391436286b70926) (q (ReplayFast.packedGroup 6 0xbcc2758e411c6239246fb81570e5d126603b828700f205c428880611c8a13ac17980da82e302dc35f86b702e1036e05b88cc80f3018424c80791d7a39446e488a501b516ee0ab85788933018403b8287091a121405980791ca23aa42e184eb05e62a0203cc077050e018424684850932105403c4499810221144218e451cc23aac750804502ae18a424c85ad0afa247c4c288fd22b112660ab8081108a210c41f87b10f6a1d2c1c686fd1d6e0a5c13e88bf117224f44c2892511ae15ec3ba834688d7105426443518ac21abc4a2896112be291203bc07701b3020442288430d921b1437d8a7d09b101de35b806100ee1b142f380d911261564484851d11b6036e17e84ea81b301dc03086b70d92152435f80d9016e05c206cc07700c2121424b831d0d6e1b242a486c50bce036475e88c3114a18c206cc6bf0d6e190403b8061090a125c18e86c90a921b142f38679113e22dc06d4077810212643648497016601dc1868051109a01ec46982cb05220d443d582b10036044c06c814880ef1b1435b85e700c22114249848500ee224c1e4846b1ca239a476188c307321a944568cbe88d7121403b80610d8a1adc2f3889308d602cc35f848d0c8a105447085bb11b613dc10bc2f3010214448ee407788d602cc35b86bf00ee05c632284f680ef02cc36286b70bce020442288430a2205c403b88c30fe639440228ec3108a124c24283cf112e1c6c10b407782e202cc0408845108601dc3f9c15f0113021437d86c90d8a022426c40778d6e1b142f38863106a0204368875100ee1f0640c8e8a80ef01dc3b18a0682e301847228ebd1d7601140b8446b80c2020436486b7091a12142a0846b109a01ec47384150f57126435b848511dd11ae35f86b70c821b2403085410d8a179c249848508d6224c1e487ab074b39447348ec307320e923d5c48509260f2443987ab0a2a3a9c3f98e5c8f5720ac264446b80c203c406d846b0cf31adc36480610a821b142f388730cf21f0428a87aa8f833a9c2de8e9e8f571b2403086b70a8202043e091dc81b71afc35b864100c23af47558ea10c52036c0af87aa91e33a74749883f0d7e1adc7488641101218a468d48ef87720902473c0b3061a014408e407b816601ea470c07911ab02dc16742878102210c41f86c50d6e0a1a469c30d119b0b3c2468485082911ae36486b70a823aa42e186b70d7e190c36285e71d523ad4461846b1c2d232e36480610d6e150404086c5092612147228e4d1c7a394428a82c507920fec2f388778eb21b421fdc3fb108620fc43b48c78102161c36848c581020f8242fc05510bd230601f917687231f8c1c8891291630bac16648a5901214546da488d8b021b4243ac03f0a3a47ca439c6bf0d6e1f4c32086c50bce236c71e851511192146428800c90d301540e4484d861a014414a46798d7e1adc3e98641107e223428a8ea70cf2206469748358fa6210c420883f0d7e1adc69a8d370faa19146954801861a0144368835305291f0e3528ec31be21f0c2e288ac874b1a9475e884510861b2435b85411d5232bc2e183a4839b09d48a481cc8f5701844588dbf114a02cc0278555803a006a28fc1bf0f56070203cc6bf0d6e1f4c32086c900c2150426485151cba1afc35b87d30c8220fc33c8e0700f2100c38c8cf0899313242aa8841107e147a3dfce6107323aea3c6c0b302391c6e352871b197d1d96090810081130124044441781c6105a39fd16711ad105e74b91c30da63892030c83f0102211439986b70e6a0bcc28891511086210435f848d090a018420b91b701c61cfc7188df71c8239248a684290ea6105472886450e5f100c397473f9086210435f86b7229220ac32284eb1d3a396c7018e971d26100c8a6872f8c5a33b48eb8cee89d702048ee441780c2020441f88450e6a0c5436487330d6e150c05b82f30a22454442184171b5238e47188df7007e054c05386fb098a129c47e88ff130a25ac4248873001a040c00e82231baa470402484ea882f0184040883f108a1cd418a82f30e6614448d091dd2292105a378c62d0af51806316857c895b0e342d685c68853020436844179d363a7472d88811c05022e242849307921aa4352882b2292210c420886501161e2c2e28ccf0fae37c2030c08100c20f863ae86d087273e0c13f42f9927a21d216bc5c5095501860408843107e1b1435b8061050f1d5c8af87b280c31b2441f8081108a1ccc35b8735062a150c05b82c509320184179851122a2210c36285e705ae0a1c04282f909b21bea17cc15f118102160408084850f1b1435b85e70d7e191443182871d663b0c6f78e15044623ba16bcdb31b5236846de8dc91b8a011490742c5908220fc905428790c6124c24283cf0d8a1adc2f482c5007e085c1438e50858b380c6f088c904462e4a10bc5c71196225a06bc62d229d020636c86db0101022e24284930792210c36286b70d5217bc3528c9d0f163282040c08b010203c41628497090a1b5418e82cf1216121404584930dae0f24162808101e2125c36a831d059e1adc3648549105638e4726803f129e0fec8ba408b8db61b6436a86b70d9202040788549090a125c18e82c509321234165806101160b5c40484f3241a166406b86d70726147474d40d7908602040788485092e0c7417c82170d6e1b242a482c5101213dc39786cf108a) (ReplayFast.packedGroup 6 0x2396020827c911f05442e083a3111d23861d1879891bf16f443648db854e0a42469c37d06b5234615b84d50dfd23361e481be9197058c1af48c98db212fa463c51505ad23162ee83a109821594260889f09a218ea077d19510a103ae077801101d5230e0a6848c91731fec3fb8461050122de1f7839e9163149c26684be87a3058c1ae43cd87a211fc1e648af82ba168c2c648ad8c3616b444f48a985760e7a452c907099118ee31a863b0d99227e3ac858e913b0abc148489b8db60abc1d78292873b139c1ce857a913346541a5489780663e42381c39f0e05207e315881e912713bc2bc488f80820692446c3a3008209fa445c0391dcd222602980571f21221e1d1827e910b247c439cbaf034921be35f88e890db0114254486b8dfe1bec1fc88678c160e7a432c0331e15218e0ea8859804e0262424c0211e15211e1b3834690871d6c8c4483f8066480a41ad20311ba0d1a419c91509c5209e1f583ca901f1d343fe87fb104e203c24d46198c3206121c2c38504e520c637091c8905f055c849482d89ce20ae2d685110985208631584bf098214442d6881f89ce0e74403454586360a42065c0330242007c1f28545019520563ad815f07720d7a405c3fd1005201601f880490130d2c35b89148f27205c3c948078c56453a402c5170955200e3cc857d102e186c3fe47f982b2248a3f9c83912950b5e02182d6832720fc0c942d990720b62109c15f042508560138214834f20e40d347d1907a2a0a3e2c3f124a51f0e41d87c48f7f20dc40f47ab906e20823c5c839100904de12781368e8320f43a041d3849a074a0e7c24d039d074612681d08e5f20e4403471b9072202a364c83910051b1647c88a88d7f2524457448d91d6123235bc8eb11bd1abe475889c8d5323ac44446a5927a226a33cc93d110d190649e886c8c63258446845c392f224da2ccc979125915764bc88e48ab3264c48b454b92a622622a2c96b10dd13ae4c2886a8993251435744a392861aba24cc9410d5d125e49f86ae88f723d423d449391e611ea006c8470019123642c800c890b21240064233849208ca09ac24f026908d61248234884b157417b4281907e0a02163c257058d06ae12b81aa81ab109406a4133849e04ca235c83d1489105e0148ab28743015c1d042198c1e086213cc25304f109ae128826a847f0fc411f43fb805a22121f0c3f124bd052612b81488287095c0a1414184ae05020a3c257028d051612b8144843f094c10f424584a20912120c25104810f6e41f8832873f210c3e8424384a2090a17dc83f10610b1641f882e850f20fc41642699082205210bc0af1161084612b821083db10ec2cc41cd80922aa2087c47b0d5e246447b40e191da11ea06cc47b11f223da045c6df0a7a022602984c2810b16f43148085000e0024043c4e7073a15f2042c5bd0c52021400591f2810b16f431491768107055c8ed40818a961ad42a24077814e0bea030c07700c2020403fc7550da1018603b808110ee036403b8061010201fc1f0888e80ff018424b848d090a020c05b807f010a0c745404085810602dc03b8081011213dc4468077010602dc03f81cd011212342428415059a0b3c179815d09260f2424b808b0d52013c04281c50036021c13482bc8117121424983c90d4a3324432878b07f61c644334089839a1214249807f0792020c05b8077010212340448415059e0b34179810f0222231c00d808b111a0722045c6a901c221942e2808b1ba9022604180b700ee020442288430d8a1adc0f685ef02c202220f6c07f091a121420a81cd090a124c03f83c9010602dc03b82cf021e04444ae848509260f2435481ed1cd21f0c72841cd80fe020c05b8061091a121420a888b03070bcc16740838d92018435b854100ee020424b848501060c7403f8559101207340c1888d00c21b2435b8541090a124c041807f0792156440482c4830700fc24284930792210441f8217050e0b142d684ab11fa2614486839f1d4e060c0548c6f18f21f54636439f81020e7c40c82fd07b639241d2c74f0da10b1604083fb1c9a060c8ee42878f7e391210bc8410d4a32cc3ea8cac839b121424983c90749020e35b86bf0c8e1b2403086b70a8202cc03f8083039a121424983c900ee1b142468415059e0b3417982c5042e16b42f78161009e006c07083991ca20a1c71e42c59d863a9c143c5150991085e1fd85151d5238f41cc81ec839b12142468e691cba14542354083890a124c1e48061010501fe462807780ee01fc3a9842880ff036403f40db82b2072203fc07700fe452471c407f80fe01dc0408845108645246fb88db1c82055406d861b229e247c4c288fd0df61bf436884c50e9a12a472480390da6357c15b8e1a81b70b1471880b7010221144218841107e1fe43fa84f707fa1d3428886fb1c92131425188fd130a235c8ce91c31c3501fe03b87d300c20734465407780fe01dc20b407f81b2018403b888f1d3a3a5474d881901b6057c03f80b701022114421808881b73a6c2498485079e2324352407f80ee01844478e9d1d2a3a6c40c86c50d6e179c7498081108a210c41f86c90d7e1504748864111e218a46978db310c602cc3f94079808a01fa03bc0d90932394403b828700f205c410b80da8933126403b828700f205c428880e31086210435f86b7091a1214322841511c2))) (q (ReplayFast.packedGroup 6 0x95c62cc50913f5315e3e3870098ab1d441ad4c5381de0d2a628c51102292a7612b825517de2a740348a00989f0fb41494bd18ad22f42625c3f107d20a4a624c02d05de09ca08dc37b01b9046608c80150235275e26a804d097d15c604980990ae20b1a0c8c9d7032226c2623c03f0a2e1c52622c099012618242b886cc8be30cbc2b081ac896f12dc09a45ed8be21acc2f64c4381e6113c11a4c418ab6195c2514c3f809207220ddc1630eba06ec1af8c2f9f0a116412185d9185d06ee3ae816308be06ec1218c2f8d22163a378c1550de1307630786070981304e37380590c92191c34685d70985303e05a853109e5151602886e10a89302e36d86fe980f1b949304c038a6e13ca600c055077e0a525ffc5bf0af12fee2b4868d0a912fde016850905de03a25fac2a50052012c36d88db04e221145f8c29308ba0fa40304be797ce2fc428d851d21e12fc687b851721e52fb6233869d04852fa6165801104dd2f9e7e78fc90a2a3f2a5c0c2e317012f76172871097b300a415b8bd585ca09ba5e9c3ef09352e0616582cd14f62e025e8c335021605125e7c68f0fe20b125e5c46508b623525dec45d08aa23525ddc699177311841624bb78d32116c1624ba996be3dfc25f84c316431a2c5904ba382b247da5c5c2e50e252e1e34b893c970300b4171899116fa2e04139439d8c520e725c2c015001e2e0e16682cb04de09cc5bf842d17052e062168b809707115c5c0c33309352dfe13983f104dd2df6171802d13220fc41394b79802e013c44f858d0c0e17ba557c059155d2dce01482a516e52dde02886e106360a525b9c26f086a09c25b8c2a70db609bc007829296d701642614b5f816e13ca5adc6290af92d6634c82fa96af0fdc0df493f8dce24fa043c629010d2bce059830d00a21b84579807a969f16f440f4b498c7e227a59cc2cf085e0b2a597c2b112a52cb6370873a964318240ef4b118a36139a575c6e700b22baa587c2e91617102c1664aeb85222bac16749fb85d600ac4fd4afd816e1b9c02c88d515e70a44575c2cb08aa2b8e1f58ad8848b0b3c56c82ca8377117c0dd869704892b76040805908be1a6c0408547048a1b9c2b281bb09812b6e28d887189ce21c4081426b861e1b8456d826b061e1b8456d8aad08be090a56dc69b0d3a1cea56cc337085e126a56ac62f0fc52b4e15386db0e012b46933828c958f01445634acf84ae09540258029159d27f6128825513f92b3e1528092959b095c1288ac6959700bc129825502b648b2563c30d02252a063718a80958316fc8f9419584a209548b39155095623940ca819d147d2ace3ae858a88731c3c3888439156319c41344aaf8dce12fa556c30f0dc20b3c00a82949553069425586a912092a8e3038aa18d261b3254fc6dd104a1ec254dc63f09e92a663ad835c952f1164348824095271d6c1ad4a91872e053c547c45104f927de0a48143066a27da546c0b509e92a2e3d288b695131b5492b4a8782c2177c3aa858a8f5f1a543d74a8582361a5c0dd845f04811ebe23087af05892a0e19f81489503015c2f284c2838f1a5c13541c38386005c0e34a7f8ea648fa53ec30f12ed29ee05782cb08ae0b3253cc7430daa29d4232873294eb1b543a1873694d71994335858c94cf1aec10d85a3030e06041f9921694c3143452fc7430e2123e615783b10525018603088f8918b0184462480f80c2203a31dc0610c75077e03081de8f8b01843e246cd80c21b3224dc0610935297616f82ca94b71cf43874a4f80c20b2c148829505be0fac24d4a4b8f221c9a522c03f094d290e30d851109ed290630d8f7e94730bf48d749ff93fe2f22517c1e7165925864b081ac94570a5c13843d58d12114c1ea4a2195e6064451c4a1da49a1eaa50dcae116ee07c45b84a198c5e47d2506c5c5074601e2504c14f072e0d1a503c5e5079127fe67781e5168d05de0bb81c493fb0ee40df49fb815e03a24fbc0b3059527d602c829293c300ac90e49df84420bcc08e49dd80aa0a424edc819109d2736025801a9397029c01d91fc937b02dc166499f8a2e00fc8b985f2932701642604821815620824c8c2e3005a09ba422c029108923b61cc85c6908b0a94137406180c2466a420c5ad071a1f0628885c68853055c8ea4171852e23b2030d1c323960182086c223020501864c88e8700c21f4c214874f02e1018642088450e1a142421480610a5e04343e08e7e93233a1c747874d0851262646e834a930b24d43f1498185fa00f413d497f809a25e6013801a92ef0bac7a8497382c6163a4b6c92b093125ae0ad835c8f831d343a587c11d1d032e05080ca92c329644d2495f854a254a4aec0b10a1213ca4a9c04b052111ce12784c909462184191813508e6074a4a7c21f086e06124a5c66f129310c410f49458cc6191a4a1c0b5003525063ad815b06f60d7249fc059052924f62318242926f36b46d786cc925b00dc0208eea924b05842c549238d56129a48ec4c50dfd246e19a8148923300dc0208eec89c7145427149178e7e0d1a477c15711dd244e07b813492170e6c484c14f0695240e288873a840721442a5820291fb090408e48e18b8a238247cc4350662126a47bc02f04dd23d60a7834691e71b7c25f48f19b22363c24d48ef87320d1a476c36104e123ae49d88bc91b71b6c46d44fb89f61f0a474c38d04f9) (q (ReplayFast.packedGroup 6 0x9a46fd86c7092228bc3b18a49073e3a3436b8dfb04a2094c3ea812319631e6c36847698ed23a0a657c0ab0c562c823b4c189197639540c48caf0eb21da473c4caf8d72120c658476983121b4c24886c7073e32bc65d802f0d72094c360848304aa15d42d58e89030205642f583cb1bb617041cd8cc10ed232d265ec2e5059132ee35c84830eb632c63fe91eb07b532be248848b092a120c7104cad83ca2c625a2c25104a62d12655c5bf103d32a61288255001e004c0e04ca7816213d264fc6e50da132763f2870c93df095c12989ef01862c325e4c03b0f0d2f1e1628ac58e862b125cfc6dd05a52cae3aa923a958714dc27b496b82b60d7a4b0c8190f311e86058850909e911ee3a8837f12d508b60a79202844f0adc04941cf856e09ba099c9610f55043e1138561065e043c23d820d09662b0c0998223039d089e197822d044e11ec56181ce8ef309445cd825308a6112c0918c9f0d8e1ae424187a1193a22da2e4c7610f85170e3bd877902e9128e25185c30b911f66128825303f607c43ec8afa949309441298b9f03ce2caa517c25104a628ba51bc25104a6095451b81e714912d165a281e5178d2e860f2866117912956128825304aa29540f28a3a8faf094412987db0fae27fa3eac25104a61f54517ca2f174122861f483ce872302ac201862f114220641c84ca5992a011448284a6994730743664ca1861a0a4264ec2c515120f6a64dc3390291326605381530919325e18a82ce9643055c27f48f3895e2c844794c95808a123240fc0ab103d324e054851b09ce3224486805f23f20402438c51b05fa21c2648c4c10aca130a300c6010c5a4942647c4f50ac613da645c74d101a1fea644c0330a361e1a643c91509cd1a7634e82c4990700a40944c6786220c1424d4ae386ba0fa41af4aa388aa09cc5718270943302ac28a8a1922a529ae2b1875914d61d6444f8aa30b192b0601391d890df00948b4485b8af6488c3f044058e9a20343fd87f70da21194396828084671114202886f0465065636086b9032a15d43218c890c36065442d84e918ce321c633885b0a22065412882550016001c30d8ac1001e004c8f985ad0b7e320a644cc5b1361321e288825704a6027c64385ad0b7e32240738d869913094412a800f0026320a643c00b000e47ca560c09f1582321602791c09583319c42d80a30a22065400580070c362b046e54c838382376a63cc2a70525319e63c885b09d2303c4d8825704a6027c6334c7990b613a404f8c7904ae094c6334c799b16028c7004a0789220944241825500ae06fc50381c090b731e44ae885a990317042d94c7d8b5a0702635c1bf0386015c2f3485b832a095c128809f0c3626c4639884102320454179805110b526c64d880a1014e35f24d8cd750146367a443c04f0229216e0278c6b18f6120c24883cf0aea1b1c35c85e70016001c42d857d123e459c8aa88871c96365c6f68c6904fd221e12b8255000e12a44438d5500da01bc4d8488784ae001c4438d831aba31a40368a0498d7120c24883cf0aea1b1c35c85e704ae094c6c58e991bbe38dc2e083a318d5216e2ba86c70d72179c005800718fa3a646ef8e370b82216a63ec48309220f3c12b800b000e31ec2be891f22ce2ebc8aa827b1b06374c6ae8c690952281403581a298f716f42df8dec98f31b5c36881950d821ae42ba87530c8931de1c5817498eb3a0c3698e1e98d3095c128825304aa31a2637c5bf072e16ca634ca2101760642425c2e50595210612b8251240906560ca86d700fe39e20cacc69032a1ae4248825704a2122c24a8483013e210405380a31aea23c46398ac70c7e3664162884b1b260c5429b81189097360c6c58d970d8e1ae42488483103231bc0278d79079e17bc1d1884a98df095c1288255013e044c08a82f30a22197c4aa8957240e47fc16b914b1af20e340b081be908331a40ca825704a2095404f8d7d0142367c6398ac71c1238046fa8c6f009e05a40b081bf022a0bcc42081c098df37d47008e130d8e1ae4248825704a6120c1e785ef1b960e8c6374c7384ae09440298531022931be2e28c6b940a02ec58d4c6998b6065673a8195015224de36386b90d961b0449b4c678056039a0cac25704a2094c04f819518d20c54089800f01ce31bc04f825704a2044c0078c6698d3065435c825704a2094c365809f18d2150408a800f01ce31bc6354c6984ae094404f8053022631a426fc0ab1bf5065612b809f04a2065408a81130d721b2c18a854118d202ac6378e090652095c055809f04a22b3408a851109f2186c26f890d22aa38cc12b809f04a2044c179800704fe09ec63981631caa0e5c6e54c7384ae094c1fd86b90d82006c012821718ea0e5c63984130c8d31d66aa829b1b9d31ce6b0829b1c3931be05580a51af931a66348c6b9b1a028c702432984a209540b0832898d3095c129809f042e0afc01580e4832b13e404f861b001e01440238053009e31a416682cf062a065470280a305d636320cac49104ae094c24a8007014a02ac6e58d7d1bea35647008e0d07f6145415e8df309be0a6c0ca890c98d3124412b825104a61254003809f18ce02940558dcb1afa37d46ac8e0101ca0fec15f82bd1be6046414d8511032a243426f4c6784ae094c04f8e05014648c46c64c638f8e1e0262fc6dd00fd31760158d8698b7) (ReplayFast.packedGroup 6 0xc3c59645c9808a09ea2e3c6d911a1170e36f88b0834f19840d3424780aa091a118c15f0461082e22d820a8abf02cc64b432980ae0ca22adc0b518e515663738b6a89fb1b644eb446788ce1a7227dc6e71325124e5678bf488db182c54544458ae62a0a213c1631565108e22d8bce883b1d74465441b80aa226a1e8c75d07a11006137801105990f9e2b4814487c702dc27a43df8e861bf21b5c51d05fa171a193c40718cd0c260af835a85b30b2c05981c685ab192c3588648853f1b8402a83090529071e00c801503aa07340e381be84cf12c445d42478dca0f1414a42318eae0ef41ad420f8cce09a2106c4330fd209a20d6c71d0359082e3f8868f05f504b635c84830dae1b541ed41238cc21c6a087cdfb04ae0944123825304aa099c3b08c8b0416083414f883b05b20b545cd8ab5141608c430281230d12043c2138423041e10ac61e8c8d19de1df43858ce119b204b4620410f841a094416a8b9b04a637ec1338c8b0462048c229820b053e095455a83e70c0a095c505883b0ec2091c0878c3d064e29a2087c20d05aa091c6fd82511736095c50582d904aa2ad4105829f10760f9c1298267191608c409184530c0a043c67586890ec21c1c38489ff19b2198438d855b12d90b5616c820b041a0a7c13387611bf6295430283e705aa1fcc4ff42d59bf60834123820b053e0b6420e8a5507ce095c12881e513b2094c1338c8b0462048c223836b07c620ec3828707176a286c0618327092618c416a436b907605b6197856102d90b66105820d053e20ec1338c8b0ec237ec12b8251048e094c12a8b27138228ec57a860507ce08c4091868905b2106c20f8419161a2d1c58c870b0efa2cd459e84fb18810b661b5825104a6083457a8dfb04ce322c11881230d122c9c222820b053e095451d83e70c0a095c4e0883b0ec2091c1ef8327065e0b6458683e313fe1c243c58b351256156c32e849887bf20ec1238a6886d709441298dfb04ce322c106823102462c9c57a844504160a7c12a8a3b07ce181441d8761048e10043eb8a6905b3094c12b89c1164e37ec193832f161a1c1c1f142318d72120c16c420d84ce322c6fd86b904a2094c241820d04621f6c09182d985f62e7c16242319bf608340f8825104aa094c0fd8a3104162be41f386051076095c4d9826719161d8435c8247090608c4576855b0ca21f0c4bd897d14b2251c235867b15ee048c3a182fa8463094412a825314622be41f386050ec21f0c129825704a226cc4ba897b125629641b58afb0e0a11ac57b420d8416099c3b08dfb04ae094c51b8a490c0a0f9c10689b904620b6459187c312ea25ec4958a5908d62ca43828a2f06d7194c36442d984a2094c574867d04ae26e451b83e70c0a20ec123855b0ca22a52118c25104a60834574867d04ae26e46fd8a37041629241f386051076099c3b082470c4208c4591855b152908c66fd862104a2094c1068ae90cfa095c4dc8a3704162924302883b04ce1d8412382d912ea25f449589470ac22ca43828709145e08c438d42d99bf628dc1058a4907ce18142e48266841b37ec51b820b14920f9c302883b04ae094412381e70caa27441068a2f05b218bc313836b172e1c141a88b9c86d7156c06184990ab213f216cc25104ae27441338c8b0ec237ec12987c312f629642358b9d0e0a1c1c0758b97143603146cc420d9bf628dc1058a4907ce181413387610fe5082e1338c8b1bf60944129820b05b211b4091820d0faa3a3216ccc8b0ec237ec12b825104a609540f881fb136628c423681230fb619ec223820d15f6107c3c5898f132e493452c87bf0f561e2438b846b15ee1bd4379876315bd083612a82530b85082e1338c8b1bf61ae412b825104a6120c1058a55041a0f8c41e82d9058a048c22383df13820cbc235836b12ca256c4958769083e10642af8b4687bf20f46fd8a550ec2095c128824703ca10744ec832f08d625944ad80d912560f7c5c6877b13fe2e8438d47698ec2091c129878b01b22d1c1ef855f8ef62c621b5c25104a637ec645846d02462bd42228a550ec2091c20087d708061dec58c83df174e2e941b5420d8416099c64587c704190f8e1288253168607945e2420d84a2094c6fd86b909060b140918a5504ae09543a186f50de6026c106855f00d201bc509420d84a2094c58281e516cd082e1338c8b1bf60944129846d0246082c67587c70ed1082e1288b9b04a637ec1338c8b08da048c34488370ef2095c5058255156a2c9c123832f0ac211ac4b189650966082c60286f919ae01ac3018137041a251a105c06907c604dc10580d88ed3095c5058255156a1d0c37a86f3180a1d8e04d80690abf35cc6b788191ad511b635c8483058a1e7c16942d98f8e099e248848b0d821254241876904d23a0c36987d913fe1d8c14f82671c410a7e6fd8b4519d9099e741848b0d821da413487d913fe1dc441c86d31bf6095c128824704a609546588123196a2c9c55a8a0b0ef23234215829f180a1be415b826719ae01ac6b9429f865601a41f1849310f20a7a133c2571416094c59389ff0df21bd41338cd719d611b42af80c105b132d612882531bf61da424586c104d232c409187d7196932c624886c7073e1b5c6584cb58ed23a324ffcdfb04a2094c4ff47d989161b043b482691bf632d43ec8e8c996b3a0c24586c10ed2)))) (q (q (ReplayFast.packedGroup 6 0x9ca690c8bf04f90bee34a82fa9713005c0098b889a3f100c4854d1b82ba056481e4ad1814e00ec1118ad110a134660ac903e9a2f18b42018ce1814e00ec1118ce110a134560ad8159203d2d3e0ad8b4e9a23056c8804d0f843e05d2686c1591f352b4690881a4870b24ec4b0421d95a20874505817485c30b841c24d0b814a3d2a152cacf0549341e187877a93531d2c683418da45e08d40c689a89a0f1f1c3c14d0586962dce1798af387fa23524afc15b20d121163e387b082cf0adc06e816715e506e60dc8292854b2dcc4af82a5108a0a4c138833108ba312c24d4bf18a7a13f246dc8db054e09c45f8826e9a070e8c13e4d0198960182669c7b70f62334c2614cfd8fea116c1ed4cf98066326267ac7ff06c21e1243fc041072e21fa679c6e324c12d66822815f1ff11cc6232873116b131de12a86c10916094c24886c70b5631da548c3af152133c60ac8f9699df0ff41a54ceda4062e92675c397106933a617e810290fb25dc43e821699cf0b4406082cb05e603f2672c451130114a629d85290d992ffe5ff834a99c718ac4938915100e16b4261851122f92e960208ba4953f0c0c54f4725902e1c9257cc2550916094c2488c7695eb028c7a14a9f86162a7a542c0351da105962b181648a8b2bd431e863715f1023e045853d06362ddc2a28a85011e12fa670c54b040d337e165887d87fa21f266ed1d312dd2bd627b8af509e917462e884d30981336e298855b17512e961cb8ba499b300ec64c4cd7872e46ea5d2c14b003222fc46e8ba504fd33560c1827e9687005c00c853716851e3654b878c99a711845ac4cd187362582667c4d10ba21302666c15b02b2406252ac0ab14a9321e055851716f2321a481c82512053326830815f1ff532860ae8ca09183145c4604cc7a14605848024cc588220b3a661c2231f5d33060ac815d204d21ce439834a997f16fc40342f58446040c07f82f5026d32ee2be8cb5834a07ec1a54c9782ba325a250c4a1100d32c618a8976995b056480444e3922a138a5e2c223178932860ac815b2039325e0ac8ffc84831a6c1204c93904a1ff25cdc0a11f3d29365cd87ba92cb028c24643e786760f9a0d5c09303560262465c8bf11ba052c00c88ca853b0a745268964991b0e345864c738142480a623c30f048d3106555827c987b0574602c15b21cd2ffe10386a511b92c6600c8b1909ed2fde2e2839b0f3d2fd6179851100ed2f4e28e82fd00ed2f3e0219000978b17140d24ba785e609ea5d2c18306952e8601f80451f792e7601f80a724052d0e5a184f69737205c3934a2f872e28ba439c87311ad2e5e59181a501f6452a5c6c4030c0128be0d29211175e240448f8a2e971304e40494b79807e2de25c2d1f10af12de6053848c96d705647fc4b67891a2d5a1d8c3b105292d5e4828927145d2d3e0ac9010968f16f42544b45861a091a5a1c55f062a2a5c08e4b3d88063caa2d9c91f0b662ebc0fb81a4957f0e6c55f41658026006409e8b3d02ca039a59ec017002604f42b28094966b1adc4c64b2d88260b32594c62b01561f6a58cc017003204e458c869102292c9e1dd884c9633005c00c8b18964716fc02184aa963304e48c58115162f118c1204b0d861e0a52585c5bd09552c16346894495fb16b42ac4afb8bba130257cc0b10a0e1b3429184f295eb14b42834af3802e004c26a8098886f0e2c21b818094cf1424533895c81cb094c12b80e495d708241024ae582a22b7e2df804323e508b6021822c95a310d421689bc959b46f42bc416b88ba0182076c16b01d91436285813d01d1086e015850d043603b2563c4550935141e2818506958314b42eb8224956b133c04a41f1956a2b0457281f117192b060fd8cac956b2c5c64681e717112ace3f5843304d12a8627b8c8f15412aa602a83af16ae0a4a54fc49b07622a4254ac04b05252a46156829295170954129817e95070cd40a34a6b8b9a134427d42e7815e0b9a534c30f16710bc62a1868d0d261a72176c2f105da126a533c68d14fa27ec2b48548946f058c51b4a558c561392524c30f0521290e0a88bfe9477056c51bc3bb06b523ce29784f711e613ca518c041118528be8a78a430955286e0b1835a9427104c10b45d380ae13442e984c09417198c33584f49413076c04c48f586ce0e6c47a49ff86ce2822461c0ab118527f631c85ee93ef0d9c47749d7805606124e8c5cf0b1527062558a430af926e620983d0932718fc54d8a6b09ed25f6057862705ce2f4c310497b809a135426049758c5602ac8c949738bca251e02b84c091f3057404648cb91960d2a468c2970b91232e8a5818387fa060a462c51114810b9e1738b0a9163100c31685b28a0f141c366489b8c8a043a43cd2172452183425d483b8a222572407c17f246a061a3f9c2dd060e0b2a3edc4ef0af51f660198c9285b30b641644351907a0d420b6c24f02d91f5e0548c468fab014c5bc47c380822a423cfc04315510f5612483d48f171b64462477d81562d3a300c1550c011dee575893e8ef300ac53343df821e203a192c6d507bd06b619281ac8ed30564560476386162b42382cc9b13ed1bd657e893e8de70144650469d8eba25ca33dc2e5170919760b0915c8cab02c45fb465395e62dda328c6d711f1192e0598acc8c93057c4fe463181662b1a313c753246d18863a98a9e8c0b) (q (ReplayFast.packedGroup 6 0x39fe1498333052925a64c389688c271834309858a9cf7003c00982930d9e0d6a51dc75714752d4e36d82948d5b3f047e185151f7d1a8e22f81c516a519c602481be88ef158c237c50f0ce21c3a204c409153104ce356847708de1a8c38c81329ce31d0c36a86fe9cd302c400d4e67804e19ba731c027012504c601389cc81ab04c406a4e6188ba499a2b9c33505950cfe2b9833e9c1b00f46398d2086fb1d441be8e0c9af3117c6bc4c73807a31ca72fc43b09360cdc19c8092854b1b9c1524e5d81621da24cec3ed13392b1e1f48ac69cb70554901416b87d22cb40b592389cb3203464587f70d1e198c3214e518cbe38b640c8e2c9c9b0eb41b8835a86330c6460045718092009c0ea857093530f1402a82928c331694705874f0b1626a434586190bdd3106139826f06c20a5c620466f82fe0614337821e9c931d441ae499d8c1a267215cc6630d1e1b3209fc13f0572135c04d4d31814e05346984de186263782720ce411c8b3914315862d222d391688f862f221d390683b906f0c5241b21b4c36920a64134314904a86d30da4317862d21592b760408add0d3624f449f4801900201ea651cca30a9138f605b840d06160b3a71cc055037d349e69390dd20ba18bc86b4d279a4e18b4314905a9a4f349c82f458d8eba058c2c646079416181a71ac0b7059538c654385df077a08c40bc81c29c5b1f8c49a89509c2b385416a4e1b804a2732184c3a902be01545548e1b061138963ab83bb0dca1eea42fc15f10bd388602b88f29143107445083d09c3b24342fc865e9c370eac1f981be9c2f17b42f58609097d3856322866516bd383e36a873a85430a8470742418226090408b40e18832038250dc75d143519d63ab835e87bb19d410f43098d9e0c22070c3dd01c10a3602a83b905190cfe19f81449c23103420982c49c1f0b6c1818be89c1b2a8c1ae4e0b8e9e1632704c7430e221c3421e866d04d1381e36784f50b1a163c33586078c0e2a8230cc6190f051f7631487dc9c0b0fa41f787809c0718b46704dff8142357a3b2cf790ec937e615b811a9bef0d842144df18442040a6f7c29706c20372682c8bf11ba341413f4d718db2336a54fc905124e2702460c6e5153d20f605488c086a3093c1a8416d907a05b2438c0a910e11f563ac87d487ab20dc1ea478b80ae1e2a667c0b31ae10a9602582a4811f1b7c0474ab5809a2ad2286c0250a191de60ae8778868b20e41a2431781660c5a548c04915212c9e3728b2685c300bc17045d18dc61742586c6e1161928de36c8cce92f71d5451b41ad8aa606b23f9c0af0fe5174e36c85d292e71b644bd46538dc625ca325c65300a2192a324c0550c9137ae29b8de9862a29d20efc4d103bd37760d18ddd068d2d9e02185bf16cd379e1798cbc9bc70e5c43e4827861e1b8414846f3909a1bcc03d831708aa209a6f0c307093536be3a69254876320343fa43178dca0144186864b07620c5a6bdc52f095d1c0626a870090e70e5c6bd45b3808211441cb8c5316e609fa0fcc0430b7e055c1cb8daf0b6607fc0fc88729b5f0e5c02185bf02ae21445908daf18a537761b081cb030937664618ce29b6b1b6c27e897b09aa0ac434987010c1617aa68bc1571a2d35de02c830d0c9602cc3bd4a958db60ac454a4d718db636d25c0c0af170107de2e08157008235dc6b888dd121607dc0ff8baf123e453a0fbc1570082223c0fb8d709bab485c35d821e9ba3009c0944ceb808233aa6e7c0b305990c5e379830d062e0912044c5310111336e0298cda9b9b203438946fb8e861bea076c013003203b2222c445022d3726055862b0b7a23026e2c80d0e1d370628a877c9b7f4794254491d808a459c8aa84a7123a17223f6c4f70fda1cca6dec6db24ad36d6325830d00f61bcc1658411055e2b626a9c74d1aa536be90881fb03492aee0218dae8b67010c2df85b3229d1e5e3c2877f06c21ef41a38abb0f2d2b362de8acd23690c5e1e083170529067e124824d033d36ce314851515bd36be05584ef197d2316462857c9b5716f44ed4c638e96318a6c2cd85042e1e84333820c9b0b0bac6c2431b863629d246dc6db11b536a62c88cf49b4b1d2c3e3877e99eb465449a834919ea1f8264fc74b193d299e53387a099030e6c6404da18806229a3dcc7570f7132363708c8c9b3b16f406b4d9b917e26026bbc0411aee480a6cac8190fb9364e315917c9b2323ac4b040ed8a120bbc0768c489b1f1a541434cd38e961f1c6694d8d8ea21b4266fccdf05992cd659a87e29b1303bc8da491d852e24726c2c5090e2535fe17582170f4214243f587129af731244c88361052e46ac1a34d778b8235da6bcc3eb079135de33c91d3111e07e42be4d718b820e6c4288b21242246540d281fb121535b617585090e2135960ac90409ac300f40538d5f88a246ea67ec80d19fa322a6abd1552375355626984bc9aa720343c24d4f8cf22e926a5c39923753526201862d13b5351e1798a749a8718a44b08cdd0af935061728a629a7f0e4441589da9a77190c0874d3985d6298269bc0ab014e3f8a69ac6c10c8934ce333870c9a63088c1034c5380820e5c629419b8696066c1034cd38dc6334a697d21b0b952e0e009801905ca2e0a44dc4830d82122c20a889a9a5b199c17487129a570b941394d298c5232260548c889a4f18ac86d4d238872) (ReplayFast.packedGroup 6 0x95407985ad0382013c6d687f50072108c07985ad037a2414253805d093a1b1c36584d900ba04b43248491092a2b2c15e87070536387a0dec25504a204b40af81c1002a070c65486b90d8247fc8a591c505e60a6c91c88cd0d3a191c74e88d481e71fd402e849d0d8e1b2c436890523fe452c0de82f109b2095c1288a1101e62eaa178c89b1b5906f644d8dad0d8e127435c84a50bce21b448291ff22960bcc3fa8079113600e402e8dfb025a057c12b825104a61b2c05388df037a136417f82f1025e007462e848d024226ec0f089d291bf0a5c3fa805d093a1b1c36584d915391fd621184a5093a04b40af86490d8e0944365825511be1d7447d87f5038619c42d68d5d10da24148ff914b05e613645d948fb825a057c324825104aa23ec6a88d5d009e31f444d48fb804e0954128812d02be01240e085ad0c9204a475f8da691bf04b40af86c70d72094412a85e71d7a35a23fac12d02be094412a87f50b5a07040248d628feb00fc096864902be12a448291ff0fea005400780491aba452c1798e9d059d1fd646f80270fe9237e09686491aba0dac8f58d6a913704b40af825104aa013c059889b071a06fa211c4a5093a04b40af86490d8e1ae412882550aea179c63581c1071a01242118df51ab2384c2de8a0700f1108e12a8251025a057c363849d0d7212942ba85e70382013c0188c6b071a19240aa88df11f616f46e18e4b014e35bc2428ca522aa144428b851d22963a9475c82f308463dfa6b7c25704a6007c0108d9707f638a247dc8df02aa0954128812d02be1b1c24e86b9094a15d42f381c1009e00c400a8c6b071a19242548901120a473c49d91ff1b321d6c209923910060bcc13f8e4a91bf0954128812d02be1b1c24e86b9094a15d42f381c100920054635838d0c9235746b785bd11be240448291cf23fe035c8a592451ae51296096815f04a209543c483bd0eae070c338835f0b5a104c2528901239e23ec6ac8ebb01ae35ca47dc251025a38c411888fb15960dfc75648fb84a204b47188255077a070c2d6815f0eae0d7c20984a51202473c38188fb116610844828eab009e003c018801504620d846cc8d9f1b8e393c6be812100e6281e5658a069c9f371c12b825307f603946f982d11cc5371e12b8253003e00846be83fb1be5366612b825302aa035c6e38b79003e00846cc83fb1c551c0e09686491bea38fc06b8e4e894b1ae4360812d04a238c40af83bd0eae0d7c209864504aa070c2d68eab009e00c432484a510da14447bf87029f7f011422885c89f370bac0724f858a22364a7bec51b1b25150618a85409ddb00f427f4eaf8daa4722753cbe3183e03ec5b64dc39b8616f46d84e9d869a2a2a74dc29b04f9398e14d82649767095c1288a01189a03cc5c748cf81e603dc5d948cd9596389a3fac25704aa1fd244dc04f04ae09440b48ea702291fd604988cf0b0104b60968e548e0f095c12889e501ea2d72381ceaf1c75160612b82550e0d04b644d812d0e063bb4654858124811c0e096889b02c2094412982551d3a04b444d816104a2094c12a870300aa226c1a084910906208c1e447039d36070a096c89b02c20d042488251091612542418255021e10543ac889f0bbe23347318f7d1dda0f240df80150da204b436a87f5063a0b2c0688a8b07c21c0a7bec89b1ea31d649204e63913605841a0849104ae09442418255009219c41e482b11cc5233644d81610682124412b82510906095402786311199221e36382570d96095444384d89ddb226c0b08341092209442418255001e32a40df85df07913b0691981009d5b3b047564a07853637ca44dca0706821b5c930889a99df055c59092030c362374677810e940f281c24e83410d8e1ae412882550bce070c0ac8eec9e970a6c13d4f438146396a776c6c70d721244128848304aa179c1e4805503813b0e6fd862b1ce9281e761834102b239b450386e70682495c44d4ec38682056476140ef81de0d22761c6c70d8216ac1298255030200bc63b4ec18da6389a44dc6b911353afe12b82550126025414b84c500f13af602481c09d7735bc2ef8d689a771ae43608d3a9d57094412a8eaa9d6316fc2e28eb098f3016463c4eb7854e1b6c1474c798dce31e275ac4eb09093ace1cb83a31cc93abe28b8da69d570ef40df4ea38d721b042418ea3021d3aa61cb8e649d4f0bcc3e04ea39142190a383c04901291c0e40687070e053a8628d85171cfa46247364e9f812a233c0494e9d83823a6e2bf81809d331b4c7414e97829a37ea443c2b101251eb612b8251110d1cb635c8483082648e48e4875b0fee0d7c39687ac99c305346704e0f829a054c0aa8dd7083a3792211c48b0906235470787f10846490c20a4e958d961b048cc4e93882635ca701c1511c051cae08784130e561d343ac8c768e573dfc35c86cb09061b443fa872b07b61b8c2a447ad8f5a0f6a381c6c709221b2c38149af80de26ba675c033007a357217fc25704a20bfa55bc6e3243d1c0e36c86d709b21c0a3d1c74f0d8e1ae43bf858b0f4617ba4f8c14f19d50bfe55b82ff13e203ec4e942ff84ae094417f4e7b8c360ff40874943a3a645fc00b814b105b20b42be48d3808e250a1b7c75111a50a8e151836f1cf609c22f5c6930bd52f465e8809a9d23185445b4e8f8d1e1a72745c6e5077639fa743c0b50239))) (q (ReplayFast.packedGroup 6 0x94c17580ea817f095c12980c7017e26da320c76507c907961fd86b904ae094424586c109061054087861b0c8e2d7c46a851105e639546fd8e8d029e100c4e58dad0c62156c719839703ca46ba2c0c30f0595150601f9202896b095c12880ad022a003c072449586fe1e12211c2fd13e50bfe36382530d82095417f817487f703cc6ed4329882a018e059806285ff16ac0ae8a8a857b1d4c3db422780c6125424182cf0fee209418e41e781e637ec6d68ce11bb5079607980450082377a089c39700824692031c06302260794368875b1ca9018e03180470579044e03180470226079c07986c70d721d6443b82270dae004c2f78b4883cb018c02381e5057b1b3c013822784ae095474f41e5a4ae0d0403180470d8e095c36082550b56009c1138af8822709540318257008e1354013809480c7095c128863101e6358c03180530ab6045408982f31bb6079428882bd1cea06241cb803704fe22fc45e917f232a3a2448583fd021e186c0ca84e6857b03cc0c48e5508263a8a0f2c6d901e607947178413243e3a8a0f2ce3b01e6374c01a86d904ae094c0f28e1907f606246c18e4b10ee02941cd8e3f0b82007c67741e58db2495c19440658dc60b4a031c1891ac639b401c825704a218c407986c70d7217bc03188bf11ba25bc03281e5057a3acc717839b1c950af612b82510c62124424180f3079e0af20f2c03900ca095c12886310922120c07983cf0fa6079415ec75b082625aa0f2c25704a218c4248848301e60f3c01c80f104a60af41fe82cf0abe0bcc13f8e2f1c96390c0a785c50f320d1c5c98b1b103a10640f28232857b124424180f3079e0af44848e64857b00e412b82550b8a242c5028aa51c5e01a413e406584ae094431880f31bda374c032914b05e648e41678dd707fa372c0a991b480cb03cc12b82510c62124424183cf05fe108c3ad841303de372c087835f1c1e379430d801718a247ca031c25704a218c4248848301e60f3c6b18039240e019417f84ab0952144408a801700c6108c0f1c75b08260d7a031c0390922095c1288253092a09540c88a2100c601ac0368a5314de065c15e920307f602ec0f18d7c85ff124424180f3079e0bfc0f784230b8a3aa4725442381e637b46e983991bad07be209841c80cb481c12b82510c62124424180f3079e108c03281ef029a383c0a984131bad108e01c825704aa2814552806b09510196903825704a218c4248848301e60f3c01c86b905fe07bc03284a70a2204543ea8195240635bc2e28dda85ff03cc63d8eb11bc907be0798dcb0b8a384a032c03904ae0944129825500ca26b451a8a4700c6078c90140658072095c128825300ca01ac90189b703c6273a0f3c6b904ae094436581150a82044a096c5bf153d03ce079812d1ac503ce07984c5004e1602096c12d0c92079c01c803705fe38da0f3c12d0c9207bc0f38e3286531b4c72341ef80ba03cc09686490922095c24a825500ca018c03381ef1355079e0f38dfa85ff094412a812d02be015c0df83290d721b0436c91c90c8a226c08741ef95960af20f3c1e705fe387a0f3c05d01e604b4324849104a6125412a825905360af40f38195084601ac51981ef14e1108e0ca825704a626d40f789ea83cf03cc14d8495025a1924248805d04b20af425a86b904ae094412986c10c8201ac4da89c7240607940f389e3084627aa320c12d0d72094412986c104aa28cc51f920303ca079c5328a710847104c32380b7084512d6128825304aa12d40358a3303c228fa25ac25704a2094c4da81e1138d108e096815f0d8e1ae41288255116a22fc13e827b071a0bcc16582d104ca0d841188a1b18d503ce07980af00563e6a079c495025a1924248842300ba2b2c15e80f304ae094412984b501e200cc4d886410e06362c71b87071c46048414d8073136a271c27581e109091c0e320812d096a03c44d8842300662b2c0af8649092209442458495090609541948057037e0e3438188f11b0636040aa829b00422a3a3d6ceb500e51c0e25a84230242007c1288255025a057c02b81bf071a07042d683290c8203c44d88033159619243fa84431c7e055442884ff239e186c3d6870288870a6c22147f584aa0944096815f00ae07042d683291c4e055427f861b0c5a043c2098e2a8887110c13e4641884612d4019812d159603cc0af864904a209546fa8e011afa371c6f9805702420a6c0df8073071a190469044b581e61fd470084b51b3d1fd607987f5096a39b23fac12d1596108c079815f0c92094412a8db1136235d46d38da30652015c00f8037053636e40df8e5b071a34823d6c413021d12d602b812d02be02cc25a801a894b029c72d4423884612940128d628847108c0798e6c884703cc3fa812d02be094412a832900ae07042d68423002212d44d8893712fe04b43248d591ad233ac0aa84ff0c3618b4749810e896b00441288255025a057c02b81bf03820ca43d684b50ab634ec44dc3530da1108e211812d02be015c00d80b3013e04bc12a8251038216b419486491ab235a46ae8d671aa205543158eec8feb007417f84a50e0e108c6a680231ab51c1e6c580231c4512960578f9a884713542c042ff959604b2079c255094a1b1c35c8251025a057c079838d18d6286c178cacb03870dfc63a41bd9596387a079c12d0c9238cc096815f04a2) (q (ReplayFast.packedGroup 6 0x30fa038c29700e1031690188dd1215030628b85f2817f005404a40bd8a2a228a05dc20d0e1d018e05f86cb0d82030406280bb003a018c05e850e80c702fc28480b70182031405d801d000a018c30d810f07fa0fec6c38023037a007c70f8e551ac60b941398acf05960d8471982f3022503166fd80c5017e028c2848d86818b137c73a40c187f6095c1288041007638cc3188dac817702ec2888063017e1b2c3608dfb0182143c73a8e951d8618bc25a8e791d1a36b43ac8ea0818302ec2888a4100c502ee36086cb017e02ec2878707091a241406080c51cf20fec0638dad0ab62c8c73640c79bf6031c1fd40c581821b0436580bf0176143c1fd8dfb018a36b4063c07705e602dc42540c58d821b2c05f80bb0a1e1c1c246890507f6156c73682d710463a22060c6c10d9602fc05d850f0e0e123448280630c36043c1fd848b090603042ad8e6d0e2a2c8c2d68e790d3a0ca2060cdad1c3e1b0436580bf0176143c383848d120a0f947bc800d1166361c031861b07f637ec064822301fe03040908d63004e031473c862d1d1a031c1b082ff101a1caa063c3fb04ae095413282971646026c26a8e6c818b018c30d80d11d3102ee05d8c5b1ce902ee05f84f910660fec4618dfa80c7018c6c380bf0a12018c6c3802b017e3a5403180bb1b0d02f674a80bb815e0392031c0bb1cf202fc1fd80f30922095c12882530d961b0424180b90a1e37ec031801d004606f400f8e1f1caa358c0ae88d3159e36b471983c704460e5c57380bd139d018e05d8e7900c639b436086cb017e02e428780b707f637ec2ad8dad044600ec051870709f2121406491f919ce032c0ae897f1ac5018e05d8e790d821b2c05f80b90a1e37ec051870704ae09440628063016e26f416583fd05e6079c32486310a2238cc56588411f7e387c14d8d6280c7122c24189bd07fa105403181e6818b02fc24e80f30e1605741728e1f0da63a0c2d2874f0f461b42061c75d0b4a125205dc0bf07f61b2c3608151018602e428780c50ab639b402185bf1bf6028c27f80c3018e02ea062c0bf0d821b2c06180b90a1e031405d80b70e1615d435c864501ce0ff417288d501d631dc0ad872c81d710143a58c07044d039e1fd8dad1bf6088c05f84f901760b4406181510196358c05081e7004606f470f8e55159e2ffc1cb8e32818b02ec06180c5018f008c1728e1e818b043c1fe81e681771b0436580bf018602e428780c70176006427680c5021d02ee06386c10d9602fc06180b90a1e0fec0a8857501e61b1c35c825704a20954073855b1cda17a402185bf01d6070c6b180bb09ee045408c819500a20bcc24684851c6624148aa8fbf10da452c036819081770fec2df815104ae094c28884e910ae2d0405d8a2683870fec36086cb017e030c05c850f0ab639b42df80f30d7215d436385e902a2095c12a8047108202540498511098a221c14b88571c6631a403c40eb8046007c70f81cf1ac5039e06380c307f605446d6803b01ce008c0de801f1c3e39546b18acf1c660e5c62040c587fa0312063c011003a030c6fd80a3018e039e0f383fd0599031e0078011003a1b0436580bf018602e428783fb02a2095c128855b022a39b4288885c8187031c36080c30aea1ae432140c78186361c05f810f07fa00ac06280191d2a0392062c5750d8e094c3608255151606041b085910b5610a41bf8e548187316c6c340bf87f6095c12980c31bf603146d680bf1b0e02c465380e709e6186c00e80ea817f030c05f861b07c502fe1fd8dfb018a36b411180f30922094424180c71caa070c011801f1c3e358c5678e33078e0e5c05f8b90838703146d680c31bf60fec05b8b5f01d714443b240c7818a03ac0de81e707fa056c56581c315310316061870701d60fec05a855b16be2a3454d8e6d0a22186c56f8e788187030c0758413021e030c07586b90d82190c17889b8818703ac06280631b5a0b440638d8707f639540a786b904ae09443658dfb0446030c4ea80cb1ac60b040878bb505860afc7618b7b1cf2233c0ae897f0a850b0672a8dfb07f603ac06280631b5a095c1118251018627540638d8704a62bb405e8cd9122a0b440a780cb1ac639d405286b90d82186c32184e102ba145c07b8e6d16f60b044bf40c387f603ac06280631b5a37ec111803b1cea031c6c380a51caa053c35c825704a21b041728e1f004612148fc80c9018603fc26e851b0a2e276473e8e6d0c8623c636f887681930fec01d88510a960322062c0c71b0e031407583fb00c636b41118dfa8ecb33840c1807684030d8407740c5818a1d92064c223040239ec10140c584ae094412980c515da03044ea40c584ae094412980c9018a26ca46fc6e90efd233601481ce916b18bc670489b8b7e13fa3fac0b51805079636b87ba81d703ac0f286b90d82031c6c381bd0fea0f8c5af861b0c8a1444324cdfb014606f41fd814d04ae09440f386310ab639b432487150b5a109c56585a518e91fd66fd80a307f6053474686b904ae09443608e750c8e18bc08781e70c6238cc020848d07ca245491084e709ca081428880c902320afc4f747d58b8213fa3b2c25704a2094c5ba8ae1018627220dec02303791c1e74b83fa8e07009c0c040eb87fa079456580eb03860f42324c3fb0082010c71b42038076088c10140eb821e1ae469a40c784ae) (ReplayFast.packedGroup 6 0x5ac4dc49d780ae32424a4c1550c5632221bcc37306f2044a0bac37f1c921694068817513ae19a44a4464985fa1922532cb3512151f560a887d494a71d542c74a51816200b44c880ed14a21952527c4110225291e1c491ac94830c5405982cb1166045a50ec039003e480a13ec39904f9283e2e283a306d526be0ea80be9227045458b8116907f16f48f94681804220fa05fc011017d0636227818c80d30c8403489128a77155c32b853a88d319fc3408c20889311a4226844917c9111e22389af141d111e03680691571038641b8447143a0382229c4530f7d28d60b080550eba0ee451a835a87631d341d844838bca1b8c3aa8483150d28fe0a88db2946b0a5420e48418daa210217dc7b70f66116c17d42959cfe0a54625888688130ddc20447eb816a0bb2396c74f0fd61cb22f1c6cf0f0517563a587c70f6e17542f181909467149427945eb898217ac25f448380ae32441d08161039e19746bd8089158218cc241467183aa19c2293c3671069110e010844289f714e429341b980ae1b9c0dc84fa944f015c8fb410b8ad2042a510c37f046128462de8578941716b44b9491786fe31523cec79d06491db60ab85bd129a12ac5c2876d122d281e1bd835d04aa0d6a502c61b10790bbe345864680c7056c031421192ba142417786550a6e084438842a387520a8a2fec5fd13e924f6361927082231a4449e864505aa02d4088866509e527d60548b10910b0e6c0a985c1110a453a49ec691127926ee3ad89ba93e708842d681c8835302d40d449ef8eae39340258a3b0dca0eec745835f110e0a524f5c013001e278e37185db0b1e1cbe2c584c319221a343318c1d032110c621883dc824f049c39742f181620bc2248c42d0921277e34685630321276630a839e93ab0ccc24784810489274e0a88484939f053c90891951bb9211636b8844849b1b7412649c98a2e29124ddc41307170d741c5835e8e7f0b5c39f890a936f167c4e844df814e088c2df86008217042c541438b87d223544de8bbd00c10d3e1f483c908fa0e2a1a6c34d069e22e219bc15f076e10341ab428b805e0b841388273066e044a039c07304f50a26144828b09bd26d637389f493670b945ea82cd059609cc5bf8333110d0efe60083bf08c638e24d8c1d50b1e15cc08286910d45218e0248862935b02dc1764437886e06124d5c489091e0e2a4c9c057097d25f61818112929f253c0c0407381ee01ca4b6cf871fb125ae2618c91037924de4eb8d0e92130554051801f10a1217634e84b50b191dee16b85c5120224ec668471f82a22172301c357032a0b32290c3b9127d0cf619e842587d6044a126c8250e69033e126865b019d0c9e0258326853b1094036829c831b1a2407d871f031906b60d680fb089e1dea230c5530e3a06b490c85208897103c3fe846106bd08d622586870469074603583d90c060742483c68d0a8d1b1e20a8457059519ee28d80a9179117c623282c489730e6441a44b790221b1a23cc45504a511d6219811288e717c425c867a80c7018c1b741d388e611d423c84b703a523ee20a845712ed23ce3a785a510f5048e215812291b7092c330896d034d14ee2fd836c8997241c265422589b214ec11242438d22090a095c6870255233e0c882ff0bc20892460c66b0ad715ac0c848b38ada039a33dc5610cf5223e36887e7041d221e2168457022521d636d8d8c90af055c0aa906490970c3c16786e1161a11540f344df88ba137a420c7430e6520ce2de88748f8b055427f47b581462e6a3d1c0b3046e04441678b390829122e24a8c8f0bba015c24585310a5a162450584828f172afc48547858a3a0bf476045658c2a15940c8477b959208d23b2cf031e3a0d9c79d4731a03616f480e472d8afe1e12395c5bf20591c1e3698ff28a4f149c0c846f5853600847df46a38d46090a366c63709e91b2e889862b20e51b1e3a1870c8d83135432946b982ae0d22355c7490e1d1a5e35b8ce28ce719cc389467b865e04d233ac68d04491566373855919221a340c840d3803200440ea817f01a610ec7334649807a22341118f828c77015c57d41cf8db20e842ee81cf0a8918c634886970d39181e020814f072e09fc90981a4857b0f142f286e30ab213ec02c829513ea1be415e87310f6917a628d8e1d09cd16ae1e3812e8ae705640ea81c0855b0aa415681128ab71d4c64945458b162c142c74529809a009446682b702ce2a9c283c4d5009a025a276c48707e219ba274c1570152145c04344e1a3ce17221bec42d0225018e031837c89bf018c68044dd80c6378225ac0630c0d126e0318aa0892b018c703416b80c605aa15cc063057112460318ac68917018c710448380c6328a214c0631cbd077e03181de880b018c46d43fb80c6341a1e3c06317050ca60318b80864f018c46042ff80c614a2178c0630a890bb6031899285a3018c28342c780c625f2161c06311e50b0603182ec857f018c193428580c619ea132c0631889095e0318c6684ab018c551424580c60912129c06315b109460318ba8844f018c37a420d80c61dea0f3c063149d01860318060839f018c3c541c380c618ea0dec0630509065603187c48323018c366411380c6126a087c88f13be2232079c3bd0ce903ae05a8ac281cf037c64d40e58152145c065c03f0d562912064c145058e15ca063c15f077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230214ec667156503ce0af80f285031b6c597426b8dc20c62132c04d0ba1093e325826a8497010417a423b82a632d20cdc007033508d60a98bfe845f053c43941ed82ae2b320e9c14f18a506f61818a5c835b459c01c81ad10d906c600b8019161a0c3c2c08291113a11e416741ada2aa2ebc0d1806f11c903f602f80fc834f005c0098404833b0cd453d831c8327195c45284c6831b1b7c4a341458d261a5439d4133826602520a1c6930d2a1cca074c50b01d104d602284e082670644306814502860cec132412b8b4e01a2093c39907461cc2091c59100d103de30d917881eb054c0ab907e81cf1b4c89f40df8386227a06ccd2f092d033e369912080db119422b87f680d301a43a6880d0dd21dfa034cd5311be10d43a6880d0efe0fd43b087d30e1a36943e581330246063406786d1035e47ac36d86ed069a01a43fd87f703a2064c54e82810322037c220854d01ce08bc2f78575031607b403680f70cb6036412781270b2e24a449788ab14b20bdc5e68ccb046a03d451441278d4217ec5d88cff035a319206cc65b0496036421581a707ae049c4c786a10bf622ac5008b8f1886313206cc8390856069c4cb899b14b2036417b8321065627e207bc12b034e263c4cb88ab14b20bdc0e9406d853a0c8c59989c516962c540ce8b1e80d31d348f5880d1b4a039c03483b10d2a33f2034c0e70e9a20343bf8d5307ea237c21a870d0f96369409981230d7e037c36886db23d60d3437681af031a033c3b087d310521a2c3f881ed0a9a179c2f785750b06062c0368135049e04ac32d80f7036206f42cb8933125e29b452c82f7145231fc0348ad6837b17fc2fd8abc81ef046407b412b99f6349465c8a25033a31c207bc24b0ec2196c095832d037a258c49885970bf6319407b8a1682572f3467f8a2918fe351422780f50bf620dc0954135831619840d3898f132a265c455859914b204d417b81d30b2e1a842fd8a1518c2310c5d641d39a122f0465b823b144504d622c80f185be044a036c18b0ec20ce40d88459185e044c078831f026a2cec5a58b4d1662270c59f8a3d0d0a17ec036865903a504d63a0895912c6256c92684b3125604d4552837d049d04d64df844702690df65a88b1f089a1a1438c87aa86731d8408c829d0646093c4e28b4b01ee2c52191c6c9154a1a7c59f8b37162606b4578429d931e265c4558a5905ee2cec58e8af7138608ee07a823481cf2034386874d1b4a04cc8f580e70a021ad467e887b0c85039e3a6880d0efe237c38687cb1b4a04cc0c880e70c7a4662073c80d0e1a1d343bf87cb1b4a04cc6a983f511be064416f837c81bf15b419c80e701be05140c881130a1e08ec13bc0471d0d03de38e80f708e63f0c1c4829b1f6d093e67b8cb318da287c0ce8d1c83a31fec34787f6837b154c3a0418d8dde495a099c74d23d61efa091c56313be06f41d840cf8e9a20343bf87cb1b4a1c346a988df086a0fd43b087d302661b440d791eb0db61bb41a687bf049e1fdc1d886bf03da20a4345854d0ada17bc0c5818d03621164089831f03a2048c6138c3b182a2ff45838a77106e17ec1ec8c1f0d0a033a091caa502462c0a0e8c995132e0c8c52c8741182229cc4f681d117f1093e3e98193153a1a540c885ef0a9a15b40c581ed031b063434f824f12b624ac3648c1f0d0e2db2127c24f0d0e279c2358c1a849f2da43e88b54831b06345808c0913ce306c60b8c1f0cc217ec1a8418d849e063461b8be3035a2db2127cb6317be06b4612418d831a2a9424c898f0bf622ac5ae8bdb18862792099c74d101a1dfc09986ed0da104ce3a6880d0efe1f2c6d2870d1ce21efc09985010322092631e8f7e82671d344068d530efe0fd46d28c0b1ce20d3438688df0ec21f4c3cb82770a9a15b40998a9d031a092460c8b65181a308c618868705390926124867f0d062d82124c2491572307c61b8c1517c63a9c24f846084932fcc5b18bdf182e2a84612418d8492093c4e3413384ee153473887970e9a20346a9877f07ea3694605834d0e1a237c3b087d30fee1afc0f68449026611a40c689251072103c3c88aff17de2a9c5f9440f91b630a2099cc19186630346118c31185a04cc342829d8bf6126213bce710dfe1e5c14e880d0e1a36943df874d1aa61dfc1fa8c0b069a1b643e588df0ec21f4c0c886770d1e1fdc0f686bf0892063428780b90582037c2078119134230645b28be1185a2f9c13b81ac934324941a28b090f222bfa492cc3b0f222ff214ece71101a1c346d287bf0e9a354c3bf83f511be0ec46458cfd08b61ad414e47bf8e9a2a8a3cbc80d0e1a1d340c987f707622a6c4928a96869b0d3445c845507911afe22b806084ef0e6c0a78796833b0cbc13b418d8d7e308c5f98b63033a063235fc8db0f7e26844d3892b0d7e2a946188bfd16da3a9c60f819d0469236e6198c3b184230e458485f51072154c46d418d98522d8c5ef818d182d2ae62fa8498954f17ec46d4aa58cb21b2224cc8390cb2126449586c895471ac43328cfc954306740d64a9d88ca018214ec2c10a1d09de1eb827705392a6e1d88665249120a6332868b03210df61d88c8b10520df246fc74d0da22034387874d11bd1ba637486d08c6f1a3431b852303212a6637185db09752a360b183bd01e6177c10581e58eba0792545c68b0bde1aec3234a8383de) (ReplayFast.packedGroup 6 0x9520f2c69d084e10740f2868f041620944a2443f8d3a109c54683bd1c62189c21f445f87761bcc20e410585d20b22066c049004e0cac0ea8769039a117c049834f079204140bf848f019a06aa348c6910655173e75b86bf16e104fe0b185cf0386161c0ea813e88f320e41bf802708f112fe01e8d5e83431d3c0b080570e5e068217fc2ff097d046e153811a91d70b9466f80111881095650d825507a1239e50d83d108aa0f3c1f583ed10b1237e3aa88288d4f454c28a86a691b70f1454a4793864221043de8792919f02cc7cf4295852a0d6a415c82b09fd16262ee81610b110bfe2e682fe91830e5c45548b38d320a1a455c04523ce4712322c6b50c8a323a351c6a303811ea634c87a8914b1b841d247b1808a170400b801922ce2ebc8aa84ab0a22043a335c2e51b9d18c601f8b0a887f18c44a242b98dc61d543d882b90cd50f7621f83dc839317940e4489f89120c7244ec4030691190e2928642841f1c44386843d041d0fd63ae816307e9221e0b091cc8c13183c304842690ff088c1cb82348cd71b8c3aa8a530f62005c4b546658cca19ac2c448798eba058c1c5487390322992438c81908062992278c4cd016a143c27882d1029121ae0168e6889032bac0c341499226052448d848111f918de5af863707c521a6877881921d1212e36c8876908b1b643a3886a8bb302d451941c38eb206440e185d90b1d20e60ea8174906f19742ee86cf06850fd6373858b07ea163a3d3c6d919221e9c26048298dca2cac2ed83f50b151fb62df883c8fd7100c11a47a98f522ee21f9c18707e606023f2c68f10811f461af842d06b5143e31c850e8a0b141428081908f7f0e8c3df888c8f970e8c1c487bf91d61e622b5c3a3088114be2978023003e3bf2297cf5500423b221f9c3f310f101d601980748893264c1a185e10ad5077e29786d914ea21043a187bf03be17c48c487e508921c3400a85010a0a23243d3c4d10321077e297884103be35ec3d3918883bf1b6429788410e861efc00a84f709e646240ef879b06411efe29781430d1e35ec00a84f68f5f1b7423347ab8f920aec19247978daa1cda226c0a1024211323c8c37f1c9108e605a87f501d614dc3328663047219123c2c3991a091dfe5bc8b568e83058c3f547338b7a2012120d0d10c524322030c305062201844438dce8277044c12b8047016604ec12047319eee3d3c3178f6c8e3b0c0c20381128c2318442134719805e281a1fac05907e91c0e0ea87028df700ec36446f38afe3894921820a8ddf101c05986ed94ba044a374c0b710b91b2605492028d43396c4c4469f8f5e2eec261469582a2021a344c51701091a1e0ab85bd153d1a162d68a048d070bf466b8f81021919de2df81a4840705341014667804a39a226cc4d906b511d622b84748cc7013c08e466187e2221a324c5090fe9046605b80eb0fea14dc2af8315152e0b2c45981188bff0ab44a94595881a0c8c08945878632044c1b883ab152513d6647859509e90b0e161814b0032411c2c3909f0bfe1b5436b8045214a42a42de8a9f0d5247fc33085bd002e0064288851d09ee3ebc30d810f229e40148e9815f0c92424a330c4ab240e1924325c15b212519261cc88ca8c8714d40c845ff8db6421a2c3c15d214516162a9807b0a220ff439f42c385861b648518019002e1b442c3858509ee323c27a84c10a5a13442cac50503210b0e82384db0032165485382c30db2495c855862d0bfe14442988faf01c642a46c690930806394417982fd041a421a2ffc6d9002e09422ddcd8d212516562ca86d90bfe190c26d814b05861dc432490ab2392336c8498faf02b240142e0803b044616ec8f185828c9318b437892231b29190e2ff85950db2052c8549261215618b4321877110b5190e20186198f72424a2ffc7750b2b1b640ac815b200a424c2ca90ab080618b435c88dd0d4a474c698914f1f5e16b404445958296498466d90a91f5e0e6c01d82230b2a0f5a2fec159200917be288810d814e00ec08645e98042008c76345d19f4202ac7e045ab8ba201042d545d18ba23e3401b8ecc8ba300f401d85d08bcf010401e8f928bab0fdc62745d180663b9a2d5c03b006a3b4a2cac5950b05166611188848b2f165448545838b820e6c0d2458185e608322b9d15513a515be0108eea8587005c00c82c28adb0e3452642c3a14a0b0c85045638c56272a2acc2f911b9154e7bf88e7152e01ea287c6330321142e371805909c328ec1dd84d9852a0d7a15cc60f0571089605682cf05ce095a10cc2f50432014c11244c7878a21a21fac663183a0fd21c1c56f09b108561c18214844b1ad411244b380a6233a245c1610915127e01e8ec08407029c10144999cb201a224bc043178911e60ae861888e7053c43f446b807a37fa221c037088511a636b85d488c3029c324445381522b6a227c51b0bf911360228784889702a42f444498d9e1fb2223c0b30de511060a68ad0886b05544ba442b82aa2ca2163c7f3058d103e3ad844a881329a442541cf82c2073a1fac0590ab10f6601e887087af055c1a343898082340a0bac15d02e90df6344845286771d2c422433982b627ba19ac15d136d0a9601482a4865b0a142d5432b809215ca191c15b1c990c8636a86fa863f0144667408f80a2023a0d8c6e103610c660ad840885ef1d544f542f58c1e)) (q (ReplayFast.packedGroup 6 0xdc3858f1e947735fc4678a330dae28ec51e81551cb6438c3c2910a947b00f47ea4a3b8146029c7a04a3382b626ea514c6d5220d28967e48f171447029c5024979814e25e250bc1592045233e46786d9142d25e601e8a06827704ec12b8cc4849314b4124470b808e25e2036c413165a48e4385806c942f28048824a07a4061e12500c15d135927ae3699108919f27ac92b8877119e47249308cdb1402005c50382f10d761acc2e987a71c2e14446608fd908c24472503c14b140e3f647b7911d004628561cc846a940f052c7e68f6721fa008c23583a31941280666d91c924c2495c5008a15142e288c0a98a06942f01343334a01942e2804511c6d31fd528060a980a7140a280445f8d4b1e72287e05b897e942f3f347b380a705fa02dc4bf8f1b05360484502849f029a144480e805704a1280601e8a00942b1b4c87d4a07814e3c8c502c29b0d02366a500d20313f3008c7b749eda346211a4f5d25710ee27ac0ef86d3228127ae92b88cf8da644ba408c0490ccd0b2e05983150595202e05280230f0d200e17e844a8d4f02bc70d41c382c2070a1edc02b190905ae14a86db20ae0a5436b86a720da1b3c36d86d50db2200c0b583db052a1b5c83a43db8daa204483b906f0b6241c20b5c6d720ea1b640b5906b0da6418483981ed20dd05ae36c86d50dae202c20986cf0da60f6c0b5849921050f6e24c908082d7011420986cf20da05ac00c815f24720f6c179890523fe223424c8ffe82d7104c36781e3071a05ac05988cf20fa3ea44f2c5bd06d5233e36784989017104c36786d3093241ea401d04320a24134824904f13ca16f40229153120224148ca91cf127647fc40190450732055c40591b490070d0420988cf02962d641d18802919f078c1c6816b2376233a353c2950d4e1b6c82b49cf8a361f7e17e865e8d4f411c4e7829520da204402286d30daa1b5c83a907720e641c43539061073203dc00580a510fa3d3a353c6d720ea1b5483888190d9e1a9c7d282b706e61f3450d83d10f020eac1fe87ff1ff61f7c463920713151a9e02282fd0d4e113a15bc0b304aa0adc1e848118db241aa177c0c301a223cc40882ee81ef034407b88f293cf02947a749e5a0a6414482690490b62413a4f0c42701ee16324e7c9cf208d277e02280391de9273e3699073138f169403447f7815e27820bfc30f02fe29d45628bb715590f6e28a915305ae16f47fe41d182ae053c7fe406d80da1fdc0e883da937f056404640f78b5a03da23ac47513531d0c387492b82be0ee402a84d8924b17045ad484d806a1f5214ac92b052915e63a99254863718a43c34295924a071483689a920ea0a5483b86890b6202147d2831b20e10a560e289251352411c83a82950b7a41b4369907300d216442bc891f22ce1ccc18f8fa4852b16f42ba906d0012002c0ab815120c23fec14a83b91c8241dc8bc868920e22ddc7d241e780a20c34059884d167239840f3431b8a220c6a4dbc40b0bfd26a6823906b124a15d40e2906d1352390483a89a920ee26dc8308157137d271601980a913871e1c29484fe937f41dc02c8d770da23e940c2907108960bcc14089771dee14bc64449b79aee3e9405489b706af057c1ab49b7a0ea15d47fd8db50b82054477b8b5b004200d427749a99b5e23f24d3c52916b526860a886290cf50d5e02c841b0772148473f830b0e3a044c1bb8356915b1c54456878693371d142a149978776078a14ac15f0eb601541dc82951029111e4c98446932b1a7c39a499380aa0c340598c011672079a4c7c0af12eb009400d46358c6a22ba4b5c511098a1e4a224c4fb08911c06158870092c706cc47e495b80423bda0c2c18516190bfe0c884cd05fd226e021889a92b30a5c5c4494b82d6078a499c0b319090d7e3ab82fb06bd24be057897e838b0714495d04712530b4c47e48b38b5a1eda271cc9509c522a601591808f6f0ef43db46f38576024a21fc5df087d19362ef86268b63145404244b39ce222a419043518de609f20e2d06d038a411c82b89250aea0b5483b862920ea24a4830835120d6021434480830a2a3e941fe855f20e10d4683a892920c20e640ab83510a7a3e94054803d10fa3d3c0118e0d0887097441a4351a0ea24a4830839902ae41dc31490711032350c2d685b90b6217044b98ffb1dee174c1a189d7128e0a6c0108c891166131461a8fa508861bdc2598d3d0c9a0d42494c6d31b1a41ca492d06f208e1b4c1d2907292371d740d74143908229d41a181430be1244e53a8bbb158914f629e8de888cf119c08e490ba29647143dec2f3052e2b1419288170f7a1e5242ac5dd034120e642a88ba8d4f1a9c30d88388983015c046416b882605ac1ae42ff80a60bfc26048fd8da641ca0f6c5750e9a01a424c859107fa07b241cc5ad0d391ea62d681cc8e5f015c2ee865d02c21cba0e2d25703891bce14b8e708d7f1d0c35f46ef807a1b2235fc7ef0fd2474456241c5a0e61b4c8234185861e05fe56287a914e9034e00880af03aa034c0bf818512960b220dfc1bf170e0712330c591139d0aae37289a9048e08c407982ab0cc10e161c2890089c31d5c27045c78562135473845298a222bf219bce711d220c92145c37b066e0a2a15bc061059d095615f840d0ddd04d628e82fd0269041e01482b709fa14a42e38507020e0cfa105c02f06f6) (q (ReplayFast.packedGroup 6 0x6bc115c2eb042e25dc53d86bf0fd21aac18e412582aa029c01e88510a96396c46e80b91426440c315821707fa338410282070456438c59086b9236a10ac2fa83650cb6172c49c86c50249233e1c691ba8ff723a40f14637a1ee44ec4fb913889a71d3424c41fd83fa441414cc17d154507f603684d302aa07f47b68f6b1e7e1bbc01e88dd091a24547be8f710ff6210c53f8f731eca27dc7ba41fd83fa0bc47ea41fd82aa01b4269803d18e6123446e891503fa0a647be87410ff618ac0aa848d0db21b4421a8ce3101613e402b85110c6e21043a18c9c8ff701a42c8842a8533055463988dd0e82439414c87c18da6444a14cc74d093201941fe91b5222907f601e91030856164403489ea81c30e646a5827d236a23bc3cc829901c107ae30d81fd03ea07ac3fe87fb17da0f7457444d38156029c57a42d192761e4a04ac397088101b603680950eb21f044d6406d812a01b48514095812a01b4500906e858700dc74d406d9afe01b20ffd06b03be41c207ed06303be419a036c06d01fa411a0fcc5bf072e2a7c68286a923fe481c5cb41198232013c269406d85a203f4036906102ae233a036c2d103120d040ff80b501fa07e41619075168633242de83a300d90b460ff80fd1ae241aa0ffc1ff02ae052c07e81f883ff0b440ff80fd119f2a840c4907491830e5c23541ff85a2055c0ff80fd1f4a41ac7a78ffb03be008c1cb846b20e10b4607e8a3320c107fe07e81ff02ae0b42178c6d302fa3f72168cfa520d63d3c01e80a103be008c9019071117e28146a58ef70d8241d20ffc18b01fa07fa161c18b03ff33240fcc9bb20c103f604a80fd02aa233c05a82f105a207fc00082c3121607e480283970b7e3bf45ab81ad0d521adc48f8cba83f307e44378511200a07742df895911810b0e00e909f19b60b0c8c0490b81fa02d41ed82f089a714dc52087f485e307fc48580fd016a233c04a804502aa2a9c1cb85bf09a634120ffc90b01fa02d446781ff05e12976587811304ae2972485c90b01f9156e1fe855a81fb03f44678ab305e302541784ab382a62a82553c0b7154b40143b4852e954302dc022860793821e12178c189215103f6467809515423ebc84f80a7007a077c17890a505fa2a9455390050446335c30388bf009a0be407e8efc954f007402b81591cd12a9617e80a708e6174c8024aa1919e02547d7909f1eaa2a8400e852f009a181c8028159025d181e0ef90a505fa088c34186070a22170412886e321512a8604a8faf03be42940a9846b073233cc8544a9d9f62077c7db4a9b8146029c79e49c1a3a6481c2de89c0921702546b8909e919f0254849875b0f8226ea42cc22106551f0616186d08e831d6c0d740959afe0252366c3a30b8a22aa168c0b10d9a13cc27b863d05a11b3605885350c860b4436645778e8e1522240c6b711ca096c1eb435982aa16442bb848083f32c64437417795122a6a04ac177012a28047b7406d8eb648e403682f30f822d7a04ac095121605dc1ac8155016a01140fc801d0a5e32143858f47072e16fc5d284d3953e19e48e986b7197507e60fc835994663d920ffc155008a07fc50341f9816a01140fc88cf03ff055402284d30b7a0e643c286b70696474c0ff857c83f3055450388ce82ef05dc051890b012a07e455280450146008c0fc8a9d140e2a82188c18922390c16262885883f3008c05a80450eb61d044dd84132472052c17983050622480c45f914b071a0d641bc8aa282ef242c04a80a302aa01140118e5b117e02d424684d3154e16cc36981f91a0a2d5c1c685ad016a0624893902d00d2013c642815902ed2a9e05a875b082648e417983050622452c1c6835906f21b4c0c49126945f3abc88c497982b61c2a485ca33012a0114552890b1f8e3cfc01180a3140e3f7c0718a64921728cc552890b1eca25e47b7863f135a3dfc0b0851123de3d1c3418f7092f328cc552890b1eca02dc04a804512f214bc3b48f470b7e088c517497992f2233a552c14b02a605544d690e69217008c519809512162a744bc8aa183122a82551c6d322352a86500911c953b439c61e89ac9217029c0118c95016e0114269890b0ea61d3454dc6d3224d242e0538023192a02dc0228c7309a616cc54f85ad1a0a0e340fc8189004640b40e68f29053647ac54d48cf83123dd22d9c18921d915ae2e2856a838f0ef40e380f28b570e6448544d38b7a2d5a1f1c5bd0f8902566bf83e31ae20252124c037007a3b5204ac09507c6032612480c8812b09d41f1809509a6174c2d544d387c628cc04a88cf0a5e055436c92570ba6134c79f8fc71f22028c2d944d38ba6077c05384d31cb6237431bd12121d227fc81444d3814e174c0aa8a051dd616cc78a409587c635c41f18249012a03262828636812b233c1f18a33016e1b0c064809484cb010401e8f90812b134c132804d03be1b6492b89730c1a025404d801d052e299454dc03d014e05545498e5b21d21e148914a93814e339253bc0a3140d29ce3698f2694db1b4c7b94a658da63f721f1c3e324ae27aa52cc0371dad29360158e68947b1da481143e39afe0f8c51dc0231ed528a636b86d522610f8e5148d7f1ed6028c4678a3b147a02d438b86cf02aa1b5c1f190e30b66285a1f1d10b00da057c1f190230c3601043ea4a3d9476233c36b910b137602d40aa90e3140e) (ReplayFast.packedGroup 6 0x45545e98d4b207107860538153007a12148aa821506821d6402483350ed2047c0f0808d0386144426b8863135e0a5c19f89b11f7e09f42ef82f30f2e44ea16cc75900da0b6418c8759039e440a1f0ca89227d0786053803d090a47e428e81e0863306bc81842d9814e054c01e848522aa335c04a85ad12e647bc896413f824a103c09f831905b2001428b80a7023e4064111855b0b650b6618c8125081e04fc28b80a70a1a053480c811f842a009c3ac804903aa0cd43b4808d129e070c2d284d7135e218c08f89b1052e127c2d682f31156034c1c683e105b10c66036813f21c9078617e8df1099504fe207812500da06ec54181e3015e07840118f6d0a2e0e3454180af014e00f409f91ef1e8e3dc411182fd072507860928a83015e085418c821f082606ec207849d014e00f403681e10a2e22b40f491ef010107860f18125081e01b454180af042a0c6410f89b906fe0e3420981bb093a04fc8f7808103c2358439241e1814e00f40a690350a3a0bf40f0839283d3078457781e91731156e2e283a30f3d144e8f791108a1b145c053803d1159132e053803d0a3a1c546b085ad071a30fa207c05d024a103c00e80230996013400d80af1296017403681bb156e11844218f711e8e138c10d89588997438c54180af1ed511a624489ab0cdd11862ee832a881f04943ac81af00da049410990e3037604fc209875904ea21dc8f586d71142103c30d9023220e0ede0a6867a8437146c230413f842a1d64024813e8427212c881413f83aa084c09f832a842b1d6431a4125842a3f6410a81250042086c76a422b8b7a24f4403421b84560854092806d076e008c00280011e7e2994057887d05d607b41c683970a1a086c7ef84691f2108ae10a8125004608aa260cb6f071108ae7e3822b1e7d0ede10a83b709463f521dbc215058f01b47eb4215824a008410a8f23058e0854092806d076d12b61118bf6876f008c7b780af0d8a0f7c88e8753220a443c4b683b70daa2094551833b095a0bcc39a873b028a266a256c7c7067612b43d943df804623a47b743b7a21e25b488c86830ed2409a163c12500460854873822b1edd0856092806d042a0eda121c6d31e6908560108023000a000c00084c1042a145c31583f915ca47cc8f485ad07be090c7648f291dd60b1c1e186268487132c310862707de090c17380af058e137466242438c4e0e347a3832b07860884121855b0469132e7ba902d099302bc3b443df9ee23c94814912305ce02bc2d581cc842b130401080231eda3c842c3821514fe445210ac0231eda1fcc17380211e4239cc73b8005000216f41cc893d1422453c2c8861b0c46187410a911313ee1db42c988d70a26459c26484cb0951085610a8a4f07bd161e05791110a3a1a0c3b490248983008c00084c121ca145c31583f923d243a453f90ec8983196c20980af1eda145c31591e90fda3dd40798f46876f04941db85870c3e24e436f862b0042008c4a584c124c225667ba892f1e5113060108023127a453c2d685c112e63b242608eea92973c544978f649273161c1db8939024924f649386b7123e4554000827d04b623ba49cd0e3121629fc885490b80463dac474c00500021fa61cc887c8c4b1b4c875461f824a0084011806d09c5161e0928021004601b42c383f90bef3dc4792892f220d161e010802309c7440c7b6892f1e41128e02684d50db220821dbc1251d5e0edc1fc8741220d0fe67be890d22aa097c4c043b780da1d0488141eb9fda01140a98851232a32544828db71b7614542719153194a1e1c2fb84c50aae189430f84a30f8627fc14b87e91fd504f68da8399108e0ff42698fea824b04f47ec81890249049e36b91c8824b07ac0928153027a439a092c1eb024a01b409e910f1a6e049c072c0e5098a34dc02284850a2e47ac3a686d5093a39c4190874307f20e7c48e893d1a8d049e022848522aa47e442891950fae145c3e983d5024e0bf487c8399108e45043a683b687ab1f5c07285f7008a12148fc8c9512ae245428b914305fa138c4fa81030e4e155c30f83d4876f049c17e90f9073246d442383fd09324502093c5ad008a127437a914b02060e341cc8127044230fc78d41eb824a01b409e910f0a2e011424e88e908261d6c32d80af03d6078c1c6814d00da34dc8f5808111720f740f083d9072640ec17983b705920b7c2c341e183e60784592480585fa145c8b391550bf2201452591ba91d3078c1c68d61145d1fa636b8c568b97054c1cc8d4b108e44cc5449134827b049409e806d1fae0114369842b02463f722d5c045071a0ecc1e18cdf05ba044a283c50700d104f6036812503fa04f42e581890b551c9636991388c6f1b5c5ce8955008a029c242851d05fa358438a891d071a16b439e87250f7516ae0aa8b9d11ba1fa431b90e501ce25bc45f85aa8fd3055402280a7090a47e45bc89050a3a0bf45e98a051ac21c54318810320723cdc1c685ad044230fa2e5c06901c6141e0aa8b79124e16445089114827b055413a875b0826078c1ae838d1ac21b4c0fe83e90eb63abc0c4813d069907f60aa862b190d04f64069138804b009427e89730a0e1a4c09e8546824b04940fe82750b964412115c0af0cb5049609281fd04ea08ac0d78fd48d8b0094026801a8d570e6466a91b48cb71d6c4a5412583fa01b409282750b97)))) (q (q (ReplayFast.packedGroup 6 0xc5436a8902844b0b9c527822487ab02cc32d4283815202847b641eb8312052c00c92030da622fc46e86ab221605f489341e180463cfa09ec4e32045049e4bf84fd09aa26bc1f3886280fb01b403e816a81cb37346e284f90e7a0a0a070c5731119025613183d680fb01f40ae807d00da025407080e5024e3f6409e822b03c20e5c65f891f124e455424041e18312343209ec62b015601140f081eb027a3abc53f8fd083d701148bc85bf031234520f0c62b015616f48f49179100e144448f916712ce12a42628793027b056c7e7412781ca02ac07080450296480c24688dd120a07840938fcd027a3fb40f58a7f1fd1049e0af8eaf1f2a3fa446381271fd907860a580450156123448a862b07c605940f08a8914fe1c1a0f0c1891fe1059628a8d92827f14543c340e59fae03860ad80e101ca145c09f8165198212b41884165a1ce04fe28b80450c560fe43f691e9027e2a2453f86d31ac904fe0c48d18824b056481640e5a21e056c87280450296056481282230b7e0e5c6a781a481c3056c0a580e103fa039487380a70fa64464265818907a9039653f80e481c30114053814b2406237445f815b01c243d42e591370ea618dc53f913281c30114053814b2406237445f815b0032062487286ab0da6141c89f409580fa01b40708095027e0084092413f8156005c0a58125006e12347ea86d919c63f62092cfd51fb2128c76a409580fa01b407080ab002e052c00c803d024a059414d8021140a1a0445f813f0db2078413e80950986144426b911914fe447226bc14b007a02ac1f0c48d122a364a0f0c0ab21ce43a43158a7f21da1f54666413f807a052c010813e82cb049401e807d00da03840a5816503c20f8426b8f23198225cc111849f072e16b488c81a515122ebc88d88d713fd135e01e862b07f2128c792815914fe3bac2cc8f2887c33c54163c4a321cd07860b290e3007a441431583f902b2441c8118a7f044622148854165807a02ac0a58019091a24540b286d903c202544b986d324ae3c9a04ac03d0d92237445f85ad012a32bc81385e50d5644720f0cf1521ce3e1427e4165829600f409fc0ab091a24548828f7d0da6441c5449108824b056c03e40e19fae052c05380e100ba0a6c5028681117e049401e814b03c2439453f827d22290496757911081c31f4c0ad80e100463c848818f6d09fa25cc0b286930a8e2a243e040e1829600f4053920312de237445f910f1e42440c73990e512e616b427f80950c46409407085e5222901f609f804500fa049416380ab07c10b1e03e82c687c3299454482d981ee3f6a125c5151159090e0a9814d1f1d04fe092807d10963f5208fc0d111e61e441bf872c820711441c4407d80da049403e81030042047c09f8f2084270e644f6827c83eb034434288f2827f029c01e8a7301ee2a24792411f820601f4092802110963c7a081c07d024a01b408f8153020604fc0fa8759053604d410991ef21d1084e4dc837f0da60f820fac06d023e054c872806d024a26e41bf87c0827f054c053803d1e42145c78a91ef037612740a68759010207d4778843f1506104c0f1813f117107d64f089b9082605ee0bd81e8827f02bc1ee81e88207047c03e812500da053409f829b0426040c8f78759220e073c8144103814e00f417e851b0206260209fc14d0eb204fc8f782d8827f1d640a9814d048604fc053803d05fa146c1258103917e0be48bf810303ea27d216ccf2f039e3bc2125d1bb071a078a121cee9039e3c5a09fcf2d039e3bba08fc07d024a047c09f80a7007a12148aa806d04860a6c13e91c50f860e3416c824a87c347bc890424ba04a07843269114848700f4053806d05b200f4053848522aa092c544824284973ccc6a581891e6d04fe08f80a700fa049409f884b007a12148aa829b04fa28145148876827f029c425803d090a45543ac91eb10ee3cbc36b8d4b027d047e03e812500da047c053803d090a455412583e105b24392125c0a7007a0b64790411f824a01f43ac824b09ae212c8f5811e89af029c01e848522aa0f8614d87fa8497092c4258f168497212c3ac81e3071a35848f58f2e826b260409a88bf0b5a45fc2c7861b13e907867908a05222104fe7988a052261047e51290f280fb0494036813f03c201f41f040df811a3d1a03ec02302a60d0402e80a70eb2143428b811f09ae15ac11183970f3e16b42da858b0b3e037c2a6825f11ca22fc90382f9139201f4125456b831240b22adc6d32055135e28b8759099612b426b4513a3fe1adc355450d80461434289855b09fa25cc47885110bb6448c341902c8ab7062488545138eb2073c024808d1ed51436425890a87c301b4092813f03c2029c0a9803d05b20f8226bd1eb20510f8626b850d09ae212c3ac88770dae0f84514450d8eb208540e7804903aa0cd40e186b50d46138e2ef910a89af029c0a9803d088712148aa8399088609f2256c1530959132e28b839902a6029c01e82fd235e0e4c40281fb121a27d224fc51b0d05103e30d8b2a87c3029c0a9803d090a45546a58cd7035e40ca16cc51711590786092806d03c2008c02e84e31eda02bc3b4902505b20c660c4911485b3283c28941e1827e01b409282d903c2062401e80a702a621448ca8319081e15ac4ff83e12275103e81c903507322a2442390368633029c0a9803d090a) (q (ReplayFast.packedGroup 6 0x101c1e84587a032053483044a98c2e1a8a220c39b0881068625490aa82cf068410581a10902059c860815320ad059e0d0820b218206840b3848180b20fa601784048523016463c86d9054e0a4422e83cb07d203720b3c84b0342059c08388651f79059e2408167091a245436c90130742144482b88a321a1059e26d8166890343447de848120ad059e05485d0820f059c083455787fa379a083c04d0052041c00d41a1909606821c9c03d0725064e2ab8192824f056409340e1808203822c1c03d152515ce20385948ad705442c1454d82b61c62276c15111350fde1fb84ec8917122c41b4497829a125a0e4c057039114ae185871c8433183c10c450b82b6142a286c68b0ce9141e3aa89e2823f058c08f41d182a60742270c6e509c112660ac86708423294410843df82b6245a191c7570645002e12c800a80e700f4039434d87d20d320c9c5fb0325066e0cd90d083db05744bf419b8342136c0b583df20261d3c201862f01561b64029819b0a2213f426181ed0b4233d442880351e15066e055917d0f0e24442a59195033507b62e681ec87bf0c4484343b78806202445141a192360edc86083df03423ef21efc4db0687054c0b541a187be177436c81a112360edc1a1862521090d0e1ef85dd0db20d0c28889730342246c1db84db02d64344054862f0806228c3c389110066465477c919d1e210f7e48d83b71f7a246c1db83df212206cc36990de87bf246c1db84db07be05ac20188b520250f7e48d90c1076f1b6426d816b076e17740b08343128e068415e89730a22132c56e8499239a0e341ef8fad1f763ee41c88fb687bf0f7c7f044cb80b21b641878a49161a1bdc4ca44998bba0d0c28881a102c2136c56e91cd071a126485588a3122a424c67c8efc893312a41efc8a312224654312840302a60d2a1dbc4e309960f7c1db8fad1f163eec7dc8fb7080618bc43943df8eaa12621dbc4e3099629ac0d7874f07be135c1db90aa899702ac53584cb048606bc3aa874f07be135c2838fd31fee3e747718ff5073600d429345078c5e3f1c7ed8fdf10e23e42271c0590db206c41878b0d11be1a7c56244cb94d606bc3aa874f07be132c26bc6d90e01132e1db84a98da644a224cc15d10510ede31783b70806054c45a8eeb191240a21dbd0e9076e4062240c40311690f8601d8a8487bf0e7c45b82af13690f6e44b8eea8763133442243118da6433214cc0ab02aa0f82115d09302be40120f5c0b3059d05de2d688f2824b0564814409382a22aea005c00b053205dc049818902ba0f7c88e40938532024c005806d03d604945d291d3197e05aa092c1eb053205dc0058189012601b40b5822b024907ae14c81770126002c03e806d03d605ac00181890c56005c00c83b1174a1b644a141eb82ee024c005806d02d60084188417780160a64049817703d612041ed8c96890307ac0058299012601b40b58045029602ac67643db808a06240a5801901561214901915511ba1aac68d41eb80da05ac0bb800b0532024c0558cc1008207aa0bbc3db0312024c036816b008a02ac31583e302ee138a1edc2990016024c03e806d02d602ac0f580370da60f6c78f817d09510f6e315848109950c460ac902309463baa14cc00b02ba0a64873815b00150a66049800b00fa01b414c831102d6062431583db0daa0c542af86d10fde1cec2888ae486230c4414c43db8b7e010431580ab22f234443d8891f197d0ec6087910a8623002c049806d02d60bfc36c8311146200840ad84a31e290c4600b8ce2821f1704403881f123e14445d79155021d0bfe0ad90e28533333400540938126002c036829902ba443a14cc299001601b417f8189029644541cc88cb23a6048c50842ff82fa440a14cc00b00da056c8724213804e0aec50441ed8db2175c17f41db8f8609744f8413b8c360ec2049c06d0f81002e03e80b30016007400d804f02520f540108005000214bc78a8de31dd5002e036816b00fa04ec049875907aa076c0058153029a439480c8335042a070c0f690e90daa0c5429587450e6d07b602280f70c49076e1ea80b30eb201140ed80ab0496480c45f88dd23d6062487486ab2245076e1ea90e51ba23c8414d89c70312444c1099114812704ec022809300da05ac03e80b307aa443c87380ab02a6480c45f88dd0d560c42056c0ad07b504ee09d884b0276024c14c413b82761b4c4e3910882774414049c06d02d607b431584d70042076c03e8093090229ca049c06d02d6135c0f681db00fa1264011801d14da011c049813a89af01b40b581ed015618ac26b804508560f8c271859100d21b4c53f912689c705540558c95122a0594022842b0b2201a406744d783da076c036816b00fa126426b86d3095302ac0aa91091e4e014c36c84a889af1b4c265c4a3221112a667180370919126631584818e9a15d40348499090216441fe8df687f3028c7b641ed87f2076c03687c103da0c62240c74d0166203424c878108221f3452e43f980da440c1f3c17d0f8108962de872a83b701f4112801d004600841ea83e71eca076c78a43e79eca024c78a41db808e04ee173802b016604e409d81db0de50896036816b02aa01f411280ab0c560f541fc90e3008a32541f1891502ca0f9a1fcc17d0c4908961ea90e4812702cc02781d50272024c4ea82bb04490f9e87490ed1b26) (ReplayFast.packedGroup 6 0x3d8a15cc56f2009037e06f85db12e6136c06f86e30eaa1cbc2ed80750c2e187c307815d10f61de459585450b3e191c54c86b505721be44c8461f8c2e136c06f87550bb6057443d8b2b0b46167c2a2894515321ad415c86f91322037c2ed87550dc60574595887b09b6251434787bb071a1cbc03a80030ba215b42e583c90c4d185e03a85e500ea17cc271852f01be1b8c3aa872f0bb6000c26d815d0ef223cc595816b0c8e1a3c3dd838d079216d22f9d0ab00423caa06fc61f0be601d400e80df00ae058400d80af0c1d17ce30b81070c2e120403a801d01be015c0b0801b0c4602bc00280030002161c2b685cb073217cc313c5271ded188e03a801d01be015c0b0801b015e1886785801f1ec5185e30f8616819b05842ee80cc8c3f037c30ec5dd12e5033623081cd11e635e4066461780ea007406f805702c2006c057852e89c7424c0108f14845f212484340df81be3e44271810709c6037c03a84811f7a3f1c117860f9e7e007c76a44e380ea183c06f81e1009a138a0f0c1e11f5d183e06f80750bcb3b540108fae8487090c01080231d89090e768801f1e79037e121901901be041c2f245f3880618bc8da91af046a237407d917f1145179612180df00ea17942f9902d000a00041cc802c8be7090c06f84812025179612180750ba33d1c00f8eea8487037c08382430652037a121c0750486172e78a801f1ec915b6795801f1eed090e12180df0ada01d22c3cf29003e3dd22b6c397003a001400082e51881149e00f8f4e8487037c121848121a1090e06f810701be090c7948075003e433c7ba815d00b20232121c07500060e6c1e4848120ad037e03a8243200a15d406f44bf800a00041cc825f04c62aac13e40df804600847758cc1009a037a23bc39102d5090e03a8243097e11dc2939099213a426c28d82fd10722232293c56d08ef136c23b8527217a127c0b5452788ee149a25fc075097e424c2b6c5750042008c61e894a897f090c03a84bf2156149e00184db02d6088c201862f0792489c1cd851b217512fe0108023097212fc7bb8f2b09c705744c744bf8006136c0b58223080618bc1e492270736146c89144b980b20134424443d82ba006a121c0750aea090c21e8c3d21260084011894a887b0e5c00184db08ee10f48554477872e001400084db10fa008c0018f7702d61cc411187ea887b05ac1e4c22302e7100c0b9424389c6090a171c0231ee9090e03a908702ba008c424892f1ec505ce317823482cf0e64620407582e601d40b387550dc61cbc7c841678792212c0b9816700ea3e447ed8fe11fbe3f1c36c83a11f4a14441c8416782e601d436f887723121d3c21e8f9080eb01d4105818b02e6059c0a782431f45059e0b3817300ea11dc7e3402d805a0b8c620447780820e5c4754173909605cc1e4c20b00e905ce1e4817308ee1b8c3aa85db0152059c01e84b90a360bf425f814b1656186c4fa844f121a205c8aa88cf0f7512fe37187550e5e176c2ba8787205e186c3178c9714a512e637187550e5e40a223bc3c902ce11dc25c84db21d243bc238861b0c5e149a25cc4b909b60f2423b816702a612fc238861b0a4f13ec367865c88e30bf401e89f507b22434110915508e2221a25fc15320e112e603a83c908ee02a40b3803d0d9222fc25c803d01520f947bc84bf038a0e3411088868973448c25c8def04f913ee1d084fb0a2222ec258907120ea1f7c83b44fb8bba275c1d085470d36221c1c691bb20e111de0b99019079205cc0b3847702a63fea23bc03d0d922554814902d139e40ba1e4c6df00fe1b7c1d283c90dbe05cc21e901887931b7c1d286df02e60f240a9843d1ff51146172832908ee2f721e4c16700ea05cc054803d091a245436f83c900ae0e8428887870be6186c27c8589183a13ec3368b8a879340b41a7c03d03330e644754173869e0f240b3819908a2052c595861b02e643a2228c7550bb61b8c054803d0d922554874851b05fa15b425f434f8332059c03a82f701521f0c14b827106c227c20ccc16707920d3c0c58198869f059c01e814f0d92237445f80a913e20d841cb84bf00ea0d3c89143c98a4e059c03a83c9031602a401e90ed0b0e1144172888d07120bcc14b8be88a4f1d548c440dd870203721e4c0a913e20d841e484d1802234aa1e4c0a903050d3e0a786ab0712004451541f19f1246ea0e2c0a9007a146c67440759096246c03a4199815243b480c90e910d20e8c28d82fd0f7e12fc0cc839283831d3c8c44197814a3cf203ac6d9074a1b6403a417393ea0f6448681971aad01d641184db038a17744b9843d02d616ac0b382750742136c2ee89d70a8e1a6c443834f120e162402b8161038205cc0eb83c908aa07c40e5838d0a2218ec262853902a602ac01e84bf19321d9448a807511460a6c85e443d8742174c0b085dd0e8613ec3328a5f1c121c3421e888f0b1107162da85ab09a2059c29c8397029e010426d80a90a4e12fc22181d304ea42f420181c489a313442dac55b2009134626885ab8c4a424a2d0c3a3111a1ef41c444d189a214e65328fae89a3053c0b380a90df622fc1cb80410f8609fc14b82f31ce20c945628a7509a20e7c29c847f058916665028f148a4f010405484bf0a4d060e0e9818308e5149e88091452176053c29345958d761acc2e687a686eb0a8408983750b27))) (q (ReplayFast.packedGroup 6 0x42820f6ca6d0661066e016805301660bb417a814f005a1b6405988771aee07b4117819b07a6422a1bbc01d08790cc67aa80a52141052601680530a62052217bca750be2210217ac02d00a6165436c85310112232427e85d709e1052627981a912ba140431c850f029217346aa42ed82ba47da156c81915a90a1e558870e80fb00b402983e8805b01f4105802c847b20643c5402d805a01f405b82ed005a0a1c0ef807d047a0ab2176c161144d0ab61728291816e38d44de8457113e1b1a143c02d00fa0f1c4d6423d80fa0a4417b807d00b2101208fc5d5242d017e2098940805b017c0168fd6818b054c20180c4805b00b408f807c83831d748f5411f86521d0c14282e517ba170c237402d80fa082c01681c1007a212c36c805f2222445c81290e505fa120c27d8881222900b603e820b0382212c03e8481020e017c01e9111222e3c8487282fd029e0e5c01691af023e100c29341c180fa120402f90c680fb246c03e41818a46133455741039b1e3a3c14340f9829a040a066c0ff0f81031601e8d8880fb01f40ef805f2142017c03e81df03821f0203ec07d0479025e373800f003a0334128407d812e01f40628fb6812f01f404b82f70026004400e805f01f242bc85d82ad2016122c367818109290ab602f90af05da164c85e41818c72004c00785dd11221a8a07cc07d018b1b4c0d9912080fb109c04b82f70026004403e8181018a0bb415690ab05ea03e480642f585fa004c00780110732352c45d88bd096224ec32f89610a2216b425e84c30d9e1254279858b0c720bd2156c4a901f24002062c181001e004402f90090db203120c0c0130022060417682ad09b242aa156c18105ee42a400e814f0076004c00882ed21560e6c2a690430026004417690ab1032007400786e7044e094436882f30a221d3c3938d8512aa255c4a892030d6e24ec05083470f2a1dac7ae418180be428203ec09700fa0ab42c680f98db2122a062c5dd13ae0e842a389070b1101f61bb82fd007a025c00e807d04ea0bdc008818b029e335c1cb8473079a22ec23584b1018a168c8d783fd19be2354198831d08c6119407c887d1ee903e640c865f01f22e52062c37704ea017c062818086ef0ddc36981b321990dde04b846106ee12a6373858d0917004c00780110bba275c31d83a10a5a122c254850e88c30ddc02f8461218d16262c4869b0ff1118602f86e701bd0dde04b82f700be0ddc86390cf003a11842a6905688c3004c00882ed0b450dde04b8461003a0dda2d1c6d3036644a2230c6e700be0f4e1d287c0812f025c11ec1b30b55025e11e809710960f4c23090a48b2715348274461884e1184855458d836616d22a6c14f014e100c05f4461a10e057426c84612009136617e803d029e0e5c8d7840f8806411a1e9c23d012e212c1e9815d1fb6103c89244cf8d6e0d2a25cc0a708e3100c0e9440fa0e2103c2309028881f12742078021004617da1e9c15d07a6109e0d9853887a7109c11e809707a604bc02b804d0972404c7fd84711dd512e64b1840f829e029c20181d3017e338420790ce87a70f4c0978057009a0ae21e9c005000204bc02684b912b60bf41e94427847a025c425842688e3054c5114427a1a2109c817846180ae04ba213d077072e053c6b085f3009a04ba1fac9d90df90ea63699146847b025c0ae823c86ef016437386d1044e09443a782f30a2201dc47e423d80b204ba066cbf5044d025e0ae809700be0334048823d215e42547ab8fb32116028417e84732012015c28390b107320d0c235423d80be439411e82ad80be1b6406f423d80be033404b8fd70303017c048811f829e44447b688c1218d033604b805f019a42547d9908b023e402402b823c823f00f40a78de2819b017c872809700be047c0668fd700be40948638057007a141c00d816b222a027c0a98442819b00848128f210d82033208fc09700be03160a7818b218e179c6f1409780be025c85040bf8076031204bc15d00be025c04880591096006c872816b0dce017c05f80dfa04a21543e040bf80be3f5c0a9809f11be017c01d920311ba445468f9116812f057402c823c81233db401190a080eb4024005901480bf047c06f875d231201d402f852f12e6017c03a84db01be14bc42581bb08c2024400e85d7012e151c27e409782c6013428386bd099e191c473858d02f22ad42b484fc8123037c0b184db009a1d7403a801d0dce0fd426c85cd0bae0ed41d480970a8e064455788af0b4619a40c0818701220ddc4be8952812f01343ae86e702c613641da897f0d7a133c6098aaf0b1a15a405f809702f2164c15642ef844618bc1ec405f81be017c3ae918880bf017c08fc20b01bd017e02f861f01be058c03a84db0bca08bc1778057023e2cac30d816b084e008415c86171e49109e80286172149047e03a80df0c3e017c2f282ef00ae136c08f816a85df08bc0b1875d09b6141c0b5811f0bba1974213861b0a1a2514238800b2149047e11784db01fe047c010855b1e52086c792411fa00a429410d90a881ff047c177405f8c3e037c0b1875d00ea001400084db0dce01641fa84d90a9a24ac2d6838d133a17940b582b902ea088c0d288831ef2017c5398efc80bf000c000802100be429428d80fe8c3f037c0268163131d185e11183d88bb7057428340df9096037a2b7d0870046) (q (ReplayFast.packedGroup 6 0x173605a916c896b12d42c745c782a6411a2e1c06d2141168e3b3865e86f30de462a4595807e147438a44c78b5a131c2c54593905e428a2c6c58b0f1e42a22c5d0a30b7a42a22c4c62b0fd915862ef8a528a9b1b6c51a4547807e010c7c54529807e01147d54527807e00e47684507871a27ca27ec01f0c8113ee1798b5289ef18ac0b544f3816a190c27b44ef89de1bc2278c51d01421c7a26cc5bd12c113366d486f085f71f1c17d44c3808a147417e878e897b14743ef44b3808a2f3a258c51d0c6112a63ae859d06e61f3c3c1429d853a085a240c0a30901122e7aa90a901460f8a1b8c75d02c6184c2cf8371126d120e26e86ec853b14243d082eb053a1c4a240c62d07c505261d6814888ef0e8c24b446f816a190c28284f288cb3eec40c8fb885bb0afc08982dd1c6911260b1875d0bbe2a342c743db9daa00ec1ed42418d2e0f4a099c46500ae014c099818502ae136c1a0807d048211247948fdf205a0a6c05487c28893014c018800b02ae136c1a0807d08920a6c13e88bf23a61bbc44489251fc11196099800b030a055c26d834100fa09042328f29225600dc31486d90852113a232c4db068201f40c2815702660904232829b006e09f445f84292405119636c81330016061426d834100fa3cac31484490a7a1194792444982ae092476a80a9068910a6055816a848300040018021068a3ca2099c4db068201f4176822f030a433c099800f002e014c02b8fbd202602a4214413385da433c26d834100fa3c2c11786d9030a055c016844921a209042308fbd026611960b5846382ae100c69f4461815200cc227c82b0f0d11260be831085db0bb401080590db206140ab84db0da6112422784cb104205aa227c18502ae0bb401086d90da6112402c818502ae136c016816b1c82338c67c8d771fc23f6c7ef881908060e44294884e8893136c18f817d1fba02a401986cb13850bb602c86d9030a136c1a0807d1e520bb4792816b0da620848c48f270e9a132a176c6d909b60d0403e86d31e4e495c7958d771daa0bb40b54185805a0614851444380661b221a2c4bf0885061626d8343030a0d14227802d0db21b4c224444f805a00dc010911d0732110c052887d1edd1126169911a888f197c88e418589b60d040c2443d805a432221bc44914bd0d1626d834100fa00b479142058fc20d14102418582d601f40168f232192428c3738437005a008402c86e70da633e488d891524ae39144fa86d1030a446221bc4471fb100961d880248853055c1cd85c10076214433088928817480c45f88dd0d55023e013804d005a25cc26a84fd024e1a4c2f586c3011d01f603e810702d50efe31489c2876325cc54a87a509ad04ce29e90ca811f183435d813280fb01f404790e482e300f4706817110690cbe1c687a8811f023c197807d07621b8c9309117077e1b0481243bf872e0efa1d8c07d065e023c88a83b10732002c88b83bf941622c2152ca91004e075438183bf129e10a41ee8672811f0cbc03e8857054a023c03e87c0811f431c373802d24ae390488b840301c6445c86391150816444404780248817282c4ed43b1820e4282152d0c7054a4282197c07d005a443a163c1130616300203ec07d005a0b1a03ec4a3020e01f2073c3c7190501f60738bf101ce00b48519119065e01f488f86d3223613f4288839106fb038c88e432f8dce111a09bc03d0c5602ac7be851b05fa0f64227890d06fa47e42fc89a502021c8c4308561065e04da17ac3fd22aa2e9c65e40e7820e039a012c02d12e6135427e85c71b6a2a541588281036e00945e840e781ce0bd425180ab005a447c8518fd921ce43241ba911d07421b0481343a181560e5c1e44375897e031217ac0e7005a391425180ab009a00b488f8fd921ce100c17a82bd204e088c67083c9244e0e3428d8b0d22310bd6016911f223a0bb42e3911885db146c1c8421981560e6c1e441cf8822073a073c18901cd073e18789b681cf13f407389730bc213542e981cf151212ca0e7c5470db2495c1d841b383aa009c21b4183861e09ac2ff840b0209039e016897309fa013436c84d50bd61b0c34985470c160c8206fd0130016401203ed0c90016428a016c0e702c21774016805306ea01f42988089181e12f436782190b1501f60c186d900fa039c0c580df214101f607384db039e01f40168053036602cc17685aa82e702ac0b9407d8366060c03e84db109600b402980e702c2141c0b581a10db202ac0a9862f08060e8428884e71222465449a83d3236a1f843b8912680fb136c073807d039f1d740e7407d85ea212c016805301ce058428385dd011601f486890cb219e430436c83a10a22109e1c8905687a7054c44e42f5805a039c2ee808b09b6212c17a805302c2141c86890cb219e430436c83a10a2211da1bac61d01cd0bd66bb802c81cf00b402985db1236039a0f6c0ab13cd066e15183b506e905261b9835a81f3010405180f881cf00b40a480e72126039c0d9862481cf039c0c1c02d0293014c05982ec81cf06cc2da819b005a02cc0a481b30306039c858418385ea06cc01680b30292014c0208397029e21f41bb8183014a07b21e6c3970082337a17ac19b005a35dc867419b805a02cc02982ed0b1a00b402980b303360bb4020839b029e0bd436c802d0166014c1d2887d06ee060c0f680a507a6) (ReplayFast.packedGroup 6 0x428428a904700363ebc0749005093e12b425340e980f607c4001822d21261254850801b1f5e000407b82150eb2007419a81c301d214bc02481d508d206ac14b81351ea2421a074c0af11f225dc1758055033a03a2116c1f100f608b485088230721006e00e8005000202cc094801b0a5e013c028848b200908b60ae9093003a04bc1168faf1046147485590932152176c1338055210d08b605b801d000a08b40948a57200a08bc29782eb079908b60b085cc83e301ec0f89093208e054c24a90a10a2a02ac18f8043045a1dcc1258ba5094f17ac854431fa08e02ac2ba8cc7200a22b418f803f1f5d0c7e82380ab02c222b4022831e892b411c2ba863f135a01b47bf8161198e421c28885f1215216142568fae83e307c4411807a8917378c84341f183e20e4628a9093215642a41c8904687b3145426d861311c61e1a0cbc0a9032d07c603d882303e2171c84941f1a14212741ec9093215642a47d7851d04ce176c8438a671eaa02842a0895503e10f6603d9093215642a41ec9005081e08f21ecd047079e0a747aa80a3091601141ec448b940e0f6684386db13250f3e0b080b70e9e0e9424a86330c72167423743c3880608f20f8c1f10cbd0e1624783ab06f10c9e0aa816a862f0dfc1ef85e307de0f3a186c0af05ce0c9c16784110bfd08ae123830303f507c6179819483c72a6c3da8f48838b0bac2848977033a27ea0cac41b0db602dc600824513b904461c2915281e30e341d983c301e2337a063c1570c1501ee8528111018e00648519093045616fc0af8043208e045c850807b1f5e147459188ff12023de48e7810d01ae0bcc91c90aa80f7424c0ca90ab082601b403d9086832b07c418641178156179a063c1112146424c0ca90a1022e3ebc25381171f5e428428a900503c642ac2d88629215220f44fa82ab0b5a243448a908722ce47e48aa816b038a2604522815516f2088403380c71df9045e850851507aa42ac51f85b10c524014854804f164e0ef4079908707fa01140b58a19022e0a620cac1112126428c4dd90ab032a401418681f107b10c3605b9093210e0c343dc90a8861b054402183a3138225bc26c41f1a00a010c18b8553215214449079046832b044484989bb215606547d7803f0a3a07c484382fd0f7216320f8c9bb00aa1384097801d03e106560889093137602dc8b7804f003a065484380450f7207c685590a3208e18b4046848a832b38f4400830d07721b3c71a828d032a0d6a0f1c9bb02d6078c1c683d5098e13f41de90091f1640040f8816489fb18ec27e877d02ca423c0f88fb889fb3ecc84589e52161131e4dd816b0826265c40a861c892f145423ec77d02d50b5e2e283a3070a0b5a08bc9f3244d044608890a3022e42ac23e90a10a2a17dc28a90a316d6207c0c4858a88fb045c85585f100da42a4843847d031616147d78635208d11f60369087003211f48024117a146045c8508a3f0bf9045e851814b003217f424b90a9022e0f667d7851d07b22b9224bc5bf0086187a23ecb0f058f06f40fdc41b0db60b1a0ebc39b092d04460fd811103ae428c7d7847d2142129e2c4904688fb3ebc021851d0b7e12ac48291ff19ae421c3728901232a48440a791f30c36127405b8f7f191e1524349869907b242ac3a987bb208e0e3411d43d98c5a411a0ecc01f1ead075e08881fb214616fc08b90a10a2a207c82341178b7e02cc0a78043153e0c5c8ff86b7210e0e5c1a58b73229504460fd8111214640148508515022e3ebc01f80a902d63df414c862b0bce16b4486916722aa129c0eb908707b246ec4c08221071a019c61f8efc83af00fc12384c705e608842294117a1421454059804f168a421c022816b0aaa0a6208ac0a5003e1e1a088c1fb0be2428c05b81fb200a04443b48faf0a3a00fc0ab8efd022e421c17e86d701c61b446c28114822f3ebc28e803f02ae127412382f314ce04561a38f54822302dc3b481fb009e02dc1a081110a4a1e8c29a86d701c61b4428f8d850e0a075c0ec81690a0a064427a8d2d04ad044602780b716be3dfc4ae85010e0a045c0888114883302dc23e8489063a2ce21a3c0a109f908ce0508a1c83f718343118637046642a4850851503f508ce3e9814f008642dc856839b0b8a1454463894d0f3e1cfc47f890107fa471c8ca893b068e1e643b58419102e207485a874d0ffa186c8be89f5046507ee0a78ae517ee1cfc0fd816a8c77145428e8fb28c6f053c31d85bf0c6e0e6c8558d43214118ee85c90b7215a14543bd4637a17e28fc85846238c1a053c021818b016e188c03686370b7e2a7c35490a9210e411c2b58585198518de0c590b7211a41342c28fb50c6b14742564623816e18340a780432146162c85490ab0c3f33444e0896e8c1b0d0430690a30b26162c85490050c3e428428a877d208d187e0369087208e0154097801d0c3e3ebc05385948c3f01b418fc31f210d18768068dc12011185e28a82988c27165438a85151f6518361a090a30b26162c85490ab1a92411a303c0450c0d182e31684031b55181e0ab80b70c0d17de65590468be301b42f5cc07210d179e3159178847b171411e45e187be23cc0db81748bbb100c69842679a96099c25e459d8b3a27422bfc9e1093a136c0408515020611947dc85c51a2615fc06885388bb7401484990ab0ef642a22ebc14d02d5))))) (q (q (q (ReplayFast.packedGroup 6 0xec111828d0ad6428444182511ef217ba146c62b0446221422990ba821b034c086848a84ef442c882906b03a2285a122c0211e3d07462e08440821b301c373813324ae1f0414682f10dce005c1288511180e006410682f324ae056408688fd004201dc2ad410d9e523c9c7758ef7021a156447a40d381a6427c13b802d03a2070c03e805903a2023429780590dce05ac77e8cf919c642820e8c02d03a2091402c812f00561b9c1288511044e0bcc0bd8f54848b02dc4bf8efc83b3076477f40d381a6122c02c808d1b7a29b2069cf5101a6055c8828185221e074611380b70606074458781fa81a7034c24581cf07ce0bc4373805904a2144411382f30da605ec6de8f26839f287c03e40d381a615e409940d39ea21b6c26d8023180e034c7ea9105221600ec2e08caf02d5034e60384db1faa4414885902302d601547358e6f014a008c31581cf220e034c4138f1f052e00cc0908cf90da61f1421587ad122a16e429d8a54839f18ac02a802301723df44a489111e3e473c2bd85910549034e18789dd049e2aa41358245039e17fc06982c9070e4972286cc5f0035140e0118f4689fb008c7bb44f380463d92270c515004200e445644d7805a438a267cf2b224a00e407b44c78a2a197a25ec2370c4912ce11b912689531b8443b44a78046008476544a18db64722245cdbd13d511be0108f2288db008401c8e5a88d30084790445f80d2169c2d4846f0c7a13ca224cce30806133a1fcc86921d90bb688b82ed21dd0fd605583f887bb14bc85090051dfa42a485583310c5221321ecd025205216c481641c38386425a1e8d0ef203228fc872439182a219da1c2d0ef21da16c4872437180463dc21a6d10f030a439a1a3c0ab22fe474c72d84a111450c7e1fa86fe8613364413f43058a3600f414c42ef8eb6495204bc097025d0b5e1d185c105ae035a16ec037089d0b5e66e89608553012c333416182c21582146c4d712e636f42368a9484ef36bc29c41f382fa16aa0f7c6d9089d07a67a282bd1ebd079678282bd1dc9070e0c290ac8377204c38941ad80a614c40d4850d1c2905ee019834682f3028450340e985e614441a340758c52118200dd0a500f6006c0b1875d00ea000400180e902f614544f081ad03de196c4dc838d002a02bc29781e102f23d44843813505fa0a5c1828852835b05ec26d80e900ea000c000807b003606b40b590ab017a286448685ad22aa03dc0dd81e5071a421c8dd8538837701ec03a800302f60004074801b035a06ec26d816b215603dc50c81c30b6a0bbc2bf41c3a002171484741bb80f6006c03a80e902f606b426d8001089242ac0dd816b0c5e28642d6832b0bca08bc40190a8835b000c00089e109b606b4855816b143216b434e845f200a171485441ad89b6058c3ae83b921561074617828d02d505ee03a807b0036058c0bd865b137602bc048417b81d201d403d801b093a05ec0d681e9216618ec845900905ae070a0f4c0e900f6006c37488790c360ff40f487b900f6006c43c83fd0dd2186c074838483d33eec807909120a6147417e89ca835b01ec00d80752156112424e80e902f612a4850417b803a058c85080b7139a040e533852e81d301d400e807b0036058c1ea80b322de04a418f80e90a2a401411790ab05ae42a419182b681d301ec00d8163003a04a485086e910f218cc20684070a5e03a4287837105b901d603d801b02c6127408183d50cb6104c4dd89b9037605ac040809f0c7606b42a3817b13760f547d9839121162f4c03a41ad80f6006c0b1810307aa26ec31d865b015e027c24e808103de0e340b581bb1372104c3ae844907720d3429483dd03d20f642428fb31aae422a081c07b0036058c3ae81ad09b609dc081854702d602ac1ec814d01ee16d2081c49d035a136c13b808100f6006c2248103037605ac0f990aa851b058c3ae83b90612217c20e87d10b5a1034146811314320aa429341f3817a244449a862f0a2a3ebc8548c871032229c0f98bbe84ef06b426d8277215605ac05e8915200a010c4614277816606b426d801b00f61124027854d215605ac05e8911126a18bc05590a9210e229c02283fd13c205bc1e841ada142006c3dc81ad00f6006c374861b10f20ff42598469081a129c294875d09fa122c453898b0da207140f1827688d311a482944b380f6006c0d684a7089242ac254c6e90c3621e41fe8385a1523ebc8438e2d097906b60d690a0862f11fc1c241ad80361ee403d801b10f20ff4374861b094e06b426384fd01460c5c7af84a905390c5e43c83fd0dd2186c8558819114e260c4b3831689531ba431c863308de12a415b4317a00a238484341ad80f6006c27090a90dd2186c43c83fd09fa2a5c259840d0eba06b4453898b0da209de901814d0b6a169418b41ad8966403c84885c50746053438a84850a2245540d6888d1e0e0bcc13b44fd9ff2414482190530b8a0e8c453896912c1138603d801b098f1ba431c86330eba0cd423744a780f6006c24ac75d2481122e7dc8ce1201911a67dd8ce1201d0a3614683090a5505ee125817b13c10e461ea89bb0c76196c04f8413132e2054858877720110c7e0598a2c8037006c85242378db60e92116c6db074a14e210ac0a501ed07c611b84148387208c858419d8db6079a074c5030bb1006e03d815d00f607c41169093092a) (q (ReplayFast.packedGroup 6 0xa940ae82bd09523f6a15ecfd709c23b52152c1e914ca2a247ed41e982a63f5c76a803901d23f6205fc1bb02a601d42a088dd017e07a415282bd114a133c89e42bd87522c341c6884722510a9688b81fd223d07a60a985950b5a07a401f8153222e03a488f40bf817e0a9411b86d309524482152c0751b7a07ee3e081fd154506f611b9120817f01d40a9803f0b2a16b436980bf003206f43698dbd038502fe36981530b2a16b401f80bf02ba06f6479824b222502fe369815316f2245448281c3054a06f458784d3031207ec1fe911d017e409a152c16509620c620e1d1132236252479341bb82a601d40e18fe1016e28040dd824380723b520ddcc070da612340dd41e59fb21a1c7ef41c3816e102403a86d3038644940a98b790b2a16b40f281e991e606820f2c03f016e0766894911f193e1a1c89541c3816e054c01f86d316f2280460381bb9b7a06e65518687224d06c688c86872245065e28b88a2827f00fc28e87230e4e040440d816c823f12c483a40e9815618ac09f40d3815e102203ac075213e01d4849830100ea3ebc08f807501a603a401683690dce0a540e1833f00b202340ac90a1200a338c35785dc823f0a94074c301005a01d419f80e903be070c0ab81df00b21b9c58681bb071a0a547d98f571dfe100c0198899121103a6016807501d2054c0ab904c81d30cfc03a80d301d206140cb82f91316237431484db00b21b9c0b5840319c61f8c1a5838d127e0bcc08f81b91f6e090c23283bf057a06c20dcc6af09b605ac20181850c5201643738cf91a62007c0f484631eb5047e7688f030a360792074c33f005a01d402c81e301d2070c7d98eff03b205ac0198d1719f2480c4289009195a06e2074c0590dce00b4113825105e614440f280e91f6a2a747cf862d0806394408f8fb881d31b9c02c82510a22089c179802d01d23d6c7ac8f490c5a100c4e58e5103d107960168f011da23c0c779862d0806272c72881e4867f01d406990aa8603026c03e42f98c5245fc8e989a709cd06ee0c284db00b21b9c586838d089205aa03ac0750376438a123c247078a06fa13bc54b232a08320ddc0751faa06ec03a823713d506ee03a82f904ee01d41809103067e06ea1acc26104be28ec53e82eb0102441c158851b17ad0cfe19f834d861e0a0219fc16b152a441c1c6851b076d0c0613b807501a6443436991030602091453e833e860302a4253833f1e3e00cc221898b220a123448a89270c522d6c180878709ca17d428886570c0a166c40b89310fba1f8c4cc841f0e350cfe78f91051a52441a19bc74f096a382a13bc07514ce09da164c0a707ca488431682ed06b213fa13bc07504ee0b2411b82f982ae4412164c07513d509de36d8075059228ec4f582d3074a02dc13b8130859301d47b58075059227ac11b910485e314440bd42c98db61b4405081bb00ea034c05b89eb1e3e0b4c0bf86812216441c4aa896f103208748118195058e0bcc174881314b61c820ddc07501a6443207ec15d026101d603a8fc701fa04340dd80fd00fa01d402c82c921ca138c78a8629138a052c04642c9837603f403e80750bd2439478a8629064e271207ec075005a439c16480fc85db029c27742c981360a9602c86e7044e09440858c5881fb06ec04d807503be0164373822704a20bcc2888f15054a3da40bd815501f90a9678a80330dce01641288511044e0bcc7b280a10242040417c8955023e197c87640e98066016437380e8837701d406990ee80eb034c03a81bb0dce14e416981331fad08368e781908377077c7ed802d1fb206ec02e8fe1041a047c7ef420d8dce01641288511044e0bcc1528fa48377026c76a41b9924e23742a5819182ae100c31680d703220d2a0c0c5ad116101d60c0807d00b21b9c01680d3069a055c0dc820d004200cc0dd807502ae01643739111161a0fec14a838d013e100c350420d80b21b9c7908f2b1e4a04cc0548b0d057a0a541c683c91dd506e60c0802d069a055c03e80d3037200840dd8d29005a0d3410691150dce0b4c3e0420d841a0906053816a841b055c01686e70d02262c106421d8b823342106ce411b420a520ddc6e705da1b4c169912883731c5c0ab80590dce3c8479581330152146c04385ad19a63c9c1b38241052906de019820c830300b406981df0136060488c802d01360164373822704a2042c0db8c591edd06de373805904a2144401680b70b02026c7918033223e02840dd8121029e040481382f9057a2554223409b805a0ec44b982b1152a13546da81b9036e026c6058811067d0606069818102ae077c02c86e71e4a089c12882f3021614440bd8c591ee1064628382068303055c02c86e7044e094408581bb0592047c62c86e700b20944288822705e614bc7648f750cbe255c67c8f4e823f1b9c02c82510a5a089c181830b016e060415e8a370ca2047c0c8821d02250b26373805904a2089c0858c591eed06ee373805904a214b4288822706060bcc01180a102f63cac164865f0da62554793920307b6174c0fd850505d206ea164cf2901c629ca106c0a104190a96201862d1ca103a611380e904a10a3615883371529083609087ac83e71e8428487e70e1906c61f08f8a821b00b41a640d381a6438c0f980d381a6043484f8017003200b437390a31f5e06c4603820d21520bcc0ac9005208e) (ReplayFast.packedGroup 6 0x25dc17980e51545075603a80cb01d202fc0dec517000a00041758977042e0b9c53d82f306060ff40b581130ac618ac8f491f3205a16b41d781cc80d3443c88891150a3a16f45c2859100d21f020ddc6e50619048e4fc80230122145c00280010246301c7ba41238b7a1b4c5c281231ee503f607e8502825f145c31591f281d3032c05f80e9009602dc1bb40e9819602fc0258075093a03a409781bb0f4214244ae868d152a19440c883c1058106ee011804b09fa27e47a7840309be08ac281412f81d2032c05f8075025e060e24e8a66825f008c00184fd1eea27e42de8f4f080622c45c684df071a088424c850281d3032c00e80bf009601d424e8247025e301c53380231ee23dd47a781590a3a12b428140cb8196083406580bf00ea3f1c7ec815700963e940748fe10806060c7ed8247161a081c7eb4183818e1b4c7ef8c9f1fb903a67ec80e91fb61b84025824703063f5c0498f9081d306ec0748fd68377024c28a8f910efa06ae46d8fde81d3055c24e80b714ce2c3c79f80a3045a0b1c7c840cb81d2032c25e40e9819601d407481bd02d50496873815520c103a6065807520c206ec37282d30c49032e065834301d206ac4528125017d06ae07480cb00ea02fc12081ab104615044aa82811ea208dc36982f3225244842639126835708dc3e040e9817e0d3436d8075017e032c07482410a822374169802700960ac454a8281071a0c0c185834b07fa085c0d585d503aa0f2a074c03f0482123448286d3019e2a8c25880e9224e1c7c46d902a825b47ac1588a950f3a0a32092cc5f0519032e05f804b048e032a07ec3c50399032e05f80b7048602dc05f80fd016e01d424e8a67007e02fc152848d02621da4092859501963dbc2df8f46824b44640968124819702dc02587690a3a032c26282bd193e0ac454a82130ec60f2a15ecaa309e216d2152c0a701423d3a126c15d0495091e05b84088487052c0984145814e0512116c0b716cd08ae0ea8159048d08a6482897103d107ee2de859483d300fc2de863112d62d1a0ecc0a90a2e0c6a074c51d0a2e44e205fc0bf09c603a20ded0e503fa439a0c8c71114be15da074c0bf01d241820a2c0a11e9903a605f8fc7017e01d40de8191046e0764053849d16f2241448a90e50a2e065c07490e903d2311c0a290210e3e43fa0a2c30f0dc2209412686050ace150c0a2833a83d3439c39990ec81d300fc07490e6837b02fc0c884bd00ea02fc0de41d982aa439a0decc9f037743b487381b9816e00fc0aa85bd0efd064605f862482ff1b84368411f8a3a1c7a05fc17f0bca05fc0108005017e01540188075023e05ac0c882b91e42088c28b8bf71e5206e462f8f248373008400181b181ee29ca0c8c075023e05ac0bf8021017e015415c8f210b123c8a08fc17f023e01d20bfc1911f4a05fc0c8822c82ff064405f805500ea06e40d8822b0dc21b4c0bf82288373054c0c880bf006201d40f481b180ea054c0c880bf0062005424e85390ec206f40518a671e7d06460d8819111fa41c4370817f8da2327c92b817e8363064405f8075036208dc0a98b9d11ba1b4c02a801522420c3c16783fd069616d41cd8c5f224d06c605f803102a6029c428854b0322015400a8075037206c40dd86e1061e495c1678e4107fa321c69890248377444488c8589205106c60dc80311932005464f81b10dc22a240bf86d0837307ec0188c9900aa00543699121061e0b3c1fe8aa30b6a06e470181d8832302fc03a824302d606ec28e8055093a0644837871f1ff5090e28e805502a6029c2ca85ad0da6090c47985b50ee6208c259424382a6029c2ca851d00aa1b4c1218c9f044a447425690268487446c38f902a8373301c0dc422b9f2e3fa40498fe484533f9c7f580931f3107a67ec80e91fad064605081e8817f01d405f8021032214bc0698f248323047c0b5802108d214bc0c888f908dd064628a852f0bca000c0b2862b0fda1df448882b91e52152c8ca91cf02b208ac0c882e70be5047e24e8102817f01d405f816b023e3e94050849d03d3299c7a7411f823e06ee369823720e5047e05b811f1d9e3e9c01c81570da606f208fc0b7081241c408f813f82ae41ba08fc03f090a1b4c8b3906f20e6038c08f40bf817e027c20480a71fb602fc05180a7027e23e479f413f80ea02fc053813f0a723f640638c9f1fbd04fe29c8dbd1fc102fe0a98075017e100c0dd813f03d208a41218851232a0a944528fda854b0d2c8ce838d161a3fba114c40302a608a401c8851232a0d2c6468fda8453100c0a98edd1db63b645868207868e0e344c441e9827e08340f4413f8806054c2a08b7911ba24541e9834b032e0d8c1b2838d161a04fc88841bb817e01d405b84090376081c106c6d3046e3f72103c15300ea081c7f48edd0c5a00e423684ed10a223747cb8cf10a960832103c15300ea1b4c0de80391db63b7c06380e31dc106f62468fdd193e07920ddc0b70812100c0a985410da623741e9834b06c60d941c681bb037a04fe01f848523f2150409f41bb82a6150446e83d306c602dc2048275037644640a984030a8223741a5803f10a2152c5bc8927131618b468b80d70d0e16dc1038229074e15744d1922f0fc506ee0a984030a8223741a5838d07a60d941b1803f090a47e409fc95509f604fa05fc0bf1fc202fc0dd815300ea))) (q (ReplayFast.packedGroup 6 0x13e452f870d05d2025a049c03f0182267c48684c522aa0d4203dc743042e0bac69c80ba80ef3d5405080b7007e054c06287850a5e19e43b48477200901a68f5801a8097000484340258036427a000c04b004a428c000804b00a90006012804b0002428c02cc1c100350156016909e804b012c00080250eae15d4921807b0a16427a012c04b1f5e012c8548575012601dc01286e10096000414a80d30dc20154034900900b2132c41040d3809601dc0b5815501260da4012803b0b82088c8a7891f12422ebc91081a51a620e341fe8aac81270004418802480ff411c31690aa80ef00943708001061e024c71e88d51c6a0a3c157825280d3401c807868920110096012804b1f5d0096025801b213e0094025801b213e012c85186e700020d5c025806900b20004177815b011a0f72034c00100d2057c03f406980b2012c000815b149a078c297815b05de49543a885b500d24134373805904a2144411382f300ed012e00084950095025e13486b10d7a150c17b409594c2174c21b4093861e23541a9817e80ff0ee44da852100b21b9c05b8e3d0c0606fc2ea852a80d3016404b404b8096040c000404b80fe01a400080951fae012c7ef809324863f6a049c2ab1f2216fc02181171f49012e7eb811f1fb6024c0f085e50096034a049c11f1fb600040498f9102be0ee4135829f06f214e2049c0931f49047e28a877d1f49025604a811f2486000208fc001012a0aac03f80690682047c6038123025e33344f782b8825f145c00183410b7e162434a895f13de17ca091c33908d1047e00082ab02d6029c0fe9111023e409204ac06900fe04bc04a849d0002093c02a85ed044a39040b582d51786088c0ca902c812b04bc04a807f00d2127400080810042008c002803f0682048c6668e410262145c41f8f750d4e3ca2098d11110664452091c0030b7e04c428b8695024617ca097c06900fe0254002803f0002104c40a816b044a04bc098c4690122012c3fb409580d201fc0988094832b40bc3449024812b00fc720816b012a029c1f18915222a065c895418387b240ba098c00110620004209881502d6089404d80a70fae1654888407f800201fc081c875154501fe000807f020504b60518fa4820721d4532407f80021ee403f80690002056c24e80b70262040a04dc15502a23fea03fc0690db6000405b807f1b1a089447e803f16ae02560aa8b7880d300040348095147609141a082ff0552440c1ac8fd4812b01640348001012a009604d8024812b1fdc297406980d202547ea410582a2249204ac06900021b9c6c68a6480d301a4096405580aa0ee45864069812a016437080690002490c1878827161a0ed434f8735067a101c0824095812a04b636d80011b1a27aa03fc0b71c7a1b6c0af80550772065420d807f0525025604a802500021b9c3698d8d019e070c0b540e99b1a068204ac069000203a404a80fd835e1d4455140e980021d5c2854095800206bc3a880590dce38f405b822704a20a7417980950a220a942da80778076274c03b85f920e241dc32f9074812b057c1dc841b136a01fe295860280eb201c0b5406989420006000909300d200047d740698002411c03a812d0002428428b8095215601a400d807f080618bc62392270446401203fc069000a04b404a80750002006c85590a92142086428b900500aa0752034c0750002006c07486e100fe04b403a800100360c3c04a803f02d6326448a8183002a0b3c1fe805500d2145c0cb80fc830701d4000801b061e02544898b0c825b01d4000801b061e025405b88d514d210545e58ac481fb403c82984ad217d03a6000809500ea006c85590a301d2428427486890b7e42a4623900481d301d400080952156006c123830f00aa235480283fd09be411a065d0051a2e411a05fc03f03b1025603a8001003612a400090a300ea000404a90a102d6145c0ab803f0c5620fc854801b188e162480240958b26428c8238dbd0036025409691eb0e8607cc2974095807e006c3708b9d193225bc482926103d242a2034d0b12012165c0eb4001800201a47e3400180d2032c05f807503c2012c47c80011fae07840258fd9012a3f8407480d31fb503a651f85b103563e4204acfd903c2012c06980011fae3f6c0b5851503c21df40dd8fde8003078400282a91cba05747d28f911fb216fc0008fe10c5a100c06b8c81124e3f7c35b86e5233a1b443a58fdc80030784154815d1fb239747c880b10002301c7ef81e507361adc04a4069819602fc03484f301d2012c47c40e980d2439c03480cb01d213cc05f804b00ea034c87480fd07a2236c1c240fd80ea032c03480bf09e603a487281bb037903a603a80cb00d2060c2794069817e01a402588f900ea02fc06580e900d203f428b8023000a000c000804b040e13f40ea820d1ee107560ea8b0c841b03dc536420780461b4c4e38f7281fb012c47c809080d303a406580bf00ea01a407e910f223e145c0028a9503ab0e341db816a81fb008c02581d5040e083427486890b5a16fc069802301fa3dd2106c04b01a63dda103c1d50a2e1274040812283ab012c04880d3093a0204888851d0247098c130825f05622a545eb828105122faa072c5bf01ad01a603a80cb01d2048c53e80e900ea02fc0658123037601d406580e902460014001800100d2145c0ea911905d6) (q (ReplayFast.packedGroup 6 0xa5c0ab816701ea22fc46e827b0aae1ae2097c32903120d0403f8157005e0f1c1728bd503da05fc139829704920d840b38f290b0e3dd483a8fdf13e204bc6578583205a13142d6818d224505c60b8809e825b0a940968f3e82e30ca4017832d020e055c0178189035605c41418fd682e33f5c7b68f21222a007c1cc8170827b055c022813c837708444ae865517f61e8204fc02f00ea0ca417082e517aa06ac0ca8273119a0a5c09d811306c206244d98411013e32f417984dd04f622fc45e919501ea0e6447788eb02a606ec83c40f58b0e03d490141bb83760e6447781bd91d6054c83741bb9fbe3dd4891844d1e5106de28d91068367147488841ad898a04ba09ec397027906ae1708075032a095c089841103d5069614b857104dd04de46b88dd22aa260409b419d82a623aa0cac2db056623da0bfc0b322f505f653a8699158904ee01e813a82e7205c4c24149803e05c20a1c40319e904f668285bf018104ee0228a58826f3ccc89682331ef5025636f8094826700b40d640c5814e0312047c6d9011d04c6016813c825f007c0db412389fa42aa081c02d08f103763ab85728197096409940bb8e96052204ec1e7000101fe26d807c80eb0ad406e4069833a0002025c02d1fa900ae3a791ea800b3ebc03490a3009601d484f800502fa00aa002c02b013a06d400280cb214202dc85281030ed2424c855900500fe411c20180ba82070bf401e90ab0a5e037c071812e81970014015809d036a429409180b702061da485580cb2125040e015809d036a00148528123105e0bf401e90ab026e04ec36c80b705fa00f408181310a22094402b812e82630bf401e81310a26255c32f41319e0a05ec7af410385fa00f477d81311ea6015c081413b81be04ba09bc065005504c6801909b0b820e8c184412fa126401485483970b820c22091d09502ae048c7ab846b0732038c8584123807a037c6f19008800b00ac04e81b509b601f40918005214a42ac29782fd0c52037c80287d91df9048e054803d214a0bf428d81230c520c6c225815701c6426a091c4db00fa02a484e8f0702ae11cc0bd900f01be3d8208fd1bb1f123df204ec02b1512077c85081df005600f4034809d00fa047c00284e3215614bc05780df200a048c5cf90a88247144c4938104823f047c054803d091a02740ef807d0dbe1d0c0b58435053210ac67184f90a221644007801700ae1c4425b83f305d60ba410f411f8b2602763a89188805701d484f809d00da428404e806d0e8201f4054803d0056048c08f852f091a24540b58f7d2149048e015809d00da1d043e980b9105e05ac06f8123214a086c80240df80ae26fa015c09d000200ac036874100fa14bc36f80a9007a047c246816b0c5610ac14c8ce30b22144400780de805702740368741000205ac417806d00fa00f401584e314fe1fa4854402b8c5600ac36f80a908560a6422785910a22037e00b805707e6082410180de824718ac852900505fa1f6409b411f82ae16aa08bc15b0cb5027603a909f013a42ac31480a909b600f436c8327023e045c2da8123243e16ac1d0816a82471b6426d808f07b9047e0008977042e0bac0978457063a12243a482870e21045e36c8057024e14bc22740f18e861b640a1409d813a4282070c15505d9027614e809d00ea427c0ef80b70b563d5436c87b9214a028407890a9011e0bf40708efd0b6a411c02b815502070bc412840f18a5e192c4bf409da14242ac0008075213e077c20c80b702ae0d0401e8069053a429417e8f55035e02843af809d0b6a0e5c2078a38813b00f40c580f102b22a040e48aa50a22088404e407580d2428c000908700ea01a408181170246047c098909b082611ea098c51709b611f208fc1570a2e00fc08f84db09ed048e03480750206045c00d8075104a04ec412883d0b5a0cea08bc12309b60c9c28b84db007e045c85441238246136c193801b0dba1d2c28b84db007e1f1c098909d06d21fb48f988b3201d04c600d86dd0152145c31480870fda16b484987b72009048e07190a902ae145c26d803f022f0da441f410380ea040c544801a820701d408b8102823f20fc8544103823e006c36a85ba81a7040c069411f823e42cc85885bd073222c40b5411f8c0e42a208bc01b173e01d2060d1d3240e2314255407580d2428c02580c1022e047c03a90a8823f29fc00d41178b86030203ac0c100da16f43998901239e01d2060c0692146006c0978001210e03040ab8123016e006c098811723d63d540508aa5023d04c60ab80b7007e07e2091c0c100d2428400d90a3024604be3a1821705d6297c38784331561048e0ab80a90a2e0d04855868909d202fc1ce90a90b5a16fc29785910b6a05640e683b30365047e01f8541117e047c288884114ea1e6c17988d10649047e24287430dba248c262891d06420bcc3cd8ac4818318640608117816e006c04982f301a6040c14b90a9003601a400090a3045247fc2e49086820714cc3a183251ce218542b285051a6613d2069cf7f0fca0bda060c069214642a48508689215501de01e8403076e05cc07d91ae80d3015403b875900d102ee053887e80ef143403b40978b3e253a049ca75158a14cc5e582c480ef42ac8548059212601a43a7804b012642846c28077208d024e854804b00b2424c034874f003600b426d87430126) (ReplayFast.packedGroup 6 0x7160338397000a0f5c12e91c4830f36fc5ad41858016019c00d86d50016019c00d80050abe1afc368410f821e1f4c08c410f80ce136c0c2810f02d50616033818502ae136c0058005068201f4059817f003a22a477e8331006e102c0c48186821f019c005800500a606140598cf3030e043c2fe417d93522ac452f413982fa2f1a095c3ff06ca0d2208cc067213e002c88640eb880e103424140c9862a157c06481190a6e03ac11c80470f1903263fa853701d60c5416587f10e121ce204ec09d02a6055c82e409da0aa055486140338066031c37282590139031e01980e3062100ce019825900d24302019c033018e096403480cb218d031e12c8069219e096403490c504b201a4865803304b201a4863803304b201a428a86d304b2433406390c903ea03444e38fbd0c364344059877b202606ec056803910163d8a063c497218d00ce12c8069218209640348033087a096403490cb00660964034810b219e0964034856f219243147b180c71f7a02842ca86d30b5a23cc86640c79402434436990cd079e415c1e19012806709640348033018e03240958310818f042c09c845f062100ce12c80690066432c86290d1219e031c82b41c393be416209cd0cb04b215bc0e181391ec5070e86290cf03f63ef2019cd7104b201a40858f6304b201a4865825900d200cc09cc0a11f7900ce05b825900d2042c2b7803304b201a482b403384b201a40198fbd0272345c8094139a1c2074480b403380ae05643b490d10c5a100c13b88510066229c4c58fbd0d023c2a019cfc500663c4a085c9770a1225744fd81c50272042a0ddd0130ed23c2a0dbc4a302d506ae0338326830f019c854417580ce428a061c3df018605d447980271339030e23d837f02b6030c2d28431030d067603386d30009065e0339092832b1b5c17d418d87be3c9a0bdc06702d504262e28389141a1b3408488bc82d318ac1f14167860e11d20b0c4030c5a055c8e784cc82930ff43354145805a0df20a0c0e3151244aa09dc1df05ca35c471a89bd08ae0c7419988f6826f00a44d94135a1c601fc78a4121977a109208ac015002e196a077c045123103b61d58a1a812f2d6c872408180a607ba038c27710a1019e038820b17b2019a03bc1dd02ba1aec04b407582c22a1c2ef86911289019e017817100ee3f1c0df806700e201d403b802d027600bc194814521c63c548778f6521ca418428b8121032e24348fc810105ca0bf4076827280ef01c40ae811500ee019c7f08fa50806054c03880751fba00b409d81bf1fae0ca40f6862f0c1e03bc246808080ef06fc0ca806700e20ca40968075005a04ec03b8f1f221a44248818f6b20d6007c201862f19320674040c98d02cd01de19482e1022601dc3a1845114f101de038802d01020b840898067005e04b40a08169026a145c03b8f2b22563ddc1cc814880ef04dc0a980770c5e321c1cc858682d3208c03841678ee21f8209bd07104ce41d209ad1172222099c88a411596fa059a03aca6301a223cc09a843b0d1609e433480750c8d03d6020816880e32f640d58329005e05c41708067005e092409680f521ce3f6488f8f231ede41bc0a98121003e100c25c848501de330427583610cde09c40e5807081eb04dc096824900ce06fc72080f51e2a3d942e58fc720c2049487284ff022a25242d6851121d20a1425740f580ce04dc0968249005e055c1728d4117aa23ac07a8273052e0e5c1b08439037605ec2e8413780ce00bc09b90ef0b963f1c8718125017e063209bc12d0492019c0178157037e390409b82e517aa23ac1398297072e0d842e881ba826f055c096824900ce00bc0ac82e5050a35045ea8273052e0d8421c8743037615b4313827707a624443078137036e139a0ddc48505ea03ba0dbc517036d06ae0ad809e834b028c238419d82a603ba04fc02f06f6312417081670516027a0ccc1df052105ee37b865282d30e5c8d8409f813e19ba0b3c02f07020fdc13841078166198c0b485690e0901d6083807481db03b48744109898a1444168410589820412076c7430871027e6ea880e80eb06ec076886b12ba042432a4067813e280404f820b013e00b403390e3013e00b4033906b02a606ac0c4804b069e442a033c06721ca027c3ac815d005e47bc0d590e900ea3f1a09ac15d0b4a291a03acbd5052e04d2033c045035606240338fa51fbe054c0cc4067813e059c8f781ab031205ec1cc82e100ea0654089802d010205740178bd9008a0ca40a08067033a3bda033c51703da01143ac81491ee23d3c17e813502a6214c03388ac829305240908153140641c422e842282f70ca40f680450eb2057401790752246054c24f824b026a40b40d2858682cf027c194906d07ea054c7b691ef035606248888fd7222a0bf428e8a0f073223b40bd8393204a16b442c8f20813f017c0b3809f21cd059e02f81bf02ce027c03e82e100ea06ac0ca811308220ca42e590e51f8e32f48308313060a43a20dfc02f065906f6017817082cf027c0178167031b0cb48724167813e438c022802f02ce3f1c0b8c0b31365059e871851720c218ac8f485b2828f01f478c412fa1ca077c8744107820e26444ae86550566148c0a3409f831204bc04f8167068201fc88e8f23073200dc0de4167825e00bc196910e825f027c097817081eb0b94139836117aa)))) (q (q (ReplayFast.packedGroup 6 0x442406b85c1173e442a044c065012e0e5c00c88e500ce004c020827f05e6022c14d800b02ba052c36c80890d6e0f5c1a5825b15e60302045c005213e14f485240898016474c352809702ba019404581df03fe449406b862d0bba16b40448fda8117002c033815d012e15d4032815b002e01f47208295229e338c2d68469222e444404584b91fad01be033806f013307fc0b5406f812e01941cb814b0696019c201811900de002c4ff9125028244a2037d0a919e642aa00cc097174a0192009c09700ca0e5c033815d0296057c8a591c5002623741eb834b038a09741fe855f0035004e14b82f300ca05742df8097072e010400b801302960064903867910da2c8c1c881a3098a144411080fb039601bc08e80991da9057e032815d0b7e025c1cb8041029622fc45e92070cf2474c8ca886d1646067c1c88a430afa0f5c11d85fb0aa219f432787751bfa0db2060d1d302ba056c0a5807d1e563c847928b5b0dde16b40458ed4812f05740ad809721c61b641e3909301ca430400590ef00ca01040a5862505a643b42e083a30182474c2be8b5b0c36439409781a906120bf47e340c180ca056c0ae80e52182025c87186d9078e424c31282d321da0e8c2e0800b21de22fc4b785a112c243a204bc15b078e424c07290c1001643bc0328097117e25bc31280e321da16840af90e8812f01940ae85bf02b60f1c84980e52182002c87780410296474c060809682bb057483781af02ea002c6028065037627e488f81a51edd06ee6028065035e0e5c020814b10f905d60ba81af81ca43220d3c02312c9056611e8f7480cb0564032418982b6005c0a5803303be066c86380d31e1505864bb8d6d12ba1ca4085406d8e960582032c06500ce005c009806c80cb019481281a7031201940ad8017029606bc05590052046043403e80cb00d218ac15c8eeb0dc60b7480941af96d6069c0c4902301961b8c49441a7831201940a58069034e001c0d79025202602ac0528f470da641cc43e839901c640b20d7c06516d602ac80441a780d206240a590052026052481680e30b6906260ad9018829301141a2406d880a404a032cffb0292408c6b8815b20320394809806700da40bc802814920461b4c8158f91014e0dd4032902c829333040ad9019002e004c0c4814920250626033806d0b6a40bc071862d0806020c816415f874617144b04149880a01a2072c1a700d102c67de908720ae18ac05890c10312433c06590c50b7a20f2058d05706821d04024407f9b82431438b85750162059c843807f1e1602ac315815506520a1436c862108c221340fc40b181ca02c47de40e59b824314029874121a216c486280b11f7a02ac3158155035e1b643a88207219a262c36982ad0292421a058c62b02aa20cc4fa90c51222473c49a857b0e8243446ca876f036a4332014c0ab0b7a00a427481711f7900a600e802902d200e4785405f80be4302024d0c52182071c0af804914664342024c0b1210e18b40248021037620ec572404981ca404c0e8804882bf43047b180a30ade05540af822d2025057e843815f0092086c0ea40e581ca3ef40e8c649021503962df8155014e2de42ca89272196039436a91c921a101267de908702be01240dc81d080930074424856f009239a20e8c7b9219d071e86090c502aa421c863862b03a23ef45d081fd0b12145c41f88490ade404c8678b4f0092071c4ba41d1a18e43140e890d1022f02cc08b41d183a21f4c84390cb0b6228fc86790130da61d5c1de80f3032a43320e8d087016602ac31582cb01d60744175856f09da404c10dc3170621086684381e506821f4c0c890c704323ef42af82cb062a10bc20a845b1589086605584030c5a421c0fe84df109206048094191a10e07942ba86d501923ef40c8856f0da606e4866821385a6433a0fccfbd03f2404a069c0cb0dc6136c1a0807d109209640ab849d018e078427b846080230b943a189a902fa040c24384330022034a108c6d3210d03be0778043111508360af831684171ce43d7873684131b4c0ce4207a2fe474c41642038156342a100c403014e055410082c880e3055403841818406088424c832b071a0602101c601065e08d20fdcfbd03f302cc5d141eb83d6434c28d90d483d7147428b90d883d3059c0cec01b211100ee01d80411f79066e0ef807c82c73f847ed8fd70b623f7a081c2e51a45000608186d7000236347ee40018206066c0f480008207058c0818fdd03d6066e0ce8fbc8227044c70283788207040c0b1c75d02c63ef403380050da63f748f580ff0216030a0b1c02d00020a8c0b186db054e0c7c0cd8ad30c120e0a0cdc8670c220e7a0b1c00102c6066c1b741f386f6105a0f7c2a705420b942008b71092209b20f5c493000107a615183bb12f6173c20e41e780ce002c00241e1a18a14f47de409585d602520b3c09d006504fe0a9813e81d703ac069c2cd059e0ba426e4093816e024c3d5816711aa2ce40f04093816e024c0b382bb01a5059e18980b709060ba40b389bc8323077c4ae850905d614cc0c841e58682054c06341e39ee202847ed41e1958a116c24182bb03b904e622d813883bb0c943e4813883b3054c53b41d7816625e20eac1d504aa0ba412b88d483ab38d415f89bc80c302cc12a82cf00c20d720e8c55f0daa0d5436841cd80ce01b20e4c05107d1) (q (ReplayFast.packedGroup 6 0x191200cc00700ce1b4c4f58539154641cc3dc81b9224d00563d18106801f1b5c1d687c90249002643d8a8b01e1001e0048285001200bc2028006801301a4003c0351a8200d400390d1002a0024007849d1512025a003c0150012027401f800f093a026486387d3005202fc0318fbd000e00c402180b3003200e404b4019807e0054004809d0132431c0078029017e3ef40598063008600c400387d3003200e636a855f062a2ce420a845508b6116439d8511010e16b406d9012803300a40318031000e00fc00a8009013a0264863800f017e3ef400c80e71dea3c24787804d02a2244405e40298132431c007803f002a000c01c8035003a01b40148171218e18a424e807f09ce017c488406d806a00e436a8099218e00fc00a800f042600a6860802920ad00e604c816b045e15bc01f800f0132431c07284c91f7a16248094019801e017401c801900c7026486380630156080c194816a80c700fc00a8009013a0264863800f0c5200d442884ff0b7a017e860905700da433a00ac03500be0d0400a803e80bf00bc0314035806a00fe00490c8806b0c44843803517b23c2a01ac00f00ba026486383290c42415c0fe81bd1f79003e04c800f218900ce3a8806108fe123c243803506e604ec08983fd07de1ffc3c1859110b5002601680092189004636a8877104604e45624009801200ac00490cd0da647bc00890868013017c8668009219600cc01f8099218e057c07b403f805a00fc0e180e71f79057e04c90c70652080a081c5150f0e02c438a40338132431c055810301ed0026865802d033a02640b5805f219a431c07f80ab0066002407b405f805a0824865805f0eb243443aa875d0132431c28a90c1084e433a02fc10300be432a081c03f0072057c7de405f8ec22f641948621005e026486383291ec60294081805f0499040e3688bd50dd6040a0afc0e71e1502c62d6861b01610576016814113fa23ca038c3350a1e126c0584013802601c2089c01302250186009806082b7004c0bf4151802609da0a5c013059105060098336827f004c0e7413b80260de205dc013017504de009894a8253004c454412580260d7a08ec0130e150456009838a821f004c2a240fb8026234a078c0131c1503be009897e81cb004c437408d80260232069c01323ed031e00981288163004c2c7409f80260d6a04cc0990162027c86440b1813e031c058816101864302063c02d018e027c05883a520ae1b540f240c7837e027c0028deb033903062808747041e323a058c09f219a06fc10840998132027e0f780688133027c04c8015802a012482b409f802602dc0588137013d02c68608099837e02642ba8005019200540ce409982ae0d0401981df20ae0644862405fa0ae054c02f409780d207a2048c47f03b9023e055816881171d2c0ca4089950203c203fc1eb0d5901de0f38fe080df06140874065804e01da02bc13f0249013624e80ee8077019c048403580262b8a00bc14f07990056007813b210e1b640ef802d0da61b44866875102cd003e36c90c7005a4324007901300ae005400b90c100fa3c2c069908700ca1884785802d2192055c02b846103f5005e0168ab7007600d400b86208077431c03290c8806b00b4864803502aa415a01ad0c7156e005c785802d2192433c02b849d08c20784865807f20ad005e00980270252023a00ac00f01be404a007c013218e00b40078015015e1b148e490d11a4e00d400b88a91f7900d6009809f045d005e00980a9005a432405786c51e1600d43ea89a1219e490c865401580263d8c8638015002e3c2c013812912fe00ec82b804d0ade0dec268404d805a376486440178026431c052802d2192054402e8035003e027c00b83d51a4e113a00bc01f218e00b48648fbd0162349c2304015a18e3d8c052802d21920054018811500a601348688d271f7a18844d087d52196433c19180ea801f431c03e80170026003c029905721823c2c01a802d21923ef4142822f040202c4868401780fa3c2c01a802d2192431c00b8dd920ad005e009808d0c41004e00980e502b6052c00b80c700de127400b801301ca0f1c0ce406f82ba039400990c5012e06241e3908680cb18ac82b40178daa004c0729057002e43141e380e50026057484380970432434492b8310802f004c0ae80e520ae1b54032815b002e077c0cd90c71e16338c01a88c3003308bc19486208027057404b80650296019c02083970026006445f88bd0cf2474c8ca808900de17042be823b0131022600c91ff0026019c0ae80170112001484f86d9208e338c66d90a08113025c032839702ba006445e919507ae098c369800b011241dc89481f701c644aa044c09702960064032839702ba1b4c45e9195069624ec201821d20ea038c83940198032004c033815d002e052c0448005213e411c36c8cdb214218ac05582068113025c0328397008209fc04482f311ca019c0ad800b0da60a6c04586d901822bcc03e8b3d05290306044809700ca0e5c020801902960574369808b0db2239414d800b19ae474c03380e5002e0d2c12f88d90d6e480c4c380fb03ee338c05180c11eee058488b40fb82d6336c7d240c182ba035c31685ad0fc625cc40b8f2706763ca2045c01302ba019408c906b22120b5c071910a8113019400c91d30026019c0ae808b0da6022408c910720d6) (ReplayFast.packedGroup 6 0x6ac0c3857d098a247c4b38793019e006a02fc067064e00ca02dcf1f03ae04d2028cf2903ae43b2026c49300d100ae015804d016a015402d8051023a3c7a02dc001016a04747914055816a047478a40518002073403380b50192006c4bc8f2b1e4a01448e98d9d1ded01464b784d90da60e340c6402b816a047405a8f0b005601a2026c0b5023a3ca2025c1f300d100c600380310492099404681268083037c812402f822e079a016c11b00d100ae02880d2802b03940914011a142002c88b400981ea097c0ed4001802200bc26d80ff005e001c03384db002200540b580ab00560004059875d008200b4022800900aa002c8159129015a18bc08e804d0a22043c2d69176802b0044015800101660104003802d008a002401780152056013c05681ed13c205bc07682b6805700443ae8041005a00240038055001600bc26d802b002a03fc8159129087e017c893402b8382004200ac011008200bc26d80ff22410046008802f005a07d400a802b00220104003802d00aa002c01784db00ce05ac0a98c870c5e44a2015c0410012001c02a800b005e136c01084bf20563c9c03a9126802b00bc0088041005a07d487540118022016c00a801100823f743a78007005a011402a800b005e3f847ef91eb07323f6c0bb8110802b004402080e31fb900460158933003a0044059800700aa002c025874f023a16940568a87002a001c0168045005e136c033816b03da054c2058070802b0c5400a804c809700b402a802b00220104003802f09b6019c0568f73014a208c8938343029100ae0208009205600ac02080092056001c0168045005e136c0339029085203da008c009203200440038041005a011401780ad21d643a410a8f6480831b4c02a402d8082002402a802f000e00b403189eb0e9e23cc06891eb0b5a04c430d91070732200c4b0804b12e202cc8ff82c300fd010641184d700c6002401784db000e019c01681c102d618bc02090232216441c10682b710060002031c007005a0462004c823005e136c003806708520022020c055005a27aa004c009000e0104017802d00c627c4036807b00ca123448290ed21c6231c874406580ca01ee01784db000e019c2eb80550012001c02086d30eba01b401784db005a03fc4f58103224101c6016910b0206448a036c1c1000e002403189f1000e019c01585aa80c7001c01784db00ce175c0314065800e00bc0a7804100aa002c01690ed21c643bc1d185c5022201b4874406386c20024003804100aa121412e91550f862a3c1c4838d143643b202dc0011f8d00260c5805b000e0154005802f09b600b44f5874f0b4a208c004405b80aa097c369801d00b6031c00380411046018c0328a65224e283c8904065800600bc0fa82d880c7015401180070daa47ac08483a500f63dd202dc055000e00840168f1f00060104017805b03623c9202dc00700ce14bc13a818b005a0234658805a80b307c43314055800e019c00280550022006a026c3150166198c0278445041500be003806700c6013401780051bd6006a017c06500b200bc036c6d5074a1892032c75d23d60166003806700c6011402681cd00b202dc42e861b10f20ff403282750216030c36981a10b6a033c8398f730f72053489381a7121d019602680b700b22174319875d000e07342f080c100e101664118059000e013401781cd00c6019c2d588f321da43bc87483cf0b5a130c7e34059800e013401781cd00ce208c02c85ab11e643b480c8f1507f216b414d87ca80b3208c026802f000e019c03285aa805f01640718007009a01b402c88f3005616b40e68063010e12fc045802f1f49022e1cc808b06d64492045c0c504ce41c2043c04d00da0164043802b00c63ca483a8021005f054c0174087809a01640718065816e1da4003827502ba05840324059809a001c033829d00b2013414e806d016e001c0e680670ed21b4c53285b51ee6024c1cb814f004611ac067406d809a001c13a8deb0216013405b8deb023a001c0e68063008a01b447985ad010e41dc8388ef701c60a6c83a83991b2209f2043c04d016e01b40a0861b1bd616943a78063023a001c033852f039a021c14d808b1ee23ddc1e78823080605647a3408b82a6001c0e6804503b2028c4288a8f1f7e050c1c682f32256022c46a4087809a02dc08e800700ce14bc03180451d92038c0ec8f2880db013405b811d000e019c02cc52f11fa01340038063008a1b4c4118f7303b2449a026c05921ca001c0368067005a15d41a1804c80db018c003806700360014008c55f062a004202cc063000e019c066805880c7018c0038067005a01b484f800704ea00b40b080c313d501b6016910280c700b4881802d00c6438c0038055016e01b203fc02d147a3c7a036c1cd005a27ac4119107221a0504479910b20d6186c2d683991032100c4b089690fc50156003806700a9018e00380671bd60014016802b13d5017e17e844b0162130a026c00700ce443c8818823008a44541cc814910fa0fd40b54043806e3d2a01fc5bd09fe3d9405190608073121c247812107e2027a01ac007007a442c0bc8f6a805f001c13a810b039a00d4017912303c6052201ac0071fbe04b40a4402f805e3ddc50a912a805f147417e804504ce3dd463980a108d623744aa8485072a0e3c095872323f205b408040298d7a))) (q (ReplayFast.packedGroup 6 0x411a00fc00700ce411c0079061000241d4003800b003e41bc01d86070266002200fc001000e003c00f8009027e092483a800b00ce09d402b816b068a0664175812c803f000483a800720de181c01d4019801e43b40659114801f006492180290056026c003800f003214f4017802b04ca00a4033800503be1b54369801f1b1a40ac8948539224e04142e086290152097c27f402b805600a40038067001e006429e800503be1b5401786d3003e3634894853901120254314803d0a22202c7b9402b8052001c033800f0032077c1934029800e019c00780190a7a00a400240198002003c00380670032428c014c00101f90066003801904ea042c0078019000e00bc099812d000e019c0078019005e00d409980050da61b646c690730a72033c793815514090066007800700ce006400f90a08033003c003802f00ce1b64074800f00321b6409480b301de056c00e8053000e019c314816b03da055422780371dfa1b4c6c68f268033001c0338005001e006400fc1b50f81006600c800700ce001400786d3003e06d4793401f801e001c03381b68033001c033816b0002001c0338005004200dc01781551c8a00a400c85ad003d00a60038067000a3f5c5119110803f001c03380050da6055414d8021006e003c05582991cb6144445f827b05e61b646c6897709763dcc0d68a648033055444a84ff014e3f5a00ac00700ce18ac0aa8c870b12048c2f984c9205d003e00a802b003e006400a800f000e0024017803900523f847eb8fdb147e28847c84029800200e400f8019002a001c004802f0076390401483df14420e34812811f205100e600f8019000e019c0078005001200bc0b18001000e00ec7208155014e00a40c180391066281488a8f2903fa13241714039a2223724891402995ca1fb40d9401f803200543a8800700ce003c0028009005e04541fe801f07be0e3407180291fc23e947ef8fdb0c5a05546d54029800e09d401485bd06d641c40b08371037100a6003827520ea448c0b0815505c6358200fc02b0029006600a875123d600040078fd9000e00bc88f8015001244641ef851d05fa0e342d1837c802b000400a8007005e019c0078005001201145328aa30da6068405485170d1218a45729177224e139c2da85ad0eae03cc1de86d712220ff40b987ba802b00040038067001e001413a86d30f8205847b980230031004679384c91ee5003e00080110012001c017800f0052010c3a8806105aa390401d847f091e02ec10680a3027617b41c683eb07da0054000801f000e0114033801b053600e46158a8f14e2063c81340438002007c05c805d000e0114017806700862a8c3e081a10c52029427685b5008e033c30b816a808f02cc003802f04ea0b2c18a80eb002a024411f8230808700040038045005e019c85190ab00360cc485082cb0abe18a416f80dd00760f8c8544039800e01141ef838d007647147a188be805300040048011001e010c00380670192006c00f8045005e075419186d30052449c894848120e500a600081d506460024008800f0086001c03380c900360a6c05c805d016600bc3a8820d07be00e401482250bda0e341f68a6f0e0a01e403589e88087000400380670192006c14d801f03aa0c8c88e8aa3041a41bc07c9026801f00040088009000e09d400780c90086042c7b740438002001c03380c900360a6c017827503aa042c1918f771ee23dd42de88190da61f2c7b9820d1e8d003e00080110012003c7b7910f0002001c017911f00ce428c175897720de0b2c179911900863e2405e400f80220024003802f008e01243ab806101761b4c7b982eb001d01260238007005e0054024897700760bcc0aa80430dea22fc05591d3222e367488a40499eee3db47ba85b11ee1011e0038067003632c47aa403b82f6001a008c34100221d5c1918060806b02dc077400f8176121c0be800e806704fc004402b8daa3632013c00704ea0582004c00700ce427c4f5802b006a3c7c0138009000244140ab800700ce427c13a816101c603ec51d8032806b001c033909f006e008401a80098012440a01ac02b000e019c84f89eb04ea05840718f6b221607648354033806a3f52004d06b000e00ac00080ab220a055408c86291cde39ac033909f080600b478f81810012408a016c0ab02aa00dc01082990856225421a834503a6153c2fa867f0cae0362015c00121c64414003811900ce427c4f5875120d6055431680331faa029c0168a05005500b6000800700ce427c08c910521c627ac835862d02aa00cc7ea803d0ea209d478f802d2206058408a8a3b07fa009c1bf814a805b00040038067213e046488290e313d641ac31681550066038c033800522163f5408c813513d618a43a88803005747ac8834011807600ac2498011005600ec6fc90c080570044015802d02d601a4024403b802200ec0348f0a807700440e48f0a805b0004008803b1e1a00b478d403b800200ec02690c28077000402590c88023000400890e70002075c79140158abe0c5453a8ac50a7e3842008c0670056014400a91031e42004402280e500763db4240906c802b00ac028806700b600540239093001643ba023c7d3010a16c428880b31e2a43a402386d5062a119c39d4015805e017c0bd804500ce023c00a8f2a80bf16f402280670c5202142d8851100be) (q (ReplayFast.packedGroup 5 0x1f400e8efd03a600dc00990048017003400f8003000e019c00090a100de42ac20180290c5602ac00280b3001e14f42af82cb062a00242178c6f200a013c02c81510a2224446c940018002001c0338003000a073406481330049000e0008003000e002c0068029003e003c0118e45002a085c47d82eb07fa10b4219871309f200440048045010610d488a8c630f8100460038015015e0034175801700460104011800f00fa00541758217003e001c00588fb08661c4c27c80b90da6000c0068029019610d40718037002224b200ac023001a007c0148155001e001c1fa80150f120d140a48037001201f40658f20802b0004011801f07ea001c0058e450da6000c014800d001e00842018015001200640718e851d021f04016807d1e4d0056014801f02aa001c0228c951cb61f6c27f8927131a23742fa801480471b4c0068029003e001c01180a30056002401386071eea038c7b9402b8046001c005827503be04cc085812c80471b4c00180070016003400f802902aa008c004813300620d1472d848d11ba262c49380210de200542fa80d68043001c00580670041008e05b86d30006001c0058029001a007c0aa8067008a181c64a8e5b124e26345ab88dd0b5e0054010d12b01c6068200ac029001a007c31684030de20f4c3f0865901a9000e003800b00ce005400185f2802b003c0198023000e002c0068029003e000c7bb80e5099201dc8178015027a445a001c00d003e00a40aa84030da618b4011800304c60f4c46e88d90d4a261c102400d8052007c007800700ce09d4006801d0056008401184e309e604dc06384c900123f1c80c858902c24392015c00f032e001a006c00f000e019c849802b000e002c00f802902aa003c8778fc70c5a00f4053800d21ca189407190ed07c6002401a8599025d003601480070016003c00f815500563f1c01e90ef014e003421084a5117e03847298e5703fa10d414c81350a320a6c0c980728057001c005801f0052055400790ef0c5a00ac01790e5015600e404080088073003c015801f0052055401790e50156123448a82990a2205946f490e8805f00040158029003e001c005800f21de18b40aa8275019204cc312800901c6042c01f90ec8057003c0038045006e002409a8055028d00a6000801f001e001c03382752146015c8738029015e05841758977221e043400b82f30156002481386f509923c8a014c001000e019c851800f21ce007c02b86d322363dbc0518029001205241be40298002003c873800700ce428c00f8f6f0146015c369911b021a1b6401a8cdb028a09241a2401f803e23f4014401f81c6007a014c00700ce) (ReplayFast.packedGroup 1 0x38067001e007c014800d0006001400090a100de02ac85584030016006c004815b00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41523 : (runProg 6 (evenMask 217) (s41523,get4 s41523 0) p41523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h74 h77 h85 h97 h98 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3165,Z7307,(R u1 Z3 1)⟩,⟨Z639,Z4839,Z639,Z639⟩,⟨Z1476,Z5363,Z1476,Z1476⟩,⟨(R u48 Z2259 48),(R Z6314 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z178,Z3424,(R Z7483 u77 77),Z178⟩,⟨Z967,Z4969,Z967,Z967⟩,⟨(R u96 Z1645 96),Z5583,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R (R Z6557 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z323,Z3647,Z7728,Z323⟩,⟨(R Z1170 u21 21),Z5080,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u118 Z1953 118),Z5785,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6799,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3866,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1347 74),Z5231,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2121,Z6046,Z2121,Z2121⟩,⟨(R Z2994 u114 114),Z7018,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3235,Z7352,(R u1 Z38 1)⟩,⟨Z724,Z4882,Z724,Z724⟩,⟨(R u32 Z1530 32),Z5396,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,(R (R Z6364 u34 34) u98 98),Z2305,Z2305⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R (R Z7523 u34 34) u98 98),(R u1 Z195 1)⟩,⟨Z1016,Z4994,Z1016,Z1016⟩,⟨Z1783,Z5660,Z1783,Z1783⟩,⟨(R u48 Z2457 48),Z6616,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z354,Z3701,(R (R Z7763 u34 34) u98 98),Z354⟩,⟨(R u32 Z1206 32),Z5137,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,Z5836,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6840 u34 34) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z534,Z3882,Z534,Z534⟩,⟨Z1379,Z5266,Z1379,Z1379⟩,⟨Z2168,(R Z6112 u77 77),Z2168,Z2168⟩,⟨Z3032,(R Z7069 u77 77),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u112 (R u96 Z3306 96) 112),Z7395,(R u1 Z102 1)⟩,⟨(R Z773 u77 77),Z4922,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1572,Z5501,Z1572,Z1572⟩,⟨Z2342,Z6424,Z2342,Z2342⟩⟩,⟨⟨Z261,Z3506,(R (R Z7578 u34 34) u98 98),Z261⟩,⟨(R u85 Z1071 85),Z5021,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R Z1815 u97 97),Z5695,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2480 112),Z6708,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z400,Z3759,Z7827,Z400⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨(R (R Z2866 u52 52) u54 54),Z6892,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z560,Z4763,Z560,Z560⟩,⟨Z1404,Z5294,Z1404,Z1404⟩,⟨Z2205,Z6160,Z2205,Z2205⟩,⟨Z3075,Z7099,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z153,Z3335,(R (R (R Z7434 u34 34) u77 77) u98 98),Z153⟩,⟨(R u50 Z902 50),Z4939,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1605 96),Z5547,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6520,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z290,Z3564,Z7632,Z290⟩,⟨(R u85 Z1126 85),Z5058,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1893 u33 33),Z5733,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2614 113),Z6746,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5200,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z5986,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨Z619,Z4783,Z619,Z619⟩,⟨(R u32 Z1426 32),Z5334,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,Z6260,Z2233,Z2233⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7136 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3182 u54 54),Z7312,(R u1 Z9 1)⟩,⟨Z671,Z4851,Z671,Z671⟩,⟨Z1499,Z5374,Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R Z6322 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z183,Z3430,Z7492,Z183⟩,⟨Z979,Z4973,Z979,Z979⟩,⟨(R u96 Z1649 96),Z5588,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R Z6562 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z333,Z3658,(R (R Z7738 u34 34) u98 98),Z333⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨(R u118 Z1960 118),Z5819,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z6807,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z511 74),Z3870,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1353 74),Z5236,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u97 97),(R (R Z6064 u34 34) u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2999,Z7036,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3253,(R (R Z7358 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z738,Z4899,Z738,Z738⟩,⟨(R u32 Z1534 32),Z5402,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z6394,Z2312,Z2312⟩⟩,⟨⟨(R u1 Z207 1),Z3458,(R (R Z7529 u34 34) u98 98),(R u1 Z207 1)⟩,⟨Z1021,Z4999,Z1021,Z1021⟩,⟨(R (R Z1789 u33 33) u51 51),Z5671,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6628,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z360,Z3707,(R (R Z7767 u34 34) u98 98),Z360⟩,⟨(R u32 Z1216 32),Z5144,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨Z2823,(R (R Z6846 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z541,Z3886,Z541,Z541⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨(R u74 Z2181 74),Z6120,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3038,(R Z7079 u77 77),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R Z7402 u77 77),(R u65 Z116 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4926,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5511,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),Z6440,(R Z2346 u77 77),(R Z2346 u77 77)⟩⟩,⟨⟨Z267,Z3515,(R (R Z7590 u34 34) u98 98),Z267⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5033,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1843 u52 52),Z5702,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z405,Z3763,Z405,Z405⟩,⟨(R (R Z1279 u17 17) u57 57),Z5186,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2028,Z5938,Z2028,Z2028⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6932 u77 77),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z564,Z4769,Z564,Z564⟩,⟨Z1408,Z5305,Z1408,Z1408⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨(R u116 Z3087 116),Z7119,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨Z158,Z3351,(R Z7443 u77 77),Z158⟩,⟨Z921,Z4943,Z921,Z921⟩,⟨Z1624,Z5561,Z1624,Z1624⟩,⟨(R u112 Z2378 112),Z6532,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z296,Z3595,(R (R Z7693 u34 34) u98 98),Z296⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5062,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1899,Z5742,Z1899,Z1899⟩,⟨(R u116 Z2659 116),Z6768,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨(R u74 Z489 74),Z3853,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1328 u10 10),Z5204,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2065 112),Z6002,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2960 50),Z6988,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z624,Z4793,Z624,Z624⟩,⟨(R u96 Z1440 96),Z5342,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨Z3138,Z7154,Z3138,Z3138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z3201 118),Z7321,(R u65 Z20 65)⟩,⟨(R Z693 u10 10),Z4862,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u85 Z1507 85),Z5378,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),(R Z6340 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨Z187,Z3436,Z7500,Z187⟩,⟨(R Z985 u81 81),Z4978,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1653 96),Z5611,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6572,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z346,Z3666,(R (R Z7744 u34 34) u98 98),Z346⟩,⟨(R u85 Z1188 85),Z5107,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6815,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,⟨Z1368,Z5249,Z1368,Z1368⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨Z3018,(R (R Z7058 u34 34) u98 98),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3261,Z7362,Z88⟩,⟨Z742,Z4904,Z742,Z742⟩,⟨(R u96 Z1548 96),Z5406,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,Z6408,Z2319,Z2319⟩⟩,⟨⟨(R u65 Z227 65),Z3467,Z7544,(R u65 Z227 65)⟩,⟨(R u116 Z1025 116),Z5004,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1798,Z5684,Z1798,Z1798⟩,⟨(R u112 Z2472 112),Z6646,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z375,Z3713,Z7792,Z375⟩,⟨(R u96 Z1229 96),Z5153,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z5857,Z2016,Z2016⟩,⟨Z2833,Z6854,Z2833,Z2833⟩⟩,⟨⟨Z545,Z4745,Z545,Z545⟩,⟨Z1395,Z5275,Z1395,Z1395⟩,⟨Z2192,Z6134,Z2192,Z2192⟩,⟨Z3046,Z7086,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,(R Z7409 u77 77),(R u65 Z126 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4930,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5526,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6448,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z277,Z3531,(R (R Z7596 u34 34) u98 98),Z277⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R u116 Z1852 116),Z5706,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6734,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z421 1),Z3822,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2928 113),Z6946,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z590,Z4773,Z590,Z590⟩,⟨Z1412,Z5311,Z1412,Z1412⟩,⟨Z2223,Z6240,Z2223,Z2223⟩,⟨Z3101,Z7126,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z162,Z3384,(R (R (R Z7449 u34 34) u77 77) u98 98),Z162⟩,⟨(R (R Z933 u81 81) u114 114),Z4947,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5570,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2388 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z300,Z3616,Z7697,Z300⟩,⟨(R u118 Z1141 118),Z5066,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1919 u97 97),Z5746,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 Z2664 116),Z6775,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3857,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1336 74),Z5211,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2074 112),Z6024,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2964 50),(R (R Z6997 u34 34) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z628,Z4816,Z628,Z628⟩,⟨(R u96 Z1450 96),Z5355,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨Z3147,Z7168,Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3222,(R (R Z7343 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R u74 Z714 74),Z4877,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1520 32),Z5391,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6350,(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z191,Z3446,Z7518,Z191⟩,⟨Z990,Z4985,Z990,Z990⟩,⟨(R u96 Z1657 96),Z5652,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6594,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z350,Z3675,(R (R Z7750 u34 34) u98 98),Z350⟩,⟨Z1192,Z5122,Z1192,Z1192⟩,⟨Z1992,Z5830,Z1992,Z1992⟩,⟨Z2795,Z6831,Z2795,Z2795⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨(R (R Z2161 u10 10) u34 34),Z6098,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7065,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u48 (R u32 Z3280 32) 48),Z7375,(R u1 Z92 1)⟩,⟨Z768,Z4915,Z768,Z768⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6416,Z2332,Z2332⟩⟩,⟨⟨Z247,Z3500,Z7551,Z247⟩,⟨(R u116 Z1034 116),Z5014,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1811,Z5691,Z1811,Z1811⟩,⟨(R u112 Z2476 112),Z6694,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z380,Z3724,Z7812,Z380⟩,⟨(R u96 Z1241 96),Z5167,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z5862,Z2020,Z2020⟩,⟨(R Z2837 u117 117),Z6867,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z554,Z4757,Z554,Z554⟩,⟨Z1400,Z5287,Z1400,Z1400⟩,⟨Z2201,Z6142,Z2201,Z2201⟩,⟨Z3050,Z7093,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R Z7414 u77 77),(R u65 Z130 65)⟩,⟨Z883,Z4934,Z883,Z883⟩,⟨(R u96 Z1601 96),Z5543,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z6496 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z285,Z3557,Z7608,Z285⟩,⟨(R Z1121 u54 54),Z5053,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1866 u98 98),Z5720,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6740,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3826,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1302 u81 81),Z5196,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2044 48),(R Z5970 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z6952,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z595 74),Z4779,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1419 32),Z5328,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6252,Z2228,Z2228⟩,⟨Z3115,(R (R Z7130 u34 34) u98 98),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z174,Z3394,(R Z7454 u77 77),Z174⟩,⟨(R Z957 u17 17),Z4952,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u32 Z1640 32),Z5577,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),(R (R Z6542 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z315,Z3620,Z7714,Z315⟩,⟨Z1165,Z5070,Z1165,Z1165⟩,⟨Z1924,Z5771,Z1924,Z1924⟩,⟨(R u116 Z2674 116),Z6793,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3861,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1340,Z5225,Z1340,Z1340⟩,⟨(R (R Z2107 u33 33) u57 57),Z6038,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2984,Z7009,Z2984,Z2984⟩⟩,⟨⟨Z633,Z4822,Z633,Z633⟩,⟨(R u96 Z1457 96),Z5359,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6308 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),(R Z7293 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3179 u54 54),Z7309,(R u1 Z4 1)⟩,⟨Z640,Z4841,Z640,Z640⟩,⟨Z1485,Z5365,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6316 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z179,Z3425,(R Z7486 u77 77),Z179⟩,⟨Z968,Z4970,Z968,Z968⟩,⟨(R u96 Z1646 96),Z5584,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R (R Z6558 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z326,Z3649,(R (R Z7733 u34 34) u98 98),Z326⟩,⟨(R u85 Z1175 85),Z5081,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1954,Z5787,Z1954,Z1954⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6802,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3867,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1349 74),Z5232,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2122,Z6050,Z2122,Z2122⟩,⟨(R Z2996 u114 114),Z7021,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3236,(R (R Z7353 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z735,Z4885,Z735,Z735⟩,⟨(R u32 Z1531 32),Z5397,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z6366,Z2308,Z2308⟩⟩,⟨⟨(R u1 Z199 1),Z3454,(R (R Z7524 u34 34) u98 98),(R u1 Z199 1)⟩,⟨Z1017,Z4995,Z1017,Z1017⟩,⟨(R (R Z1786 u33 33) u51 51),Z5661,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z6620,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z356,Z3703,(R (R Z7764 u34 34) u98 98),Z356⟩,⟨(R u32 Z1209 32),Z5139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5837,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6841 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z536,Z3883,Z536,Z536⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u74 Z2169 74),Z6114,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3033,(R Z7071 u77 77),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u112 (R u96 Z3309 96) 112),(R Z7398 u77 77),(R u1 Z103 1)⟩,⟨(R Z774 u77 77),Z4923,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1573 32),Z5505,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2343 u77 77),Z6434,(R Z2343 u77 77),(R Z2343 u77 77)⟩⟩,⟨⟨Z262,Z3510,Z7581,Z262⟩,⟨(R u85 Z1076 85),Z5029,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R Z1817 u97 97),Z5696,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2481 112),Z6712,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z401,Z3760,Z7828,Z401⟩,⟨Z1255,Z5183,Z1255,Z1255⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6893,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z561,Z4764,Z561,Z561⟩,⟨Z1405,Z5298,Z1405,Z1405⟩,⟨Z2208,Z6162,Z2208,Z2208⟩,⟨(R Z3077 u52 52),Z7103,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨Z154,Z3337,(R Z7435 u77 77),Z154⟩,⟨(R u50 Z903 50),Z4940,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1606 96),Z5548,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6524,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z293,Z3566,(R (R Z7688 u34 34) u98 98),Z293⟩,⟨(R u85 Z1127 85),Z5059,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5737,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),Z6747,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1309,Z5201,Z1309,Z1309⟩,⟨(R u112 Z2058 112),(R (R Z5990 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u50 Z2957 50),(R (R Z6961 u34 34) u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z620,Z4788,Z620,Z620⟩,⟨(R u32 Z1430 32),Z5338,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,Z6264,Z2234,Z2234⟩,⟨(R (R Z3131 u53 53) u57 57),Z7145,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3184 u54 54),Z7316,(R u1 Z12 1)⟩,⟨Z679,Z4854,Z679,Z679⟩,⟨(R u85 Z1501 85),Z5375,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2274 112),(R Z6324 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z184,Z3432,Z7493,Z184⟩,⟨Z980,Z4974,Z980,Z980⟩,⟨(R u96 Z1650 96),Z5597,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R Z6564 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z336,Z3660,(R (R Z7739 u34 34) u98 98),Z336⟩,⟨(R u85 Z1185 85),Z5091,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1966 118),Z5823,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2780 118),(R (R Z6808 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z512,Z3871,Z512,Z512⟩,⟨Z1355,Z5237,Z1355,Z1355⟩,⟨(R Z2133 u97 97),Z6066,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3005,Z7054,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3255,(R (R Z7359 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z739,Z4900,Z739,Z739⟩,⟨(R u32 Z1535 32),Z5403,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6398,Z2313,Z2313⟩⟩,⟨⟨(R u1 Z212 1),Z3460,(R (R Z7530 u34 34) u98 98),(R u1 Z212 1)⟩,⟨(R u116 Z1022 116),Z5000,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5681,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6640,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z366,Z3708,(R (R Z7768 u34 34) u98 98),Z366⟩,⟨(R u32 Z1218 32),Z5145,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z5854,Z2013,Z2013⟩,⟨Z2830,(R (R Z6847 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z542,Z4735,Z542,Z542⟩,⟨Z1389,Z5271,Z1389,Z1389⟩,⟨(R Z2183 u98 98),Z6128,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R Z7403 u77 77),(R u65 Z117 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4927,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5513,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),Z6442,(R Z2347 u77 77),(R Z2347 u77 77)⟩⟩,⟨⟨Z270,Z3527,(R (R Z7593 u34 34) u98 98),Z270⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5034,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5703,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2485 112),Z6722,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z406,Z3764,Z406,Z406⟩,⟨(R (R Z1280 u17 17) u57 57),Z5188,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2029,Z5942,Z2029,Z2029⟩,⟨(R u113 Z2921 113),(R Z6933 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4770,Z565,Z565⟩,⟨Z1409,Z5306,Z1409,Z1409⟩,⟨Z2214,(R Z6234 u77 77),Z2214,Z2214⟩,⟨(R u116 Z3092 116),Z7120,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨Z159,Z3352,(R (R (R Z7444 u34 34) u77 77) u98 98),Z159⟩,⟨(R Z930 u81 81),Z4944,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1628 32),Z5563,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R (R Z6533 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z297,Z3613,(R (R Z7694 u34 34) u98 98),Z297⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5063,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1901,Z5743,Z1901,Z1901⟩,⟨(R u116 Z2661 116),(R (R Z6769 u34 34) u98 98),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3854,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1330 u10 10),Z5205,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z6014,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2961 50),(R (R Z6992 u34 34) u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z625,Z4794,Z625,Z625⟩,⟨(R u96 Z1444 96),Z5344,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨Z3141,Z7155,Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u118 Z3202 118),(R (R Z7322 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R Z694 u10 10),Z4863,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1510 85),Z5379,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2281 112),(R Z6342 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨Z188,Z3437,(R (R Z7512 u34 34) u98 98),Z188⟩,⟨(R Z986 u81 81),Z4979,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1654 96),Z5642,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6576,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z347,Z3668,(R (R Z7745 u34 34) u98 98),Z347⟩,⟨(R u85 Z1189 85),Z5108,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6816,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,⟨Z1369,Z5252,Z1369,Z1369⟩,⟨Z2139,Z6086,Z2139,Z2139⟩,⟨(R (R Z3020 u51 51) u57 57),Z7060,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3262,Z7368,(R u1 Z89 1)⟩,⟨Z748,Z4905,Z748,Z748⟩,⟨(R u96 Z1549 96),Z5407,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R (R Z6410 u34 34) u98 98),Z2326,Z2326⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3488,Z7545,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u116 Z1028 116),Z5006,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1800,Z5685,Z1800,Z1800⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3715,Z7799,Z377⟩,⟨(R u96 Z1232 96),Z5155,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨(R Z2834 u117 117),Z6859,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z546,Z4751,Z546,Z546⟩,⟨Z1396,Z5277,Z1396,Z1396⟩,⟨Z2193,Z6136,Z2193,Z2193⟩,⟨Z3047,Z7087,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,(R Z7410 u77 77),(R u65 Z127 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4931,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5529,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R Z6493 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z281,Z3533,Z7597,Z281⟩,⟨(R Z1116 u21 21),Z5044,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1853,Z5707,Z1853,Z1853⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6735,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u1 Z423 1),Z3823,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1293,Z5193,Z1293,Z1293⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z6948,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4774,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨Z3105,Z7127,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z164,Z3385,(R (R (R Z7450 u34 34) u77 77) u98 98),Z164⟩,⟨(R (R Z934 u81 81) u114 114),Z4948,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5571,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R (R Z6537 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z308,Z3617,Z7701,Z308⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u117 117),Z5749,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u116 Z2671 116),(R Z6779 u77 77),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3858,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1337,Z5212,Z1337,Z1337⟩,⟨(R u112 Z2076 112),Z6026,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R (R Z6998 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z630,Z4818,Z630,Z630⟩,⟨(R u96 Z1451 96),Z5356,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R Z6294 u77 77),Z2242,Z2242⟩,⟨Z3150,Z7170,Z3150,Z3150⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3226,Z7344,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u74 Z715 74),Z4878,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1521 32),Z5393,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6352,Z2295,Z2295⟩⟩,⟨⟨Z192,Z3447,Z7520,Z192⟩,⟨Z992,Z4991,Z992,Z992⟩,⟨(R u96 Z1658 96),Z5653,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6596,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z351,Z3677,(R (R Z7751 u34 34) u98 98),Z351⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨Z1993,Z5831,Z1993,Z1993⟩,⟨Z2796,Z6832,Z2796,Z2796⟩⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,⟨Z1376,Z5263,Z1376,Z1376⟩,⟨(R (R Z2162 u10 10) u34 34),Z6100,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3026,Z7066,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u48 (R u32 Z3283 32) 48),Z7379,(R u1 Z99 1)⟩,⟨Z770,Z4916,Z770,Z770⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6418,Z2333,Z2333⟩⟩,⟨⟨Z249,Z3501,Z7562,Z249⟩,⟨(R u116 Z1035 116),Z5018,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1812 u97 97),Z5692,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2477 112),Z6696,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z385,Z3733,Z7813,Z385⟩,⟨(R u96 Z1244 96),Z5168,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z5864,Z2021,Z2021⟩,⟨(R Z2839 u117 117),Z6878,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z557,Z4758,Z557,Z557⟩,⟨Z1401,Z5288,Z1401,Z1401⟩,⟨Z2202,Z6143,Z2202,Z2202⟩,⟨Z3051,Z7094,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z139,Z3328,(R Z7415 u77 77),Z139⟩,⟨Z897,Z4935,Z897,Z897⟩,⟨(R u96 Z1602 96),Z5544,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6500,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z287,Z3559,Z7611,Z287⟩,⟨(R u85 Z1122 85),Z5055,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6741,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3827,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1304 u81 81),Z5197,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2045 48),Z5974,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2937 113),Z6955,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4780,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1420 32),Z5330,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R (R Z6254 u34 34) u98 98),Z2229,Z2229⟩,⟨Z3121,(R (R Z7133 u34 34) u98 98),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z175,Z3395,(R Z7458 u77 77),Z175⟩,⟨(R (R Z959 u17 17) u51 51),Z4966,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z5580,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R Z6544 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z320,Z3642,Z7715,Z320⟩,⟨Z1166,Z5071,Z1166,Z1166⟩,⟨(R Z1946 u34 34),Z5772,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6795,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3862,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1341 74),Z5226,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6040,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2985,Z7012,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4823,Z634,Z634⟩,⟨(R u96 Z1458 96),Z5360,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u117 117),(R (R (R Z7297 u34 34) u77 77) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3180 u54 54),(R (R Z7310 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z643,Z4843,Z643,Z643⟩,⟨(R Z1490 u21 21),Z5368,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),(R Z6318 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z180,Z3427,Z7490,Z180⟩,⟨Z970,Z4971,Z970,Z970⟩,⟨(R u96 Z1647 96),Z5585,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R (R Z6559 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z328,Z3651,(R (R Z7734 u34 34) u98 98),Z328⟩,⟨(R u85 Z1177 85),Z5083,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1958 118),Z5788,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2774 118),Z6804,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z509 74),Z3868,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1350 74),Z5233,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2125,Z6052,Z2125,Z2125⟩,⟨(R Z2997 u114 114),Z7032,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3248,(R (R Z7354 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z736,Z4887,Z736,Z736⟩,⟨(R u32 Z1532 32),Z5399,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩⟩,⟨⟨(R u1 Z201 1),Z3455,(R (R Z7527 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1018,Z4996,Z1018,Z1018⟩,⟨(R Z1787 u33 33),Z5665,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2461 48),Z6622,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z357,Z3704,(R (R Z7765 u34 34) u98 98),Z357⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5848,Z2007,Z2007⟩,⟨(R Z2812 u51 51),(R (R Z6844 u34 34) u98 98),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z538,Z3884,Z538,Z538⟩,⟨Z1383,Z5268,Z1383,Z1383⟩,⟨(R u74 Z2172 74),Z6116,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3035,(R (R (R Z7072 u34 34) u77 77) u98 98),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u112 (R u96 Z3310 96) 112),(R Z7400 u77 77),(R u1 Z104 1)⟩,⟨Z775,Z4924,Z775,Z775⟩,⟨(R u32 Z1575 32),Z5507,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u77 77),Z6436,(R Z2344 u77 77),(R Z2344 u77 77)⟩⟩,⟨⟨Z263,Z3512,(R (R Z7588 u34 34) u98 98),Z263⟩,⟨(R u85 Z1082 85),Z5030,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z6713,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z403,Z3761,Z7849,Z403⟩,⟨(R Z1275 u17 17),Z5184,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2026,Z5871,Z2026,Z2026⟩,⟨(R u116 Z2872 116),Z6918,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z562,Z4766,Z562,Z562⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨(R Z3078 u52 52),Z7105,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨Z156,Z3339,(R Z7436 u77 77),Z156⟩,⟨(R Z904 u17 17),Z4941,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1607 96),Z5549,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6526,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z294,Z3575,(R (R Z7689 u34 34) u98 98),Z294⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5060,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5738,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z6765,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z486 74),Z3832,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1312,Z5202,Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R (R Z5992 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R (R Z6982 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z621,Z4789,Z621,Z621⟩,⟨(R u32 Z1431 32),Z5339,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨Z3132,Z7148,Z3132,Z3132⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u118 Z3189 118),Z7318,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z680,Z4860,Z680,Z680⟩,⟨(R u85 Z1503 85),Z5376,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2275 112),(R Z6334 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z185,Z3433,Z7494,Z185⟩,⟨(R Z983 u81 81),Z4976,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1651 96),Z5603,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R (R Z6566 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z344,Z3663,(R (R Z7740 u34 34) u98 98),Z344⟩,⟨(R u85 Z1186 85),Z5097,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1970 118),Z5824,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6811,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z513,Z3872,Z513,Z513⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨(R Z2134 u97 97),Z6070,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3006,Z7055,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3258,(R (R Z7360 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z740,Z4902,Z740,Z740⟩,⟨(R u96 Z1546 96),Z5404,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z6400,Z2314,Z2314⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z7539,(R u65 Z221 65)⟩,⟨Z1023,Z5001,Z1023,Z1023⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R u48 Z2469 48),Z6642,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z372,Z3710,Z7772,Z372⟩,⟨(R u32 Z1219 32),Z5146,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z5855,Z2014,Z2014⟩,⟨Z2831,Z6848,Z2831,Z2831⟩⟩,⟨⟨Z543,Z4739,Z543,Z543⟩,⟨Z1390,Z5273,Z1390,Z1390⟩,⟨Z2189,(R (R Z6130 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3043,Z7084,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R Z7404 u77 77),(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4928,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5522,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,Z6444,Z2348,Z2348⟩⟩,⟨⟨Z275,Z3528,(R (R Z7594 u34 34) u98 98),Z275⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5035,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u116 Z1850 116),Z5704,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2487 112),Z6732,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z417 1),Z3820,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1281,Z5189,Z1281,Z1281⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u113 Z2924 113),(R Z6935 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u10 10),Z4771,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1410,Z5308,Z1410,Z1410⟩,⟨Z2217,(R Z6236 u77 77),Z2217,Z2217⟩,⟨(R u116 Z3093 116),Z7121,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨Z160,Z3357,(R (R (R Z7445 u34 34) u77 77) u98 98),Z160⟩,⟨(R (R Z931 u81 81) u114 114),Z4945,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z5564,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z298,Z3614,(R (R Z7695 u34 34) u98 98),Z298⟩,⟨(R u118 Z1137 118),Z5064,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1906,Z5744,Z1906,Z1906⟩,⟨(R u116 Z2662 116),Z6770,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3855,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1333 u10 10),Z5206,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z6020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z6993 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z626,Z4795,Z626,Z626⟩,⟨(R u96 Z1445 96),Z5346,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨Z3143,Z7156,Z3143,Z3143⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,Z7324,(R u65 Z24 65)⟩,⟨Z695,Z4864,Z695,Z695⟩,⟨(R Z1515 u77 77),Z5380,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2285 112),(R Z6344 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z189,Z3443,Z7514,Z189⟩,⟨(R Z988 u81 81),Z4981,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1655 96),Z5649,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6588,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z348,Z3670,(R (R Z7746 u34 34) u98 98),Z348⟩,⟨(R u85 Z1190 85),Z5113,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6829 u34 34) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨(R (R Z2158 u10 10) u34 34),Z6088,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7061,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3264,Z7373,(R u1 Z90 1)⟩,⟨Z749,Z4909,Z749,Z749⟩,⟨(R u96 Z1556 96),Z5411,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R (R Z6412 u34 34) u98 98),Z2327,Z2327⟩⟩,⟨⟨(R u65 Z233 65),Z3495,Z7549,(R u65 Z233 65)⟩,⟨(R u116 Z1030 116),Z5007,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1808,Z5687,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3716,Z7800,Z378⟩,⟨(R u96 Z1235 96),Z5160,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z5860,Z2018,Z2018⟩,⟨(R Z2835 u117 117),Z6860,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z547,Z4752,Z547,Z547⟩,⟨Z1397,Z5280,Z1397,Z1397⟩,⟨Z2198,Z6140,Z2198,Z2198⟩,⟨Z3048,Z7088,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,(R Z7412 u77 77),(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),Z5534,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R Z6494 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z282,Z3536,Z7601,Z282⟩,⟨(R (R Z1119 u21 21) u54 54),Z5046,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u116 Z1854 116),Z5711,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6738 u34 34) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3824,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1299,Z5194,Z1299,Z1299⟩,⟨(R u48 Z2039 48),Z5966,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R (R Z6949 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z593 74),Z4775,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1414 32),Z5317,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,Z6244,Z2225,Z2225⟩,⟨Z3108,(R (R Z7128 u34 34) u98 98),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z165,Z3388,(R (R (R Z7451 u34 34) u77 77) u98 98),Z165⟩,⟨Z936,Z4949,Z936,Z936⟩,⟨(R u32 Z1638 32),Z5574,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z309,Z3618,Z7705,Z309⟩,⟨Z1154,Z5068,Z1154,Z1154⟩,⟨(R (R Z1922 u97 97) u117 117),Z5751,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u116 Z2672 116),(R Z6780 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3859,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1338,Z5213,Z1338,Z1338⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u50 Z2966 50),(R (R Z6999 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z631,Z4820,Z631,Z631⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z6298 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),Z7171,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3228,Z7346,Z35⟩,⟨(R u74 Z716 74),Z4880,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1522 32),Z5394,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2302,Z6358,Z2302,Z2302⟩⟩,⟨⟨Z193,Z3449,Z7521,Z193⟩,⟨(R Z1014 u52 52),Z4992,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6600,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z352,Z3680,(R (R Z7752 u34 34) u98 98),Z352⟩,⟨Z1199,Z5134,Z1199,Z1199⟩,⟨Z1996,Z5833,Z1996,Z1996⟩,⟨Z2797,Z6835,Z2797,Z2797⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1377,Z5264,Z1377,Z1377⟩,⟨Z2165,Z6108,Z2165,Z2165⟩,⟨Z3029,Z7067,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u48 (R u32 Z3284 32) 48),Z7381,(R u1 Z100 1)⟩,⟨(R Z771 u77 77),Z4917,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6420,Z2335,Z2335⟩⟩,⟨⟨Z258,Z3503,Z7563,Z258⟩,⟨Z1036,Z5019,Z1036,Z1036⟩,⟨(R Z1813 u97 97),Z5693,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2478 112),Z6700,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z392,Z3756,Z7814,Z392⟩,⟨(R u96 Z1245 96),Z5173,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨Z558,Z4760,Z558,Z558⟩,⟨Z1402,Z5289,Z1402,Z1402⟩,⟨Z2203,Z6144,Z2203,Z2203⟩,⟨Z3052,(R (R Z7097 u34 34) u98 98),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3331,(R Z7416 u77 77),Z141⟩,⟨(R u50 Z898 50),Z4936,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1603 96),Z5545,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6504,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z288,Z3560,Z7617,Z288⟩,⟨(R u85 Z1124 85),Z5056,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1873,Z5730,Z1873,Z1873⟩,⟨(R u113 Z2612 113),Z6744,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3828,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1305 u81 81),Z5198,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2047 48),Z5978,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),Z6956,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z606 74),Z4781,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1424 32),Z5332,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R (R Z6256 u34 34) u98 98),Z2230,Z2230⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7134 u34 34) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z176,Z3397,(R Z7471 u77 77),Z176⟩,⟨(R (R Z960 u17 17) u51 51),Z4967,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z5581,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R Z6554 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z321,Z3644,Z7716,Z321⟩,⟨Z1167,Z5072,Z1167,Z1167⟩,⟨(R Z1948 u54 54),Z5776,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z6796 u34 34) u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R u74 Z505 74),Z3863,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1342,Z5227,Z1342,Z1342⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6042 u77 77),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2991,Z7014,Z2991,Z2991⟩⟩,⟨⟨Z637,Z4824,Z637,Z637⟩,⟨Z1466,Z5361,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R (R Z6311 u34 34) u77 77) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u117 117),(R Z7300 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3181,Z7311,(R u1 Z8 1)⟩,⟨Z644,Z4848,Z644,Z644⟩,⟨(R u85 Z1497 85),Z5373,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2269 112),(R Z6320 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z181,Z3428,(R (R Z7491 u34 34) u98 98),Z181⟩,⟨Z972,Z4972,Z972,Z972⟩,⟨(R u96 Z1648 96),Z5586,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R (R Z6560 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z330,Z3656,(R (R Z7737 u34 34) u98 98),Z330⟩,⟨(R u85 Z1178 85),Z5086,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1959,Z5816,Z1959,Z1959⟩,⟨(R u118 Z2775 118),Z6805,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z510 74),Z3869,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1352 74),Z5234,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2128,(R (R Z6062 u34 34) u98 98),Z2128,Z2128⟩,⟨(R Z2998 u114 114),Z7033,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3252,(R (R Z7355 u34 34) u98 98),(R u74 (R u65 Z63 65) 74)⟩,⟨Z737,Z4889,Z737,Z737⟩,⟨(R u32 Z1533 32),Z5401,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,Z6374,Z2311,Z2311⟩⟩,⟨⟨(R u1 Z205 1),Z3456,(R (R Z7528 u34 34) u98 98),(R u1 Z205 1)⟩,⟨(R u116 Z1019 116),Z4997,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5669,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6624,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z359,Z3706,(R (R Z7766 u34 34) u98 98),Z359⟩,⟨(R u32 Z1215 32),Z5143,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,Z5849,Z2009,Z2009⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6845 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z539,Z3885,Z539,Z539⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u74 Z2178 74),Z6118,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3037,(R Z7075 u77 77),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R (R (R Z7401 u34 34) u77 77) u98 98),(R u65 Z115 65)⟩,⟨Z777,Z4925,Z777,Z777⟩,⟨(R u32 Z1576 32),Z5508,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u77 77),Z6438,(R Z2345 u77 77),(R Z2345 u77 77)⟩⟩,⟨⟨Z265,Z3514,(R (R Z7589 u34 34) u98 98),Z265⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5031,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5700,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2483 112),Z6720,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z404,Z3762,Z7850,Z404⟩,⟨(R (R Z1278 u17 17) u57 57),Z5185,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2027,Z5872,Z2027,Z2027⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6922 u34 34) u98 98),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z563,Z4768,Z563,Z563⟩,⟨Z1407,Z5304,Z1407,Z1407⟩,⟨Z2211,Z6166,Z2211,Z2211⟩,⟨(R u116 Z3080 116),(R (R Z7118 u34 34) u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨Z157,Z3341,(R Z7440 u77 77),Z157⟩,⟨Z920,Z4942,Z920,Z920⟩,⟨(R u96 Z1608 96),Z5560,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6528,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z295,Z3579,(R (R Z7690 u34 34) u98 98),Z295⟩,⟨(R u85 Z1129 85),Z5061,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5741,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z6766,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z488 74),Z3852,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1316,Z5203,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z5998,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6985,Z2959,Z2959⟩⟩,⟨⟨Z622,Z4791,Z622,Z622⟩,⟨(R u32 Z1432 32),Z5340,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨Z3137,Z7149,Z3137,Z3137⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3191,Z7319,(R u65 Z19 65)⟩,⟨Z681,Z4861,Z681,Z681⟩,⟨Z1505,Z5377,Z1505,Z1505⟩,⟨(R u112 Z2279 112),(R Z6336 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z186,Z3434,Z7499,Z186⟩,⟨(R Z984 u81 81),Z4977,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1652 96),Z5610,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R Z6568 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z345,Z3665,(R (R Z7741 u34 34) u98 98),Z345⟩,⟨(R u85 Z1187 85),Z5100,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1972 u98 98),Z5825,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6814,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R Z2135 u97 97),Z6074,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3009,Z7057,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3260,(R (R Z7361 u34 34) u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨Z741,Z4903,Z741,Z741⟩,⟨(R u96 Z1547 96),Z5405,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z6406,Z2315,Z2315⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3465,Z7542,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u116 Z1024 116),Z5002,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1797,Z5683,Z1797,Z1797⟩,⟨(R u48 Z2471 48),Z6644,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z374,Z3712,Z7779,Z374⟩,⟨(R u32 Z1221 32),Z5147,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2015,Z5856,Z2015,Z2015⟩,⟨Z2832,Z6852,Z2832,Z2832⟩⟩,⟨⟨Z544,Z4744,Z544,Z544⟩,⟨Z1394,Z5274,Z1394,Z1394⟩,⟨Z2191,(R (R Z6132 u34 34) u98 98),Z2191,Z2191⟩,⟨Z3044,(R (R Z7085 u34 34) u98 98),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,(R Z7407 u77 77),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4929,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5524,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6446,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z276,Z3530,(R (R Z7595 u34 34) u98 98),Z276⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5036,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1851,Z5705,Z1851,Z1851⟩,⟨(R u113 Z2512 113),(R Z6733 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3821,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1284,Z5191,Z1284,Z1284⟩,⟨(R u48 Z2032 48),Z5956,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),(R (R (R Z6936 u34 34) u77 77) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4772,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1411,Z5309,Z1411,Z1411⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨Z3094,Z7124,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z161,Z3375,(R (R (R Z7446 u34 34) u77 77) u98 98),Z161⟩,⟨(R (R Z932 u81 81) u114 114),Z4946,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1630 32),Z5565,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2387 112),(R (R Z6535 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z299,Z3615,(R (R Z7696 u34 34) u98 98),Z299⟩,⟨(R u118 Z1140 118),Z5065,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1912,Z5745,Z1912,Z1912⟩,⟨(R u116 Z2663 116),Z6771,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3856,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z6022,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2963 50),(R (R Z6994 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z627,Z4808,Z627,Z627⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨Z3144,Z7167,Z3144,Z3144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,Z7331,(R u65 Z25 65)⟩,⟨(R Z697 u10 10),Z4866,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1519,Z5390,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R Z6348 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨Z190,Z3445,Z7515,Z190⟩,⟨Z989,Z4983,Z989,Z989⟩,⟨(R u96 Z1656 96),Z5651,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6592,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z349,Z3672,(R (R Z7747 u34 34) u98 98),Z349⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨Z1990,Z5829,Z1990,Z1990⟩,⟨Z2787,Z6830,Z2787,Z2787⟩⟩,⟨⟨Z524,Z3877,Z524,Z524⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨(R Z2159 u10 10),Z6094,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7064,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u48 (R u32 Z3274 32) 48),Z7374,(R u1 Z91 1)⟩,⟨Z767,Z4910,Z767,Z767⟩,⟨(R u96 Z1557 96),Z5413,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3498,Z7550,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u116 Z1031 116),Z5013,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1809,Z5689,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z6692,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z3719,Z7801,Z379⟩,⟨(R u96 Z1238 96),Z5165,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z5861,Z2019,Z2019⟩,⟨(R Z2836 u117 117),Z6861,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z548,Z4756,Z548,Z548⟩,⟨Z1398,Z5286,Z1398,Z1398⟩,⟨Z2200,Z6141,Z2200,Z2200⟩,⟨Z3049,Z7091,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3326,(R (R (R Z7413 u34 34) u77 77) u98 98),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4933,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5542,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R Z6495 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z283,Z3555,Z7605,Z283⟩,⟨(R (R Z1120 u21 21) u54 54),Z5052,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u116 Z1863 116),Z5712,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6739,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3825,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1301 u81 81),Z5195,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2041 48),Z5968,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2934 113),Z6951,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z594 74),Z4778,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1418 32),Z5319,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,Z6250,Z2226,Z2226⟩,⟨Z3109,(R (R Z7129 u34 34) u98 98),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z173,Z3393,(R (R (R Z7452 u34 34) u77 77) u98 98),Z173⟩,⟨Z941,Z4950,Z941,Z941⟩,⟨(R u32 Z1639 32),Z5576,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R (R Z6539 u34 34) u98 98),Z2401,Z2401⟩⟩,⟨⟨Z310,Z3619,Z7708,Z310⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨(R (R Z1923 u97 97) u117 117),Z5766,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 Z2673 116),(R (R (R Z6783 u34 34) u77 77) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z500 74),Z3860,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1339 74),Z5217,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨Z2982,(R (R Z7000 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z632,Z4821,Z632,Z632⟩,⟨(R u96 Z1456 96),Z5358,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6300 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3153 u117 117),Z7172,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3234,Z7351,(R u1 Z36 1)⟩,⟨(R Z721 u77 77),Z4881,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1523 32),Z5395,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R (R Z6362 u34 34) u98 98),Z2304,Z2304⟩⟩,⟨⟨Z194,Z3451,(R (R Z7522 u34 34) u98 98),Z194⟩,⟨(R Z1015 u52 52),Z4993,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z6604,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z353,Z3699,(R (R Z7753 u34 34) u98 98),Z353⟩,⟨Z1201,Z5136,Z1201,Z1201⟩,⟨Z1999,Z5834,Z1999,Z1999⟩,⟨Z2807,(R (R Z6839 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨Z533,Z3881,Z533,Z533⟩,⟨Z1378,Z5265,Z1378,Z1378⟩,⟨(R u74 Z2166 74),(R Z6110 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3030,(R Z7068 u77 77),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u112 (R u96 Z3300 96) 112),Z7393,(R u1 Z101 1)⟩,⟨(R Z772 u77 77),Z4921,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1561 96),Z5483,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z6422,Z2338,Z2338⟩⟩,⟨⟨Z260,Z3505,Z7566,Z260⟩,⟨(R u85 Z1070 85),Z5020,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1814 u97 97),Z5694,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2479 112),Z6704,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z3758,Z7815,Z398⟩,⟨(R u96 Z1247 96),Z5174,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2023,Z5867,Z2023,Z2023⟩,⟨(R Z2865 u52 52),(R (R Z6891 u34 34) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z559,Z4761,Z559,Z559⟩,⟨Z1403,Z5291,Z1403,Z1403⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨(R Z3074 u52 52),Z7098,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨Z152,Z3333,(R Z7422 u77 77),Z152⟩,⟨(R u50 Z899 50),Z4938,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1604 96),Z5546,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z6508,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z289,Z3561,Z7631,Z289⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5057,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5731,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6745,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1306 u81 81),Z5199,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2048 48),Z5980,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2942,Z6957,Z2942,Z2942⟩⟩,⟨⟨Z616,Z4782,Z616,Z616⟩,⟨(R u32 Z1425 32),Z5333,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z6258,Z2231,Z2231⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7135 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z177,Z3399,(R Z7472 u77 77),Z177⟩,⟨(R (R Z962 u17 17) u51 51),Z4968,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5582,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R (R Z6556 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z322,Z3645,Z7717,Z322⟩,⟨(R Z1169 u21 21),Z5076,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5784,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6798,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3864,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1343 74),Z5230,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2110,(R Z6044 u77 77),Z2110,Z2110⟩,⟨(R Z2993 u114 114),Z7015,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z638,Z4825,Z638,Z638⟩,⟨Z1473,Z5362,Z1473,Z1473⟩,⟨(R u48 Z2255 48),(R (R (R Z6312 u34 34) u77 77) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7304 u77 77),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41523 ok41523)
