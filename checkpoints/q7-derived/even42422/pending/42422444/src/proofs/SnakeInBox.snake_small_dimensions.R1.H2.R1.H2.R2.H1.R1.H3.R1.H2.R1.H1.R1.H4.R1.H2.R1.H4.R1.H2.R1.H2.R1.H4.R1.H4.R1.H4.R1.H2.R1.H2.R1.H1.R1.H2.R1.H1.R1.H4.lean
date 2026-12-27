import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27850 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9297933719155262193694) (lf 1138823) (lf 1138823)) (node (lf 483383) (lf 141303619682337) (lf 483383) (lf 483383)) (node (lf 8120901657) (lf 108861181181966) (lf 8120901657) (lf 8120901657)) (lf 69827243499579)) (node (node (lf 43433863667727) (lf 6862999537914772619308) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341855) (lf 909815644944941070) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 108862791794726) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 103914386137229) (lf 8855401021365870575662) (lf 103914386137229) (lf 103914386137229)) (node (lf 110514274869385) (lf 1157518573728776228) (lf 110514274869385) (lf 110514274869385)) (lf 13282196222757367775272) (lf 3424599)) (node (node (lf 10994736881380318609451) (lf 8855365006862502707272) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 999913480378728590) (lf 141303083581548) (lf 999913480378728590) (lf 999913480378728590)) (lf 2007157) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 6641602578033813061672) (lf 92919001325703) (lf 92919001325703)) (node (lf 7986405415) (lf 1157533965012746248) (lf 7986405415) (lf 7986405415)) (node (lf 12765696389844770185290) (lf 11007066148) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 114852675792889672121417788)) (node (node (lf 7600842271574514024582) (lf 9371783753541599313964) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1548465) (lf 141298385453094) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 111063828348996) (lf 1827025) (lf 1827025)) (lf 3309863)) (node (node (lf 1319071) (lf 9371846808334429126708) (lf 1319071) (lf 1319071)) (node (lf 1486246157188956235) (lf 765703206922960934) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1941613) (lf 3260771)) (node (node (lf 59926403964965) (lf 9298086866831360507980) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448465) (lf 6124949611188743929864) (lf 14027448465) (lf 14027448465)) (lf 16443416757) (lf 7600833256674315042832))) (node (node (node (lf 11476787339) (lf 8855274917277769089064) (lf 11476787339) (lf 11476787339)) (node (lf 16711622825) (lf 738678858970333196) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 1044926382948024358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 117110136348821) (lf 8855392013067104190508) (lf 117110136348821) (lf 117110136348821)) (node (lf 13758963909) (lf 13557309514) (lf 13758963909) (lf 13758963909)) (node (lf 1941737) (lf 129755928952906) (lf 1941737) (lf 1941737)) (lf 3350935)) (node (node (lf 30239724216359) (lf 7896134305132256542774) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 1157536166317735978) (lf 59929625468997) (lf 59929625468997)) (lf 15906480301) (lf 3457393)) (node (node (lf 8707709976289488437388) (lf 8855401038958056620110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 78074720927756) (lf 119311307530389) (lf 119311307530389)) (lf 136905775308983) (lf 9371864802941729341456))) (node (node (node (lf 95118293049483) (lf 8855392010868080934952) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009373) (lf 1157560353560641548) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 15838953580) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 102814874558603) (lf 8855337970971087274030) (lf 102814874558603) (lf 102814874558603)) (node (lf 117661570236615) (lf 107762945310788) (lf 117661570236615) (lf 117661570236615)) (node (lf 843847) (lf 137455329034356) (lf 843847) (lf 843847)) (lf 3342663)) (node (node (lf 57727112241161) (lf 8043708259921224646714) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1157560357318737988) (lf 1695823) (lf 1695823)) (lf 13503521123394619293742) (lf 3424633)) (node (node (lf 3288719377) (lf 9372026971011221946454) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631495) (lf 137448349712396) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955257345633878072) (lf 9371702679952213475356)))) (node (node (node (node (lf 13355786375) (lf 8855220868584682405918) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 1157503178686709768) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 134149948997646) (lf 14564384921) (lf 14564384921)) (lf 140204713140443)) (node (node (lf 96217938927759) (lf 7822230229749414133804) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292319) (lf 1157552657113350158) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 129753513033766) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 8117414157133615890572) (lf 9150666020136072118318) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107132035269) (lf 1157536165915082788) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803241) (lf 3539291)) (node (node (lf 102816082665643) (lf 9371900862525073948744) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 1157554862176436328) (lf 5436465229) (lf 5436465229)) (lf 68727329415253) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 7600842277067709333544) (lf 110511187435657) (lf 110511187435657)) (node (lf 135252279746726) (lf 1044923633363648520) (lf 135252279746726) (lf 135252279746726)) (node (lf 121510733373595) (lf 13288767558) (lf 121510733373595) (lf 121510733373595)) (lf 139105067049149)) (node (node (lf 82209907429036952849072140) (lf 9150485875051465343020) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 141303083073644) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 134153572876356) (lf 1810641) (lf 1810641)) (lf 3506473)) (node (node (lf 1351717) (lf 9371864822732938641460) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 1157536166049300518) (lf 119860593524939) (lf 119860593524939)) (lf 59930564993069) (lf 3211625)) (node (node (lf 59926403915789) (lf 9298122895628379537484) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 10335879176) (lf 16174948553) (lf 16174948553)) (lf 66528440377431) (lf 9150359758868735950864))) (node (node (node (lf 13624500363) (lf 7600959370658021179432) (lf 13624500363) (lf 13624500363)) (node (lf 105015911211163) (lf 1157518572118163468) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 1062958373643583558) (lf 6241869853) (lf 6241869853)) (lf 1056881)) (node (node (lf 116560313385109) (lf 9298239971626505338924) (lf 116560313385109) (lf 116560313385109)) (node (lf 1630279) (lf 17248878696) (lf 1630279) (lf 1630279)) (node (lf 2007277) (lf 15570976872) (lf 2007277) (lf 2007277)) (lf 3506497)) (node (node (lf 1324114369164148775) (lf 9371900852629469298742) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 114912724082829) (lf 1157559256062263338) (lf 114912724082829) (lf 114912724082829)) (lf 8523751527) (lf 3178869)) (node (node (lf 3154468903) (lf 8855419053356566134862) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 10335911948) (lf 117112149942421) (lf 117112149942421)) (lf 1144050661371592886) (lf 9372062961325334003728))) (node (node (node (lf 112710479126669) (lf 9150666016837537234984) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091067) (lf 88521021964302) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 91270471270436) (lf 8523604059) (lf 8523604059)) (lf 3408145)) (node (node (lf 837756402579759242) (lf 7600977388355065577518) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1646665) (lf 111061010227274) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841)) (lf 3539273)) (node (node (lf 89464347826477860678582280) (lf 9371873833230728282170) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 1157552660871446598) (lf 43435743043599) (lf 43435743043599)) (lf 7584194609) (lf 3539321)) (node (node (lf 7583703085) (lf 9372026973210245202010) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568621101266) (lf 945846091096817676) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445854496202495295672) (lf 7600842270470639566876)))) (node (node (node (node (lf 1122313) (lf 7600959365160463040542) (lf 1122313) (lf 1122313)) (node (lf 846777897163456660) (lf 141297580048392) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16711885001) (lf 945846091231035406) (lf 16711885001) (lf 16711885001)) (lf 1144052860663316666)) (node (node (lf 113811198697611) (lf 9150395803058917769260) (lf 113811198697611) (lf 113811198697611)) (node (lf 1056817) (lf 1157560353694859278) (lf 1056817) (lf 1056817)) (node (lf 761945) (lf 108863060230186) (lf 761945) (lf 761945)) (lf 3178789)) (node (node (lf 10551960982613844549646) (lf 9372062977818008420398) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8560262142083443769480) (lf 1157552658589745188) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742795) (lf 3440993)) (node (node (lf 102266259734699) (lf 9298239987019668127816) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965261) (lf 1157559260491448428) (lf 7583965261) (lf 7583965261)) (lf 66528305913909) (lf 7600761199080276983824))) (node (node (node (lf 900803498022609030) (lf 9371729708147047514152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8120639543) (lf 1157560353292206088) (lf 8120639543) (lf 8120639543)) (node (lf 122610245001371) (lf 15838904428) (lf 122610245001371) (lf 122610245001371)) (lf 8523833463)) (node (node (lf 114908697059469) (lf 9150503889449974857772) (lf 114908697059469) (lf 114908697059469)) (node (lf 9445588753034933305504) (lf 2105498) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 14094483526) (lf 2105561) (lf 2105561)) (lf 3244331)) (node (node (lf 160532187643941) (lf 8855392017465150701620) (lf 160532187643941) (lf 160532187643941)) (node (lf 1679437) (lf 1157554857747251238) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3178861)) (node (node (lf 95119232770189) (lf 9150666036628746534988) (lf 95119232770189) (lf 95119232770189)) (node (lf 14363033811) (lf 108860778528776) (lf 14363033811) (lf 14363033811)) (lf 66528440279127) (lf 7600842263873569800208))) (node (node (node (lf 42333143965709) (lf 9371846801737359360040) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261210) (lf 891801246301208588) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369933) (lf 11007115300) (lf 8389369933) (lf 8389369933)) (lf 2105585)) (node (node (lf 10330573028833030774792) (lf 8855247898978539700270) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 17248977012) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2007205) (lf 129757942218856) (lf 2007205) (lf 2007205)) (lf 3195205)) (node (node (lf 100617059360903) (lf 9372080996614564446262) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 1157533969039278148) (lf 130305886871693) (lf 130305886871693)) (lf 7583948847) (lf 3309941)) (node (node (lf 96218744414351) (lf 9298239990318203011150) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834291348) (lf 107761535320076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440393785) (lf 7527082313574408159256))) (node (node (node (lf 918820095555379338) (lf 9372062974519473537064) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16980091037) (lf 747686058359308302) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 111061680865316) (lf 6376054815) (lf 6376054815)) (lf 3375385)) (node (node (lf 981886983952621706) (lf 7896134300734210031662) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 57729259970569) (lf 141302814687336) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 945864784405381156) (lf 66527500754985) (lf 66527500754985)) (lf 3293515)) (node (node (lf 128104447402121) (lf 9298239979323086733370) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181903) (lf 1157562556476244038) (lf 5302181903) (lf 5302181903)) (lf 1153054011328954544) (lf 3244411)) (node (node (lf 11879702701) (lf 9372063014101892137072) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 8560036924712169029644) (lf 5973401673) (lf 5973401673)) (lf 69827377979483) (lf 9371846795140289593372)))) (node (node (node (node (lf 40134926082057) (lf 9298239963929923944478) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675319459988) (lf 1157518571849728008) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 67626341195851) (lf 8560036925811680657422) (lf 67626341195851) (lf 67626341195851)) (lf 68727732084845)) (node (node (lf 7600770206283894702214) (lf 7527109346167288709164) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564849) (lf 10805788820) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 129753781469226) (lf 1056857) (lf 1056857)) (lf 3309861)) (node (node (lf 270367) (lf 8855274923874838855732) (lf 270367) (lf 270367)) (node (lf 58829174317131) (lf 1157559255659610148) (lf 58829174317131) (lf 58829174317131)) (lf 876587) (lf 3539297)) (node (node (lf 1417261) (lf 9372081006510169096264) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1157562559563251828) (lf 7583965201) (lf 7583965201)) (lf 13724918087124272185396) (lf 7379454313390888255504))) (node (node (node (lf 10403029131) (lf 9371765736944066543656) (lf 10403029131) (lf 10403029131)) (node (lf 8120639529) (lf 10805673996) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 107762475499588) (lf 138003407790235) (lf 138003407790235)) (lf 115457138711704186634616894)) (node (node (lf 7674638256168252833928) (lf 8855364991469339918380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 178125984563269) (lf 11409825834) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 135253218738246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457325)) (node (node (lf 12148088997) (lf 9372062981116543303732) (lf 12148088997) (lf 12148088997)) (node (lf 42336231399437) (lf 1157532867782803498) (lf 42336231399437) (lf 42336231399437)) (lf 13429788191944845393964) (lf 3285391)) (node (node (lf 130303739076749) (lf 9372062994310682837068) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456747122756) (lf 129751499767816) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 113039213253971786519593014) (lf 9371765723749927010320))) (node (node (node (lf 1207006484530069517) (lf 8855364989270316662824) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1548349) (lf 141301338177548) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 13288816710) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 972878685320454280) (lf 7600896323561772761134) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 118211393167559) (lf 17249026170) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 134156257230956) (lf 7986815079) (lf 7986815079)) (lf 3342661)) (node (node (lf 100067236438150) (lf 9371846811632964010042) (lf 100067236438150) (lf 100067236438150)) (node (lf 8707800064226900869260) (lf 1044942876494856260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523669551) (lf 3277175)) (node (node (lf 855780697969082510) (lf 9372081009808703979598) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 12618104422856315822150) (lf 127552744914956) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 66528306077753) (lf 9372026936926361485336))) (node (node (node (lf 1171471) (lf 7600842279266732589100) (lf 1171471) (lf 1171471)) (node (lf 8523341883) (lf 882794047180668942) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 134151425392676) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 10478164998020239958028) (lf 9371873826633658515502) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485861384) (lf 141303754211446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 8560172046994641551398) (lf 66527500509225) (lf 66527500509225)) (lf 3490125)) (node (node (lf 8560118009301034123400) (lf 9372080998813587701818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 1157559258209747018) (lf 113813078204559) (lf 113813078204559)) (lf 958579) (lf 3416479)) (node (node (lf 11879653521) (lf 141298653020193) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 90169483231246) (lf 8120901717) (lf 8120901717)) (lf 68727732002875) (lf 9372062967922403770396))))) (node (node (node (node (node (lf 1130630) (lf 9371720695450234617886) (lf 1130630) (lf 1130630)) (node (lf 942135) (lf 725156514947497992) (lf 942135) (lf 942135)) (node (lf 14564384981) (lf 111060204470286) (lf 14564384981) (lf 14564384981)) (lf 114248139091603013227069530)) (node (node (lf 87420906365063) (lf 7379508371979579588652) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819325111) (lf 1157536164438687758) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 111061815083046) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 121506572181645) (lf 9150548926545760272430) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107132035271) (lf 882795697723179044) (lf 128107132035271) (lf 128107132035271)) (lf 16712081641) (lf 3359067)) (node (node (lf 1342130966160048171) (lf 9150512912042392404040) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 999913480378695822) (lf 141303620452468) (lf 999913480378695822) (lf 999913480378695822)) (lf 68727597867123) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 8855211866882985787432) (lf 110511187370119) (lf 110511187370119)) (node (lf 104465954168998) (lf 909815644542287880) (lf 104465954168998) (lf 104465954168998)) (node (lf 121510733439179) (lf 11141283878) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792886373586534460)) (node (node (lf 1187857) (lf 7896107278036934131756) (lf 1187857) (lf 1187857)) (node (lf 1548449) (lf 107762945261636) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 14094467140) (lf 2105567) (lf 2105567)) (lf 3326247)) (node (node (lf 1319069) (lf 7600977391653600460852) (lf 1319069) (lf 1319069)) (node (lf 1486246157188972619) (lf 1157518573862993958) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727060930667) (lf 3309923)) (node (node (lf 59927477723179) (lf 8855392030659290234956) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027432137) (lf 666610819303325704) (lf 14027432137) (lf 14027432137)) (lf 1135043461982617780) (lf 7895981161854204739600))) (node (node (node (lf 13624270987) (lf 9150422822457658785832) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1157515273583230988) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 909820593149919274) (lf 1810525) (lf 1810525)) (lf 1056895)) (node (node (lf 98966516727957) (lf 9371900847131911159852) (lf 98966516727957) (lf 98966516727957)) (node (lf 14295834821) (lf 1720481) (lf 14295834821) (lf 14295834821)) (node (lf 2007273) (lf 134153975529546) (lf 2007273) (lf 2007273)) (lf 3408193)) (node (node (lf 56628540153895) (lf 8855364996966898057270) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 141301338423338) (lf 59928551661581) (lf 59928551661581)) (lf 1135039063399170220) (lf 3482023)) (node (node (lf 1433647) (lf 9150548944137946316878) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 9933258764) (lf 121510330785989) (lf 121510330785989)) (lf 140204310192311) (lf 9371873810140984098832))) (node (node (node (lf 112710479093899) (lf 8855419032465845207080) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107757) (lf 1157562552583929868) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 16375824500) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 120409073885339) (lf 9150485876150976970798) (lf 120409073885339) (lf 120409073885339)) (node (lf 113263121064070) (lf 141300398768196) (lf 113263121064070) (lf 113263121064070)) (node (lf 843815) (lf 137455463252086) (lf 843815) (lf 843815)) (lf 3408201)) (node (node (lf 57727649128485) (lf 8855364999165921312826) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1157562556342026308) (lf 5436465227) (lf 5436465227)) (lf 13503584173789402480686) (lf 3449251)) (node (node (lf 7583703087) (lf 9372081014206750490710) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068499) (lf 6125057699778824273932) (lf 135804653068499) (lf 135804653068499)) (lf 136905775456473) (lf 6641602571436743295004)))) (node (node (node (node (lf 11208351879) (lf 9371729702649489375262) (lf 11208351879) (lf 11208351879)) (node (lf 7852171301) (lf 88520619261960) (lf 7852171301) (lf 7852171301)) (node (lf 14564368585) (lf 6125057700878335901710) (lf 14564368585) (lf 14564368585)) (lf 139654890217690)) (node (node (lf 113810124972175) (lf 7896017206044386557996) (lf 113810124972175) (lf 113810124972175)) (node (lf 17114325175) (lf 1062938032275816462) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 134151559610406) (lf 17114587295) (lf 17114587295)) (lf 3408159)) (node (node (lf 1302559) (lf 9298239972726016966702) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 115459727065121) (lf 128106595131529) (lf 128106595131529)) (lf 1117024664621220008) (lf 3318163)) (node (node (lf 96218878664843) (lf 8855419050058031251528) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465225) (lf 1157559260223012968) (lf 5436465225) (lf 5436465225)) (lf 68727329415221) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 7895990182247599030312) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 1157552656710696968) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066955) (lf 13557203018) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513900345131228)) (node (node (lf 82209907429036952849072136) (lf 7600977387255553949740) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1450145) (lf 141303619944564) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 135253084520516) (lf 2105565) (lf 2105565)) (lf 3522857)) (node (node (lf 29140078370853) (lf 8855364995867386429492) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263389532298) (lf 141301338390566) (lf 113263389532298) (lf 113263389532298)) (lf 68727060930637) (lf 3228009)) (node (node (lf 59927477723149) (lf 9371909871923351961676) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399313) (lf 90169080578056) (lf 14027399313) (lf 14027399313)) (lf 69827109511271) (lf 9371720687753653223440))) (node (node (node (lf 7453250302387237781643) (lf 8855337967672552390696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260044443) (lf 882794047046451212) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820749) (lf 1126010967450140746) (lf 6241820749) (lf 6241820749)) (lf 2105599)) (node (node (lf 116560313417877) (lf 9372026947921477763116) (lf 116560313417877) (lf 116560313417877)) (node (lf 47834058006599) (lf 15839010924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941701) (lf 15839412332) (lf 1941701) (lf 1941701)) (lf 3522881)) (node (node (lf 1324114369164197927) (lf 9371909859828724056118) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 130305886871749) (lf 1157560355573907498) (lf 130305886871749) (lf 130305886871749)) (lf 7584145455) (lf 3195253)) (node (node (lf 4228243499) (lf 9298140911126400680014) (lf 4228243499) (lf 4228243499)) (node (lf 134704470319253) (lf 90169349013516) (lf 134704470319253) (lf 134704470319253)) (lf 136356019486902) (lf 9372080975723843518480))) (node (node (node (lf 112711552868493) (lf 9298239969427482083368) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058221) (lf 141297580097550) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 93469494558756) (lf 6376087583) (lf 6376087583)) (lf 3440913)) (node (node (lf 981871590655615114) (lf 8855355985369596788782) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 57729259987013) (lf 141300801421386) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 945847192219074596) (lf 62129454243913) (lf 62129454243913)) (lf 3162443)) (node (node (lf 89464347826477860678565896) (lf 8855419042361449857082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6375989323) (lf 1157554859894734918) (lf 6375989323) (lf 6375989323)) (lf 111225898279994892218925104) (lf 3162491)) (node (node (lf 3288670225) (lf 9298276025712291807322) (lf 3288670225) (lf 3288670225)) (node (lf 1108007568621101254) (lf 8560027917512914272268) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2056315) (lf 9371729701549977747484)))) (node (node (node (node (lf 22541666230281) (lf 9371846796239801221150) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 1157515273314795528) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564270233) (lf 8560027918612425900046) (lf 14564270233) (lf 14564270233)) (lf 138555311210682)) (node (node (lf 113810124955783) (lf 9371756731943835041836) (lf 113810124955783) (lf 113810124955783)) (node (lf 96718788214909369626001440) (lf 1157562552718147598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 111062083518506) (lf 761937) (lf 761937)) (lf 3195173)) (node (node (lf 999903581619609754) (lf 9372080992216517935150) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8560262142083443753096) (lf 1157554857613033508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763) (lf 3473761)) (node (node (lf 95669055742090) (lf 9372026963314640552008) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448785) (lf 1157560360003092588) (lf 5436448785) (lf 5436448785)) (lf 68727329169461) (lf 9371648630159615164432))) (node (node (node (lf 900812294115631238) (lf 7379508369780556333096) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825639449) (lf 1157562552315494408) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 16375775348) (lf 138003407855819) (lf 138003407855819)) (lf 8523833439)) (node (node (lf 114908697043081) (lf 9298077842039919706156) (lf 114908697043081) (lf 114908697043081)) (node (lf 1613893) (lf 11007172644) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 127556637229126) (lf 1777825) (lf 1777825)) (lf 3309867)) (node (node (lf 160532187676709) (lf 9150666023434607001652) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535388921925) (lf 1157559255793827878) (lf 44535388921925) (lf 44535388921925)) (lf 13429788193594314408012) (lf 3244397)) (node (node (lf 130303739125925) (lf 9298239989218691383372) (lf 130303739125925) (lf 130303739125925)) (node (lf 14631469267) (lf 111059801817096) (lf 14631469267) (lf 14631469267)) (lf 66528440148023) (lf 8855220860888101011472))) (node (node (node (lf 42334217707533) (lf 8855355982071061905448) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150619963546) (lf 1157533965281181708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 11141333030) (lf 6241755165) (lf 6241755165)) (lf 3187075)) (node (node (lf 10330573028833030774792) (lf 9371756733043346669614) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468229558850879559) (lf 16510099574) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1613989) (lf 134155988795496) (lf 1613989) (lf 1613989)) (lf 3227973)) (node (node (lf 100067236446375) (lf 7600959380553625829434) (lf 100067236446375) (lf 100067236446375)) (node (lf 130305886822541) (lf 1157536168062566468) (lf 130305886822541) (lf 130305886822541)) (lf 8523702351) (lf 3342709)) (node (node (lf 7010555477762724118670) (lf 9372026966613175435342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 66528440295513) (lf 9371765728147973521432))) (node (node (node (lf 918828891648401546) (lf 9372080988917983051816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228341815) (lf 1157516373229092878) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 14094204964) (lf 8523604047) (lf 8523604047)) (lf 3408153)) (node (node (lf 1286173) (lf 8855364992568851546158) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485877828) (lf 141303083122796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 1044950573277577252) (lf 66528037642313) (lf 66528037642313)) (lf 3342667)) (node (node (lf 128104447385737) (lf 9372026955618059157562) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300615) (lf 141301338685514) (lf 114912858300615) (lf 114912858300615)) (lf 9445818463007429755056) (lf 3277179)) (node (node (lf 11879702673) (lf 9372081028500401651824) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 8560172032700990390284) (lf 8120901719) (lf 8120901719)) (lf 69827377979451) (lf 9371864809538799108124)))) (node (node (node (node (lf 84122371432583) (lf 9372026940224896368670) (lf 84122371432583) (lf 84122371432583)) (node (lf 9002857885867424645268) (lf 882794046778015752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844770185290) (lf 8560054940210190172174) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 68727329366077)) (node (node (lf 7600842263877932630150) (lf 7600896322462261133356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564833) (lf 10335977601) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 134151828045866) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326245)) (node (node (lf 270365) (lf 7527172400960118521908) (lf 270365) (lf 270365)) (node (lf 12175328519692063703115) (lf 1157560355171254308) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 8255266891) (lf 3162467)) (node (node (lf 26941055131685) (lf 7822347340931912024140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (lf 13724936101522781667380) (lf 6641602564839673528336))) (node (node (node (lf 11476770955) (lf 7379535391378320605224) (lf 11476770955) (lf 11476770955)) (node (lf 8120639513) (lf 17248124940) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 111061010382922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099733975230)) (node (node (lf 99516339658901) (lf 9150512896649229615148) (lf 99516339658901) (lf 99516339658901)) (node (lf 178126521434181) (lf 13154656324) (lf 178126521434181) (lf 178126521434181)) (node (lf 876647) (lf 137452242026566) (lf 876647) (lf 876647)) (lf 3309875)) (node (node (lf 12148121765) (lf 9372080995515052818484) (lf 12148121765) (lf 12148121765)) (node (lf 59929625469003) (lf 891806195512819754) (lf 59929625469003) (lf 59929625469003)) (lf 16980517101) (lf 3342703)) (node (node (lf 6936768500368374268044) (lf 9372081008709192351820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531287651155116117) (lf 134149546344456) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 113038991888536552793096246) (lf 7600959357463881646096))) (node (node (node (lf 86321394720907) (lf 9150512894450206359592) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094124061) (lf 1157552656979132428) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 13557252170) (lf 16980353243) (lf 16980353243)) (lf 3416479)) (node (node (lf 7969822190145161560200) (lf 8855274920576303972398) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 113812943986823) (lf 90170759266340) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 135255768875116) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 1384489) (lf 8855355991966666555450) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 1157552660737228868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523472943) (lf 3342711)) (node (node (lf 855780697969049742) (lf 9298239993616737894484) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311441748167) (lf 129751768203276) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955258445950943320) (lf 9372062965723380514840))) (node (node (node (lf 25840603766799) (lf 8855220876281263800364) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228309023) (lf 1157532865903755278) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 135250937036836) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 10478164998020239958028) (lf 8855392014166615818286) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455614661) (lf 141304022646906) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 8560181054193896308774) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391829)) (node (node (lf 8560118009301034107016) (lf 8855355999663247949896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 999913480378728646) (lf 1157560357721391178) (lf 999913480378728646) (lf 999913480378728646)) (lf 8255365235) (lf 3441021)) (node (node (lf 450613) (lf 141300800765985) (lf 450613) (lf 450613)) (node (lf 5973385241) (lf 91268994875406) (lf 5973385241) (lf 5973385241)) (lf 68727731871803) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 9597689991) (lf 6715398556030482104350) (lf 9597689991) (lf 9597689991)) (node (lf 942139) (lf 1157502079175065608) (lf 942139) (lf 942139)) (node (lf 14564384969) (lf 14094024718) (lf 14564384969) (lf 14564384969)) (lf 114248065300118170422165562)) (node (node (lf 96216999387271) (lf 7527082324569524437036) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819325103) (lf 141301338193934) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 14094221350) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 8855419035764380090414) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912455614601) (lf 1157532867380150308) (lf 114912455614601) (lf 114912455614601)) (lf 16712016073) (lf 3391835)) (node (node (lf 1342130966965354539) (lf 9298086864632337252424) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 999912930287337614) (lf 141303754670198) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528306159701) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 7379481348182792060968) (lf 110512261111943) (lf 110512261111943)) (node (lf 1107989974287311014) (lf 1157536164036034568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003542139091) (lf 11409719338) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245757)) (node (node (lf 9346855575561) (lf 8043681230626878980140) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105533) (lf 14094180500) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 127556503011396) (lf 1826977) (lf 1826977)) (lf 3424553)) (node (node (lf 1319065) (lf 8855355988668131672116) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 1157532867514368038) (lf 120410416455883) (lf 120410416455883)) (lf 68726792478797) (lf 3342691)) (node (node (lf 59926403964941) (lf 9371900864724097204300) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948557) (lf 9933225992) (lf 16174948557) (lf 16174948557)) (lf 2023543) (lf 8043555114444149587984))) (node (node (node (lf 11476885643) (lf 9297996775047603634216) (lf 11476885643) (lf 11476885643)) (node (lf 8254873643) (lf 747686058225090572) (lf 8254873643) (lf 8254873643)) (node (lf 6241869901) (lf 1062957274131955780) (lf 6241869901) (lf 6241869901)) (lf 1056893)) (node (node (lf 116558702772373) (lf 8855419034664868462636) (lf 116558702772373) (lf 116558702772373)) (node (lf 14295867589) (lf 2105554) (lf 14295867589) (lf 14295867589)) (node (lf 1908933) (lf 135253487173706) (lf 1908933) (lf 1908933)) (lf 3440961)) (node (node (lf 10847144912193109426215) (lf 9150512902146787754038) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100344827939109294114947084) (lf 1157552658992398378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523751531) (lf 3506545)) (node (node (lf 3288719403) (lf 9298122896727891165262) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785941) (lf 747678911399510028) (lf 121510330785941) (lf 121510330785941)) (lf 139654621749462) (lf 9372026932528314974224))) (node (node (node (lf 112711552835723) (lf 9298140890235679752232) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107741) (lf 10805690382) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 16510042230) (lf 6376087639) (lf 6376087639)) (lf 3244301)) (node (node (lf 102815008776331) (lf 9298059828740921819182) (lf 102815008776331) (lf 102815008776331)) (node (lf 117661167575174) (lf 108861986971718) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986798663) (lf 882796796765044774) (lf 7986798663) (lf 7986798663)) (lf 3457353)) (node (node (lf 57727112224777) (lf 9150512904345811009594) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139599) (lf 1157536168196784198) (lf 44535523139599) (lf 44535523139599)) (lf 7584194665) (lf 3473785)) (node (node (lf 3288703017) (lf 9150666044325327929434) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164807) (lf 7231862344203410636812) (lf 135804116164807) (lf 135804116164807)) (lf 9445854497302812360920) (lf 8855211860285916020764)))) (node (node (node (node (lf 13355835527) (lf 7600878300367170224158) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966136868) (lf 10805641224) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 7231862345302922264590) (lf 16711885013) (lf 16711885013)) (lf 139654890217658)) (node (node (lf 113811198713999) (lf 8043591158634331406380) (lf 113811198713999) (lf 113811198713999)) (node (lf 466993) (lf 1157554856136638478) (lf 466993) (lf 466993)) (node (lf 778333) (lf 137450094542886) (lf 778333) (lf 778333)) (lf 3440927)) (node (node (lf 1288081174635479071) (lf 9372026949020989390894) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 8560262142083443769540) (lf 115459727826980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 893035) (lf 3375457)) (node (node (lf 102815948431499) (lf 9150566955237920948296) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965263) (lf 1157560359734657128) (lf 7583965263) (lf 7583965263)) (lf 68727597867093) (lf 7526956208386795044880))) (node (node (node (lf 110512261243017) (lf 8855220874082240544808) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682399910) (lf 1157554855733985288) (lf 135252682399910) (lf 135252682399910)) (node (lf 138003676356819) (lf 1720468) (lf 138003676356819) (lf 138003676356819)) (lf 9445872510601273245884)) (node (node (lf 82209907429036952849055752) (lf 8043699245025388494892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 135250735956086) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 137452107808836) (lf 1810593) (lf 1810593)) (lf 3162411)) (node (node (lf 1315079681447624741) (lf 9150512901047276126260) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860459298954) (lf 1044926383820439590) (lf 119860459298954) (lf 119860459298954)) (lf 68727060930605) (lf 3309929)) (node (node (lf 90673421238059478307602444) (lf 8855419052257054507084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948497) (lf 91268592222216) (lf 16174948497) (lf 16174948497)) (lf 69827109511255) (lf 6715398548333900709904))) (node (node (node (lf 1155085) (lf 9150485872852442087464) (lf 1155085) (lf 1155085)) (node (lf 855787295844155546) (lf 882782501436162060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369941) (lf 1126027460124557416) (lf 8389369941) (lf 8389369941)) (lf 2105597)) (node (node (lf 1253401) (lf 9372062976718496792620) (lf 1253401) (lf 1253401)) (node (lf 56630151028807) (lf 17248911468) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941669) (lf 16376283252) (lf 1941669) (lf 1941669)) (lf 3547567)) (node (node (lf 100617059377319) (lf 9372026953419035902006) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 1157562554597195818) (lf 112713566560397) (lf 112713566560397)) (lf 8523751503) (lf 3228021)) (node (node (lf 3154468879) (lf 9371927887421373104206) (lf 3154468879) (lf 3154468879)) (node (lf 134704470204565) (lf 91268860657676) (lf 134704470204565) (lf 134704470204565)) (lf 2039929) (lf 6641602569237720039448))) (node (node (node (lf 112711552966797) (lf 9372026945722454507560) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091061) (lf 738678859104550926) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 107763145932836) (lf 6376054863) (lf 6376054863)) (lf 3457297)) (node (node (lf 981886983952629915) (lf 9298077843139431333934) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 40136939708425) (lf 17248698522) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243881) (lf 8560036937906308562980) (lf 62129454243881) (lf 62129454243881)) (lf 3195211)) (node (node (lf 92919941079177) (lf 9150566947541339553850) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104534031) (lf 1157559257941311558) (lf 52232104534031) (lf 52232104534031)) (lf 1153054011597586640) (lf 3187075)) (node (node (lf 7583703081) (lf 9372063002007264231514) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 7231871351402665394188) (lf 1777753) (lf 1777753)) (lf 69827377979507) (lf 9371765730346996776988)))) (node (node (node (node (lf 40133852274697) (lf 9298077834343338311710) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925844) (lf 747686057956655112) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1794139) (lf 7231871352502177021966) (lf 1794139) (lf 1794139)) (lf 139654822838458)) (node (node (lf 113811198828687) (lf 9371765739143089799212) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564861) (lf 1319060) (lf 1564861) (lf 1564861)) (node (lf 1056861) (lf 14094254122) (lf 1056861) (lf 1056861)) (lf 3227941)) (node (node (lf 8191210140627843104910) (lf 7527091336166825705524) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 1098968476816801825) (lf 1663051) (lf 1663051)) (lf 1007723) (lf 3490145)) (node (node (lf 102266125508746) (lf 9298276015816687157320) (lf 102266125508746) (lf 102266125508746)) (node (lf 7583965257) (lf 1157562559026380908) (lf 7583965257) (lf 7583965257)) (lf 13724936103172250681428) (lf 6715326490739862650896))) (node (node (node (lf 900812294652559497) (lf 9150395800859894513704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 725157614727577612) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 16509993078) (lf 120410684874907) (lf 120410684874907)) (lf 8523800671)) (node (node (lf 7674638256168252850316) (lf 9371864818334892130348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 46734412161093) (lf 11141390374) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 129755660517446) (lf 2105553) (lf 2105553)) (lf 3326251)) (node (node (lf 99517413531813) (lf 9298239976024551850036) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162635) (lf 1157560355305472038) (lf 59928820162635) (lf 59928820162635)) (lf 13429788193594314407980) (lf 3211631)) (node (node (lf 103915460059277) (lf 9372026965513663807564) (lf 103915460059277) (lf 103915460059277)) (node (lf 14631485651) (lf 14093975560) (lf 14631485651) (lf 14631485651)) (lf 69826975031351) (lf 9371729694952907980816))) (node (node (node (lf 42334217805837) (lf 9298077839840896450600) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126003273486385306) (lf 1157536164304470028) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369885) (lf 11409768490) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 101715094446217) (lf 7600878309163263246382) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468229559387750471) (lf 17248993398) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1099008067021340836) (lf 135255500439656) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3260741)) (node (node (lf 95668787273862) (lf 8855337977568157040698) (lf 95668787273862) (lf 95668787273862)) (node (lf 8707854109071898132676) (lf 115461875572804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523702319) (lf 3211639)) (node (node (lf 855780697969082534) (lf 9298276019115222040654) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 65427317907527) (lf 111060070252556) (lf 65427317907527) (lf 65427317907527)) (lf 66528440295481) (lf 9371846792941266337816))) (node (node (node (lf 918828892453707914) (lf 6641611587432091074604) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228341807) (lf 765700456868823054) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 127554355527716) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 1279055281669775372) (lf 9150512897748741242926) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 99135164195684672269221896) (lf 134151224377460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 9003056033251550101540) (lf 66528037642281) (lf 66528037642281)) (lf 3391821)) (node (node (lf 6789194545579406164104) (lf 9298276008120105762874) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858267791) (lf 1157552661139882058) (lf 114912858267791) (lf 114912858267791)) (lf 7986913395) (lf 3309947)) (node (node (lf 11879686313) (lf 9372081032898448162936) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 1044950571666964492) (lf 5973401625) (lf 5973401625)) (lf 68727732068443) (lf 9371927859933582409756)))) (node (node (node (node (lf 92918464454791) (lf 9372062969021915398174) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 1157532865501102088) (lf 1499191) (lf 1499191)) (node (lf 1558297154291458122) (lf 8560172033800502018062) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 114852675792889672658419772)) (node (node (lf 7600842271574581174410) (lf 8855274919476792344620) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2105535) (lf 141298251235364) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 137450362978346) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 270361) (lf 8855337974269622157364) (lf 270361) (lf 270361)) (node (lf 1486237360290627659) (lf 1125990077601628196) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8255266859) (lf 3195235)) (node (node (lf 59926672416811) (lf 8855365009061525962828) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448521) (lf 666609719791681544) (lf 14027448521) (lf 14027448521)) (lf 139104933028053) (lf 6862963493724590800912))) (node (node (node (lf 13624254603) (lf 7600896320263237877800) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 141297580081164) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 129752708055148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153061709118423230)) (node (node (lf 117108525703317) (lf 9298086849239174463532) (lf 117108525703317) (lf 117108525703317)) (node (lf 178126521466949) (lf 13288874054) (lf 178126521466949) (lf 178126521466949)) (node (lf 942187) (lf 14094516298) (lf 942187) (lf 942187)) (lf 3391797)) (node (node (lf 98967590600869) (lf 9371846809433940754486) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551710733) (lf 1157533967294447658) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091597) (lf 3408241)) (node (node (lf 8707709976289488486564) (lf 8855392031758801862734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308438262711230532) (lf 137448081276936) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 113039213249465437307715638) (lf 9371846788543219826704))) (node (node (node (lf 95117487743115) (lf 9298086847040151207976) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389107771) (lf 1157554856002420748) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 1720474) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 87421711769739) (lf 9371783754641110941742) (lf 87421711769739) (lf 87421711769739)) (node (lf 118210990497927) (lf 141298251284516) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 137454792163436) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 22542605918217) (lf 9150503897146556252218) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1157554859760517188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503584177088205996110) (lf 3375481)) (node (node (lf 855780147877691534) (lf 9372026969911710318676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 134149814779916) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955258445950812216) (lf 9372080980121890029592))) (node (node (node (lf 43432789811215) (lf 9371729710346070769708) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228243487) (lf 891801246435426318) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 137449960325156) (lf 17114587355) (lf 17114587355)) (lf 3375389)) (node (node (lf 86322065875085) (lf 9150539919346505515054) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 747687708901818404) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044840) (lf 9003056034351061729318) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424597)) (node (node (lf 1400875) (lf 9298077857433082495048) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1157562556744679498) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974963) (lf 3473789)) (node (node (lf 483381) (lf 141302814277665) (lf 483381) (lf 483381)) (node (lf 8120901705) (lf 93468018163726) (lf 8120901705) (lf 8120901705)) (lf 69827243696219) (lf 6641602572536254922782))))) (node (node (node (node (node (lf 11208302727) (lf 7379481342685233922078) (lf 11208302727) (lf 11208302727)) (node (lf 1378164162030911540) (lf 725157614459142152) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 16711885015) (lf 127552879132686) (lf 16711885015) (lf 16711885015)) (lf 114248139087094465260372026)) (node (node (lf 113809185431687) (lf 7600869300864496861228) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819325087) (lf 1044923633766301710) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 127554489745446) (lf 17114587343) (lf 17114587343)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 9371927869829187059758) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147913) (lf 1157533966891794468) (lf 128106595147913) (lf 128106595147913)) (lf 15638012073) (lf 3490139)) (node (node (lf 1342130966965370923) (lf 9371873840927309676616) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1712209) (lf 141304023105658) (lf 1712209) (lf 1712209)) (lf 66528306159669) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 7527055300772736909352) (lf 92919001391241) (lf 92919001391241)) (node (lf 135252682408119) (lf 141301338144776) (lf 135252682408119) (lf 135252682408119)) (node (lf 121510733439131) (lf 13154549828) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180221)) (node (node (lf 82209907356971112272592904) (lf 8855337969871575646252) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515681) (lf 141302814638184) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 129755526299716) (lf 1810649) (lf 1810649)) (lf 3457321)) (node (node (lf 1319057) (lf 9298077846437966217268) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 1157533967026012198) (lf 113813212455051) (lf 113813212455051)) (lf 68726792478765) (lf 3178857)) (node (node (lf 59927477723173) (lf 8855401037858544992332) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432081) (lf 747678911131074568) (lf 14027432081) (lf 14027432081)) (lf 69827109511283) (lf 8855211853688846254096))) (node (node (node (lf 13624369291) (lf 9371783751342576058408) (lf 13624369291) (lf 13624369291)) (node (lf 103916399583387) (lf 765700456734605324) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369947) (lf 1126007668915257412) (lf 8389369947) (lf 8389369947)) (lf 1056889)) (node (node (lf 954862087519273109) (lf 9150666019036560490540) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 116561924391109) (lf 15570575464) (lf 116561924391109) (lf 116561924391109)) (node (lf 1908901) (lf 137452510462026) (lf 1908901) (lf 1908901)) (lf 3473729)) (node (node (lf 1324114368627277863) (lf 9371873831031705026614) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 100344827939109294114897932) (lf 1157554858015686698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584178255) (lf 3539313)) (node (node (lf 25841409253391) (lf 9371909873022863589454) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 1125981280099319820) (lf 134704470319301) (lf 134704470319301)) (lf 139654621749430) (lf 9298275985030361579536))) (node (node (node (lf 95118293082253) (lf 9371927866530652176424) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107381) (lf 17248141326) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 16778477690) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 120409073868939) (lf 9371846805035894243374) (lf 120409073868939) (lf 120409073868939)) (node (lf 117661570228358) (lf 141300532985926) (lf 117661570228358) (lf 117661570228358)) (node (lf 6912794663) (lf 7231871364596804927524) (lf 6912794663) (lf 6912794663)) (lf 3490121)) (node (node (lf 57728185999369) (lf 9298086856935755857978) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214727) (lf 1044943976006484038) (lf 5302214727) (lf 5302214727)) (lf 7584194641) (lf 3506553)) (node (node (lf 3288702993) (lf 9298239996915272777818) (lf 3288702993) (lf 3288702993)) (node (lf 999917878962176198) (lf 7305649320498383061004) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445854497302812229816) (lf 9371720694350722990108)))) (node (node (node (node (lf 13356032135) (lf 8855274911780210950174) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 17248092168) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368537) (lf 7305649321597894688782) (lf 14564368537) (lf 14564368537)) (lf 1144052860663316666)) (node (node (lf 96217938911371) (lf 8855247897879028072492) (lf 96217938911371) (lf 96217938911371)) (node (lf 1056825) (lf 1157559254183215118) (lf 1056825) (lf 1056825)) (node (lf 1056863) (lf 107763548586026) (lf 1056863) (lf 1056863)) (lf 3522847)) (node (node (lf 10551960982613844549646) (lf 9298276001523035996206) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7969930299079227113608) (lf 141301338374180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8255283307) (lf 3408225)) (node (node (lf 102816082649227) (lf 9150666034429723279432) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436448841) (lf 1157562558757945448) (lf 5436448841) (lf 5436448841)) (lf 68727597867061) (lf 7526974222785304559632))) (node (node (node (lf 756688309946753158) (lf 9150368779262130241576) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3825655849) (lf 1157559253780561928) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066907) (lf 15570468968) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 79724190736521) (lf 8855355984270085161004) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105505) (lf 1319066) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 111063962566726) (lf 1777873) (lf 1777873)) (lf 3195179)) (node (node (lf 160531650773029) (lf 9298086853637220974644) (lf 160531650773029) (lf 160531650773029)) (node (lf 119860593516682) (lf 1157552658723962918) (lf 119860593516682) (lf 119860593516682)) (lf 62129722466349) (lf 3342697)) (node (node (lf 103915460059301) (lf 9371927886321861476428) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410953392339) (lf 107761266884616) (lf 120410953392339) (lf 120410953392339)) (lf 69827109511223) (lf 7379481334988652527632))) (node (node (node (lf 24740957921293) (lf 9298059825442386935848) (lf 24740957921293) (lf 24740957921293)) (node (lf 1126004373065261226) (lf 1157532865769537548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241820701) (lf 1126029659147812972) (lf 6241820701) (lf 6241820701)) (lf 2105593)) (node (node (lf 1261056277933719577) (lf 9372080991117006307372) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12027736550504854519879) (lf 16375881844) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2007237) (lf 16778936442) (lf 2007237) (lf 2007237)) (lf 3178821)) (node (node (lf 96218610196615) (lf 9372062982216054931510) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793849485) (lf 891820489163980868) (lf 121509793849485) (lf 121509793849485)) (lf 8523751471) (lf 3277173)) (node (node (lf 3154436111) (lf 9150666037728258162766) (lf 3154436111) (lf 3154436111)) (node (lf 9003002018649834406084) (lf 93467883945996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393833) (lf 7600842268271616311320))) (node (node (node (lf 774704907479523466) (lf 9298275998224501112872) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16980091053) (lf 1157515273717448718) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 108862657576996) (lf 8523604055) (lf 8523604055)) (lf 3490065)) (node (node (lf 981886983818403978) (lf 7822347324439237607470) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 57729259986953) (lf 127554154610792) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 945863684893736996) (lf 66527500755017) (lf 66527500755017)) (lf 3244363)) (node (node (lf 128104447402149) (lf 9150666026733141884986) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214671) (lf 1157560357452955718) (lf 5302214671) (lf 5302214671)) (lf 1153054011597390000) (lf 3219847)) (node (node (lf 7583703057) (lf 9298276037806919712880) (lf 7583703057) (lf 7583703057)) (node (lf 5973401685) (lf 7305658327697637818380) (lf 5973401685) (lf 5973401685)) (lf 69827377979499) (lf 7600959364060951412764)))) (node (node (node (node (lf 40134926016521) (lf 9371873817837565493278) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098979476296204436) (lf 1157516372826439688) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 67626206978123) (lf 7305658328797149446158) (lf 67626206978123) (lf 67626206978123)) (lf 2072701)) (node (node (lf 6420178585566483398790) (lf 7379535393577343860780) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564857) (lf 2105492) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 127554758180906) (lf 729169) (lf 729169)) (lf 3260709)) (node (node (lf 999903581619609742) (lf 9371765743541136310324) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 50033081294923) (lf 1098968477689872420) (lf 50033081294923) (lf 50033081294923)) (lf 876619) (lf 3514795)) (node (node (lf 102266259726474) (lf 9372062992111659581512) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436416017) (lf 1157560360539963508) (lf 5436416017) (lf 5436416017)) (lf 13724936103172250681396) (lf 7379409277394614468624))) (node (node (node (lf 9597722763) (lf 9150404808059149271080) (lf 9597722763) (lf 9597722763)) (node (lf 3825541145) (lf 1157503178955145228) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 16778428538) (lf 138003407855771) (lf 138003407855771)) (lf 8523800639)) (node (node (lf 7674638256168252850312) (lf 8043708252224643252268) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1459212463857270853) (lf 17248337958) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 134153707094086) (lf 1712289) (lf 1712289)) (lf 3391789)) (node (node (lf 11611218085) (lf 9372026952319524274228) (lf 11611218085) (lf 11611218085)) (node (lf 59928551710789) (lf 1157562554328760358) (lf 59928551710789) (lf 59928551710789)) (lf 13429734148749316948012) (lf 3244399)) (node (node (lf 130303739125901) (lf 9298276018015710412876) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (lf 113039213253971786519593046) (lf 7600878292670588829712))) (node (node (node (lf 1207006483456327693) (lf 9371864816135868874792) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1126004372998013082) (lf 115459526590476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853205) (lf 13154598980) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 972878685320454292) (lf 9371765740242601426990) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1468229559387799623) (lf 16778535034) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 860263) (lf 137454523727976) (lf 860263) (lf 860263)) (lf 3293509)) (node (node (lf 100066833784966) (lf 9150485882748046737466) (lf 100066833784966) (lf 100066833784966)) (node (lf 8117504253868195217548) (lf 141301338636356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523669583) (lf 3252619)) (node (node (lf 792729753094504590) (lf 9372062995410194464846) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12618104422856315822150) (lf 14094008332) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 66528306077785) (lf 9371864807339775852568))) (node (node (node (lf 918828892453732493) (lf 7527055302971760164908) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228341791) (lf 1157518572252381198) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 129753378816036) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 1279072875734892573) (lf 9298086850338686091310) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 99135754527527676485877768) (lf 141303619993716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7305793449980110340134) (lf 62129453998121) (lf 62129453998121)) (lf 3457357)) (node (node (lf 8560118009301034123428) (lf 9372062984415078187066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 1157554860163170378) (lf 122609439695047) (lf 122609439695047)) (lf 8255348851) (lf 3391869)) (node (node (lf 11879686289) (lf 141296773898254) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 747678911533727758) (lf 5973385289) (lf 5973385289)) (lf 68727732068411) (lf 9372026939125384740892)))) (node (node (node (node (lf 110510650499207) (lf 9372080983420424912926) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228309031) (lf 891801246032773128) (lf 4228309031) (lf 4228309031)) (node (lf 1558312547588472923) (lf 1261716) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 114852675792889672658288700)) (node (node (lf 7600842271574581174406) (lf 9297996777246626889772) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1548473) (lf 91270270844966) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 108864805060676) (lf 1827033) (lf 1827033)) (lf 3211559)) (node (node (lf 270353) (lf 9150485879449511854132) (lf 270353) (lf 270353)) (node (lf 1486246156383649867) (lf 1157562554194542628) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7181262891) (lf 3228003)) (node (node (lf 24741897609229) (lf 9150512914241415659596) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948559) (lf 76974940848136) (lf 16174948559) (lf 16174948559)) (lf 16980549845) (lf 7379472327789397770256))) (node (node (node (lf 10403045515) (lf 8043618178033072422952) (lf 10403045515) (lf 10403045515)) (node (lf 12416622745) (lf 738667307118895116) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 137449289449594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061708849987774)) (node (node (lf 117110136316053) (lf 9371873825534146887724) (lf 117110136316053) (lf 117110136316053)) (node (lf 117111747322053) (lf 17248600134) (lf 117111747322053) (lf 117111747322053)) (node (lf 194621209395302) (lf 127556905664586) (lf 194621209395302) (lf 194621209395302)) (lf 3424565)) (node (node (lf 1368103) (lf 9371864823832450269238) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 909820594022334506) (lf 59928820162629) (lf 59928820162629)) (lf 16980484269) (lf 3441009)) (node (node (lf 8707709976289488486540) (lf 8043744299713359953998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 7305658325498614562824) (lf 119311307530437) (lf 119311307530437)) (lf 140204444672215) (lf 9298077826646756917264))) (node (node (node (lf 112709673787531) (lf 9371873823335123632168) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 1157559254048997388) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 15570518120) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 120407194837147) (lf 7600959373956556062766) (lf 120407194837147) (lf 120407194837147)) (node (lf 118211393151111) (lf 141298653937706) (lf 118211393151111) (lf 118211393151111)) (node (lf 974951) (lf 135256305746036) (lf 974951) (lf 974951)) (lf 3293511)) (node (node (lf 57727112241189) (lf 9371864826031473524794) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1157559257807093828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503584177088205996078) (lf 3408249)) (node (node (lf 3288719401) (lf 9298239994716249522262) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 135249326424076) (lf 135804250415303) (lf 135804250415303)) (lf 113643749955258445145505848) (lf 7526983236581629083676))) (node (node (node (lf 43433863553039) (lf 6715425585324827770924) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341871) (lf 1157533965415399438) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 107763280150566) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 121506572230797) (lf 9371900848231422787630) (lf 121506572230797) (lf 121506572230797)) (node (lf 128106595147973) (lf 1157516374705487908) (lf 128106595147973) (lf 128106595147973)) (lf 13282160193960348811304) (lf 3359063)) (node (node (lf 32438747504683) (lf 9371864833728054919240) (lf 32438747504683) (lf 32438747504683)) (node (lf 936862535504150670) (lf 141302815146088) (lf 936862535504150670) (lf 936862535504150670)) (lf 1007731) (lf 3506557)) (node (node (lf 942133) (lf 141303082745889) (lf 942133) (lf 942133)) (node (lf 5973286937) (lf 107761669537806) (lf 5973286937) (lf 5973286937)) (lf 69827243696187) (lf 8043555122140730982430))))))
set_option maxRecDepth 524288 in
private def p27850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c4a8826508aa047c327894f0c8216341fc8dca8d4b192c327894f0ca2253425a84b1055a0aa435284e909ea20e46dd831309a605ea6ddc64b0ca22534327894f0d4a13d441c8df11bea00b4012802b0fa61ee408e84010732370c49f8e050c9619444a6864d12a214ac6db84ab055e0ab41528a5d00a2014c3f688951b76041a6e1c64b0ca22534327894f0d4a13d441c802b0f7200b43e98df51be236dc25a84ab1c0e370a705c1071c13011c0014e078c9619444a683990c9e253c200811d1c0b0134701c0ad1c0319ac6f9c65d0cea03426f6c06300051a966db864b0ca225343268951096a12ac352852d0a56225449f8dff1be637b41af804d00d601b43dc87ed023e07bc22a8265128e19a432d867f01f137fe325864f129e12c4154823b1bea37f66bd87d29be7192c327894f129219344a8858d1be628ac2618a2e9be7192c327894f12920fe432689510b1a19042f087610cba19ac328894d0d4a14ac49f852d112a36dc25a84ab1be2251c6e1c2c106bd251e026806b0f72047c6e146a59b6e192c327894f0ca2253432689510c8228b45c48307061637c44a3873f0cba1d846fa86a5129216341fc85e08d4b192c327894f1b6e28b46fa8b89060e0c2c328894d1be2251c39f865d0d4a2d745b582e9076e37cc1f984010fa600b441c816909ce37ee16a8df9857637de69586da9beb08e411d8839005a1f4a6f9cdb7145a2e24183830b0c9619444a68df1128e1cfc32e87610cea27fc327894f0c9a254432084b1095617842c0858f07a2245c06880bf0fa5251e6db864b0ca2253432084b50956128c2b58391071a0e6449f89470f720d7c05783829be307b40f7883900561ee26f7c4b1055235ea6f6cdb70c9619444a6864d12a20afc49f852b145a0c2c5c44dc3873202b26dbc64b0c9e253c326895105520a946db84cd098213246e18b8a9bd719cc0674de983de0e642b54de784ca11542f086231bcb1d7c6f1c7790eed378668681849bbf12d415782ad00d602e237dc58d07f211342f083bb0df61d7a6eecdd90579376e15b8dd98db2375e6b381329bab1a740a44d718d321c2e38586d68d372c445ad812d0d3635c415e4db78992192c328894d0c9e253c279893d09ea20e4274864d12a212d425884ab055e0aa415284cb099a0c4c10980110056009401689170f721f4c2c78235023e07bc1cc84011556034c33a80c30cba36dc3358107009a02b26e9c6630cf5374601280029b9f17ec57d4dcd88aa03ea6e5c5e101f61d043af4dc98572371e25f86cf1b8b1db438d4dc38b1e084c48b4dc1968e29740cf8b129b7f12c415782a901ad36f602080029b7706fc6dcc045000536de156829d000636dc022803f03b205626dbcb330c960ab414e8045007e2d2454781d3038e235a6dacb4703922cc26d9c36716e136c612780f09b5f00e40014dad8c9a192c3058437156136ae156829d001e00340e94da9807e000a243c64b090e12e2284c5090bd1367e2248465101907d60fa813502e91b1614985df1b2e1b126cac3a31b3d20366ca80fa900b203403f88049b4f128c1c14da5853a128c08a40e181c2000a6d1c03900e5368635e820c9b3f0afc1874a4b9496293c15845738ca215ca685c6c30525204625f8d0b0305201e408807f00fa201a408c81100f6237a6cec2db0005366e01c806e9b33198c38c4d978cba1d826cac49b0cfe1de438740f59b0a03d237dc7790df51c56330871509351be638b86f88f031e0c3c04d9382f2003c1884b03960a2c0c1584d9187f20ef26c7ca4314820ac258ecb1d163e0ac26c6c1251af612c41584d8b81f6083434087630d7d362613582129b0f133426983549b0b1a1414986610d91360e230862c96432c8459182b085070a0c1264d81801e000a6bfc0c30196103c6bd4d41863e35040c24d7d824a104c06c4d7b824a03626b0c4bf1ac2051a6bcc2650c8a115414980fb0d861d063bc867e8d8f0a4c3a087430d8d35de1e483b29aeb1de439e4d738eae1dc2421c03b036201ba398c76d0e612106328864d0c9627642a789d0907707240e78a768dbf19443278843107613cc42046b18e161b7a32ac6550d611ad60e181868d3b355434e46598cb21ad26b8c6590db135be28f8d6d864635040c34d6b9a660b4a351c6590d451b8635182d70cb21b826b4c3690a22351e6a384be8ddf1d5c3774d678cb21a6a6b2c1331ac7355435649438ab6153c4a14d618d3e1dbc38e4d5f839e052a6aec22115a9356e1b38b6e9ab30bac1694d578c9e192c154829d0446171a6aac76d0d21354e2888d519a7a0c82684cd090ddd353e05780051a9b00dc04d4d4b8a2e14645a04d498b66275a6a3c7231a8b1bc41914d439a5a0ae26a0c6b30de31c2c3784d3f9612057c5ba4d3d8de212fc32b87229a772c640af8b8a9a731944327864b10e221a42a7882e9a6f00dc00680029a6b0c8c16b8d339a321bb2698c3371a5f0c8415e8d2d8dd634ae3b686ce9a53193c32583e50b89349e01b80af0135349601b8d23800a000a690c0370005347e19b82bc9a3b12fc16b8d1b8e3a34663b786dc8d631ac40c24d17897e342c0c34d158eae1ac2689c6551a231c7c25f4d0f87ce1712686c4bf1a171ac4684c7570e3d341e3b7869e9a0b07245a24d038a1a14645a34d01855a0aa40a6817699ff12d425882d90619) (q (ReplayFast.packedGroup 6 0x163449489a5026a22d4296820d01822aa2106c4b5055e0ab403b8075006e02da033c94d009a04a4327864b137219344dd84b5055e0ab410687c1016e00dc03387f300ea11541328135125208d408d8d8a80cf253449f864b0c9a26ec32889b500ce370a106c94d127e192c32689bb0ca226d425582af054a028c1068135116a01dc039852d00722e441078104841b192c08f894d009a04a432789b90c9a26ec25882af055224a412f82350d7a1f5c06d820d0d7e19743408dbb1b9a1fca6ddc64f0c9a03f405e85a315ed1af6327864b1372100411a864d1376097c08f8129041a1af432d8dea929b193c32589b90ca226d44a684f510ae04dc6dd4ddb8802034a6c9c4b509620ab415480251b25372e00781789b7736ec3258651136a24fc32689bb1b8722d429684d1172136ee325864f137219444da894d09e625fc27a88571b6e1f0449f864d137612ac15782a50b1e163449489a5026a22d43b087f3018204226dbc4b5055e0ab401580b89b4319343258221173634263068a2184962ac24a6c4c7129926be598895f844a253e11081f4929b24fc327864b137219344dd8651136a2e2429688b509a204ec5c589498b1e24a24a3c4bf1a120c7a49fc4c9128e082432686510a860664325864f137226ec4da84b5096212ac49f858d134a252426084cb079e25342e784f312fe0c346948b611bb62c6a4a6cb111bba2d6a4a4c64d128e194409d8542927f251c32686510a86192c32789b9136a04ec49f49478c9a1944325864f137226ec4da89290992163c266893f8c9a19442a18199163213042658b8b16be13cc27a893d8572245e6b8812e91af193c32589b90c9a26ec15482a50b02163c2c68929134a086c06080bf0fe61f5c08d845504ca03ec200823b01a6225633f87790ce503e6311877f0cc21a1407c4839810e000a3f6c00b016d1f4e2f5864b0c9a26ec25584a3054a0a74129844112be17ec4d747b9855a0a940e0803b03791d8607981990a5a013c03b8a5c8e7f288450e82eb14551a963a186e48d37002c00142f9855a0aa4691817883eb192c328894d0d4a24f41ca864f129e13cc326895103ea2254296864103d215ac39f865d0cea1fb43e9823b023a0ff406741f58c961fb43e9869b1292193c4a786a5127a36dc3268951096a0abc15682a9054a1d842c7891705f224fc09d821b037a0704060803b0f72000c0388011003202dc41c800b03e91ee66db864b0ca2253432689510a5628b4327894f0d4a24f42798b890fda1f4c11d83fd072a1904156829d128e15ac0f181ed03de235c41c87b902e202bc0ed4947823a37cc39f42f98c96193c4a787ed0fa608ec08e86a5127a0ff4328894d1b420be403587b903de38044a342f99b42192c327894f0c9a25443b0858f122e1fb43e9823b0ca22534352893d09e60ff41ca8db7096a12ac15682a506be07041598129026a0be441c86e903da05ac33186aa8ec3192c327894f0fda1f4c11d869b0ca22534352893d09e60ff41ca8db70c9a254432084b509562e442f0852b0eca24fc32f86e51b420be43b082b306bd368632587ed0fa61a9449e8011002a377c3dc47ed9292192c328894d0c9e253c352893d09e60ff46db864d12a2190415682a51b96370c6df80bf017a245c3f6825f046a17846dd875f0382196c0948da09b872524325864f129e19344a8858f1b86245a6e5c69b1292192c328894d0c9e253c352893d09e636dc3268951096212ac44a852d17122e442c78917017e13141e8469b89861a6a6e1c0bf1b7d1d86026864b0ca22534327894f0d4a24f427983fd072a190411d85e10ec219746dd811d0cd61fb403387b903de02b26ddc04d0c9619444a6864f129e1a9449e84f307fa19344a886411bce370c29587b900d624fa34dc58112920edc3258651129a193c4a786a5127a13cc1fe8db70c9a254425a84ab171214b42958895127e36ec1af804d00d601b43dc87ed1b8608e411a8839122e04d434d4dbb92920f343258651129a193c4a786a5127a252e2798aa69293192c328894d0c9e253c352893d09e619344a889490b1a252c6cac4c5099e2e2a4a5c64d0c962544327894f12921634328894d0d4a24f42798db7096a12c425582a9129624fc1aa835f007a01346ca84c3172214b444a806b00da1ee43f68dbb047208ec41c87d3000600846bd4d95895612d46db864b0c9a2544328894d0d4a24f44a5893f06be01341aa803d0c9e253c27982ad05522e24296889500d601b43dc87ed1b7608e411d823510721f4c48b813502f60084001494b8a560ad45ae46a58c9619444a6864d12a21a9449f852b1b6e2b32352c6a5002236dc32584b5096212ac15782ad05520a9414e894b1072372c15f8d9506aa0d7c01e8003001a02dc6c687b900261f4a6e5c64b0ca225344a588390d4a0044326895109620aa46e5852d112a377c3dc80131bf9372e326864b12a2193c4a789490b1a19444a6894b107213d46db8b8909862e424a5c6a5002212d4258894b09d20b04189494b929636dc2838b8892971a940088db70c96193c4a78651129a19344a884b5096212ac154852d1bfe22546ef87b905820d541af8313061e00f4026806d09d21fb44a58dc30b1e245c6c081f49297192c327894f07e6252c16e80029b871934325895104ca115408f864f129e19046e54dbb8c9a) (ReplayFast.packedGroup 6 0x27b423580f70d0e107433187089b770ab415482a5053a36346bac64b0c9e19444f8801b000a008c01087c9132e21c4285807d09ee2a223e9c4a3055e0a7408940bb8c9e192c25a84ab055e0a944d280bb1272164c3e9800300c60d5c02381068fa72db45af84b509621f4c011830e8fa71944327864b132e0bb41758a2f17160084285477b8c9e192c08d811d0ff21f6c4d280bb1402164c49c46898f061a22329c0231af517e6325864f0ca227c425a84a3071a0e644eb87c9010e0df2096c4cb0fa6193432885430b62019c32584b50962128c15682a9054a1334260830d025a16345b68b5f17160ad427a885102ee05ec00385f90376000c01e803716f22a3c1be8369130d17e632686510a8606dc52f833916f213ae0248002825b12d4258830d0332193c326864b055a0aa4152829d0ef6265c5a88b5f16b62c0c27584f70b12164c177812d10e2287434881770ca6001c38d8003097e35d40c6860d12ee17e45b14d75855a0a940dd8b39007a147c5a947d38b62019c328864f0c9612d425889f10b1a132c5af82b513261304186477b8c9e192c25a84b105660ad418689968777098c311877b0cba1bf41dd45b18b62132456645b189921f4c326864f0b46083c2d88d7500cd362e069889501f51d563b787548fa713242d880670fa6087c26889489aff193c32585c69aeb252410f47f385520a7411145a98e7e0bc42d4421f8ca21934325821f0fe627ca6b8c03d00052aa66b882ba935f2e4c154829d135d25263dc8002925313e443646fb85c634841c045b180ce192c25a84b1055a0aa426786fb125225242618313134a13242d8800f02f20b742958b8916ba28b4598816105e221422d8c4cf1252130c37d89a51292019c15682a9099216c4268817a93732e4c4dacb61066e2dea2d8c4b509620c4c32582dd0a4614ac2d88b89135713d442849a58c9e193405e80bb0b451f5625a84b106261944327864b0fb21f6c2d887d492ff005c51549498c9a192c25a84b1055e0ab41548949001a02dc6bd87cb0fba130c4a6c64d0c96193c4fa865113e612d42588313133213cc00a8a2a92931934325864f13ea19444f984b509620c3c26185b1133124a6033864f0c9612c425182a9053a001c00484c9044607d42e38929127f2b541f588b492532b34328864f0c9624a429589f09253002400386510c9e192c25884a305520a741118acd03ea171c2958ad507d6235e2d989e0916b193c326864b13ea16cc4f14857893617846cb87108fe714bc46746fb90ae001400480070c9a192c37d865113e612d425182ad053a076c1c187f290af1bec1548857041e35fa42bc00100ce215c03884c90fd9215e326864b0ca227cc25a82af055a02dc04280870fe7244c2a889d88fdb1934325865113e612d415782ad054a02e40e087cb119e014c2978a5c8df70ab415482a5053a1fb406280cb041e36340008067055a0a9400d807109921bea3f6c00100ce0ab415285a10992030c6f7801b00e2134437dc1c1159a087e328864b043d1b3e15682a9054a0a740038d8c8b6313cc39f8b5b0b530bb45b445238ca2193c25884b5061e142c32589970fb621c400c873e85bb1944327850b0c9627c43ec886d132613e400c8a2a843f14ac29888ca80cf087c2618066803b12d415782ad055200743f6817480cf194432589b50c9a26ec3f9852d043e13a4033864f1372190415482a5042624a42c7823516322aac16e815b0a461bec4d283c916be245c15e45238c9e192c4dc864d1376019c15482a5042624a42c78b8285bb193c325864d1376019c10f893f0ca226d43f9852d116a1ee428584c50a460b7400145238c96019c15482a5042624a432789b90c9a26ec2c78651043e142c17489b50fe613145af82b90d9e194c38d85230b8a26ac5cb85a90b6212fa16ec4b50962128c16e830f000e355c1f547f380ce24fc327864b137219344dd82a9054a1fcc109894917211fce261821e84bf097c15c47d387962e0235ec2bd04bf35c4098421f8d7a019c49f825f0f72192c15282ad0382000c32789b90ca226d43e9885709ea27f40f68239009a19344dd8641096a0abc55880fd0fe601c413280f5043e001c3f6421f85520a74597821f044607d23ebc01314551af6327864b137219444da86bd0fa7019c49f825f0f721f0615682a902f605dc3b0c0070005097e033893f0c96193c4dc864d137619444da84ab055e0ab415482a5116a14b45c484f309ea25fc42b8d9302f6004401587c10ec21fcc12f8dc11b72041a12fc6510c9626d43e08399127e19344dd88b50a5a27fc13181e900ce1904026807311ae02b401d803d007219a43e9865b0eee1872033c93f0c96193c4dc864d137619444da806710ae13d412f88b50a5a131c5c4425f8276097a35fcd1b097d1af642b84f5154d1ade0ea81d90016348212fc64f0c9626e432889b500ce215c27a864d137624a42c784d1098e2e2a033c94d009a04a4325864f137219344dd8651136a1904033897f072a13cc12f81371169097e0f4852d04c606b42b58d750d6d019e4a6804d0252192c32689bb0ca226d4033801100561f0408f81ef073202b4334865b0d6e097c4948135116a14b413181ac84bf192c033802d0fae00ac3e0864f137219344dd858f0d79019e4a6893f0c96193c4dc864d137619444da80670b1e))) (q (q (ReplayFast.packedGroup 6 0x27c42c6858f08391fc62558061054a0abc325865100421fdc08485b115a11b3e2a1821f14b919fe575833d1479188608d86208ce70fe408d823b0c43034c44a80f687cf12c425182e307cd09f6290827c846b13241af40d78a4212d425582ad054a011402381bf06b602fe10f8066814f010c00140218042196c33f864b0ca219344f9826508aa008e08d80f68043192c328811b0c9e27c433980210fb2100411d80ce8043192c3288023126e1d7c32789f109620abc15682a9054a0a7406b8d8d014e02fc56889dd041e16c41fc8235047221b401680211326130c00184cf0c4108d615782a90962035c0538ad10b62018451d82ad053a0a946c6864b0c9e19444f886410bc21b3c3e2804f119615040e040238ce61934325865113e6193c4f8858f103a1f6411a83f907fa27744c9806109620abc15682a9054a0a7406b8d8d15a216c41e680230fae000a367c0270052043a11ac64b0c9e19444f882350c9a27cc2c786410ebe17742d28673103a1f643678dbe8b6727842d981f48d9f1934325865113e6193c4f8858f04120184154829d15a2168c2d883cd07961f5c3f8800303ea1b3c111481d846a046c20080ce90372bc42e78af88d4f19dc3a186a6902704746c547f18c96193c32889f10962128c56a83e911ad1f6e3b1867480c30184001803915611dfe156829d0dc7053c0ed46c3855a0aa400781790cc3131c0ba43bb80fa299a0f3c0010ca2192c25182af053a367400689d31412045c03e881a80c32a5c325864f0ca227c403087d904761004026864d13e619041dd849308aa113422887f713ba019c060806d00d224dc46587c50b1e079c33085e109d21a1400a80131326364c4364685823a380a330c11d0ece198433c80ce883b277406089368777192c327865113e201843ec823b08020474026864d13e6033c339865b0cfe0eec3fb80fd1561078625182df0705029e326864b0ca227cc32789f10b1a163c4ee80bf126d018615682a9054a0a746c686510c96193c4f8806100060084011850b0839018615782a90962035c326864b0ca227cc32789f109460a7401b81171036029c3fb80bd134a018c03089dd00ce150c465858d0a622e42053c119007200ec026864d0c9619444f9864f13e21904152845504ca0eec33f865b0d86029c46581e110da08e40f2829304f609dc0fa828312e507863258651005a009c4c987c503ce1f6a053c64d0c9619444f98455023201341dd86850cc21dfc33f865b0dc619a4132803d007200dc01d80110c9e27c432084b509460ab4152829d00ba01943e28067072602b405381e103d601f4486886d13a6074c016837d02da05344c982c9037a0ff417b85210c46173c6bf8af88fb719443258397023619a425882a9015a004400a8d7b0fb11886326864b0ca227cc32084b50956128c15782ad05521f5c026806500c600dc01c805f007a232c3fb8da50f8a0d5413181e70236115440d83970a421f6c4f484410bd618843bb84cd0cb605ec334801101591f6e08d846b10191f5e328864b096a12ac15782ad06ae010c0238327016a36944e987c5103601f453547d58476177406987670f7b1c5c33c477b8dae1cfc1758d05165d1cfe59381c9167909f6260827c8daf2ce40e48b2484fb12c425a84cb061e132405d86510c9e192c15782ad025a264c4cb89890e7e27f45c5858f1242030405f87f10faa08ec36b885103da037c3de80b9016e013401b8d790006020c042881304fa239a36bc2ad05521b5a39fc4cb0962192c25a830f025a193c4cb82ad0552043c36bc4cd02f5195e021869a8bf313dc4bf45a996d20d9c5ba43bb84ca03ea096c5a90e7e2d441778b5a817702ec1fc858d099604b419884b50962130418684c917162d7c5b6810f05d60eec291c4cd16310eee0ad844d0c820ae436b86570d320eec097441d9592043e328864b021e13cc494410f8ca2192c4d5899281bf13d43eb40bb899604b422683b70ca2193c32589f10ef602ec3ed83fb083a03142fc80df009a0d44036806901fa23343e481e90a46193c3258641096a128c1578da506fa20744eb847500fa126c054866d0e25037e2fc80010c9e192c32084b509560abc15682a506ae041c2918a11016a0cbc4eb87c901be038c40e897708ea01f413b849b021e1a243864a11896a369a291c001000a002c29184c105f117e6325864f0ca227c425a82af055a0e341cc85f913ae1f241a8808701691076096841d076e12d425583570fa712ac15782a51c160312384c6750ec61c4220ec12d1bda0edc06240bb8ef6193c32584cb025a113425a84ab055e02ec3fc8265083a000c3e9881d14221c241ab806500be366c01b8da4942312d425584a3055e0a740088a110226011c1ab47d38c9e192c25a84ab055e0ab43e9801114220d5c0238327008629ac4eb80b500fa1f22508c64b0c9e19444f8804d00ca017c07d88cd0f921a0c0f48399015a19b632f866c8fa7192c327865113e2190425a84b10956128c187899707ee0e543848357009a00dc406837d08ea275a384c64f0c9612c425a830f132e011c5718ae705da284220ec2ad05520a9414e8d8d0c96193c384881d00021fe425a84a3000a35d44eb837d064a0d44075841c8e1312c425182af05520a746bd8005022d107625a84ab06ae0c54327864b0fa620746dd89d7064a) (ReplayFast.packedGroup 6 0x114c367406980221934325864f13ea008415784b5055a125c249839907221f2c4dd80b5005600a40358069009a21cc3ee88cf0ff608e4367c26110251b0e010864d0c9607b40f7887300561f2a2d8c64d0c9612d425183710b6106ce25a84a3055a0a740d94173959205cc13e86510c9e142c0b88031000612d415682af016a1934325829d00be017401d89bb0982074c10f8db5122505ce326864b09460a741578117103e04640108999072a004413e86510c9e1904564850b02e205cc01387cb03de000c36180ab0cde1c5c3a286c70a4237a2363ca6f04fa193432580031292233c54681a9034228dc01d8a768d87193432584b509460ab414e807d00f62764489837d0092074a2d8c38313b109f6251829d04fa001c00484b5055a06ce1c181db036509f6326864b04fa266415784b50962128c15682a9053a02dc3e585b1001e036408b87dd103e0054504807b0d73076c48945b18b6212d4156827d0ca2193c251829d0a160e0c37181b38c9a192c4ec81b3004116c6325864d096a0ab415780b70f9609f44cc81ad09a604b213ec27d0c9a192c2d889d88cbf1d1432ec7170cdd16c6326864b0042193c25884a3055a0a742a8891303b6054400789510b8e24fa13ec4b509460b6c1c140a983de0e6405442358c9e192c2e2421180be000a106c4cf061906ce2a8891282130d0c1af89ba81bf08e411d8873005a1f72012c0df0c9a192c26784d10992130c08488cf12921934325864f13ea008425a84b1154e13cc27a899910e6009418941098c9619340d985a1127613442618109099e037c32789f5055e12d425884ab055a0aa41528235041a041401c80030012001c1868177042108d6326864b0c9e27d425a84b1055a0aa40bd8313042321cc0878210841b042426181990992133c25a84ab041a0d5401e806f0c9a192c06f864f13ea008411a894b133108d626884c30c9a192c32789f5004200ac0d988730b4213d449d821182562c42106c1990c9a192c32789f5004226ec10680770a5e2e2427984f5133200ac4394109899e037c326864b055e12ac152827d046a042446789bb0d1e01543fd41b38c9a0a9406f82a909a2193c10885a281bf12d425585b101be133c26481b31ae20d5206fc64d0c960abc25a82ad09a219740068009016e1f2c26180de8cbb1934325864f13ea008425a84b1099e130c186865b933213cc56445c992a2172433145b380fa207a0d6c0210c9a192c25a84b1055a0aa40bd831110e617e44cc40df8c9a192c32789f500420abc25882ad0552003c004817701b221cc06f87dc81f316c4030804d1b5e000c01e806300be03e426184d1035909960d08b10835b2bc4326864b0c9e27d401082ad055213d42798873133205ec01680c507962bb207cc5810042193c3258641055a0aa407c87f90fce1e4c0f482630a5a047c1cc85b30eee1df432d865f0cd21cf435c80ad1bd206b400884e909ea04a40bd87e081f316c42c080210c9e192c32084b50956046c22a826501f603e434085210a5a19741aa88cd0dfa0acc1e68d91118503e622a80f88d1f194432686cf00cd08d625a84ab0469018603080028cc722d456a41b3896a12ac0d9441d8aca2bc213ec2ad054a134420e41b3899e08d2030c2ad054a06cc020827d00c11846326864b0c21188e326864b0956128c30684408c3b198c34741e795be091457d406183660184021861c836712ac15282af00c2041c25a82ad053a02d40d9861d0092079c19381d90d86132431146c389560a9415781070042193432586c30ff614b43f346c3855e12d415680b50042193432586c30a5a1f2c48989d9009e01fc51b46c38042192c45f855110f9188e156829d03b212d415780b50c962d1c52e8a8d039a1ed43f5804f10f9079e328864d00ce150c10f81e68c3b12d425584c906b6019c10f8af28b67193432587fb0c8212ac25186230c3a111c2f584410fe90b7627a82390d8e15aa0d9c06105ba012436181b30b651eae18080328cff0084327864b12ee13d442341b3896a12ac0d987f306b6019c33f8d7f135d1b0e16e818b02aa04dc2d9c2ad054a107626481c085bb0a94156827d899206fa05dc64d0c96244c4838dcf11b9018625a84ab055e0ab415280d7008e00fc02280b500c2042405d80670992079e32582ad054a29740df81e70f2601543d541e780a2014c3f340bb8956011c25a82dc80c312d425582dd0b610086328864b096a12ac15782ad054a018401087f70212041c0f3881d134a16c405d8009000600fc3eb80b5060200c205dc2a500c212ac157864b0ca200843fb8109103a16c4083864d13e612d413e800301ae011c3eb835b079a02ec4ee427d8c96193c32889f1054a018425582af00421fdc084841d103a26943ec811d03ce004432084010faa169425884a305520a74003822b07d616ca0f3c81d0fe20184325865100421fdc15284ab055e042432689f30c9e12d44d286c30b460f341af87d704fa079c00146c38c96194401087f7054a018425582af021226943f884b5018222540f387d305bb13241ad41e78c9619443ec84b5055a0abc03080b90f8a1b0c43682dd0026079a44ac6510c960a9403084ab055e00843fb81090fe219344f984b504fa133c1af481d883a2b423f8c7f1083b0a9403084ab055e192c32880210fee042432689f30c9e)) (q (ReplayFast.packedGroup 6 0x14422980fa80b70f2c1d940538476100424d8709019d00960128053000a0172029c02500a60104001805b004a193432586510c9e12d425882ad055201a2029c05b004a1944327864d0c9612d425882ad0552014c0028069801a002c1878999025a1984285405380a634840124053895612d402d806906ae00940218d2300a501a60128053000a193432582af09560ab415289bb00d206fc467868f00aa1fec6d4810680d3193432882ad054a01a42a1406383922cba029c64d0c960abc25a82ad054a02e43e5806300a602ae0df8069899a06ea029c64b0c9a26ec46780530d1d018e25a805b004a12c4255835706be018c006837905c6130418940638c96193425a82ad055e02e43e5810900b71314326864b0c9e27d401084b50962018c02d806900b6018c00180250c9a192c15784b509620ab41548005001628ac188817901b2266443980190fb901a627984f5133221cc6e8831080b7018c01280790c9a192c32789f500420abc25a84b109560a9401b803f020e1fec08d805b09e613d44cc8873062200ac00886c3005a1f2c3ee83990476100470080aa80c70094006805d8c9a192c152829d000600fc0208043049a25e40f386230c21016e012803f15e10096326864b0c9e27d401082ad0552016c02e8115004a131454484f309ea2664439830102f5009608a805b004a1934325864f13ea0abc25a82ad02d634a403480d70f9602dc008830700c5035e08a805d13ee008432084e901ae1b1c02685210152197c6f441ab922e0aea0b5c1151509035e08a827d146e035c5468003022a017453586510c9a12d425582ad054a0114023816983760d5c2a1411580b60abc25882a9022a05a418380d902d505ce01d800282d7193432587dd0c96193425a82ad055e016c08a8169060e02dc3e584a305520a7408b881f00f601f448989d905b208d43318a0f12a2004c115814d10e505a608a805d00b61934325864f13ea008415784a3055a0aa414e8ac909ea21cc0bd802b0f96045c40f807b00fa244c4ec8d0105b2172208ac11500421934325864f13ea26642798ac900c7193c328805b098209f4326864b05c60b94285802113320e544fa83fd059213cc17b86e50e8619dc37387170e8a1b243b38025055e12c425182a9053a045c40f811902d20f940318a2f01b228c43ee85d101a5018e326864b09460a741578117103e046402e827d0c9e27d40108641055205c400189490456233c4a881e9046209ec2b58293043e06ac13081a713761fec0318a4282d3017413e864d0c96193c4fa80210c8212d425884a307d216942ef828d0ad6000c4a4821f13760c9c1c041158c9a192c4cc82af096a12c415682a9002202dc3e5801501b21f72034ca8f1512173c548405d80d2192c32684b5055a0abc02e80b70f96047c02d82c90962128c154829d01b2045c3ee881f002a266408a82d90776276208ac64d0c96193c4fa8401047600944f1847115a2033c33887830dfe0f642e784c7159101a602e864d0c960abc25882a901b21f74325864d096a0ab4157805d016e1f2c03484e909a62532034c05d098e28aa02ec1290c9a192c32789f50042004402e86c300d200ac01488730fba13d411c816b023a100435380d280d30094326864b0c9e27d401082ad053a05a427a887302da01a45998115151d01a6325864d00ba193c4fa802102d213d4439802d0fba05b43e5811f00b60c0403486c3002209f4156829d0bb2175c06986850cea1d8c33580ab01ae076c48981cf099a2cc206bc04d0c9a192c25a84ab0a42035c1af87fb00a226ea0b5c23902d505a602d805d060e2b2208ac1cf0d71017626380210c9a192c327865b13e9016e02e82ad0c96193425a82af00b602dc3e58115098a06b202ec4b500b612c402e84c70621017602e864b0c9a12d415682af00b602dc3e5864f13ea00844cc84f3098e2a2451580a514b5045602e864b0c9a12d415682af00b602dc3e5810989620c3c0848999098e04b2084c4b50c9a192c25581ad09820d7c3f689ba80bb09f4326864b055e128c14e810900ba207a084c27d1ae2193432584b5055a0abc02d80b70f96128c1be89d900fa2a0c1b38a7e81bf0d3401e807081bb1b34374405d9b5e045202dc64d0c96193c4fa80210022016c27984f5133221cc361802d00561f743e5823b08020e64342864b0c9a008432789f500b613d4439805d02da06ca06bc2af09560a9408380d70005017602680210c96193432789f500b613cc4cc84f510e600ac3e58399005a1f74200823b023a12d425884e9061a1b0c008827d055e12ac25182a501a619d43b1866b0156017406f8003018a1f4c083837d01ba16cc4ec40df809a193432582af09560ab415282bf1376014402987fb119e041c6dc81ba80bb0094326864b05520a94555821b153a082c49d405b8c9a192c32789f502e6037c0b986c315920c2c034864b0c9a016c3e5811f0022017438b866f015602b408487470d9a1aac33c864f13ea05a4439802d1bb61f72084c04d004219343258641096a12ac2b585b10a4204245a8416982d204fc0d9405d8c9619340b98ac90d86004432789f50d5206cc09f817110e608e40b4405b82e6004413e864d0c96193c4fa82af096a0ab405a802b005221cc3ee82390c96193410889bb0c9e27d4200804d0006016c02e87fb119e) (ReplayFast.packedGroup 6 0x197c106813f166e22ac57d46a98cbe0124354832f041a2e1c21c8aec8dcb0dc454946a9894612d41c188951015197e106813f0c9a192c25a84a306f61aa43bb88950fc220bc3058415086e1b9432f83d3082a2bac27085171a691b962708b8d16f6145c19186ed1a7a1dbc2bc86dd1ab217da32fc3b110be2bc41a586510c9e19ac465814d0cbe19842d686e4905f13845cd8b7d0a2e15f469e8323082a22641da4777841a19343258b87105e08342518b870c9a192c255843d0c151b8e020869a8d5319343258b3516522cdc270851706ce15f42dac60b082a351a1a5c5b50c9e192c371420d896a128c152829d0bd62b1410680490eee22ac1288197032a07441c1832b0d520ab4152834b069a134c0e046a9896212d41868ac90d520dc453346a98d52232e327864b0042275c27989868eef04fc25a84b1055a0aa45978b350c6200842b28b31099a05dc08784cb0619083609f84b509460dec10688950fc21ddc1e987358afe138439a4777827e2b1425a84a306f6083444a87e10eee15fc270851505520a7411385b516f6230e69e88b5864610541da477789c2145432589c70c621ddc5bd48ad836e06523f0c7e106ce2a0a106c64f0c9612d42588b2f166a2ca431883670042275c2e784f3166608344c348ab809212d4251881d112a0e0a44cc3d31a391dde3bb82d7082a1dc244ac2a9053a089c2aa480b827e2caa3b8cd33064515560e8800b02b104fe326864b0ee204fc6848b70827f04fc6ab85548c23160c2c589328aab139c3b8813f05520a741128ac51b5a2e6c6d0857d03ea202c44c83d3112a1dbc38e84bf0aa615543084899876a10d4558480b83ea139c328864f096a128c1bd8b7d128636cc405489589ce1b7434f82d70422052a43dcdf905a521e66fb82b88ee304fc6ab813f053a0aa411286cf0ee22b52439cab110e3092c249c64d0c96183215fc2bf0b62193432584928f271934325879290db193c32584b10946343a433c60b166d218e327864b0b8e171410e83d30c23139c308485f896a12c4161830c90bb12d425882c10619216e0f3868f8d1e1a1240bc64d0c96236447c88f70be62b623e1cb3d168a0bac59c407b902e01ec3e145b58c9e192c2da8d4903e916d62d685b512892126108866a908f0a9414e860d0c1610dc126467b8ca2192c33d483d8c9e19344ca85f1131920be125860c905715945b5480b9016184240fc5cf0b7519ae328866b103e13e427a8980903f194432789cf09ee260a40ec435065d204e46a864f0c9623e42d788f4901716b44a24809896a12ac3fdc4cd03620d7a3fcc64d0c961fde219860a8eb31ce43ac47738e721dca3fac6510c9e20a447a84f511e51fce327864b0422073c5978b35166e18c401089d709ea217a3f8c00900051ed63da807d10151b26331810f0a9a1b22371c6e3138d1b1e32786c68cd71944327866a8f2710e430546c98cc6193c32687930be620f427a89648d8f1b1c364882f09e620923f6c1cf039a2c8a3f5c1a103091f9e30c80248fc30dbc1b88b648fbb18645b647d9866e354a3ebc65100ce153c4bd47d582661a4625f8dc50d211f4e36781f48f971a5409747c58c9e192c01089ed09ea219a361c6c315251ece328864d0042279c2f9896a8f27217427b89848e0f1634430441b883618e438387170f111df62b28560822b194432581148eef193432589c5138e17c44df47378eae1cda303c5150af618c430347718c6207d23a3c52b00cd1cf66e382bc817f2dec5bb8631017d181e3038d130ee11cd628a8d1c8e4b1944327898b13ca13e443146c78ca2193c36347218e4a1c262bf84be8dff0a74154822515f21b3c37f81f48d730a74154822516e22dbc35c8b268dff18c457d46e993ae23d4372c54f139d197e328864b0cbe23c2371c9410b5e270a370cb750b5235ba36fcd5b16f51b3e6ae8ab68cc7043c328864f0b6617cc36f896f09f225522d9c6510c9e19342d9410f8c9e192c010810f0cc613dc4cb46a78ca2193c35346c989ea13dc47146c7921220b427c88e08d870a74154822514e62a4435cc631129d1aae21a83e88d5318c457c46a7920620ac27a89008d1f0844328864b12c6153c4b446858ca2192c46c867b91ba153446d46798e4212fa33bcb4b055a0a7415482a512be2c8233ac8db0be6242a338c51f0c9a192c47c88f70cdf17cc2f88d6c8cd7216442d84f31091198e327864b021e21c2330c6510c9e23d447984f311bd197e4e3854f1381196e3b787348c231b840a545ff8962128c1f583b48bef2e5c2678b608ba31c9425f45c98e3a12fa2d9c9ef10d613e44c845b18c0217ec01244978bfe17dc0124493857e27342f989ca87eb0cc46a843bb86ce2daa185c33106410afe326864b12c225a42f88966851b147c6a0427d8a9a1ecc03e880884f721ec2a6887884c31534482425b85d60ae211bc8990c0222b210fca63067a2e520f4c1e90423156c2a8802083d3194405d854d11b6180457d41b38c9a192c30680e70c1506b625f8d1b05a505e603386510c9a26740b5c54d115614b44d0411591be261c2a789808213201c3dd40d3823608dc06940dd81a60bdc06e867a81e303c41da8485022d03de1d1845909710396092811681b30ad41c7834681af046c12d80f6819f12b424e82870226045c0728d2280d30fd4067405d823e)))) (q (q (ReplayFast.packedGroup 6 0x8b619882c6845308b414b8228919f0cdc46748e3866e237e68884bf0dde1c2c46cc321082a233a46bc3d305a9233e1d983b70579230e21b83b2916b0f141d948ad87920ec41d982c707b60bec21648ab8d661cce38586f105721ccc18f48998ef233f244ac43719c921765d18d21173910b6212842d097121061b088b4905f0ba4171481d8dfe31b238cc00f0b9e1c62307c4df1a22172468a86ef0e1e1d540c181850386090c0ac821d0b7a18bc2ad854f0c1e0c8a406c4df19ea2c5458b81668c1f105430786170a691c7e2b284fe81ff03ac09180ff0971196e688871f0aa514ce2b285c9097e344432d86f11a2a1c3c2af8321030e14cc31784150486185c30741678b923444386865b1a2a1c3c0b345d58cb2060a17ac23b046909d617d82e284bb0bfc17141cb8a66157c30b81c58c5e183a0d1c15d025d06765fd84df039a20420b3c4df0aca07140e5819d03460cec0b341cb89be072c31b855e838b159426f8185030614d429b8275038a114412e8167866a08d436585d50d4a13ec27e816705e90b5e1b382d6901733ec3a18bbe859f0d9c1674551863e154429b47e1801a2fe23eec00d17fd1f0e20a83228f070bfc17246bf8d7e0b523bfc77b05ae33da3bdc337128d1de610581328eef34b418f476f882a0c823b6c3610ec70b8c17486fe8eaf08740ad81568e9f173c2cc4749874e02da02cc0a500b11d0e0d0873e8e3316ec10e815702b6140427e82e90a5e1c64171473f82ca04ba39cc15b025d1c7e68a8d550e3d1cd6137862c8e5305640ab81c302b61ca2399c2e906c20b8a394c1831ac604ba393c6990d661c7a391cd43063d1c7e097871d8306056c0e181548e37173c2e487550b751c661b0831e8e2f00e407e80ee8e270cf418f43ff86d20b5a16ec0fd019503761ff80dc83d310540f441ed83da0b72384c11b101903d608d80f48dcf046c6cf427d8ab609f2029c11d00a51b36050877a8ce717ac3844645889e19ca225c0a10f850fee023881c81a70fec0694069823a01a206cc44b01b118e6050873e8a13193c28445e18c8e17822efc6470bbd176e32385da81f7046c07d45dd8c8618e208fc6470bb902b608f80ac8ad719242b540d1823a034230fc6450c3d1a1e36686868d831c5c37346678d82199a37bc7430ded1c063b187008dfb1d8c37e47058ef21c1237ac7790de91c0e3c187028e231ce43a7470f8eae1cca332c7570cc91c363b787288ddb1db43a446dd8eda1c9a25fc723097d126e38c849a8d971c4c24d46b98e22126a354c70f0935111e386849a8837191423485f1088e106a2b1c6310a2a137c2b1410d82320432088c1190221039624280e48153047c05440d78892035a34fc64d1b051a6e10888408173049c05c40b7824e02da082c123020902d609380b4820f048c08341178242045a089c121022515c632885708adf19442b7456d8ca215b231fc51f0641036e09280da8c5b193431645e98c9e17a231ec64b0c7d179e32785e68bcb193c2f2463b89c6357a315c64b0c790e16325863a86ff19343154299807622b2149c0a1167908d6149849b1b321b2a106c2930d9a1b2a0fac037015e01ca0eecc1b039230620ebc38509420dfa09fc1d705320772050cabf158a1a6c32581f50c9a182c219813f09820d2c25a84a306f6355c14e8235055e124c12581130142105426183d309c21f8416b86dd0ede1bb438e84bf0af2083234dc1f5027e194432684b509460aa415286b916e2145438d804909862db426384c10bfe15dc5838b6b004a1a7c59382130d36082c1c186a88d3f0094327864b0b8e087427184bf0e3a1c7c3b787570d3e1ccc0a581c30a9e064c0cc85348e371ae409f84c7160e2d945b8864d096a12ac15482a509862db410984c1098a17fc1058b6b06aa2d4419b89268dff0cdc15c46b98c9e07d43258ac50b8e12d425182a5053a1bfc02486b90d360e0c40e8251032e0544001469b80921a6a384c4ab09460a9414e844104a20afa37fc1f50d7204fc26384b509460dec11a83d30986130426286e309c20d2c3f082d70dfe1b743b7871d0e111ae66ab81f48697145c2868b7683eb2b146d6813f03ea2dc45b786310bfe00920fac2a9053a089c09f81f50696012456284a3096a1ae41c1832b055a131c26082a5053a2074128819503820d340cb871b0efe000a38dc13f0ca2193c25a84b10a16055c003830e86970aa414e822706951bfe15282a9042612ac25a8355055a0a745be8b1d16c62e645ca820b066e248a1a5c4a3096a1ae41c18ac509620fac27087e106962e6c5bd857f0a2a230a35cc89503eb07d435c45ff8982130c3ee8b6a83eb07d456285ff086a1bfa0fac4a3096a0dec25881f48bff17fc56241f587d60a74154822515aa1b3c1a581f506ce1b963188b7c8d931934325860a8d5324d42a6892e8cbf0cdc5a8413f827e2afa2a9c71b097d0dc62a98547004104fe439813e841b0c8c5bc40a18082074400580a0827f04fc327864b0b8a0f4c6ab84e10dc608345c78a890a2a15fc1b8420d894612d4106813f1aae1b8c1c1864f0c9617141e985c7054a0a7432f8049103a0cac128885d032e053436486e50cd5197e27087e105ae1b743b786ed0e3a1cd45be8517063e12fc2bc8b99099e13245b1833717290dc61b88d1c841b21b409fc64d0c96197c35487f70d52) (q (ReplayFast.packedGroup 6 0xcc1c8455195fe2c4458081c90d8d1146057808702aa0e445098aff02c22c421c8c3911456057c50b439182ba059459743458142194432683310a86148415682a5062a010c26681bb0f8220e402684b1096a0c3403c8345025a001401943458ca21934425884f0f320e4422880a9068a1bd433444258252056c69d8b33001e05542128551012302440014551801e0554328864d0662150c156829d03b2062c001442582b604a469d8b33001e0554328864d0662150c156829d0aa2157c5bc842514be06dc0ec455f8ca219342a182ad053a0cac0c581d88aa30cc42a88b7900860caa2a8c4251a42297a212c3390833132c5af434788a219042f8841900420e441a3871507fa0fe415d43bf801e05620e5c40b08060b820cec5650a6e1c3c688414586de07340e2413f94f229ec25c413d827e131c26f8d111a2a04fc2e9819d030e090c0c181a5033217243868d070b7a1cdc29081cb084a15942af862f028a056c09e84d1077d05160a285af09f9072e2e9819d09be34442de8cf9039614ca0cec4df1a2216f438786ef0392072c2a881a5033918d62e784fc838b344468a86ef0e6e071230acac9158e0ac2307c6670de5175630f8de31a15174e269813e8b7b1cdc3778d1506de07340e2c1c5030515b61db89008ac30edc1d8455d87a6156e21b83b48097012c001442d866e2362212cbf31a4230721dfc6150c1a116c481437594b2295c15842fd8b9e165a14bc3a50ae509d60cc818484bb0bc437f41dd8dd634ac68f41cb867a0cdc0cecbed1a42305209fc13f033a137c68884bf1a2a1bbc39b86b118e607740e58183038a0dbc3f08c6e839707240e681cb181e002c67441cb801e003460541678baa1bca09fc4df1a221cdc3778d15027e06740b38183034a072c0e2c31f0a5e15820b3c4df1a221c3c377813f033a07340e2831f0aa20d9c0d28166838b0cf40e684df097e1ac468886ef027e07140ce825d1a4207745f3425d83ba303a0e5c36706de059e6078d2117cd04fe09f8167033a137c68884bf0dde1c2c0e5831f06c20b8c174881c8397137c6888d150306069439b83370a5e2f942b0836f039504fe09f81c302b2087426f8d110b921bbc3aa8275039a059c0ce833d066e2f940e5cd211819059e0ce84df1a22345437781cb0306069414b831f0a660d841b7825d02cd0a5e26f8d111a2a072c0c181a50b921d5438687370dde0acc09f82c9033a14bc2b0836106d60dbc12e82e305ce0ba41e9816709f61c642e984cf1019072e26f85c90eaa3444377813f0386056410e81cb04eb0c7c1b0855b05ce0f4c2de41cb838a04fc26f8d110dde070c0aa815b039a1724386873705660b240ce833d039613a42b2871f09fa0ba41fe85cf05c60d84191855d082a18d41d983c71019072e2628167982634845f5413f838a067426f8d11097e172468a86ef0e1e1cdc3858755027e059c18f863f06c2105413a81870486072c2a68297076a0f4c11085bc852f1d8c673427589be3444377863f082a12fc38581c9119e339a0b3c13f033a0cdc636413f89be17246838d110dde067414b813f063e14cc1b0825d19da08840a5413f89be344468a82970306069439b81c5033a14840be852f0ac2157c1b0836b06de0c5c321813f04ba06746908beb033a07146908a43147e290415984df0592059c1f6827506e904fe09f8a6d14de0b8c17f82fd05f615b4216890486eb248c1e18920852f137c688870f0dde07140ce81c3039207346058aff15fa0a5c18f863f0aa20d8420a81a507662f8c1e183bf1a9a02c44904297867a34845f141c5833a071467884df06ce1dec6778d110dde1cdc18f833d17d2131467985650ac2073414b41c5833a137c25f870b06ea137c2e4870d1a221cdc0ce82c916162c3415981c5098a33cc2b285330ac20d841b582e302ce0ba42e984fa838b0acc26f85c90eaa1c3468886ef033a071467582c916162c340e1815502b2056c10e842507a616ec2de855b0c6a0c7c2628cf30ba6059a212c78305ca33cc174871e86eb33bc3b6877a838b06740e484df1a1a060c0d28be90b92341c0e282979a4230420e2c2210c75067626f81a11a2212fc68a86ef0d62060c0e481cd038a0a5c0ce81dd1902002c600419d801e00340ce4297990a002c60241c592520714493829709be344437781a10e1e34540c18551066e072425f86b119ee22541b383b507a61dfa14bc4df1a221bbc0d0870f1a2a060c2a8833703920dd463f41c592520a5c26f8d110dde1c3c39b85531aaa068468a8183030a090c32d84c5038907761b38323082a0ed41e982d6838b06842a8833d039a07240e1817d084a07742b285350c2e183c1b383230aba10540e2460f982e2fbc69383610f86184a0eecbf11a420772212c1a110160d9c191841507660f241e388990e86217214bc92909be344437781a10e1e34540c18551067a0cc40e681c90386154c6aa829706eb183c1e9884105cd0a5e26288ad0e860a5c1e483c3077e2f145fb8aa1174e2a7c49083751a4d0a5e1d983b1052e0b1c21283db142e285417d8920915b2cbc59688ad188124a626f8d11034234540c181c9190a249e26f891692470ecc1d883db0859248621684b907c20ed248bc1a10cb52436241863c920709b4316423d847a179a480c415076523c610e85b8852f0c041718361063e) (ReplayFast.packedGroup 6 0x132c25a84ab0cee0d5c2a184c90982192c25185451b0201140c680410c1a188c1c080bb103a0afc5c78a6316c62df45cc84d70672212c4a346c79a52089a33bc1b70076064a2a2c54502ea133408784c1055a0aa40bb84b5094619dc1c08ab105520a7440686c7044635fa363c7f30d851a9e4258b988a8b043c0ba84c90996130426685450cef00346de465b8af22e5a2a2c2ad055205dc25a84a30702196c00482e305d215145848a6f16220dbc3fa45458cee1ba4328864d0c961a9c3fa88f911ee23cc5ad8b8b0a8a15242c685830cf51a9e353815f16520dbc53946a796ea0dbc54446778ca2192c418882d0a9a20a232dc2ad055205dc25a84b106261b1c5ba8b2f14562a24588815d06de20a20bac4b50962128c15682a90996133433b86a70f6a05d426083130cb60e042a88b7e8cb7133408784cb0c96193432d860b0956128c353843d02d200346d747b58c96193432d860b0956128c353843d099613340b487b5021d1a9e325864d108e196a33bc64b0c9a196c30684cb099a05a408782a5001e0efc6d782828cb713042668677163e2d3408786510c9e192c15682a9171e196c59b81770392057c363882d1a7220c42a687f505b2171435385ad1735196e33b8b8f09ae132c5b184cd163e2df45a68d4b021e1944326800f02aa056c2648b99109612fc2a9865b0e1635540cc813110a2150a425c575109521461988947057a1644096484f9a2a1bbc0c3884984220c8a2acc12f0d32156434a46758ca2193433a407b80f6299a3dac0390fe101ee325807b0f6a23e203dc64b042201ea33dcdc7057519de2f5810f05520a7433d884903d2213c33b48498cf6043c3e9cd29168519ee2f582a5053a093c3e9884910ba14545bd857f048a2144328867b11b6152413a48639a8a1aca42ec5150c9621245bd857f048a2374428c2110a9609d23e9c5a505520a74113810f0b4a18c41df87d2909f089c1df484b973634a45c34849821e34a45624841971a20ee6948b7e8dd304b4328864f0c961ba2413c54d121509d625f86f10ba21964328864d128e0c8c19885b104ea150a412c7590cf115663788d15064616c40c2454b8ab2152c010481d8a2e14545be480d808a092c0cb480b966e08845cd47e18ca2192c47f88fb0a9a23ba04dc04306f2026c6db82e28faf0ab415482a5053a20ec37f8b2084c32d240e68a8e83d32d343188b4a8177194410881e904c202ea3e1cb8f0c622e323dbc5450a9212fa3d6c00f02e91e563d687b701021e523cccdd5025d1e0e2e4870d0a011dfe251829d0136027c3b6c03f0225043e260810e8ec735ac18f4719969a2d242bb81ac8dff07340e48a728daf194432586d68deb06640c1410f8996043a330c16d0b7904b610886510c9e192c484854d1221043e25a84a3021e0dec258830d022a04b42e9cb7516ca0bac5a9412d8ce212c425a830d0946043c1bd81150896146409686510c9e19342e983310a86066438c83670cc22d6c19c86671a9e1bd4264818311ee23d45c586cd9a2a160c6884661896212d418684a3021e0dec08a812d0142154433086cd0dfe1bd238cc4b1096a0c34251810f06f604540968b6916a21c64330833906de199c6a78a7e8ce3138426b8b688ba712c425a830d0946043c1bd811508961464096864d0c96174c2fe86711a9e1bd439d8743830e090c306473b8c9a192c35986f10c7e105430546f5896212d418684a3021e0dec08a844b0956073438c813f05d62a22338c4b50946043c1bd84cd0de917f65b88b6305d62e3a2e9c4b1096a0c34251810f06f60454225812d0ca212ac2fe85d30e3219c41b78a7f1a9e0d5c033854d11d51c6625884b5061a128c087837b16d2154408a844b025a02840e686cd14fe1bfe0b686fe8ba712c425a830d0946043c1bd8115089604b4050836705d619c403185d3039a05b454486ff9a9e05a22fec4b1096a0c3408a844b0a322d445ad83670cc2232c18f869b0dde17b468845f58bea17f401241698ca2193425a84ab055a0a940b4410f8996130408784cd0bf61bd615280a1055a06ec25884b5061a194432581150896199c334819f0daf18ec13d887c8cd30ab415482a5053a2c4458182eb160d199e15682a9054a0a7452d8a5305d6292a31dc2110ca2192c45c854f117d18e6175893c8bf700f41a8832a8ba704b436685bd800e05522a8c8490d8d0456328864b022a0844470854d11cd0d160508d11097e345438581831672112c15c410f894612d41c184cb021e133402187c085f3002c17c410f868a02842a881550b7a18ec0878b4516d2018c2fd8826821f12c425a830d0ca21b1c08786cd0ba516f605084a3096a0e0c258830d0aa216f41a2815506c218ec31c8b4516d2018c2fd45bd8ca2193415682a50a8613340dd84510b7917ee5a2851906c2193432583250c16218c5c78b8d0c62158c48989070e7617ec32c81868c73138c25884b5061a028436386cd0dae18e443c82d28c7715440aa84b1096a0c341a286510c9a192c5928b2f164e1b1c08782eb0fae153c192898b0b6617c44334551896212d418684a3070602840058005025a18ec26685508c7719443258391104a21442e9c54f10950d1625184b50706010c05086510c9a12c415682a50662150c26684cb03760c341a287c108a216f40058005072215422dec1550aa2))) (q (q (ReplayFast.packedGroup 6 0x2d4c5bd8b410b9e26544cb85f30bde255c25f81890e1606342a1427589961064327864b04ea0dc45b0427581ce135c26584190bfa17ac0d680630c9e192c25584a304ea36ac5a585230b9e265c41e8daf088109d628d84190aee160403186510c9e193432582a9054a133413a85cf132a265c25f85f30e16255c0c4854304260cc448f8593056d09d6328864d097e1c2c15c83310672150c0db8a6081cf132c20c85770bfa018c328864d02fa14746d582e306c2039c13a84d916c2133458d84ed0ab206642a183310e4513b6328864f09e213b44c74523835a13340b440e78bfa018c6d584190bd606b4327864d0c9612ac2518b7b0b9e26544cb85f3107a255c22080e70005109626c8d10883317f427481ad09922de45cb851b0af6136429185d10aa6359c69584190ca2193415c8331084a1ed42a14635899e2de22fbc57b0bed0c2e28e84bf0ba21bc432c830a8bfb02842fe86350af6136433384c91691199e28e81ad097e17443788659061613245bc430b8a3a018c0e186510c9a060c0c381990b620c2c2a14635814206b403181c316f62dbc5a5851b09b618d413a84970bea35b231ac1ad0dbd17f605081ad0aee17f45bd8b6f1696146c26d8d5b04e917f6327864b06e3173c3188996835b06b41b88635014206b433384c1099614542fe8635014206b425e84bb0cce2dc405d8b4c868b0ab414e81d4835b0d143c981ad0c6a130426587d30e32028425884b5061a17f433485790aa634ac3eb85cf173612fc3588b710c9e192c46b85c48faf0a9414e824f0c9e255c0f38047170e10d40c6832c8f2706b431a87f90fae1e4a333c2a5053a199a3ebc57510da2e123c9c7f90c6a13041a286690142018c0e1864d0c9618341218d1716851c665c787f916fd19a63348b69171e13943fc886d171919a605082a5053a136c5b8866789261e4c12643458c6a130433883448bf7136c55f4345899a06b42bb87d3099618d426080630386194432685fb0a860cc41a887190aa634ac15c86670cd2067c1a24719889637222fdc1ad0aee17ac2658635098202842c08063055a0a940dd85fb06c21f5c149844b0e311f5e0cc81c310211f4e2658635098202840d680630386194432682ad054a2d4459c8b5b09b613343eb8543033206ec01e832d0fa61fcc5b1857710211f4e0508b390a3a1f4c5b147d7899a132c58286350982028459c81ad00c6070c1988351149e067c3fb87d716c51fde5ad80a116722d4426d85770a3a0d123fac5cf0b6d1fce26587d78d921f4e21c8ae28c6b18d402480630d570a0c001463580c60a0c156829d014e07622b1cdd90571157e26b84df1719098626b84e3165d06b626487d304c21324031855f035a15fc28a83610386344439b8563013506b62af8361099609842648b5f014213045b68b4917160bac26d851d0afe06b22afc0630abe0004141832b066218d22afc261099214542658b5f00c60ab414e86ab03b2157c2bf80a106620b8c17482b90e1612fc3e9c4d709822e2a3dac199025d1aae264804306560cc435586348137026c5cb46ab85ce010c19784b10946026c3558af68c6b0984264851509962d7c03181c3014213045b68b49171619c417582b90da61c2c68a84bf092e061a141c2ad053a003400781da84c313245cc87f91705063619882b8821f018c328864d0c96150c0c4860c817714640d640638c9a192c08780bb031a130403184c917162d2426b851901362e5c1418d111a2a1cdc3da83790c6a09843a18b988f6b018c0c684c9169202ec2668b19055a0a942fd81bb103a297a31ac36106f209842b142838c9a192c2bd8b990fee2e0a04dcd291705018e031818d0176193432582a50c6a026c28c851516962d346bf860d0f260a0a31ac10f00c61304420409b821e018c2bc818d01361f4c5a5409b89ae1ed404d837584161f5204dc7b5021e02ec03186510c9a0ab415482a5053a06640cf854306a22984694837480c7063405d864d0c96018c28c8515169a182c2198b4280c7137c2ba818d0176043c2a986790dba1d643f980630b9e1ba41bc87d7001e0efc0aa821d02b616e42a7863480c713040c680bb021e2d140e680631512003c0aa83790bf6026a3f9c4df0aea1ed468887370ba2196426080bb099a063415682a50fe62d143fa85fb0376296c40ec19f0dad1fd6326864b06c2158c3a18b8e8fe7137c2ba87b51a221cdc2e886590b4a063405d86510c9e193432585cf025a1ba448885630fe607a40c18199033e150c1a88a628fe71934327890f0f6a160405d84cb0ca2192c25884ab0c1610cc19283cf0a8623f40cc85930fa91ed6260810f017613340c6864d0c960ab415482a5053a2c0428c87b51636137c2ba85d11a22196439b8b110b9e04b4374837914de07340c385630486183458e47b5821e13343f9418d8176043c2668049032613042a0832d031a2c443da8b1b0fe734a458747b589ae1054024819704861ed43038b1e8f6b20342198aec8e432d8433bcd2916ad15162ba881e857f12c425583af079d063605d8049032615041968197054a0a740c68433086a09420c6c0bb0092043c0c9819909820afc004800f072204bc5bf84d703190afe5bf81930332135c0c6812f02b6057c0aa8b2a831b359c0c68b870a2a1c820c6c80d15d905d600482e481771944326810f02ea) (ReplayFast.packedGroup 6 0x10c04c832b06be02bc1878a1905da175c4aa45d98d1e018c14185d909d62d1a2ecc68f050634a43fc85d909a213ac2fdcb4d03d21f9c5a445d98d1e0a0c69487f909d62d2c5a680630c96137c3188021004a14b430388a1082a1ee419741978092065a2ebc9530a9a25622d8c2a5055a018c0de829d04a6194432581e7113622842a6889c8a6700f41a6832a8677018c5b58b5d05da28b2162c56509ae02840318d03096a12ac251831506f60b141b38211046a361c269865f0a6508d614980a100c61944327864d055a0a940de8b070342232411a88c6858b0c5425a84a306f6159426b84e90142018c68185810ca2193c32682ad054a27444e7858d0b06163c4de8d111256217c39b866b0efa04e40e181bd09aa1b5c162853113390cd6031857507cd0be6327864d0c7622ec0c18d151a22160c45e41458a22051213fc5771a22354468a85b1030d08d6366818283bf0be4690413586760cd428880630ca2193c3268641055a0a942b283670042273c4e885d90bae14c42c7861b0b0622e44958d110b9206f409a87371a3221643be82cf03be09fc330846f13f208d2299c5fb0a22018c328864f0c9a0a4c41589b11366267430c8583042214cc6d946df8aca0d9c4c046c98ca219344bd852d12f9198603182ad054a070c31d81bd037e19846a786fe8aab16f4594430b801e0b920a0c4b50946003c17282e307a60e042a2821d0aa904f625a84a3055a0aa4152829d0aca04b418583811a22172400687370e1a1d54172877d09fa0f4c0e1815b0b7605540a08b2916421dec09e46c789d2148c33546b780c62b3235ac2a9053a1b1a33fc0630ca2193c156829d03aa36d4484466980c60ab415482a5053a2e5458e81a11699199e6e08667160206945214667834206a4524465b896a128c0e88380820f12ac1528037007e041a311cb7b0bfb34a45b945f7875e0fa22dcc2ad02fa0a740ea865116be2ccc19b81c911d5148e15682a90a4516de2e884bf0cb21bc442481828a872df419b8b628a470b8c0048dca8a3b003417144f18c620f9a276cd291701124e31885b68833018c2bd83e7970234a45c9430b86161ba2096c361061604b21b8c6ed0aa506b600487aa82a3147c326864b06e1023e0af814680c7018c0a88283011e12d40d684a301220e021b8c60b0c1a10541218d6c811f023c174806306170a0c171415180c60ab414e80a109961adc291408f8996023a05dc3670525023e0478063055a0a740a884c1168a02ec6d581d91a4206b45ba851f16b6018c0e186510c9a12d42558a5b06ae0ce42a188ab0de90a662ba8840817706b425a84a306f6023c260829909922e2c5b484b1096a0c340a88b450ca2193c326864b1306261c4c089850a92160c05d4299835a16a20c6cb7b16f215d426f84be82a31304264808f02a22e2a0b4c1b706ad05460478b5b031a0ae4695816902a22e342af85750aa506360d68b750ca2193419883390a8606dc52d4169835a145c5ba4151811e20ec050408f835a018c327864b09d2023c0b480a1099a34a411286c902a2171c680818c84eb028415682a9054a0a740648003001236320a8c1ad011e05a40508d2900c6192c32785c50b8e12d4154829d0446054427484a303a20e0427883e6844b028469484ab094610ec438843c82d3023c112849300c609d46bf8ad902d205346ab4275811e08940d680630c9e192c3118d570b8e05442658daf0a450896326864b054a0a74127824d0c1610dc562418d82d22e1a0c5c38105c5059e6e382b6821f147c0b340e78d461cba047c08f01ce043c2648b98821f023c0738b9b09b2043c03181c30ca219342ba85cf03162d3428f8d110b92345438687550306140427d819902b6150c1988947031a1534478418b811e039c2668b1f1736173c2c084e90c9e0ab415482a5053a084c105818b166e202c0bb822502be20da0c5c64f0ca224cc3258939035a018c25a84a303a20e042a6892c81cf043c274864f055a0aa4152818b1b5a2e1426c84c91706173c13a8b43014213340738b0f0426082c48f8301144e05ec0b2883484eb018c0e1864d0c96147c6888d150e85062e2be84c90cb5043e0d6808f16fa36b45b940e7835a12d425584a3021e1b241ab843d04960a62047c18b011e039c121851d09ae0acc20c8d0d0d6a018a073c4d7056610640d6827506162dec2e7863101cd059e0b3831e84eb13a42af82b30832199a073c64f0c9609144bb408f8316023c073416989da17da047c17d096212d4274830d04ea018c6d583130bd606b425584a3055a0a9414e800303b200dc01f808f02d2094c220810702da13b41b84345806e076213ac34500c5062e07384e900c609d405084f1053216e40c586aa8bef19fc2d887c48b7306b4328864d096a12ac2a182c106ad13c605080630ca2193425a84b1031e06242a182c10fe20c4a276c6510c9e193427685b10be225c44ba84f5108913b632687b309da13d443285f3107d13b6327864d13d617cc4b644198aee17da1b8c06106e203b440d8af684eb135c2f58063055a0a745a58275169207640ea800b03d2348403043718c9e192c4f685b112ed09d62bd81ad1682146c31885cf00c619e42e487590e1a16e4280821d02b60636156829d03b20754005815681cf132c20c8577035a018c328864f0c9a192c07384d704ea)) (q (ReplayFast.packedGroup 6 0x182c20a8167054a0ab403180a1037a01ac25a84a306f61adc32884ab0c7622e42b2852b02f20d5426286e11689024e0b382a5055a018c05081bd00d612d4251837b0d6e1934325829d01262c245a08b7d034213ec45e88bf0be6093c44d44fb8d6e01ac05080931682059c58481a116fa0a941568063037a194425a84b102fa18645bc84cf0527130c18685a90ba61594453417d8ca2193427d409382ce0a941568063014206f435b806b06961944326809304220d9c6d98293160e06840c18d1502fa13ee012854d119105f603586b700c60d2c2ff86710b5234442b285ed0041024e0b382a5055a018c05081bd00d612d4251837b0d6e12ac049863b0d3619a4298861902f20d54160866b1b29024e0b382a5055a018c05081bd00d612d4251837b0d6e194432680930cd22d3445e88b90a56043a049c06b096a128c1bd86b702ce15fc04982a5055a018c05081bd09c22c1c32684e10ce20a4c2ff81a11179024e03580a10d6e018c1a586510c9e192c0e28d110b9205f414987371a3217143be83d3168a024c1674493801e055a1f5c57b104a124a0b3c06302ce2b320f2c6dd0aa5059e25a806b0956361c26384d109a6018c1a586510c9e07945a98b7916ea159426b816709f614c41f585830b16231c09d893289f72dd45bc86510c9e193425a84b113de16cc2e7862306190fae03584d316a6018c1a584b50956361c2688b79098e2dd42b284d702ce0d0c52a86510c9e193432585310c322df4305860d04860fac46381b10aa634445a086dd1a2a13ec0c082f1038607242aa8a2487d701ac2638b7509a22de426986510c9e192c2e7858f0b1a2dec2e282bf126204ec46041678ca2193c1f589b110a6160c2c684f902cd079625a806b0956361c26384d109a61944327864d0c9607945c58b5b066e019c27a8299083a157c5c68631171e182c29989b31362106c2d682bf134d14ce325864d0c161054031806b0696153427bcd3d063513d625a806b0956361c03384c709a22e2c031834b0ca2193c32684a306f616a44d0831f133e267437885830f6d1076263883a83cb1344269806300d60d2c328864f0c9a159426b81e5066e2d7c162841d13de173c33b89b4883b0aa4156829d066e134c152833d149613445af806b0ca2193c326864b0a6218642a1860b082a19dc4da85750b9e16dc46381b1167107962b2802109ae12d403584ab1b0e131c26884d300c60d2c328864f0c96190425883eb1362214c11c84f912f60c3420e8a01056e268c1fc844d03ca2e5c08f85c50ece33fc4ce847306c61c520f2c23909ae18c431b85a7033a098c0f285d4856f2d7c25884ab076e0f3c15b8d290e162e5c2d384be883b194432789b1096212ac2e7841b0b0616341e785531a5234ac15b8b608837194432789b10b1a268a1f5c6510c9e19344d9885509ea26da193c03901fa01d2157c2ad055200243d6427d89ee04ba132c06304ca2e220f4c4db05a507860248195065a090c20a860482171644109893481e30094328864d104e23da070cb7f09862e0a057c0210a560092049c2e90a1501ee1db85a280db14342a9819d0e622e3429c84c30c322e5a035cac500c62b3405787f9054a0a74036810b03c201ac2b28063015e340c3fc864d055a0a9414e825301262bec070854f0a9203c40de8adf15e22b7426181a100f62bda078c4d1098e2d145c581870aee3432070c7f9015e01ac0498afb053a0a9412980630c960ab4012852d0c3222840de84d115ed024e3fc80af03cd01ae036810b015e01ac3fc82a5053a09f41298093064a079c01080630ca2193c32684b509620ab4152897112de256c298889d037a04dc26984d1098e04ec48c858f17322e2c3188663172e34a41864093821609f4010828101261fe414e80af054a042c13e8253004201ac1568d2906f207a40ec80f1039a19d457d4093876a1fe414e80af054a094c18a84b109460fac2d281e7004219443268971083625aa036c06b09460a7403680e1012602bc3fc82a5053a0784328864d10320a9414e825315f617cc40740e1815e1fe4031864d055a0a9407082af15f62b7c20e84c3098e2bdc0de8add0c32068440042af81c209f605787f9054a0a740f0c047086a36c2070c06b09460a74049406d815e01ac251829d004200942958067064a0c9c0368093822e044c0498da880db0084012852b00ce14b4031864b055a0a9440181bd037e01b426380eb083902be03587f901420de40578afb00c62b340708631004a18640f08ad081c302846948ad4815f02bc07041e1898618c40108565159103c60318a8d15262a443188021004a159430c8a8909862a3a070c047086a0cb2057c4b500d60c941da8327055e128c14e811701e203ac0f080e080f7186444f406b8ff20a9414e83fb015e094c05080491a520cac299818900d6134c404406b8dd2128c14e811300c6194415682a9054a0704035809d1292003c115807b15f216bc3188943152609f4409453381421aac0c940af87f61fe403182ad054a02bc26985330382065c33385b0861f076436b419780920652057c3fb0ff202bc0f380a1032e0a0c275417d80c62d1c0f485fb0042130c2b28b44815f0a74156868f015e05f40ea865703b102be34784a3053a0fec08980630ca2192c25a84b109560ab42ec80a1052607540ec8b390016) (ReplayFast.packedGroup 6 0x341c8838110b1106e0e18155166e073c6de8a92835b059c58f84c500f6024c35b806300d60d2c32884b509460ab415281bd0cd214dc39f88231172087c519838108a206b21a2c4d700c601ac1a5834486d7192c326860b082a018c035834b1a8d0d8e328864f0c210d16325864d0c16105419186ef0af2344215bc64d0c962e2c30c8299171e18340be8a211689098e32d815482fb192c326860d0486182c20a806300d60d2c0a8884f0a963442085c4cf098a01ec04986b700c601ac1a5864d0c961594296852b16ea2e2c30c8299171e182c306841504860c6c14686ef168a3444112855e80f7024c35b836100f60dbc08584c504c605f42b284fb15120b0428e417d84c6042c26784c500f60d8404986b702ce0adc00682e305820b0c18083451a4205f45c58a5b067a106a0bec0630ca2000c4a48d21008205f4333833d115d0d16031865110a614c44a48822856f098c08584cf098a01ec1b783610126059c328864f14de2a24547855105860c042bd8a0884c7042c262807b06de08441b080930d6e059c328864d055a0a7401280f10a9a0a0c43582e305820c044d9833d02c61aac0be803b068905f652181651409058e544813f9a42296a085c06b00c6194432684b509560d5409f8067021615344d9413f896a12ac03d836f01261adc25884a3055a0aa4152829d066e0cf409f8d371495042e35b84b500d612ac031835509f600842ab81670216135403d836f04220d84049834b0ca2193c326864b055a0aa4152829d10a626c4475828305c60ba40b1817d16060ae4369870b0dde12fc2f685a7163e2c6c3058225082a18fc580417d896a01ac255806306aa194432789b1004212c425182ad054a057c08f82b9027e2c940e881bd167204ae0d088ae823f08e42c086d30e161c3c25f85370bda169c131812b124a16844d1844d07f2187c6f2811e82c712d403584ab00c60d54328864f13620084326864b16222d6c15c86d30e161c3c25f85370bda169c0d08b8f171a2d14112860a821712d403584ab00c60d5403d80930d6e059c1a586510c9e13a4261850b060e0ba408584fb096a01ac255806306aa0dbc1b1836b04220d841a582ad05520a9414e80210aae058c5818b19066e05f20b1c4b500d612ac03183550696194415b853510a6218419b8162856f008425a806b0956018c1aa86510c9e161419b89b102fa0ada2c2c64d0c9612d425884ab09462d7c09f8619001a2d8c17382bf0c1514d60318651096a12c425584a3055a0a9429a89a30fc20cdc298813f143a23040ae81bd03a22c9229ac6510c9e19042268163066e26c420d823907f2280442b43419b2e1ae20b1cb5f083616242c985310fa9042e1b7821106c21944327864d096a12c425584a3004a03c42ab854d050627bc43589b305ce0cdc18b8b0516be04fc50e89e702ba0afc59289db03a2161448b8b3880f708441b080930d6e059c03586510c9e193415482a513f62c2403d802501e2155c2a68473050627bc43582e305d2162c5a9816316ea130c5bc833f0216276a19fc06b16a6024c031834b096212ac1db83cf057634a4385818c82c7194432684b500d612ac031835513660cfc1a0864f13de08e41a584e902c613542d483b70b420aec49a86d302561c3c29a45a98b021934327865113de009432089db0b460fe4104871509361d9c08f85a70c6e1f540d3820c8b1701ac262830116ea0594512407b80d6059c584836101261adc328864f00f613142678b7516f215942a882c3060228942bdc1650e0e21a22a8c2e30506154203dc6b700d6018c25a84ab06aa01ec27dc54d0e8d01ee035816716122d4c25a84ab00c60d5404986b70696194432780210aae01ec5bc84d50a160ba40be8531046a0a4e2ba8622846b17442a98d671a5604cc2c982ba82fb194432789b10572160c6e3407b8042155c035816716122d4c25a84ab00c60d54108836101261adc1a586510c9e130c5ba807b0a6206a442989b111d6295427c828305721c2c0be84be80f700840358b5302ce2c2404980630696193432582ad054a01ec0de82350bda2df430582250afa2dea11ac06b09862dd4327864d0ba2154c3ea8d671a56082439f85a3144a0edc004882f057501ee03584c316ea00840b38b0916a612d4255806306aa024c35b834b0ca2193c32688af0dae231c4118343050613e452a817d0aa61f54695820900f60aea0bec06b0c9a192c25584a30bda169c5be8b7b0c1634a46d7843c81271adc0b3806300d60d2c328864d0c9612d425882ad054a02840de80930c16183420a824309f608442aa80bb034205f40c086b30d5a34543788d55046a2d942708d110af604cc2c5829316f115ee325864d0126183412184fb0422018c035834b01761adc0b385550342060468a860b082a1acc378823516ca138468882a5055a02840de817d0ca2193c26284cf0b522de42b28583118d08d615282ad00c602840de806b0aaa02ec0d0817d04220d2c1b3863f066e02bc2958b510aae133c11a8b6c8177028405d8b408aab2c241b38b0689f7059c15282ad00c602840de806b096a128c1bd86b70ca2193425584fb117a27442b2852f13420d54262855489f7059c15282ad00c602840de806b096a128c1bd86b7095613ec298817906aa0b04262866b0aab09945a244fb8c961934049860d0486))))) (q (q (q (ReplayFast.packedGroup 6 0xa9414e8947067a363c01b87c080f700cc03d82ad055205dc0cc811900c603843334119806601ac25a84a30142148c085c3810cb601040c940e180f600cc15682a902ee05ec0038daf01262b7c03181a115e502560318b9103422d22049c033055a0aa40bb80a10076360203dc06b00da154c6aa8739006501b6031834a806701ac03186510c9e0d2c0b386b701260384012810b0aca1524019833100da142c5888b75066e2d6c2678b8b058e0a641db85530dda082c2cd406d8d6e042c019852f01c200942a4854f0aca01ec049816700c601ac1a5806d066e0cf404a8b1116b6296c26782c317160a642e881c51ace2d14099803b041209d45534095866e13142618b0516be02542ba8720812b018c035834b06e901b617486b7021600cc29780e1004a15242b2807b0126059c031806b0696193c3268b0916ea13142618b5316f20a4c19f84bf0ba21c2c6b382bb026616445b989d505b20ec2019c0e1004a042c2a486b70aca024c031806b06961944327803316ea1314261850b16a62de417482b90526371a019c0e1004a042c2a4854f0d6e15942b4807b0126059c035864f0c9a192c32084b5094600cc04889a111da21544db838105b2025411c85c5135220542d683f308de04641408b1b0bbe1d743b48781041a17740d3857f00d902460358063096a12ac160835480670384012810b0a9e01ec049806b0ca2193c32684b50946142c04889d510de243c4ca83810506023401985f90f8d0246328864f0a160384012810b0a9e01ec049806b0c9a12d4251811f130a23941c082830121047e35b810b0aca059c4fe80e1004a15242a7856700f6024c164806300d60d2c32083fd023e1b043528767027a133c5c582991a2214cc3778b8f063618cc20b86ca827b01ac031864d096a12ac1aa84d510aa160411c85e0823f018c32684b50956128c17982f705660d544d088ed10aa0e0404680170f7d042e070807b01260b2435b806b0ca2193c326864b096a128c4f789d110d60e0411c8079001a047c2d285c505b2142c4c885b307fa2dd42ef87650d4a04f408589b2827b0e3c19b82f2823f12d403584a30c9a1944070807b13a20e0432789ef004a024c35b816700c612ac08f84cf09860d544d989b50c6216b42a189df028233fc19b85b316b5047e006807900d6018c328864d055a0a9408589b3027a047c026833d03822c240d488c8827b1934327865113de0094035806309aa26d428585ad05b2277a08fc00d00f21934328886b0c9e27bc01284c5023e0c0416c89df02c616b458d81651461047e262800d0b6604fa085c06b00c612d4255835b06aa0b0402684c50b66058a070c07b01261adc0b3806b00c6194432784b50956042c1aa813d01c213542858307023e00840aa81891362214c4ce82d905b6269c2d68b1b172e28c430c858302ba2e6c0be8b3504c62d2a0c4c06300d60d2c19b89b516be137c3188575031a150a0aac6510c9e192c25884ab0b8a34a416c83cf139e26744de83370b1a2d7a08fc2e9096a01ac255806306aa193c326864b09620ab4152852b00ce153c08f85c51a520b641e788e902f2267c4cd81bd03121634306809b1731047e296852b096a01ac255806306aa019c2a7810f0a920d2c0d6811f17322d8c3538235163d047e326864b0c16105418d86eb0dde34ac08f82b91671047e68885790689038609e84b500d612ac031810b06aa1adc261811f0aca14ac033854901c21f0c5c6857d0a65038635b811f0aca16040498d2901c1047e261813d096a01ac255806302160d5403d80930d6e059c328864f0c9a192c15682a5023e182c0aa85c51a5219dc1128337037a2dfc4d88853133a22bc27c82d90d910556325864d0c16105409e84b500d612ac031810b06aa01ec35b834b0abe05544da857d031b192c32685b482ab0084328864f1362214c18d86eb0dde34ac68885a7171a06345b0411f8042130c09e84b500d612ac031810b06aa01ec04986b702ce0d2c328864f02aa157c3e1811f035b018c035834b0c6217b42f889b509ed055601084c3096a01ac255806306aa19442518d29087605545ad8b8f066e17c44d64155895601ac2518d290876192c32785c5004212d403183550696194426b81550be2047e5b18543163e26c4429811f031b13e415c41558ca205544e4413d812601ac2fe813c82ab0b64392413d82161adc0358b7b027a130c5ba856500421b940a0c4c309be15f4325864d0c1a1adc0358b750aca059c03d809300c60d2c25a84a31a22154c39b86dd0efa070c0a086c7070200340aa8b2903922ac41258b40828301ac5ba84b509620ba418984ff0b7a34fc594413d80d62dec26f81671612042c5a980930d6e018c1a586510c9e13545bc818d0a160a4c38582e9046a14c415c410b81261adc0b3806300d60d2c328864f098a133c08581ad16122dd45bc84d70c322df414982b716f6173c43486791a7e162c3ac8b29028204f215bc06b0bf906b60858021099e131403d80930d6e059c031806b0696193432582b709ae06b458c809b1732182c306841504860dac1a28b490342218c0c243458c961934305806b044a15f45cb409b8c62026a0d6c1670d6e024c03d84c5099e042c15b84d700c601ac1a58651096a128c30c834510962c7c68885d10e1e1cdc6b3877d038606b420d8009001e) (q (ReplayFast.packedGroup 6 0x13fc17885d302c62892012c06b003a2d040318b77006612d42558b09034201ec012835b06aa00dc26281de804b018c035801d16ee2c240d0850d0066056c328864f0c9a0ab4154802516ea05ec2b284d703ea047c46488c700da295203dc4b509460ab414e8381061d01b6031806b16ee0d0c5a9818d0c690096031806b003a2ddc58481a10a1a00cc0ad84c316f204bc34a8d551a2a009414985530a96060a012c06b00c62ddc286864d0c9612d4251837b16ca18ec27081810aa6090c24b860d16f90076019806b00c612d425584a3055a0a9414e807b098a131c1aa80f1037a0094000801d055e01cc1bd86670dae053c0ea402580f6131c15282ad00c603c40de8025096a01ac25584c506aa130c036803302b6026c19b80af05c60d8405d8b19012a04bc08ac31f0de21a6205dc337098e0a941568063037a12d403584ab098a0d540368115096a01ac251838100c6131c6908666811b023403940af80ce194432684b509460dec0bc816b0aaa04ac05d409b80f6131c15282ad00c603c40de8025096a01ac25584c506aa130c03684a305520a745818b5f1672068408a809b06f62d44270836705f1026e05782e306c2026a078c4b500d6128c03d84c70066028415782e30702010426380a1055e000a04dc6770311009603d84c7098601ac036803302b6018c15682a516262e440128199037a04bc0508d55066a154c26f83e6804b00cc03d84c700c6130c5c884b500d601b40ad84a3004a028415782e3066a0e0402081930386074459884e31ac10096019807b098e04b403184c3098a01ac32684b509460ab414e8b47013600941bd89850d360cec078817103a90096012806317220cd40be84f1172904b6031836107760abc171409b80d601b40318b470066056c03d84c7096a12ac262835509862e445ae809b02ba0554589812d009a13a4327864b054a0a740a8854b1b6a07340b88a8d001606344cb88cd067605fc19a897702fa36bc129418d8b06163c0b3c5531aaa04c20a8c06b00da018c5a38155066627fc019815b02a22e542ac819b0ad61d1432e86f902ce163c09886990e161bc41a3832282cf193c32582ad053a24444eb81d900f2023405487c882ab018c2a7854d0cde05520aec03302b601ac03684b500c601ec26284c71626130c5c88b470ca2193c251802102ba263c33f817106760abc37d415d80c6160c2c781311aaa154c2ab854b02fa19bc5ca412d8ca2193c326806702ba26cc09689b082bb018c2a785490a9a09fc0aac151172904b62c7858d0d79045603386510c9e193445988b1115e160c2a4854d128d026e0318b130c9e19343338a5d025e0ce434c88b311621c2c2c682bc80f701ac036803300c6194425a84ab055a0aa403d84cf09a20d540bd8177000e024c08c809b168e2c4c5ae81150cce297439483391a02019c43b854f115d04560318b89096a128c156829d03ea059c1c081d90229026e04d85650259026e03d84d1099e2c4404d8b5a825b00cc15682a900f613440bb84b500d612ac03184cf06aa024c08c817b0ca2128c152829d0042047c19b833d16062ce452581a103ea0e040ec866104f5026e03d84d1096a01ac2558063099e0d5419b864f0c9a026c2d1820900ce01b4019815b0c9604c434c86951aaa1bc4387812d0aca15242a68553063610542fa860b171d04b608f81990a6d026e03d84cf09a2024c1db8337096a01ac255806306aa026c08f4093855a018c15281bd0126070208fc033055a0aa40bb817b00d6018c32884b509460a7408c88af0cce07d41c081d902f20844475409b896a01ac255806300f6133c1aa833700ce01b42a687771a3d01ee019806b00c612d4255807b09a6361c09c809b17122e2c5ad833709ea019c0a08299083a152429987c28137026c08f803300f604e425a806b0956361c09b84d300da056c03184d702aa2d740ae818d05d613cc0b38b6b14ba04b419c8946831b135c031864f0c961e0c2e78b930b8a0f4c25f86b1059e13b45b5416780c612d425182eb05e22dac51681638a4607d41c0415d82ba079427e415d82c6018c5ae8651096212ac2e7858d0b1e2e4c48e893105d605720b1c06316ba1944327864d096212ac49a89ef132216442e782eb13b62e4c0aecb6b1a520f3a0aac09b006601ec09c84b500d612ac6c384d309460ab415482a5053a15941628523070200340a08337067a348452541418ca2193c32689b31362163c49240e18ca2193415682a9054a0a745b18a4b0c320cf44d9409b823e12d403584ab00f6361c269806d0066018c5c88b5f01c2159426b833702da00840ce86c90b72112c291809b06c20dac5cc411f806601ec09c84b500d612ac6c384d300c61944326811f027e2e445af85650b720cdc0108b49136617b41a28b98827f018c2bb813d0aca2e546d68b80827b1944327864d06c624d42c389ee823f12d403584ab00f6361c01984d302da15e4070c0630ca22e445af8a2f0aca0cdc178897a80f7047c58c803301c201ec2bf806b00da056c326864b023e2e64305860d068a105412180951692213c3e5411f81c215e403d40e180660aa4327864b054a157c2e38d0104260384328864b09ae152c5c5820b11a6152446840e189ae2c4203dc03300c601ac03684b5094601ec5898b1916220b1429183610702018c58982ad0552) (ReplayFast.packedGroup 6 0x146425f40ff873602841da80ff076505c626b816d8a1a154a0b5c4b7095a0d540b1c127024601c20aec12702420aac14d809d0132002c0ea415985d20b4a0aac127024200341bc8098806b1a740974013824e04940ad8013006a280a0a8c3610131053617882eb143d027e17885cf05760534280409d813a000404f414f8816100c172414d8e161cb20a4c04306f20caa0a3c03b03620652049c479012505060228194827f070c0c9413d86721ddc15e41398496184a09bc00f05c504d60808074825b003c173412b86ba12a41ac411f85da0ae208cc4330769042e0cb81d68127101404941078512121408b4105850e045a081c127024a001c0b6802e81ff100c07cc481012103de219832c81e30cdc18f40e780860cb2070c5c10479032620185f6817f120c14585c3070902ee0b0850101ce0522057c101018502a621983b28143116422e83b2813701d403881f7016d02562538103078a032c062823f1af5007600e80fe8127007407b4091803a12e2046c01d056101ee12a829504ad01ce10c829f042d01ae385875080cf166c6eb875280c710dc075406184960652025c0fb008302a433686828067136438687550a021d5c2dd40259ae634540c285310c0900862738146803b00cc00e85071b2600946dc801d012200cc01084b10a0e12d42698313005604dc012806d00d6010404a8a548083018c0358041003a02440198021026e12c428384b509a60c4c015802500da0d2c25584a3088205b4130830d027213440ad865100962bc4030813f083217d45af8565066e26b2030caf700c2019c2b2833701c1019e0318b5d06722972030c06300ce05042b2854f1ac22cc2025c0631732087c5ca808d171d010643980258066007428384b51b2601ac2518025070236a45584025804200cc258801d0a0e12d4269831302da0ab414e81d50056364c3bf84b1096a007401985070042134c6c9831302da0ab414e81d50056128c15482a5004a000c02081b3022e08ac36786c3049e1e543f6880500fa205a020c01d006612c428384b50042134c189816d1aad009600e80330a0e364c012806b0095009601080330962007428384b509a60c4c0b682ad053a0754016802b061a04e409b84d11b260244035864d0c9612ac25182a503ea01dc6d18381020a0b9c06483cf057e34a430582530d86079c3f686848043007401985070122018c25a84b109560ab415482a502f600ac0168025037a0084186885f099e010433380771b46041410980c880830074019850700d60a941568063004a06f4154817b012201040fa807a808312c425a801d0066141c010830d099e01ac251837b054a0ab40318025037a0aa40bb817b01220ba4327864b069619c436b814d0b8e01045bb8b91168e0eec17c4041896a128c1bd82a5055a018c0de86510c9e02bc0208b7516f22dec2b285cf118d0106338833d14b6297c09a8a5280430a941568063004a06f400e80330552141c0bd802b1b26024403580211b46199c6d4807a8043018c035803302b6007417480250a0e0d2c326864b0956128c020860b0c1a10f41218d290abe00845bb8b7516122d0438f81a10caa1caa010c01d00660aa4156850702f612ac03584a30c961934020860b087a0094694855f082a018c180834b012219443278061168e2d1459c8b4b0aca0cdc01089b10b4e3542030c033003a141c255806b0946192c32680410c1610f4694855f0c1a090c20a806302b60ba401282a9055a05ec180834b09aa0a940de802b1b260244427872b1a220184333826500ee1c7c28081051726169c07c406180d600cc0ad801d05d2009415482ad0a0e05ec180864b0c9a010430584150c1a090c031834b109e1cac6c984ab094610f415280031a52157c26a81bd0056194403d8185006e041c359873b00c21bc4191854d0f4e1f9427f805114b501061528025003a00cc283864f0c960a7412980410b8a171c16c8d0110b5010625584a300d6110401282a500660074283806305520ab40bd830109aa06f40158d9301220ba40ad84b5096201040fa807707020414173805b07d1010625584a308820a741528253055a018c0de82a90cce0184049804116c6087c49e8b1c8083018c31889b9046d00960508073096a01ac251801d0066141c6c982ad055205dc012800300820e040228d290122193432586b502b2063c3068a6b01260dbc3398afa8127018c05f8b7c80e700741548033055a141c050802502ee364c035864f0c9a192c25a84b10956128c152829d00e601040228381087a0b9c3058251032205342e383e880e7007401985071b26000a036c03b00e50096019801d0a0e018c6c98948803b00cc0ad806b00c60ab4152801d16ee14340128199026e2c240de80a1012604bc2618d5516f20a4c2a984df0c450096019806b00c612d425582ad0552009403683551b0e131408c817680db0094050806b00c600745bb850d0066056c25a84a300da295404a8b09035204bc6aa809b055e042c171409b80d60ab41548b2909c605dc2618b790526154a04ac06300d62ddc26984d1098e04e45a98b7916ea0d0c046c565028101b601280a100d612d4251803b03260a0c171808d070100960358063003a2ddc286803302b612d425584a3004a134c26884c71b0e04e45a98b7916ea159426b8141027a0d0c2a98a550dba))) (q (q (ReplayFast.packedGroup 6 0x62c1748313061a00bc0ad8177025e1a4c57a8aa507620f4c1f280331559062e15382a3043612cc2f4812705560494018817b15ea282c0b282f110661644426416983320aac15181bb02c606f42608001007200dc56d8127024a083c0188169140e059417881aa82d300040cc816305560a8c0de84c1037600e401b8adb041e129425b818b02d1083e2598127096e04941748313060206aa0b4c4b3024e12dc092830d006204240d582bb02ca1b4450f8a231a320da40f4416381560aac15181bb02c600e457040ab81560aac15181bb037a0d4c1538123054604945aa8aa3052603141e58212829b093420d40ab815605a402482b3096e12b43fd819906620484091814d01d62a6456d8123024a094a0a6c16903320cc40918125064a083c0a682538526031410483b71bb905360a68aa4841f0acc25b84ad01561fec559416981560acc25b84ad02d20d52040c12702420202055c06505460aac055414d87f62a62032c49700ca048409182a30536053410784a303ae094c031824c84a7075c25984a502420a8c25b829b04a5128e0dc82b302d610d454c420f892e04ec149414d85662a942598123095a049414980c5041e0f3a084c14d14520bb45b34081900e04243d780810f2d042609381210211125e24b82a3055606f41a88ac0892f0acc25b84ad062a15041aa445d957206cc53244578966129409082a3096e0a6c0eb801d0499094e00e825288a3114453e81b31675114655c810f836629c40e48367021d113610c806b80d608e2053c005014d112e1758dfa888b102420783b083f307e405c44418806117c048443f862e11143548705084105b631585c4827f137c0b640f9827e03e2043c0710742021c04d40f9880603e2218c457080611e4048442989b60b521bcc4dd06f1027e26c809e8483137c12042d980720b620cec19d035f01240d742378aea08da080c03b02010e46023839085b310a421882d888530b6421482da885b10e438b41b589ae06d21bcc15f0f31024e0218379001a024a15bc50f056d10965e982eb17b1107628f851b1939106e21e81d68833137c66a4255853612b4151825104a9055619c8bda8293145428b8cc681270b8c173815506f2024c0a4441789ba32021ffc5111a610fae0cc8060867f0cfc26084c718ed0fa666c84d118ed0be61a181a905f1077664584c3190d03c60ee80f085cb135c17243e78e661a621e8c51706de135c6a343bb8a2e135c25f439188720cb21bbc53f0c2505e626b8178865f14442898c4284fb34ac15c87311aaa09f20a2c4d702890b6619782d906590dd66c2805c86d7173431785c486c70da43b883fe86bb0d7426384d119a50d7663a84c318f10d661ac84c90982334a1acc35919a10d6e62f84c118c10d662618cd8869f32fc2608cc085ef136c17b434b98c6130c62f4347999a0d162618cc886832f2c2698bd086372f742678bd0806b057c01a808e833b0184125880d08720674137861285ef0c6c2a941af89a2133421c806104960cb40d782f6867f33442668c74867731842648c628337067c38e819a866b0d0c12d43338a26061218dcd2b04b50c3e0d0872681ff057c34c86a1025e03fc047430799521314669430182b600ba13ac16504e90bf6178816512790be625f8d110aa61c2c3878d5504fa0ae217bc69f0c2509f613e853685eb0ba416342f385d6355469586dd025e096c29784fe85cb145c2e842db807a05fc048837306550b661bb817e85af01bc3a48074859f08fc2048d7a858b0a0426b85528587371c10c426b8246049c037426784d6099c0cb42c1842608fc06242bf874e0d5215bc6190c090ac628d8190855f04cc29c870f0d29095e28b8552836b14642e84101820206d4037417f8692095a0a7c3db029e0ec207cc32f02fe03e2156c03901dd0aa624e849f07a10a9625484af07a10a760038dae8533143425f4293824a048c061428b87620ed422b83d08513116c1bf42839806147c5fe42819aaa34ac3768131057613e42cc413f88ae117419640ff833204fa07bc43301ee03fc197427f88ae024213dc51b097d09d609885910a010606288842c80cf09d403382bd0db21b546b38711030204ca033c5290a4a019a13ac6790ba21cf43888d670b3614c409942658a22238a131c4db05d619ea130c245031b06846b2818c84af0d3c0484255887e075a049c093065d00ce2ba803283cb04740f242418a2a0faa012c513004906c608e81b08323136c0c8401d8072007206ec11d01b907b632381ec834f04740d3418f8716063a05dc4dd017508f62ba82fc847315d43a7423789b21fd2029c64700a503c628880f0811f1374047423589b21512112c4e105ad085e1208216841b100410640c988f2032210fc51f063d0556021815481c3101c0704061808a018210cc2f1057507c61fe84f30bbd074e0f881d2842f10342844211898218b2106c23b0bbd07de30082790bb900ce2e7803283eb1a2c0f3c7410045079620082f483bf00f41a8832c83af048409180ed155d07462be8424838b005444b41c182be18e204bc1c3012d06ce1b781cd021d06c611d84010d8906b60068096834f191c11d84010682177a0cec1f10381066e0cf812e83230bac35f418f87e211b424d418d8a261faa0c4c2e5073a0b9a0c0c5270b3505fe196839b065d05f6386869282f3) (ReplayFast.packedGroup 6 0x12bc0088053009a1c24373847108da1ffc09388b7011602da029c0110172048c09281270892119402988a9002a1ea2093c8a5002a1e92092c125114e0e643cf4125802a0e543d34123914600543d141218db2359c3698d150002066a087c19f0ef1042626d844a8207136c6b440f989c20a6204fc161013d004e009844081ef004c07c40df802610c2055c01305b1027600980f68133004c0bf409780260b6a048c013090d0236009809080ff004c046406580260b9c23d81890762053c13f40638a1e18642bb86790e221dcc2ca836b0c05015626c873c809f12f409e402f87ca04b2010c2eb03d1004e0098021159e05641e380548027013c56080130662049c0918abb06720cdc51c8acb00ee06e4017401380262b04027c169155d004e0278063062a004c09381231b362aba027c04f00ca0c5403180aa809f019418a8063094a12dc03f8001009d01fe0318ab9024e048403f81d7082a18fc3798659155e027401f809680ff049c09082a30536090c126828d007e0542032ca3900c62ae40108acf033e1344559406380ca018c28b83210dd62b2c28b831500422b3c153812702460a8c25b84ad05560a6c26184d1099e18545598abb06aa09f40cc81a900ee28e2032c41502062aba031c02109922b3a02ac3cd15490086153812702460a8c2c0814d004228e402a8843042501560108a3900aa00e45574055824e048c032826b01be2aea027c00d06f60572010c02114ca2abc0848415007e05342c082a70242048c1518125042a2b0c06281530132018c1db8ac11576015456b402182c601fc010804f009a05341048127024612dc2568125018a15e45618aaf0792043c55d8ac106ae0db41b283390f1e1e3415e86d50e22166c2cc845500a5058e1db816b00ff2a645528021021e05da010c14d0b020a9c1518215155e05641db8121024600840818045082a03a41258ad715860f240878abb1582015619c851b1a5d008601081210246011c02a80ea804305641db804f00f2004c0b186eb1a56008415e807f1575008625284b70041058e5608013094a12dc0b18021870200820acc123024a05620b5c123024a03120acc0c51529013e091812502b20314557804f02d3043c561404f82b2013c03fc3c91585013e56083b7009a12dc2568abb06ae0ce415e86d31a2a1bbc55780a5141a0484091816306d201f403f8abd0fbe1fc40278045013a2ae20b1c31d043e10540818ab882b305342c082a705460852087c1210246043a017c1b7005d054e21a8108829b0a4c54a410f886a011c07540df81be004a084c1210246042202ac43508720152032c127024609ac032807082070484091804501d50266091812507920312040c4d90e35015602a812102460a8c14d816b049e011c0744055894a0952018c5751aa5008609381230f4201543c840138316131c155829b094a12dc010837b013207640c58013020612cc188810f0102134c018410f8966062c0098103096e008418884a506f6026409381231502281c543828314fa043c26d816305de06e43b187bb0fde014451a410f896e0aac2b884b3062212941bd8a81140e2a1c5458a7d05de1b7a04cc0130316049c09082a30556002c08780988043129425b8013004205341f2812d02a60e020a6c013001e062c15182ab029a13346d781be8043004c01081538316002c15182ab1a4206f2084c03f01d502ae22e8ac0806300c40848b4e8043004c15382ab0536089c01081d9077d008614d82ab03b20a6c15382270316004c08180ab157a008453240ab82de054a010ca0d00422b1a04ec51f0305008625984a5096e0b24177837d06220202009cab5002602ac0cc84a5096e0a6c5608ab9157a147c273809d03a60df453281c706d2008204ec0ab094a049c09084b705560a6c1bd81d50139043e01b81bc8177173c05d403182122d641778a1a80430004093812503061f3c3d886af1a320b4c174801500622832009c0ab0316066425282a7024e048c15184b705560a6c1bd81d502ba06b40dc8013167e2c8453a8a4702c6073c3f487b100a206aa009c18b035a06e425284b701560dec0ae81991582043c28f82ab05360754093812302c6004c5388a3503921fa402887b080270aac14d81d5024e048c092816903061fa43e787b10d5e014468c8d07148a294401084e302b2004a0d6c4a5096e02ac1bd815d055606640938123054606fc038833103562b04087c10f036629f20d5c451167d05ae25282a3095a0a6c127843b03ad053625282a3095a0a6c0a640ab81560a8c15581bf099a062a055c0ab007205aa055c0ab05560a6c0ea818b024e048415184cd037e29a401b81ac8157129425b8079070206ac153829b0446062c15182ab03760f940b580ab037b13340df40ab894a12b401c80aa82d7000c0c582a30556000426681bf09a605aa0ddc18b09660a9c17082e70b9600040dd84d10bd106ee15182ab09820bfc0b581be83570a6c2528169096e01e41c082ab03aa0a9c115817711aa2b4c1108ab482d30a9c15182ab053605a20c5c2a3055606f4265802e82ef0dbc5604169839a073c590416386ce0dbc53e40ab887a115a017c0ab05560a8c0dd8127024601c415582a3037606f4260803915de066415582a30376058c0de84c90982000401c8adb09660a9c0938123096e04940b483b7018a)) (q (ReplayFast.packedGroup 6 0x9bc1368075111e00b4014888300560234008840d112213cc0484011805a00ac046804d04de09b4014888300ea223c1ca806904e21f8c12c8053112213cc008862702de11bc4458409018e18cc626404d89820132029c3ed023601f2026c26f04da00a44418075111e0e54016806904e21f8c08d8259009a22440298893005602341f6807d880e222c2378162805701a4137826d0052220c13887e304d2220412c82a108c2117c22d8885111222341fb802a80a70a54315863d0c52178c046404d89d209bc1368029110601d44478395005a01a413887e30236096414a83fd0022224c045862b0c7a223431485a5011a1314029807d06be013407d86810e82365c354820d08ca1f34204888a80fb223414a862b0bd618f41fe811b110a0334443816f111a1194235888b0ffa0f7c08b80e706f50046137826d0052220c1fe802d00d209c43f18269110209641508011011a118422d888500562232008c26f04da02444448269110209e4014888307fa01d4447839500d209c43f1811b04b20a8425380b5111610243e6801108e611dc44387fd00fa21fc2d7820d03ce1d7a008c23b02361ae40f287090fb607bc02680d10f36004405c40b588de16b438a87890ece17742ed85eb0b020dfa048c26f04da00a44418075111e0e54016845f00260234445840f08de16b40d387cc80a709bc1368029110601d44478395005a09c43f1826904b20a84009888b081e014c3e6408b88b61824261837e80fb041c045879b002a1912015c38f02361804066846902a2221c24d80790d0e187401580fb0ffa0144045879a80eb0a8429d856e80d309b413782a10c92191c44788910a0614ec2b94037811a18a4315402d84de09b4014888304e21f8c134888104b20a8424e849f005a221403480370c86224c245809108fa221c44680ed062e0ca45744069893e1274137826d053e0fdc1fe83f111122244445859d02c217a41f184c5079d00de1c784630236054424d80790c3a00ac3fe847f091612244468893110e180421f402d84da09bc134888104e21f8c23180291106046c12c82a1005a1e6c01b87fd04ee01a43c5807500fa126c1ca816880fb09b4137826904e2127c24e88830c86224c048847d0906221c076888b05960b845724075893e118c137826904da220414f83f707fa0fc444488911116058423c84830b4a223444986010bb901a612c82a10d0e187407d802b009a01e405a40378236122c24484851126221c4458643031e1a1c011402d84da09bc13482710fc600a4441825900460e5c44087e3093e118c24e811b0cfa1a1c01b870300d21ff403e888701221204449888b0c860fc424d402984e209bc13687e304d20964014802d0046220404684630cfa1a24381803700d2054c3fe406988c611fc2458489111a224c0bb8886806f19f438186891102118c01587fd08fe122c44688930c02107a016c26d04de104c3e68411112208ec202888b04e21f8c12c80230d021f6c034402b84ee0442014c27104de09b43f18269053e09641508295093a129c230862908be116c01186810d061f6c336802d005600a406580da80571f8c44487cd005602e405b803700e900ae008802b01a62082016c7e3110a220444680770f3601441c9802d018e2f1c300862b112500b66be8011005a02b40f5882080bf09bc136815902ba221c134888104ee09c43f182a108861244227845308922224442888d08f60234207840b0f9a220c11d810d0d1a1f6c0688011002a1e6c05c80b700be20e20acc26f04da09c43f18295094205642298449110a22341d2839b111e221c2a6889302ff1824315415984de09a413682710fc609640fa815882df191c08d825911120fe40b1c1e70d510576137826904da220413b82710fc6191c08d825905420574445816302de19f43a086890e06044403c807d0f3602dc008817f11120fe432286a90f9a0e2c014888282ff09bc134826d1102037c009888d0906224c0bbc60106de10820b1c26d04de057444582710fc6113c0b18403111105be136826f04e21f8c12c802282d715340b4c88f0a7a15ba0aec26f04d209b4440827704e21f8c323811b04b20a841f9810d0d161a243a0816901f6111c026838d0712223c0ae888482d309b413782710fc609a44408277021a1a3438083f3052a113c2248889111a058c24f840b11060b2c1ec85a50b5a224c304838482c709bc13682710fc611244468443011a09bc136847908fa222c44983f304de09a413682710fc6191c08d82a10a9a223c2b7853d110a114c1c484470d1205620b0c59d0bcd0576230853d052e13141af41599102054e13b810c82a30e3c354874101f6013402880b50f35053e2df890c829b0b3c062413d887204e2093c1cd030e19640da41259986082c6384123993e32cc1788bb0823b2aa409940cd88ce0e2421f405387da12bc02981230022033446281270c9202dc05c804d0e1211c423687ff011622da066c01107da12bc08e8465019a1b9c24d804d0d0e02e406b81c50f39033600884af019a192446388a7081a006400a80c710461e9c54d82ad03f1048e1f6811d02461194092849b051e1882092c6871ba6035c06882331101048e1f6888d04661882029c3ed023a191c11d805301a21ef43ed87670d72119445288c509e607c41ea80dc80a7191c2e683d307da) (ReplayFast.packedGroup 6 0xc9c0c980611b360cc4667808503e615fc28782d705ee0024658402d8992332a014c0150992332c00a84cf0a1a00a4651402b89ba057c1bc802b025d00a600a8029066e32f2015cd550406154a014c015005213442c08cb1068e31cc65e802b057209741748175176900ae36886d30e16341c377831f06c204b41738c850002003407f808f180a071c64a4029802a13442c0834718ba31cc17582f70afe08140ff8ccf031a158c1f58c94804f30b400ac4c9099e0ed41d88015082a0edc0158027005230e461f811907fe30ea015c015099230c41da8015099e143c0158435184e0ec41db83b5082a00546988c2a8057005460f4029882a156c21a8c4707fe312a013cc3d0ab6313a011c0f70765005e128807b050a064a00ac3cb07610046137826d0022008c3cd801511120eb44478649052a096413887e3002e113c1c3811b02c609bc136801100461e6c1d0888709420a540134023802a0044136826f04e21f8c134888104b20a54014848f0046220c1d1839d07522214443888f00a211cc236846703de224c445888d0c12053c05f889110fe08c413980f480470a5412c827104da09bc008801500521f8c00b8889089e00ac01186811b2e1bf4016888f006e221c1cd8885056a0ee201bc011094209b4137829508e611b423384751126222c44687fd0c12053c0838385112221fc2d2823103e100b612c827104de09b43f180151112113c008829500461a0c37b86810dfa00a400b839f074a221c442847308ce014415a8893111a03641de86090a421604144402b852a0964138826d04de004400a802909421f8c03c802b004e221a015c39b073e2214447805100820172014c7e3002e22242278387023600a4447864902c500a605187e31112113c1c383a9074a220c4428077056a014438482c71499005e44483f707f20fbc441889111160e741d4814f110e010c4474015802209c4137826d0fc6046c134888104b2005444783a9075a0e94441879b110a005c24c83fd07e22244445859d01c2085c43f882104e607ac1178374802f09c4137826d0fc6004400a888f074a2214229839f110e0eb43cd84a1070e046c12c829500ba1a0c343866d002e126c013c47308ce00ac449401784e209bc13687e30022005444783a5110a0eb43cd80510752220c1c3864705222244056859d042e005c4104015802209c4137826d0fc6046c13488810c92009c4468449002a0e8c1cd8883110e00a4445818f0d0e035a014c26f04da009c4468269110209c43f180d704de09b4013888d002200541cd888708ce0e8c44182710fc6112432484af070e046c1348881053e0a5433e87410f021aa41fe889102c2053c2d281f711250056137826d04e21f8c013888d089200441c38259052a2214014846508ce11ac44588870ffa0e841ce879b110601440f780fb00961a0c03c866d01ca02b400a87cc805309bc1368269110209c43f18027111a192400884af09420e1c14f8295005222440ac87fd0892046c06b87410d520ff41f984011106222c3e6865301ca1db4001402984de09b44428029112609a444082710fc6009c44684490c92004425783870952046c14f82950b3a053c2f4888b01ae1d0435483f111060c241da83ce805309bc134826d110209c43f18027111a0044257829f04f218042348029112205842d285dd0f0a1d0406b402984de09a4136888104e21f8c3248011053e096414a84690c0209e402685dd0b4a16bc113887e804f192400884af095209c4137826d0fc600a444880270bd6189c3128609112600dc4428453005a222c1d783cf00a611cc44383a1073a1e6c03b888300a213cc2628bf480a709bc134826d110209e400882710fc6096402685dd0b4a0322026c453070e046c3c287890e821c5402e83fd0f360eac4414037873600da013c26f04da0044013839b110e128414a862b0087153444940278b3e009a01bc54d110d00b61f9864900220e1c254827104de09b43f1811b04d2220413c80b509e61534441839d110d009e138826f04da1f8c44280291122192400884a1070e12a408d826911020a7c12c82a1052a0dfc290802d070a224c13c81ed10421f8c22984af070e12a426084cd099605ec15283cf075e030c445802707e611bc3cd80510e1100b625784a10952132c1e783af02d900a63248011095e12a414f859d0bd200a4260837e80530a7c00884af02c216942ce85e9070e12a4138826f04da1f8c08d8269110217ac3048893098a141413c83cf11060ebc44583f108de17743c387890e021c541eb8453059622141cd8886802309b413782710fc60a840088443089e114c2248889110a22340148893005a2244206808d08f605ac443402d84de09a41368029112609c43f1801108922234227888901be114c4428495091a110c12c82a1052a017c3fe847f011a102c20787cd02d2220c44585ad110209e427981b103de078c3cd8875011215340ed81d9110e0c2c085402984de09b413887e300221124446829508fa05fa008c26f04da0a540168011112600dc137826d07da00444498029110601d44478395005a01a413887e302360a5402184470e0618ac137826d0bd6182420f888c808709bc1368011112600b41388269052a18ac31e8609111a1194233846b1116221c3fe83df06f60e0c089804301dd00ae0bf888c8023)))) (q (q (q (ReplayFast.packedGroup 6 0x14442ad83b5076232b420a83b70c32166c3a887530de2359c190813306620cf40cc832717a1001600a8005006e009c01880771946327c03d8cab07ca0ed420a806507a21f7203dc015000a00dc013803100ee32a465384cd18da082c65184d90b9e01ec2ad83b1195a0edc28d83710b3101ee00a8005006e009c01880771952173c65384cd18da082c64f8ca307a601ec1d983b70b321d2c3a987551ace08d4098821d0442056c2498c7e80f7173c21b8241195901de2658ccb196a0f246bb83b111861054217842707ca0f6c66e808d19b6146c03b4031802a00dc01380050a2200c46548cb7199a0f246bb83b1082a10bc21383e507b6023466f807785f613641fa82c68063144400a8037004e001401884d31946327c03b84d909ba32ac0288c7e80ef328c2a985c91a221bb43aa8d7300ee32ac1f2855b076a0ec46568415076e018a03bcca30b9e01dc1db85990b2a07ec30c85bb0aba32b203bcca307620ecc46183d3082a32b411a8201056d00c629084e9002a135403b8c7318de0f246bb83b1082a10bc21383e507b631ec04684d900620bec11640778a22082c26b85530faa35540d481a10262057c0b2807700f2003c0048bac80f336bc0018045179d01de6408bd3053a2ec201bc005002a30b46138c291866134c2658579184230c41058511006e136426e805f986a308c028c3e50083003c03283b4806f154c3ea8d55035204c45e1816500721fc45d24005802a136c0028c271866134c2658579184230c410585110aa61f546aa81a902622f0c0af81650072308c3b08ba4800b00540138005006e328c6548ca7099a31b41058041076e014428f851b191e32b402dc061049610dc1bb405189b6154c25f8d550dda1ac4098859902be059427c8c7f175e0b4c00383691b522ffa020c4db0766230c20a8cad0a360d9c6a3403789b6132c66583c91aee0ec4461841507a6337428d84bf1aa21ac419882f50851009e2bf85791952338466683c91185001628884db097e1ac437880270082328c5e88713006e0da420a8bff076a36a41e9800508520bbc5d74041804e144426d801509a600dc20a8d77199a31cc5eb820b03521f5201bc0270a22136c2a98d550206354419e831b06822f0410581311b52057c0b2800500162e82013c4db0a2234446b984bf0d62154c6aa8015007203f401384d3006a0f246bb82dd018a105411f8d511b120cc41934035802a3334639820b0262057c0b28c850ec22ed2013c0fd1b5e00e46518ca9004e0ed4075871707a6121421480790209009e01c851109b6105421b81031aa232b45ff8331056e01c4121808301d100562c084cf002a0f4c01380350082014402f80770a22309c02d83cb082a10dc656857f006e327c26d8363097e35445ff86b1067a10a418d807985de34945d740378a220f9465584d91aa20cf401b831a80ef0054013805f004601442678ca080eb13e4214405f80a2133c62b4051808200d4013801507a6014402f83370a2200a460f8c5900b60f9420a8c6506421bbc0e8405f80a2010401a8027002a0f4c2688c1f18b6314402d842b084610cc633857f0a1e01a462c83e507b6025c6328bc909b20be2028c041006a009c00a83d30046014402f82eb08521b6c69582bb076e230c66380698afe143c0c8405f80a200540138023008200d402e84d90afa32bc01184d1185631c402d83cb086e331c28782f9006e2f5202eccc500a70f946574051808200d4013801507a60cdc026857f0afa00a402983e51852014465d405399c6014461a402985d600a412d40518796230a026c4d704c9012e3788180808300d401380150986133c2c0804107ca3294617834b19aa016c011857d082a32fc20c87d88083130c2678ca50986317c01380150986008c65f8027098601041e58c2e808300d401384c309a20ecc4618415009601043ec404b8afe335a020c3370a220ecc20a83210dd634ac3788cb318ea047c2738bb7190e1d84003830f008a325a01ac58106b2009c00a84c9099e160401a83e518620cec6538cdb00b60f2c01188c309b215f420a8cc119ba146c6a8833917b600de01c80fd05ba1fc40a640358992318426784c9194e009c26784c9002a0f4c01a8cb5004e230c00a80230992330400a83d3006e132466e40378afe0ac201ac3b7079631140848c48804710d40238022804f13246658027185900b61758335005337dc2144027868a00541e984d1004e00a462e8c7317ae36bc01a8bb5000e00246428cb109ba057c175802c806b31740138bd701fa36bc2688c73002a00a41a283d3006a32c416f80370156072c20480c4806f31740138bd71b5e00541e983450052134463980351962003c64280390a1a32f4015825d03421c2c07f8c94806b0bc40b284db005b0bcc36d84288053133c6514027868a1344267802719460d0c63981a905fa2ed40038009190a0704658402798ba0d1426884cf18e6328c0d4834300063824022850d197a32540158c85061e0484399825b196100562c08015068e00542688c73002a133c6518015004e00a40168037008200d40238bb505fa0cc41a1832b17ae36bc021c0fd010d00d60238761014e321460281cf0069010600a8c5c806f005462e80150b020d1c00a84d118e6066400a802d099e06a40d08ca30052011c00a8027005a2f5c64a8daf01fa) (ReplayFast.packedGroup 6 0x21e28d801d000a021c260802681170ec4213842f01fa0b740628445059e035404680b31b12366a013c005003a082c28d808917b62f4c13283370096186413080270eea18145e7819904860502044c33911be0c843758d551a5604cc15c81a9033e32d464c84e705da011464487611771021e65984e100e5021607e82dd053a0532039c8df097e0ad4023405f8a3600741db83b107a6082c0098005032200cc26b88df0faa0cc419c8199064e2f4a019c4d7076e0ec41f283d311be154c3ea85c906620ce415a8d550dba066413a8131064e2e7c0af8bcd17be00240194013803a008c0028015185630cc2bc805f00e630841058085186213046178013082a10bc2138437186e146c04383b707620f4c0c88c2907ca0f6c61a85e5011a173c26c807b11be2e9415a8305123d021e61982b30502098c375808718520c8c1d8828b06c2072a009cc3305660ecc1da83b705520a941408013010e147c28d8c25027230da043c55304c6136461483e5186902160118c2b00be308402586990ea21dd40998199035206845e18c25007201840ca8c370486186415b856d0b35017e26684c7186230bc132802509ba136402f8c2880ff180c2d5859680fb156c46183d3076e00a41758191063221ea03dc2f102ca04c40be850080971c2c0254077844202ea023c6b10e160b541e98561057500fe28981a51bc100de26c8552806b136c0b2803702cd009e2b18133059a0452012c511066e0bda010c2f102ca097a00ec005002a33342bc807b003a011c01081fd041631cc26684c70006332c6648077011634441988d73065a0e4420a82b7199d008601f8cc909ae008464a803f19920074023807b002a33342bc80050aa634446aa8d2b1ae6009c198832d072210546678035099a332c1a182b717ae090c0a34021807e332400e804700f600546668579000a05e43858021004e31cc19884cd00060cb41c88ccb00ee10546678d11048a0092010c015199a15e403d801d008e00fc66481790d620014159812909aa01f4667824500fe0cac1b08085004232c2042c093024e301203fc33106a2009c5eb86d9033e375a01fc01d008e01ec00a8ccd0af230b400284c1098e332c639803f192a09840c68ccf048610e41c8861301de09c434f403f898e31cc2608ccb008e00fc03f8133055e1a5c19883430e220cac5eb859b1b5e03f41db8071010e006c062407f898e31cc2608ccb008e06640d4819703262f5c12482471b5e03f41938d9b069202140f980b700fe00243b080d51962321406284e7076e019a01fc6170c3204f4667401d80f600546668579185a001465e803f199213042638ccb18e60cdc1058089192a01140018cc9098e31cc2608ccb197a0acc0478133033206a40ca819317ae03f41938d9b010a0e9c0f98355016e127425380cf08b20072047c3370d32355438586f10aa60ae418f82cd196200341b78c0481130054666820b034209840c68133055e333c12186990c2e1bc43b78612807f01ec00a8ccd0af200140448c95007e31cc105808f000601dc3488034811f000401c8bd70672067c17b813307ce32c201fc089192a01ec00a8ccd0af200142668ccb066e022c01f81451809022603d8015199a15e400280450112332c19b808b8006009c03b8dc6811301142668015199a15e41728d67006901ee03d8517197901ee616807b1992130466585130a1e3254667824b085a067203dc07b18e60014159801509d2135403e8515199d01f60238015199a001421c839103be0cc42a08bd7004e018436c8c951ace043a03dc4cd1996144c2878c95035e333a013c25b057232c417887f11769001600a8027000a011c6668ca30af2131426984cb1992332c01a8d5502e101de26d84dd1962003c6424005804e001465e4027800a0054011802700fa132c03d850f0112143c1978077189502266bb8437198d01ee03e84cb00f501f60118005194100de25d816505de04c43498d190e1a0b4c2a384fe804f001401180271942131465f40278046001400a807d1942134c2658cc3024a330461580271aee0f2421b83b1198e00dc02e407d8046001403e807b0996328203ec023000a30ac011800500fa35dc650407d8046001403e83b10792328203ec023000a32841e9843709b6008c002801509a6330c0928c71004e331c2a984bf0c32355437686b10b2e01d4098407b804600146604023886a008c1da4077918610dc030824b07861cd430940378c3200c626c83710479001600a8005060e00c426284d3099633246178c7519a20f246bb820b1186105466b8261192e011401b8133033206a40ca8bd9048e038c16082dc806f186428885790d321a546aa86f11ae6154c19185570c0500c600a8005060e15e418a8c271946329426084c7194e31b41058031195600dc0998d55027d00de653819903522f4407e83271b36028415f4031802a00141838579184e328c65284c1194e131c636820b00620f4c1f183e507ba327c03b83b31186109c656808d04c2323c0228037026606640d4819517a2038c19383a71b3501de6518015000a0c1c2bc8c27194a130465384c718da082c01883e5193e0f4c1db8077195a01ec0998037806e1a4a03dc199034201846474077802a00141838579184e328c65284c1194e131c636820b00620f4c30c859b0e9600de68c82248063)) (q (ReplayFast.packedGroup 6 0x131c65f84cd1982330c005855b0762331c1db86190a1e166c3a887110e1619e415d84dd09b60ba4641830b195d002e01184c7197e13346608cc305660f4c006812b17aa0d0c016800b195e014c02e83b707b617942e783b311860a246638619136d003601184c7197e00e46d780fd001a0ebc16e80c502760b3c00d806e801b03f401c83d30e2e03ac24281050106010c0388caf066200a2005c3d3068600b415e806b00b9000e000801d004600546618579000a004c63881250006002c1db806709c232bc26f805d076a019400784e31905002e0928c7119860ecc461808b198e2f5430c850f000f0d0c0d482ae8007008c1a78007195e000c34986990d2e35543aa870b0e2200341db83b1001600dc02e400d995e0aec11c821905d201740ba8bb28017230c1d88cc707a6017411e85ef046d000e0118133026205940af8bb31906000c3f8400780460d3c26d82eb006a011c5d98699026604c40af8c830ec2000e14e804517aa067c6494001803a001400a800d00020cfc0038579000600642668c6f09b601f4175800b18f9006665a84db00fa0bac66e800b808e09ea003c3e9099a31e2001c00d00020cfc00e80050006001c1f2855b076a0ec403283b7001e002400c84cd18fa31a40058baa803333746448bb90017146c26e82c2800f336c2668c7a80070034000833f003a001400a84d9000631e40058c69000e0f4c1da83b100ca0edc004809f1755002e0078daf17960ce428b88de800f136411082350eb61d6435186790296147c28d81c318d6203463e4003801a000419f84d9003a001400a84cd19b2000c007800919122ee41788076800713346d7800300c2011446f851f1931000600c801d000a0054010800107ca001c132804d0831001e2be857919bd0006002801d00420f4c19b85110032003400a80070af209940058001004e0bdc26c8cb8804f32cc2728cd48017002c65984e7190d002e17b8416800f0d740148cb680030074002802107c6004c00c804b0d6614440008daf000636a4022800717b2013c64b80f1034a06141db82451186335a003c005009a0072000c3d3066e144400080070016009c01986d30cca1bbc190831f082a017c079804f05ee2f4c5d88c01014a015a027ccb306d2301a019c2b30572048c0c8811f176d009e005800101fa009a00cc00d003a0014274835d067e15e400c8264804f02141d7805e80430ed41d88415076e0ffa00cc4c709c231bc26f84e318f60144634400d802600740028015001a15fc0ff857d0af2338466f855b118610dc1f283dd076e0f1465b803317ba0d9c027400d802600740028015001a006427484c106b2099419b804b0d321acc0108bdd035204cc0fe83331936009c07c8cb6804f01141ac81a90a221fc45dd81a303ba1b8c604836f00b2183c389402180460acc01c8daf01fa008465b87f1001e2eec04a81dd0346066419382bf00dd00861ac83370a22139c0ee829d00162eec604811f06d21dda00cc00d0252004c00e80050566005466984d500320084198833917ba36bc19381990056322c0078cb709b601cc131402191be0bdc26e84d9196e322c0288cde8033147c28d8c9b00b63382006c013003a001400a820b004e0ecc1da88b5076e0f041e9800d0066006403f80790da21b6436a870b1a32359c38881310b3201d419c819f044a3244659804501fe00846408761176101d65ec807517a501e603c82ba80ff04cc08e86990e1601e615e8339084900ce01c80fd0e2e03ac1438485022e02340588d9b00e206641988ddc8033130400a8005003a004c1058027001a0ed41e983b3076e018415e86d10db234646b38133044a2f4c0d48cb4801b0ecc1e083b7116a0ed401182b305920f841f2808d070e010c01984e909820c0c0958061057a1af436a815b0e2216642e6850b073e04dc17182290002003402f80c1017a0062030c33702a9006635e891512361f44117801901b9017e075810501dd00ce09482b300661352021c03901fa1c5c69b810501d500ce0198339057a1b643858d67026606640cf83bb192e0184047851b19ad00ce5ec8bdf0502113426c8b9f0aa6002428f8078804f082c0948013003a001400a8415086e00cc1ff805f0a3634bc1988339004e01fc0218bd905021bac2a9832309ba13641b08bcd005e2f7a021c0391b5e03f43f88d37011601c4021809b075e0eac170407f89822f6c01c8daf01fa1fc469b808b0086026c1d7830305c1009e002841500660074009820b086e0ffc02f851b1a5e0ce41988427085e04a400a807f010e13040138cb5007203f4045832700e20f040cc808d023a02cc1768bb8810f109c217812917b232cc01c80fd01160c9c03883c10332023408e80b305da2eda03fc005082a00cc00e820b086e0ffc02f851b0589017e0118cdd0982335c14081490dd6098c2a983231976137426c8361191a00bc6714033803a10dc20a820b0252004c0028015076e0ec41e9808b00be2f8419c8033197600a466b84c119ba1444044403386720edc1d8843707ca01fc2608cd7004200cc5de841d008a1fc203fc437082a3374288809080bf005400e801302520edc04583b1082a082c002851b00be021c1f2808f01222f6c5ef8265009618643a8877500fd024619c88df06421bac6aa81330352137c66d408f89822f6419c841911bd) (ReplayFast.packedGroup 4 0x15e460f8c5d098a134c2658d7718be314463084330416319c130850f18aa13ac005802b0faa314c26d800f18b1002e02481990352065c5e48017069a04d2001c0150002318c2bc8c1f18ba000c62f835b098e3144105800b18aa012404e8c670c32143c0038bc902e600340cc8197002e0a7c13380af0202111400d8d7a801b0f4c09982af0d261a5c1988d190e220cac2cd836105be0ad41688c58801700540008c6318be131c628820b06b6307c62e81a104c2063463382430866184c45a80110421000e0008c5d000631842668c5100121454633809d0092146462a4009802a0004631820b07a615e462e819118b20f9463284d90b9e17242a9807b0eaa35545d482350262002410e822102b6055c629400387a600540008c630af231740058c670c32143c034800318b207ec1f2803118c9002e1e9809d015200f402483b7179231541a1802d0a260154002cc5907ca3192001c3d3002a0004631857918ba143c0348c5907ca02046324001802a0014159801d0046004c0008cc30af2000c26684c7198232fc00581fd03f600641e9800d02562f541a1802d195e014c02e83db0bca13642e78235007e25743ac8c930cf2092c0a440198046156c1da83b1198e10541db86190a1e0adc3ba876b1ae61c2c3768d11057613bc2ca400b8046))) (q (q (ReplayFast.packedGroup 3 0x4c40cc81a903422f2462a81730076065412182070286314c00784e118b1001e01284d90009000e00a800118c615e462e800b18ae000c1da83b1023210541db8c67000e314426684c718c2317c30c850f001a166c2ca81fd0b9e1814632877500c61c2c27782ba801b1bb40b84007800231740058c5700060ed42158423183e0ec41e0808d0232319c1db801518c615e4105800706b6145414082630aa6316426e84d906e6314c0178c64800f00540008c63041631740058c57000604646338c1f07620f041db83b5085615e430c82610a1e166c62a80070e9a1d4c5e48d731ace0264099819903c1002e00a800118c6) (ReplayFast.packedGroup 2 0x1b400f8ba8800f00040018c5b002a318c2bc8c5d000e31841ad84cd18a2082c005800d0a2e0022006cc61099a31441ad83b1076e0a0412b400b8002001c63084cd18a20d6c62e84bb09ba136c0048c5300823162003c0010006316c00a8c630af23174025802104ca1a6435d800718be131c628820b0266)) (q (ReplayFast.packedGroup 1 0x315c26284d3099635dc1e48c5f18a2318420a83b10416002426c84db000900262888d530aa61f54198833d1aaa06640d082c7179204c462a817302ca) (ReplayFast.packedGroup 0 0x2005462e8c1f18c615e40018c5b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27850 : (runProg 6 (evenMask 217) (s27850,get4 s27850 0) p27850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s27850 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5942,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2261 48),(R (R Z7059 u11 11) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3121⟩,⟨⟨Z320,Z5432,Z320,Z320⟩,⟨(R u32 Z1582 32),Z6138,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R (R Z7323 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨Z714,Z5573,Z714,Z714⟩,⟨Z1848,Z6356,Z1848,Z1848⟩,(R Z2652 u50 50),Z3719⟩,⟨⟨(R Z1064 u17 17),Z5764,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z2027 u119 119),(R Z6636 u41 41),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2946,Z3880⟩⟩,⟨⟨⟨Z175,Z5314,Z175,Z175⟩,⟨(R u25 Z1375 25),Z5996,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R Z2319 u13 13),(R (R (R Z7174 u10 10) u11 11) u75 75),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3182⟩,⟨⟨Z352,Z5463,Z352,Z352⟩,⟨(R u96 Z1649 96),(R Z6184 u10 10),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z7354 u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5616,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6402,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2734,Z3771⟩,⟨⟨Z1102,Z5794,Z1102,Z1102⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u114 Z2992 114),Z4805⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5369,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1457 96),Z6046,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R Z7221 u10 10),Z2345,Z2345⟩,Z3264⟩,⟨⟨Z504,Z5490,Z504,Z504⟩,⟨(R u114 Z1750 114),(R (R Z6262 u11 11) u75 75),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R (R Z7372 u11 11) u75 75),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3613⟩,⟨⟨Z941,Z5681,Z941,Z941⟩,⟨Z1941,Z6464,Z1941,Z1941⟩,(R u114 Z2779 114),Z3829⟩,⟨⟨Z1147,Z5824,Z1147,Z1147⟩,⟨Z2166,(R (R Z6885 u11 11) u75 75),Z2166,Z2166⟩,Z3035,Z4875⟩⟩,⟨⟨⟨Z281,Z5399,Z281,Z281⟩,⟨(R u32 Z1533 32),Z6096,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨Z652,Z5547,Z652,Z652⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6310 u13 13),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u55 (R u49 Z2587 49) 55),(R (R Z7396 u11 11) u75 75),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,Z3651⟩,⟨⟨Z999,Z5727,Z999,Z999⟩,⟨Z1977,Z6564,Z1977,Z1977⟩,(R u55 Z2810 55),Z3860⟩,⟨⟨(R u32 Z1209 32),Z5859,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2226,(R (R Z6931 u11 11) u75 75),Z2226,Z2226⟩,Z3078,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5231,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨(R u112 Z2275 112),(R (R Z7065 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3134⟩,⟨⟨Z334,Z5436,Z334,Z334⟩,⟨(R u96 Z1604 96),Z6148,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R (R Z7327 u11 11) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨Z723,Z5581,Z723,Z723⟩,⟨Z1856,Z6372,Z1856,Z1856⟩,Z2672,Z3741⟩,⟨⟨Z1070,Z5773,Z1070,Z1070⟩,⟨(R u48 Z2032 48),Z6656,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2952,Z3885⟩⟩,⟨⟨⟨Z185,Z5332,Z185,Z185⟩,⟨(R (R Z1410 u75 75) u89 89),Z6006,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2330,(R (R (R Z7179 u10 10) u11 11) u75 75),Z2330,Z2330⟩,Z3194⟩,⟨⟨Z377,Z5470,Z377,Z377⟩,⟨(R u96 Z1654 96),(R Z6216 u10 10),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z7359 u11 11) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3514⟩,⟨⟨Z883,Z5624,Z883,Z883⟩,⟨(R (R Z1918 u97 97) u117 117),Z6420,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2744,Z3794⟩,⟨⟨Z1114,Z5805,Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3002,Z4810⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5374,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1506,Z6056,Z1506,Z1506⟩,⟨(R u48 Z2352 48),(R Z7260 u10 10),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5504,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1765,(R (R Z6272 u11 11) u75 75),Z1765,Z1765⟩,⟨(R u114 (R u113 Z2553 113) 114),(R (R (R Z7377 u11 11) u41 41) u75 75),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3618⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5692,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1954,Z6484,Z1954,Z1954⟩,(R u55 Z2792 55),Z3842⟩,⟨⟨(R u55 Z1161 55),Z5828,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2171,(R (R (R Z6917 u11 11) u13 13) u75 75),Z2171,Z2171⟩,(R Z3048 u121 121),Z4902⟩⟩,⟨⟨⟨Z288,Z5412,Z288,Z288⟩,⟨(R u96 Z1549 96),(R Z6110 u13 13),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R (R Z7307 u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3393⟩,⟨⟨(R Z665 u73 73),Z5551,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1818,(R Z6319 u13 13),Z1818,Z1818⟩,⟨Z2628,Z7492,Z2628,Z2628⟩,Z3660⟩,⟨⟨Z1014,Z5731,Z1014,Z1014⟩,⟨Z1990,Z6580,Z1990,Z1990⟩,(R u55 Z2844 55),Z3864⟩,⟨⟨(R u32 Z1216 32),Z5865,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2238 u75 75),(R Z6952 u41 41),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3104,Z5107⟩⟩⟩,⟨⟨⟨⟨Z141,Z5269,Z141,Z141⟩,⟨(R Z1354 u89 89),(R Z5972 u13 13),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7088 u41 41),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z342,Z5440,Z342,Z342⟩,⟨(R u32 Z1640 32),Z6164,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2461 48),(R (R Z7334 u11 11) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3488⟩,⟨⟨(R Z749 u11 11),Z5585,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1869,Z6380,Z1869,Z1869⟩,(R u49 Z2687 49),Z3760⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5784,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2044 48),Z6680,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2962,Z4760⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5339,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1420 32),Z6024,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2336,(R (R (R Z7183 u10 10) u11 11) u75 75),Z2336,Z2336⟩,(R u55 Z3222 55)⟩,⟨⟨Z383,Z5478,Z383,Z383⟩,⟨(R u96 Z1658 96),(R (R (R Z6236 u11 11) u13 13) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3521⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5634,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,Z2754,Z3810⟩,⟨⟨Z1127,Z5811,Z1127,Z1127⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6770 u11 11) u75 75),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3007,Z4818⟩⟩,⟨⟨⟨Z262,Z5381,Z262,Z262⟩,⟨(R Z1515 u89 89),Z6066,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z590 u11 11),Z5517,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6284 u11 11) u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R (R Z7383 u11 11) u75 75),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3633⟩,⟨⟨Z979,Z5707,Z979,Z979⟩,⟨Z1960,Z6536,Z1960,Z1960⟩,(R u55 Z2797 55),Z3848⟩,⟨⟨Z1186,Z5833,Z1186,Z1186⟩,⟨Z2188,(R (R Z6922 u11 11) u75 75),Z2188,Z2188⟩,Z3056,Z4982⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5416,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1561 96),Z6118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3432⟩,⟨⟨(R Z670 u73 73),Z5560,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1834,(R Z6328 u13 13),Z1834,Z1834⟩,⟨Z2637,(R Z7532 u41 41),Z2637,Z2637⟩,Z3668⟩,⟨⟨Z1025,Z5748,Z1025,Z1025⟩,⟨(R u55 Z1996 55),Z6600,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R Z2891 u119 119),Z3869⟩,⟨⟨(R u96 Z1229 96),Z5870,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2247 48),Z6965,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3108,Z5156⟩⟩⟩,⟨⟨⟨⟨Z161,Z5308,Z161,Z161⟩,⟨(R Z1358 u89 89),Z5984,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2309,Z7101,Z2309,Z2309⟩,Z3163⟩,⟨⟨Z348,Z5455,Z348,Z348⟩,⟨(R u96 Z1645 96),(R (R Z6174 u10 10) u13 13),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R (R Z7338 u11 11) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5604,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1874,Z6392,Z1874,Z1874⟩,(R u55 (R u49 Z2694 49) 55),Z3764⟩,⟨⟨Z1095,Z5788,Z1095,Z1095⟩,⟨(R u48 Z2050 48),Z6708,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2970 u50 50),Z4789⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1431 32),(R (R Z6038 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,(R (R Z7192 u10 10) u13 13),Z2341,Z2341⟩,Z3234⟩,⟨⟨Z405,Z5484,Z405,Z405⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6246 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7368 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3531⟩,⟨⟨(R u114 Z924 114),Z5651,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1931,Z6456,Z1931,Z1931⟩,(R Z2759 u50 50),Z3823⟩,⟨⟨Z1140,Z5815,Z1140,Z1140⟩,⟨(R (R Z2158 u10 10) u41 41),(R (R Z6774 u11 11) u75 75),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3021,Z4848⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5393,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1519,(R Z6076 u41 41),Z1519,Z1519⟩,⟨(R u112 Z2376 112),(R (R (R Z7298 u11 11) u13 13) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3328⟩,⟨⟨(R Z616 u75 75),Z5534,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1796,(R (R Z6292 u11 11) u75 75),Z1796,Z1796⟩,⟨(R u49 Z2577 49),(R (R Z7389 u11 11) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3641⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5716,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1973,Z6546,Z1973,Z1973⟩,(R u55 Z2805 55),Z3855⟩,⟨⟨(R Z1198 u119 119),Z5837,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2214 u11 11),(R (R Z6926 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3067,Z5053⟩⟩,⟨⟨⟨Z300,Z5423,Z300,Z300⟩,⟨(R u32 Z1576 32),Z6130,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R (R Z7317 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨(R Z695 u13 13),Z5565,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1844,(R Z6344 u13 13),Z1844,Z1844⟩,⟨Z2648,Z7591,Z2648,Z2648⟩,Z3677⟩,⟨⟨Z1040,Z5752,Z1040,Z1040⟩,⟨Z2016,Z6620,Z2016,Z2016⟩,(R u49 (R u25 Z2902 25) 49),Z3875⟩,⟨⟨(R u96 Z1244 96),Z5906,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2254 48),(R (R Z7054 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3114,Z5191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5221,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5954,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u112 Z2269 112),(R (R Z7060 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3126⟩,⟨⟨Z331,Z5433,Z331,Z331⟩,⟨(R u96 Z1599 96),Z6140,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R (R Z7324 u11 11) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨Z715,Z5574,Z715,Z715⟩,⟨Z1850,Z6362,Z1850,Z1850⟩,(R u114 Z2665 114),Z3733⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5765,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z2028 u119 119),(R Z6644 u41 41),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2947,Z3881⟩⟩,⟨⟨⟨Z176,Z5323,Z176,Z176⟩,⟨(R (R Z1407 u75 75) u89 89),Z5998,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2326,(R (R (R Z7175 u10 10) u11 11) u75 75),Z2326,Z2326⟩,Z3184⟩,⟨⟨Z353,Z5467,Z353,Z353⟩,⟨(R u96 Z1650 96),(R Z6194 u10 10),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7355 u11 11) u41 41) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5617,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6404,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2736,Z3773⟩,⟨⟨Z1104,Z5798,Z1104,Z1104⟩,⟨(R u112 Z2067 112),(R Z6731 u10 10),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2995 u121 121),Z4807⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z6048,Z1466,Z1466⟩,⟨Z2348,(R Z7230 u10 10),Z2348,Z2348⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5493,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u114 Z1752 114),(R (R (R Z6266 u11 11) u41 41) u75 75),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7374 u11 11) u75 75),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3615⟩,⟨⟨Z945,Z5683,Z945,Z945⟩,⟨Z1943,(R Z6468 u41 41),Z1943,Z1943⟩,(R Z2784 u117 117),Z3830⟩,⟨⟨Z1148,Z5825,Z1148,Z1148⟩,⟨Z2167,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2167,Z2167⟩,Z3044,Z4882⟩⟩,⟨⟨⟨Z282,Z5408,Z282,Z282⟩,⟨(R u32 Z1534 32),Z6100,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R (R (R Z7304 u11 11) u13 13) u75 75),Z2401,Z2401⟩,Z3339⟩,⟨⟨Z654,Z5548,Z654,Z654⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6312 u13 13),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u55 (R u49 Z2588 49) 55),(R (R Z7397 u11 11) u75 75),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,Z3653⟩,⟨⟨Z1002,Z5728,Z1002,Z1002⟩,⟨(R u55 Z1980 55),Z6568,(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R u55 Z2813 55),Z3861⟩,⟨⟨(R u32 Z1210 32),Z5862,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2227,Z6946,Z2227,Z2227⟩,Z3086,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5234,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u25 Z1316 25),(R Z5962 u10 10),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2279 112),Z7082,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z335,Z5437,Z335,Z335⟩,⟨(R u96 Z1605 96),Z6150,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R (R Z7329 u11 11) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3462⟩,⟨⟨Z724,Z5582,Z724,Z724⟩,⟨Z1860,(R Z6373 u41 41),Z1860,Z1860⟩,(R Z2679 u115 115),Z3756⟩,⟨⟨Z1071,Z5779,Z1071,Z1071⟩,⟨(R u48 Z2035 48),Z6664,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2953,Z3886⟩⟩,⟨⟨⟨Z186,Z5334,Z186,Z186⟩,⟨(R Z1411 u75 75),Z6008,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2332,(R (R (R Z7180 u10 10) u11 11) u75 75),Z2332,Z2332⟩,Z3205⟩,⟨⟨Z378,Z5473,Z378,Z378⟩,⟨(R u96 Z1655 96),(R Z6224 u10 10),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z7360 u11 11) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3515⟩,⟨⟨Z894,Z5628,Z894,Z894⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6424 u41 41),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2748,Z3795⟩,⟨⟨Z1115,Z5806,Z1115,Z1115⟩,⟨(R u112 Z2074 112),(R (R Z6765 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3004,Z4812⟩⟩,⟨⟨⟨Z244,Z5378,Z244,Z244⟩,⟨Z1512,Z6062,Z1512,Z1512⟩,⟨(R u48 Z2359 48),(R Z7271 u10 10),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5505,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1770,(R (R Z6274 u11 11) u75 75),Z1770,Z1770⟩,⟨(R u114 (R u113 Z2554 113) 114),(R (R (R Z7378 u11 11) u41 41) u75 75),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3619⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5697,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1956,Z6488,Z1956,Z1956⟩,(R u55 Z2794 55),Z3843⟩,⟨⟨(R u55 Z1163 55),Z5830,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2172,(R (R Z6918 u11 11) u75 75),Z2172,Z2172⟩,(R (R Z3049 u115 115) u121 121),Z4903⟩⟩,⟨⟨⟨Z289,Z5413,Z289,Z289⟩,⟨(R u96 Z1556 96),(R Z6112 u13 13),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R (R Z7308 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3394⟩,⟨⟨(R Z666 u73 73),Z5555,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1821,(R Z6320 u13 13),Z1821,Z1821⟩,⟨Z2634,(R Z7494 u41 41),Z2634,Z2634⟩,Z3661⟩,⟨⟨Z1015,Z5743,Z1015,Z1015⟩,⟨(R u55 Z1991 55),Z6584,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2866,Z3865⟩,⟨⟨(R u32 Z1218 32),Z5866,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2240 u75 75),Z6953,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3105,Z5114⟩⟩⟩,⟨⟨⟨⟨Z158,Z5276,Z158,Z158⟩,⟨(R Z1355 u89 89),Z5976,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2286 112),Z7089,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z344,Z5442,Z344,Z344⟩,⟨(R u32 Z1642 32),Z6168,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R (R Z7335 u11 11) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩,⟨⟨(R Z773 u75 75),Z5586,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1870,Z6384,Z1870,Z1870⟩,(R u49 Z2688 49),Z3761⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5785,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2045 48),Z6684,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2965,Z4767⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5342,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1425 32),Z6028,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R (R (R Z7185 u10 10) u11 11) u75 75),Z2338,Z2338⟩,(R u55 Z3225 55)⟩,⟨⟨Z392,Z5479,Z392,Z392⟩,⟨Z1712,(R (R Z6238 u11 11) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R Z7364 u11 11) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3524⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5647,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1925,Z6440,Z1925,Z1925⟩,(R Z2755 u50 50),Z3813⟩,⟨⟨Z1128,Z5812,Z1128,Z1128⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6771 u11 11) u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3009,Z4822⟩⟩,⟨⟨⟨Z263,Z5386,Z263,Z263⟩,⟨Z1516,Z6068,Z1516,Z1516⟩,⟨(R u48 Z2363 48),(R (R (R Z7294 u11 11) u13 13) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3318⟩,⟨⟨(R Z591 u10 10),Z5520,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z6286 u11 11) u75 75),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u114 (R u113 Z2558 113) 114),(R (R Z7385 u11 11) u75 75),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3635⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5709,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1969,Z6540,Z1969,Z1969⟩,(R u55 Z2801 55),Z3849⟩,⟨⟨Z1195,Z5834,Z1195,Z1195⟩,⟨Z2189,(R (R Z6923 u11 11) u75 75),Z2189,Z2189⟩,Z3060,Z5001⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5417,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1573 32),Z6120,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7313 u11 11) u41 41) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3433⟩,⟨⟨Z671,Z5562,Z671,Z671⟩,⟨Z1839,(R Z6332 u13 13),Z1839,Z1839⟩,⟨Z2645,(R Z7546 u41 41),Z2645,Z2645⟩,Z3670⟩,⟨⟨Z1031,Z5749,Z1031,Z1031⟩,⟨Z2004,(R Z6604 u41 41),Z2004,Z2004⟩,Z2892,Z3870⟩,⟨⟨(R u96 Z1235 96),Z5871,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),Z6995,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3109,Z5164⟩⟩⟩,⟨⟨⟨⟨Z172,Z5309,Z172,Z172⟩,⟨Z1359,Z5990,Z1359,Z1359⟩,⟨(R Z2316 u41 41),Z7112,(R Z2316 u41 41),(R Z2316 u41 41)⟩,Z3176⟩,⟨⟨Z349,Z5456,Z349,Z349⟩,⟨(R u96 Z1646 96),(R (R Z6175 u10 10) u13 13),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z7340 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5608,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1892 u33 33),Z6396,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u49 Z2698 49),Z3765⟩,⟨⟨Z1096,Z5789,Z1096,Z1096⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2971 u50 50),Z4800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5363,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1432 32),(R (R Z6040 u11 11) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2342,(R (R Z7194 u10 10) u13 13),Z2342,Z2342⟩,Z3260⟩,⟨⟨Z497,Z5485,Z497,Z497⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6254 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2495 49),(R (R Z7369 u11 11) u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3560⟩,⟨⟨(R u114 Z927 114),Z5652,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1932,Z6458,Z1932,Z1932⟩,(R u114 Z2771 114),Z3825⟩,⟨⟨Z1142,Z5816,Z1142,Z1142⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z6776 u11 11) u75 75),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3023,Z4860⟩⟩,⟨⟨⟨Z275,Z5394,Z275,Z275⟩,⟨(R u32 Z1522 32),Z6080,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3331⟩,⟨⟨Z617,Z5538,Z617,Z617⟩,⟨Z1798,(R Z6294 u13 13),Z1798,Z1798⟩,⟨(R u49 Z2578 49),(R (R Z7390 u11 11) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩,⟨⟨Z989,Z5721,Z989,Z989⟩,⟨Z1974,Z6548,Z1974,Z1974⟩,(R u55 Z2807 55),Z3857⟩,⟨⟨(R Z1199 u119 119),Z5848,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2217,(R (R Z6927 u11 11) u75 75),Z2217,Z2217⟩,Z3073,Z5055⟩⟩,⟨⟨⟨Z308,Z5427,Z308,Z308⟩,⟨(R u32 Z1578 32),Z6132,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R (R Z7318 u11 11) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨(R Z697 u10 10),Z5568,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1845,(R Z6348 u13 13),Z1845,Z1845⟩,⟨(R Z2649 u50 50),Z7599,(R Z2649 u50 50),(R Z2649 u50 50)⟩,Z3708⟩,⟨⟨Z1041,Z5757,Z1041,Z1041⟩,⟨(R Z2024 u119 119),Z6624,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u49 Z2904 49),Z3876⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),Z5922,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u48 Z2255 48),(R (R Z7055 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3115,Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z5223,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5956,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u112 Z2273 112),(R (R (R Z7061 u11 11) u41 41) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3130⟩,⟨⟨Z332,Z5434,Z332,Z332⟩,⟨(R u96 Z1600 96),(R Z6144 u41 41),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7325 u11 11) u41 41) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨Z720,Z5577,Z720,Z720⟩,⟨Z1851,Z6364,Z1851,Z1851⟩,(R u114 Z2668 114),Z3735⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5766,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2029 u119 119),(R Z6648 u41 41),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z2949,Z3882⟩⟩,⟨⟨⟨Z177,Z5330,Z177,Z177⟩,⟨(R Z1408 u89 89),Z6000,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2327,(R (R (R Z7176 u10 10) u11 11) u75 75),Z2327,Z2327⟩,Z3191⟩,⟨⟨Z354,Z5468,Z354,Z354⟩,⟨(R u96 Z1651 96),(R (R Z6206 u10 10) u41 41),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R (R Z7356 u11 11) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5621,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z6412,Z1899,Z1899⟩,Z2742,Z3774⟩,⟨⟨Z1105,Z5801,Z1105,Z1105⟩,⟨(R u112 Z2070 112),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2999,Z4808⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5371,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u25 Z1484 25),Z6050,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u48 Z2350 48),(R Z7252 u10 10),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5499,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u114 Z1755 114),(R (R (R Z6268 u11 11) u41 41) u75 75),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 (R u113 Z2551 113) 114),(R (R Z7375 u11 11) u75 75),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3616⟩,⟨⟨(R Z958 u17 17),Z5684,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1948,Z6472,Z1948,Z1948⟩,(R u55 Z2789 55),Z3831⟩,⟨⟨(R u55 Z1152 55),Z5826,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2169,(R Z6904 u10 10),Z2169,Z2169⟩,(R (R Z3046 u115 115) u121 121),Z4900⟩⟩,⟨⟨⟨Z283,Z5410,Z283,Z283⟩,⟨(R u32 Z1535 32),(R (R Z6106 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7305 u11 11) u13 13) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3375⟩,⟨⟨Z658,Z5549,Z658,Z658⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6315 u13 13),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u49 Z2589 49),(R Z7413 u13 13),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3656⟩,⟨⟨Z1005,Z5729,Z1005,Z1005⟩,⟨Z1981,Z6572,Z1981,Z1981⟩,(R u55 Z2841 55),Z3862⟩,⟨⟨(R u32 Z1212 32),Z5863,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2229,Z6949,Z2229,Z2229⟩,Z3099,Z5098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u10 10),(R (R Z5966 u11 11) u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2280 112),Z7085,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z336,Z5438,Z336,Z336⟩,⟨(R u32 Z1636 32),Z6152,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R (R Z7331 u11 11) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3463⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5583,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1865,(R Z6375 u41 41),Z1865,Z1865⟩,(R u55 (R u49 Z2682 49) 55),Z3758⟩,⟨⟨Z1076,Z5780,Z1076,Z1076⟩,⟨(R u48 Z2038 48),Z6668,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2958,Z4742⟩⟩,⟨⟨⟨Z187,Z5336,Z187,Z187⟩,⟨(R (R Z1412 u75 75) u89 89),Z6012,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2333,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z2333,Z2333⟩,Z3210⟩,⟨⟨Z379,Z5476,Z379,Z379⟩,⟨(R u96 Z1656 96),(R Z6226 u10 10),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R (R Z7361 u11 11) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3517⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5629,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6426,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2749,Z3799⟩,⟨⟨Z1121,Z5807,Z1121,Z1121⟩,⟨(R u112 Z2076 112),(R (R Z6766 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005,Z4814⟩⟩,⟨⟨⟨Z247,Z5379,Z247,Z247⟩,⟨(R Z1513 u89 89),Z6063,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2360 48),(R Z7282 u10 10),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z565,Z5507,Z565,Z565⟩,⟨Z1771,(R (R Z6276 u11 11) u75 75),Z1771,Z1771⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R (R Z7380 u11 11) u41 41) u75 75),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3620⟩,⟨⟨Z967,Z5704,Z967,Z967⟩,⟨Z1957,Z6492,Z1957,Z1957⟩,(R u55 Z2795 55),Z3845⟩,⟨⟨(R u55 Z1164 55),Z5831,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2182,(R (R Z6919 u11 11) u75 75),Z2182,Z2182⟩,Z3052,Z4953⟩⟩,⟨⟨⟨Z293,Z5414,Z293,Z293⟩,⟨(R u96 Z1558 96),Z6114,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2406 48),(R (R Z7310 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3395⟩,⟨⟨(R Z667 u73 73),Z5557,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1822,(R (R Z6324 u13 13) u41 41),Z1822,Z1822⟩,⟨Z2635,Z7495,Z2635,Z2635⟩,Z3663⟩,⟨⟨Z1018,Z5744,Z1018,Z1018⟩,⟨Z1992,Z6592,Z1992,Z1992⟩,(R Z2887 u119 119),Z3866⟩,⟨⟨(R u32 Z1219 32),Z5867,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2242,Z6961,Z2242,Z2242⟩,Z3106,Z5137⟩⟩⟩,⟨⟨⟨⟨Z159,Z5283,Z159,Z159⟩,⟨(R Z1356 u89 89),Z5978,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2295,Z7097,Z2295,Z2295⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z346,Z5453,Z346,Z346⟩,⟨(R u96 Z1643 96),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z7336 u11 11) u41 41) u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3491⟩,⟨⟨Z774,Z5589,Z774,Z774⟩,⟨Z1871,Z6389,Z1871,Z1871⟩,(R u55 (R u49 Z2692 49) 55),Z3762⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5786,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2047 48),Z6688,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2967 u50 50),Z4772⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5349,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1426 32),Z6030,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R (R (R Z7186 u10 10) u11 11) u75 75),Z2339,Z2339⟩,(R u55 Z3228 55)⟩,⟨⟨Z403,Z5480,Z403,Z403⟩,⟨Z1723,(R (R Z6242 u11 11) u75 75),Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R (R Z7365 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3525⟩,⟨⟨Z920,Z5648,Z920,Z920⟩,⟨Z1927,Z6444,Z1927,Z1927⟩,(R Z2756 u50 50),Z3820⟩,⟨⟨Z1129,Z5813,Z1129,Z1129⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z6772 u11 11) u41 41) u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3018,Z4825⟩⟩,⟨⟨⟨Z267,Z5388,Z267,Z267⟩,⟨(R Z1517 u89 89),Z6072,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2364 48),(R (R (R Z7295 u11 11) u13 13) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3322⟩,⟨⟨Z605,Z5524,Z605,Z605⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z6288 u11 11) u75 75),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u114 Z2574 114),(R (R Z7386 u11 11) u75 75),(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3637⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5713,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1971,(R Z6542 u41 41),Z1971,Z1971⟩,(R u55 Z2802 55),Z3852⟩,⟨⟨(R Z1196 u119 119),Z5835,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2206,(R (R Z6924 u11 11) u75 75),Z2206,Z2206⟩,Z3061,Z5020⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5418,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1574 32),Z6122,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R (R Z7314 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5563,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1840,(R Z6338 u13 13),Z1840,Z1840⟩,⟨Z2646,Z7554,Z2646,Z2646⟩,Z3672⟩,⟨⟨Z1036,Z5750,Z1036,Z1036⟩,⟨Z2010,Z6608,Z2010,Z2010⟩,(R u49 Z2895 49),Z3871⟩,⟨⟨(R u96 Z1238 96),Z5872,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R Z7016 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3111,Z5186⟩⟩⟩,⟨⟨⟨⟨Z173,Z5311,Z173,Z173⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R (R Z2317 u13 13) u41 41),Z7131,(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,Z3180⟩,⟨⟨Z350,Z5460,Z350,Z350⟩,⟨(R u96 Z1647 96),(R Z6180 u10 10),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R (R Z7342 u11 11) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5613,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6398,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u49 Z2699 49),Z3767⟩,⟨⟨Z1099,Z5792,Z1099,Z1099⟩,⟨(R u112 Z2061 112),(R Z6714 u10 10),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2984,Z4802⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5365,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1446 96),(R Z6044 u13 13),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,(R (R Z7197 u10 10) u13 13),Z2343,Z2343⟩,(R Z3261 u119 119)⟩,⟨⟨Z498,Z5486,Z498,Z498⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6258 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2499 49),(R (R (R Z7370 u11 11) u41 41) u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3564⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5671,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1934,Z6460,Z1934,Z1934⟩,Z2774,Z3827⟩,⟨⟨Z1143,Z5819,Z1143,Z1143⟩,⟨(R Z2162 u10 10),(R (R Z6778 u11 11) u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3025,Z4867⟩⟩,⟨⟨⟨Z276,Z5395,Z276,Z276⟩,⟨(R u32 Z1523 32),Z6084,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨Z646,Z5541,Z646,Z646⟩,⟨Z1800,(R Z6296 u13 13),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R Z7391 u11 11) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3644⟩,⟨⟨Z992,Z5722,Z992,Z992⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,(R u55 Z2808 55),Z3858⟩,⟨⟨(R Z1200 u119 119),Z5849,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2218,(R (R Z6929 u11 11) u75 75),Z2218,Z2218⟩,Z3075,Z5056⟩⟩,⟨⟨⟨Z309,Z5430,Z309,Z309⟩,⟨(R u32 Z1580 32),Z6134,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R Z7319 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3451⟩,⟨⟨Z702,Z5569,Z702,Z702⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨(R Z2650 u50 50),Z7620,(R Z2650 u50 50),(R Z2650 u50 50)⟩,Z3710⟩,⟨⟨Z1042,Z5759,Z1042,Z1042⟩,⟨Z2025,Z6628,Z2025,Z2025⟩,(R u49 (R u25 Z2908 25) 49),Z3877⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),Z5930,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u48 Z2259 48),(R (R Z7056 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3117,Z5209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z5225,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5958,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u112 Z2274 112),(R (R Z7062 u11 11) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3131⟩,⟨⟨Z333,Z5435,Z333,Z333⟩,⟨(R u96 Z1601 96),Z6146,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R (R Z7326 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3458⟩,⟨⟨Z721,Z5580,Z721,Z721⟩,⟨Z1854,Z6368,Z1854,Z1854⟩,(R u114 Z2670 114),Z3739⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5767,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2030,(R Z6652 u41 41),Z2030,Z2030⟩,Z2950,Z3883⟩⟩,⟨⟨⟨Z184,Z5331,Z184,Z184⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6004 u41 41),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2328,(R (R (R Z7178 u10 10) u11 11) u75 75),Z2328,Z2328⟩,Z3193⟩,⟨⟨Z375,Z5469,Z375,Z375⟩,⟨(R u96 Z1653 96),(R Z6212 u10 10),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R (R Z7357 u11 11) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5623,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,Z6416,Z1901,Z1901⟩,Z2743,Z3793⟩,⟨⟨Z1113,Z5803,Z1113,Z1113⟩,⟨(R u112 Z2071 112),(R Z6751 u10 10),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3000,Z4809⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5372,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R u48 Z2351 48),(R Z7256 u10 10),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z508 u73 73),Z5503,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6270 u11 11) u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u114 (R u113 Z2552 113) 114),(R (R Z7376 u11 11) u75 75),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3617⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5686,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1950,Z6476,Z1950,Z1950⟩,(R u55 Z2790 55),Z3832⟩,⟨⟨Z1160,Z5827,Z1160,Z1160⟩,⟨Z2170,(R Z6916 u10 10),Z2170,Z2170⟩,(R (R Z3047 u115 115) u121 121),Z4901⟩⟩,⟨⟨⟨Z287,Z5411,Z287,Z287⟩,⟨(R u96 Z1546 96),(R (R Z6108 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7306 u11 11) u13 13) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3380⟩,⟨⟨Z664,Z5550,Z664,Z664⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6316 u13 13),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u49 Z2591 49),Z7491,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3658⟩,⟨⟨Z1009,Z5730,Z1009,Z1009⟩,⟨(R u55 Z1989 55),Z6578,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u55 Z2843 55),Z3863⟩,⟨⟨(R u32 Z1215 32),Z5864,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2237 u75 75),Z6950,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3101,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5264,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R (R Z5968 u11 11) u75 75),Z1353,Z1353⟩,⟨(R u112 Z2281 112),Z7086,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3154 u121 121)⟩,⟨⟨Z340,Z5439,Z340,Z340⟩,⟨(R u32 Z1638 32),Z6160,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2459 48),(R (R Z7333 u11 11) u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3467⟩,⟨⟨(R Z748 u13 13),Z5584,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1866,(R Z6376 u41 41),Z1866,Z1866⟩,(R u49 Z2686 49),Z3759⟩,⟨⟨Z1082,Z5783,Z1082,Z1082⟩,⟨(R u48 Z2041 48),Z6672,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2959,Z4759⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5337,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1418 32),Z6020,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2334,(R (R (R Z7182 u10 10) u11 11) u75 75),Z2334,Z2334⟩,Z3211⟩,⟨⟨Z380,Z5477,Z380,Z380⟩,⟨(R u96 Z1657 96),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R (R Z7362 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3519⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5630,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6428,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2750,Z3800⟩,⟨⟨Z1126,Z5810,Z1126,Z1126⟩,⟨Z2110,(R (R Z6769 u11 11) u75 75),Z2110,Z2110⟩,Z3006,Z4816⟩⟩,⟨⟨⟨Z261,Z5380,Z261,Z261⟩,⟨(R Z1514 u89 89),Z6064,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2361 48),(R Z7286 u10 10),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5508,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R Z1786 u33 33),(R (R Z6282 u11 11) u75 75),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R (R Z7382 u11 11) u41 41) u75 75),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3632⟩,⟨⟨Z968,Z5706,Z968,Z968⟩,⟨Z1959,Z6534,Z1959,Z1959⟩,(R u55 Z2796 55),Z3847⟩,⟨⟨(R u55 Z1167 55),Z5832,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2183,(R (R Z6920 u11 11) u75 75),Z2183,Z2183⟩,Z3054,Z4971⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5415,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1560 96),Z6116,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397⟩,⟨⟨(R Z669 u73 73),Z5559,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1828,(R Z6326 u13 13),Z1828,Z1828⟩,⟨Z2636,(R Z7524 u41 41),Z2636,Z2636⟩,Z3665⟩,⟨⟨Z1019,Z5747,Z1019,Z1019⟩,⟨(R u55 Z1993 55),Z6596,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z2890 u119 119),Z3868⟩,⟨⟨(R u32 Z1221 32),Z5869,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2243 48),Z6962,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3107,Z5149⟩⟩⟩,⟨⟨⟨⟨Z160,Z5291,Z160,Z160⟩,⟨(R Z1357 u89 89),Z5980,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2303,Z7098,Z2303,Z2303⟩,Z3158⟩,⟨⟨Z347,Z5454,Z347,Z347⟩,⟨(R u96 Z1644 96),(R (R (R Z6172 u10 10) u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R (R Z7337 u11 11) u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3493⟩,⟨⟨(R Z775 u75 75),Z5597,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1873,Z6391,Z1873,Z1873⟩,(R u55 (R u49 Z2693 49) 55),Z3763⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5787,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2048 48),Z6704,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2968 u50 50),Z4774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5360,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1430 32),Z6032,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,(R (R (R Z7187 u10 10) u11 11) u75 75),Z2340,Z2340⟩,(R u55 Z3229 55)⟩,⟨⟨Z404,Z5483,Z404,Z404⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6244 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7367 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3528⟩,⟨⟨(R u114 Z922 114),Z5649,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1930,Z6448,Z1930,Z1930⟩,(R Z2757 u50 50),Z3821⟩,⟨⟨Z1131,Z5814,Z1131,Z1131⟩,⟨Z2136,(R (R Z6773 u11 11) u75 75),Z2136,Z2136⟩,Z3020,Z4841⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5389,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1518 u89 89),(R Z6074 u41 41),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2375 112),(R (R (R Z7297 u11 11) u13 13) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨(R Z614 u75 75),Z5531,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z6290 u11 11) u75 75),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R (R Z7387 u11 11) u75 75),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,Z3639⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5714,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1972,(R Z6544 u41 41),Z1972,Z1972⟩,(R u55 Z2804 55),Z3854⟩,⟨⟨(R Z1197 u119 119),Z5836,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2210 u41 41),(R (R (R Z6925 u11 11) u41 41) u75 75),(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3066,Z5028⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5422,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1575 32),Z6124,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),(R (R Z7315 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5564,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1843,(R Z6340 u13 13),Z1843,Z1843⟩,⟨Z2647,Z7588,Z2647,Z2647⟩,Z3675⟩,⟨⟨Z1037,Z5751,Z1037,Z1037⟩,⟨Z2014,Z6612,Z2014,Z2014⟩,(R u49 Z2898 49),Z3874⟩,⟨⟨(R u96 Z1241 96),Z5882,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2253 48),(R Z7040 u10 10),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3112,Z5189⟩⟩⟩,⟨⟨⟨⟨Z174,Z5312,Z174,Z174⟩,⟨(R u25 Z1371 25),Z5994,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,Z3181⟩,⟨⟨Z351,Z5462,Z351,Z351⟩,⟨(R u96 Z1648 96),(R Z6182 u10 10),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z7353 u11 11) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5614,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6400,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u49 Z2700 49),Z3769⟩,⟨⟨Z1101,Z5793,Z1101,Z1101⟩,⟨(R u112 Z2064 112),(R (R Z6715 u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u114 Z2989 114),Z4803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5368,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1451 96),Z6045,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2344,(R (R Z7201 u10 10) u13 13),Z2344,Z2344⟩,(R Z3262 u119 119)⟩,⟨⟨Z501,Z5487,Z501,Z501⟩,⟨Z1749,(R (R Z6260 u11 11) u75 75),Z1749,Z1749⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z7371 u11 11) u75 75),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3566⟩,⟨⟨Z936,Z5679,Z936,Z936⟩,⟨Z1936,Z6462,Z1936,Z1936⟩,(R u114 Z2778 114),Z3828⟩,⟨⟨Z1145,Z5823,Z1145,Z1145⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,Z3031,Z4874⟩⟩,⟨⟨⟨Z277,Z5396,Z277,Z277⟩,⟨(R u32 Z1532 32),Z6092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨Z648,Z5543,Z648,Z648⟩,⟨Z1809,(R Z6304 u13 13),Z1809,Z1809⟩,⟨(R u55 (R u49 Z2586 49) 55),(R (R Z7395 u11 11) u75 75),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,Z3649⟩,⟨⟨Z993,Z5724,Z993,Z993⟩,⟨Z1976,Z6560,Z1976,Z1976⟩,(R u55 Z2809 55),Z3859⟩,⟨⟨(R u32 Z1206 32),Z5858,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2223,(R (R Z6930 u11 11) u75 75),Z2223,Z2223⟩,Z3077,Z5064⟩⟩,⟨⟨⟨Z310,Z5431,Z310,Z310⟩,⟨(R u32 Z1581 32),Z6136,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R (R Z7322 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨Z706,Z5571,Z706,Z706⟩,⟨Z1847,Z6352,Z1847,Z1847⟩,(R Z2651 u50 50),Z3716⟩,⟨⟨Z1044,Z5760,Z1044,Z1044⟩,⟨(R Z2026 u119 119),(R Z6632 u41 41),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u49 (R u25 Z2911 25) 49),Z3878⟩,⟨⟨(R u25 (R u9 Z1264 9) 25),Z5934,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2260 48),(R (R Z7058 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3118,Z5217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27850 ok27850)
