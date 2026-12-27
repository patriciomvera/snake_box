import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s12335 : Store4 := (node (node (node (node (node (lf 1589382) (lf 52232641470487) (lf 9371846792941266337816) (lf 135251071254566)) (node (lf 1286285) (lf 16577798375) (lf 1117012562409111610) (lf 1286285)) (node (lf 8120639513) (lf 69827377979507) (lf 141296640360460) (lf 8120639513)) (node (lf 1486246157188972619) (lf 3342661) (lf 141303753916532) (lf 1486246157188972619))) (node (node (lf 110511187370119) (lf 8120901657) (lf 9372026940224896368670) (lf 127556905664586)) (node (lf 1368103) (lf 8855486620552901755048) (lf 9371900864724097204300) (lf 1368103)) (node (lf 2105521) (lf 114852675792889672121417788) (lf 141302814277668) (lf 2105521)) (node (lf 130305886822541) (lf 3408225) (lf 7453376395475658784780) (lf 130305886822541))) (node (node (lf 43433863553039) (lf 14832853205) (lf 8855364989270316662824) (lf 43433863553039)) (node (lf 96768366002312) (lf 62129722466349) (lf 9298276022413756923988) (lf 96768366002312)) (node (lf 954875284611965122) (lf 3416479) (lf 1157562556342026308) (lf 954875284611965122)) (node (lf 5436448841) (lf 3506545) (lf 127552879132686) (lf 5436448841))) (node (node (lf 1745049) (lf 2105565) (lf 7600959373956556062766) (lf 1745049)) (node (lf 12819226767) (lf 68727597867093) (lf 9372081032898448162936) (lf 12819226767)) (node (lf 57729259986953) (lf 3490077) (lf 1157552661676752978) (lf 57729259986953)) (node (lf 119861130453186) (lf 3506559) (lf 13153894436) (lf 119861130453186)))) (node (node (node (lf 11208351879) (lf 65426780905495) (lf 9372062965723380514840) (lf 909834884653596740)) (node (lf 999903581619609742) (lf 16577781927) (lf 9371864833728054919240) (lf 999903581619609742)) (node (lf 8389107741) (lf 68727732068411) (lf 17248141326) (lf 8389107741)) (node (lf 1053962173263995074) (lf 3162443) (lf 9224011622776840503304) (lf 1053962173263995074))) (node (node (lf 1155085) (lf 14564368585) (lf 8855220874082240544808) (lf 135253487173706)) (node (lf 11745435815) (lf 1925227) (lf 9372062994310682837068) (lf 11745435815)) (node (lf 1630403) (lf 2105473) (lf 141303753916452) (lf 1630403)) (node (lf 8707854109071898083468) (lf 3162467) (lf 8560199054298754662412) (lf 8707854109071898083468))) (node (node (lf 113809185431687) (lf 6376087631) (lf 8855419032465845207080) (lf 113809185431687)) (node (lf 1425580) (lf 9298240007368016167116) (lf 9150666042126304673878) (lf 1425580)) (node (lf 179225630408775) (lf 3383707) (lf 1157554859894734918) (lf 179225630408775)) (node (lf 7583965201) (lf 3252619) (lf 294934) (lf 7583965201))) (node (node (lf 10330573028833030774806) (lf 942187) (lf 9371864819434403758126) (lf 10330573028833030774806)) (node (lf 7583703081) (lf 69827109511283) (lf 1157503178686709768) (lf 7583703081)) (node (lf 128107668906183) (lf 3309861) (lf 1157560358258262098) (lf 128107668906183)) (node (lf 12544308438262711230546) (lf 1144046259834699888) (lf 13556596772) (lf 12544308438262711230546)))) (node (node (node (lf 22541666230281) (lf 135804116164807) (lf 9372026939125384740892) (lf 111063962566726)) (node (lf 270353) (lf 66528037642281) (lf 9371900862525073948744) (lf 270353)) (node (lf 1564847) (lf 69827243696187) (lf 141301337702422) (lf 1564847)) (node (lf 42336231399437) (lf 3342667) (lf 111059801817096) (lf 42336231399437))) (node (node (lf 112710479126669) (lf 14967070931) (lf 1080956277062320168) (lf 137453047332946)) (node (lf 1384489) (lf 16846266603) (lf 9371909873022863589454) (lf 1384489)) (node (lf 46734412161093) (lf 1056881) (lf 1157533969039278148) (lf 46734412161093)) (node (lf 43435743043599) (lf 3309923) (lf 9224434963340837355532) (lf 43435743043599))) (node (node (lf 82209907356971112272592904) (lf 6375989279) (lf 9298275998224501112872) (lf 82209907356971112272592904)) (node (lf 1417261) (lf 13577380161132188794928) (lf 9372081014206750490710) (lf 1417261)) (node (lf 118210990497927) (lf 3457297) (lf 1157562556476244038) (lf 118210990497927)) (node (lf 14027432137) (lf 3506553) (lf 1126010965704917014) (lf 14027432137))) (node (node (lf 1294492) (lf 1876163) (lf 1117002666804314170) (lf 1294492)) (node (lf 11879686313) (lf 2039929) (lf 1157540562082611208) (lf 11879686313)) (node (lf 7969930299079227113608) (lf 3309863) (lf 1157562558757945448) (lf 7969930299079227113608)) (node (lf 121510330785989) (lf 8855193839290336739344) (lf 16778215460) (lf 121510330785989)))) (node (node (node (lf 84122371432583) (lf 8120901719) (lf 7379481342685233922078) (lf 127556637229126)) (node (lf 1319057) (lf 128108608430249) (lf 9298239987019668127816) (lf 1319057)) (node (lf 499745) (lf 139654890217706) (lf 2105366) (lf 499745)) (node (lf 112713566560397) (lf 3424597) (lf 1044909888126124040) (lf 112713566560397))) (node (node (lf 112161730035853) (lf 8389369947) (lf 8043681228427855724584) (lf 112161730035853)) (node (lf 57727112224777) (lf 1925323) (lf 9372081009808703979598) (lf 57727112224777)) (node (lf 178126521466949) (lf 2105585) (lf 1157554859760517188) (lf 178126521466949)) (node (lf 999913480378728590) (lf 3285391) (lf 107761669537806) (lf 999913480378728590))) (node (node (lf 7674638256168252850312) (lf 14967038159) (lf 9150485875051465343020) (lf 7674638256168252850312)) (node (lf 129754184654988) (lf 7852679251) (lf 9372063002007264231514) (lf 129754184654988)) (node (lf 8486466157489704943750) (lf 3490073) (lf 17248632906) (lf 8486466157489704943750)) (node (lf 12470512453668972429395) (lf 3416479) (lf 137447141703702) (lf 12470512453668972429395))) (node (node (lf 1286173) (lf 128658297356482) (lf 981902372551442490) (lf 1286173)) (node (lf 2023615) (lf 113643749955257345633878072) (lf 141296371925000) (lf 2023615)) (node (lf 50033081294923) (lf 3408193) (lf 1157562559026380908) (lf 50033081294923)) (node (lf 14832804037) (lf 9371900831738748370960) (lf 111061815083046) (lf 14832804037))))) (node (node (node (node (lf 9597689991) (lf 65426781003847) (lf 9371873814539030609944) (lf 137450094542886)) (node (lf 1810589) (lf 15638257863) (lf 1117024657037197370) (lf 1810589)) (node (lf 172627486801979) (lf 69827377979483) (lf 1157536164438687758) (lf 172627486801979)) (node (lf 120410416455883) (lf 3211591) (lf 1157562559697469558) (lf 120410416455883))) (node (node (lf 110512261111943) (lf 14564384981) (lf 9372062969021915398174) (lf 1044946172009840714)) (node (lf 161631296618535) (lf 9150634525732254580904) (lf 9150548943038434689100) (lf 161631296618535)) (node (lf 2105505) (lf 114852675792886373586534460) (lf 141303082745892) (lf 2105505)) (node (lf 8707854109071898132676) (lf 3473761) (lf 108861046964236) (lf 8707854109071898132676))) (node (node (lf 43433863667727) (lf 14832853197) (lf 9150512894450206359592) (lf 43433863667727)) (node (lf 127555161366694) (lf 68726792233005) (lf 9372062998708729348180) (lf 127555161366694)) (node (lf 1026932878649893058) (lf 3449251) (lf 1157536168196784198) (lf 1026932878649893058)) (node (lf 7583965261) (lf 3178869) (lf 9530408974) (lf 7583965261))) (node (node (lf 1745053) (lf 2105561) (lf 8855337970971087274030) (lf 1745053)) (node (lf 855780697969049742) (lf 13724936103172250681428) (lf 141302814277665) (lf 855780697969049742)) (node (lf 57729259970569) (lf 3359007) (lf 1157554860700041298) (lf 57729259970569)) (node (lf 1744981) (lf 1144024269602144328) (lf 909835981346619428) (lf 1744981)))) (node (node (node (lf 13355835527) (lf 119311441748167) (lf 9372080980121890029592) (lf 13154287684)) (node (lf 270367) (lf 15503777959) (lf 8855365006862502707272) (lf 270367)) (node (lf 4228341791) (lf 68727732002875) (lf 141296774578190) (lf 4228341791)) (node (lf 1053962173398212802) (lf 3195211) (lf 9126985736) (lf 1053962173398212802))) (node (node (lf 42333143965709) (lf 1794139) (lf 9150368779262130241576) (lf 137452510462026)) (node (lf 96218610196615) (lf 8255283307) (lf 9372081008709192351820) (lf 96218610196615)) (node (lf 1663171) (lf 1056895) (lf 1157554857747251238) (lf 1663171)) (node (lf 1695823) (lf 3195235) (lf 111060070252556) (lf 1695823))) (node (node (lf 96217938911367) (lf 8523604059) (lf 9150566937645734903848) (lf 96217938911367)) (node (lf 15704899756) (lf 9298240007368016167084) (lf 9372026971011221946454) (lf 15704899756)) (node (lf 179226167279687) (lf 3178765) (lf 17248600134) (lf 179226167279687)) (node (lf 14027448525) (lf 3277175) (lf 11140382742) (lf 14027448525))) (node (node (lf 10330573028833030774792) (lf 23757471850) (lf 9150666020136072118318) (lf 10330573028833030774792)) (node (lf 7583703057) (lf 1684412239321120854) (lf 1157532865501102088) (lf 7583703057)) (node (lf 128106595147913) (lf 3326245) (lf 1157554862176436328) (lf 128106595147913)) (node (lf 12544308438262711230532) (lf 1135043458626453624) (lf 14093533220) (lf 12544308438262711230532)))) (node (node (node (lf 40133852274697) (lf 9076798002144061571270) (lf 9372062967922403770396) (lf 909835984165224518)) (node (lf 1319071) (lf 62129453998121) (lf 8855401035659521736776) (lf 1319071)) (node (lf 1564831) (lf 69827243630651) (lf 127554154201110) (lf 1564831)) (node (lf 59928551661581) (lf 3490125) (lf 909801899304763400) (lf 59928551661581))) (node (node (lf 112711552966797) (lf 14698569931) (lf 1116985074618155048) (lf 137454792163436)) (node (lf 22542605918217) (lf 15906726091) (lf 9150666037728258162766) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 2105599) (lf 1157536168062566468) (lf 1459212463857270853)) (node (lf 122609439694991) (lf 3342691) (lf 9529638926) (lf 122609439694991))) (node (node (lf 82209907429036952849072140) (lf 14967070935) (lf 9372062974519473537064) (lf 82209907429036952849072140)) (node (lf 59926403915789) (lf 111225898279994892218925104) (lf 9150666044325327929434) (lf 59926403915789)) (node (lf 118211393151111) (lf 3490065) (lf 1157540566511796298) (lf 118211393151111)) (node (lf 16174948497) (lf 3187075) (lf 14093533206) (lf 16174948497))) (node (node (lf 14631026844) (lf 1925351) (lf 1144026463994478650) (lf 14631026844)) (node (lf 16174686381) (lf 66528440393833) (lf 1157552656710696968) (lf 16174686381)) (node (lf 8560262142083443769480) (lf 3326247) (lf 17248911468) (lf 8560262142083443769480)) (node (lf 14832804051) (lf 9371846788543219826704) (lf 7305793449980110340134) (lf 14832804051)))) (node (node (node (lf 92918464454791) (lf 8120901717) (lf 7600959365160463040542) (lf 129755660517446)) (node (lf 160531650773029) (lf 128108474212521) (lf 9372026963314640552008) (lf 160531650773029)) (node (lf 96718788214909369626001440) (lf 139654890217690) (lf 17247928342) (lf 96718788214909369626001440)) (node (lf 130305886871693) (lf 3359067) (lf 9224416946743304585224) (lf 130305886871693))) (node (node (lf 1171471) (lf 6241820749) (lf 9371846801737359360040) (lf 1171471)) (node (lf 128104984289447) (lf 1941613) (lf 9371909876321398472788) (lf 128104984289447)) (node (lf 117111747322053) (lf 3187075) (lf 17248583748) (lf 117111747322053)) (node (lf 999913480378695822) (lf 3375473) (lf 108861181181966) (lf 999913480378695822))) (node (node (lf 7674638256168252833928) (lf 14967038111) (lf 9371864818334892130348) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8255365235) (lf 9298276037806919712880) (lf 1433647)) (node (lf 1646665) (lf 3375389) (lf 141300801110090) (lf 1646665)) (node (lf 120410953392339) (lf 3441021) (lf 891803990382395428) (lf 120410953392339))) (node (node (lf 1279072875734892573) (lf 15906709733) (lf 1117010363385823290) (lf 1279072875734892573)) (node (lf 2023591) (lf 140754200477912) (lf 1157562552315494408) (lf 2023591)) (node (lf 12175328519692063703115) (lf 3178821) (lf 2105460) (lf 12175328519692063703115)) (node (lf 990910679573217476) (lf 9372026932528314974224) (lf 115459861659686) (lf 990910679573217476))))) (node (node (node (node (lf 11208302727) (lf 47834326425623) (lf 9371900836136794882072) (lf 108864805060676)) (node (lf 34636696838159) (lf 15638257831) (lf 1135043453861691450) (lf 34636696838159)) (node (lf 8389107771) (lf 69827377979451) (lf 1157552657113350158) (lf 8389107771)) (node (lf 981897982156300482) (lf 3293511) (lf 78074452492296) (lf 981897982156300482))) (node (node (lf 110511187435657) (lf 14564384969) (lf 9372080983420424912926) (lf 129755928952906)) (node (lf 19730333735) (lf 9150666052579047833768) (lf 9372026965513663807564) (lf 19730333735)) (node (lf 140750240481440) (lf 14093889002893577273406) (lf 2105380) (lf 140750240481440)) (node (lf 8117504253868195217548) (lf 3490145) (lf 891789699818504204) (lf 8117504253868195217548))) (node (node (lf 87420906365063) (lf 14832804045) (lf 8855401018067335692328) (lf 87420906365063)) (node (lf 1044931881915957384) (lf 13429788191944845393964) (lf 9298140915524447191126) (lf 1044931881915957384)) (node (lf 1026937276696404162) (lf 3482023) (lf 1157540566243360838) (lf 1026937276696404162)) (node (lf 7583965257) (lf 3277173) (lf 135249460641806) (lf 7583965257))) (node (node (lf 14228357272) (lf 2105553) (lf 9150485876150976970798) (lf 14228357272)) (node (lf 7583703085) (lf 1675407239156768882) (lf 141303082745889) (lf 7583703085)) (node (lf 119310502125765) (lf 3178789) (lf 17248698450) (lf 119310502125765)) (node (lf 64327135158341) (lf 1144026468625399884) (lf 13288128548) (lf 64327135158341)))) (node (node (node (lf 13356032135) (lf 122609976631495) (lf 9371846795140289593372) (lf 137452107808836)) (node (lf 270365) (lf 1908841) (lf 9150512912042392404040) (lf 270365)) (node (lf 4228243487) (lf 68727731871803) (lf 1157562552718147598) (lf 4228243487)) (node (lf 1679437) (lf 3244363) (lf 9127100424) (lf 1679437))) (node (node (lf 1207006484530167821) (lf 67626072694859) (lf 900812289283145768) (lf 14093811794)) (node (lf 127004935774343) (lf 7315742795) (lf 8043744299713359953998) (lf 127004935774343)) (node (lf 1728707) (lf 1056893) (lf 17248337958) (lf 1728707)) (node (lf 44535523139655) (lf 3228003) (lf 909804098328018956) (lf 44535523139655))) (node (node (lf 113810124955783) (lf 6376087583) (lf 9298239969427482083368) (lf 113810124955783)) (node (lf 1917100) (lf 9298240007368015970476) (lf 9298276023513268551766) (lf 1917100)) (node (lf 179226167328839) (lf 3408145) (lf 141300532674630) (lf 179226167328839)) (node (lf 14027448521) (lf 3408249) (lf 13288128534) (lf 14027448521))) (node (node (lf 118757994471560) (lf 1892581) (lf 9372080992216517935150) (lf 118757994471560)) (node (lf 11879702701) (lf 16712130775) (lf 1157533965012746248) (lf 11879702701)) (node (lf 128107132035269) (lf 3162407) (lf 17248878696) (lf 128107132035269)) (node (lf 119311307530437) (lf 1144050657881211000) (lf 15838576676) (lf 119311307530437)))) (node (node (node (lf 40134926016521) (lf 999917878962176198) (lf 7379454321087469649950) (lf 9224281872839343685702)) (node (lf 1319069) (lf 66527500509225) (lf 9150548940839411433544) (lf 1319069)) (node (lf 2089151) (lf 69827243499579) (lf 141302814277654) (lf 2089151)) (node (lf 100344827939109294114897932) (lf 3277139) (lf 115457848393736) (lf 100344827939109294114897932))) (node (node (lf 94568470151309) (lf 16846119123) (lf 7600959370658021179432) (lf 94568470151309)) (node (lf 57727112241189) (lf 1941739) (lf 9372026966613175435342) (lf 57727112241189)) (node (lf 178125984563269) (lf 2105597) (lf 1157540566109143108) (lf 178125984563269)) (node (lf 999913480378728646) (lf 3211625) (lf 9529753614) (lf 999913480378728646))) (node (node (lf 82209907429036952849072136) (lf 14967070927) (lf 9372080988917983051816) (lf 82209907429036952849072136)) (node (lf 11879686285) (lf 7986913395) (lf 9372026973210245202010) (lf 11879686285)) (node (lf 8486430125394151096454) (lf 3408153) (lf 1157552661139882058) (lf 8486430125394151096454)) (node (lf 1728595) (lf 3219847) (lf 16509747222) (lf 1728595))) (node (node (lf 1786012) (lf 1892547) (lf 1080977167783411770) (lf 1786012)) (node (lf 16174686353) (lf 66528306077785) (lf 1157554855733985288) (lf 16174686353)) (node (lf 8560262142083443753096) (lf 3359035) (lf 141303082811500) (lf 8560262142083443753096)) (node (lf 14295916741) (lf 9371864802941729341456) (lf 107763280150566) (lf 14295916741)))) (node (node (node (lf 110510650499207) (lf 5973385241) (lf 9371846796239801221150) (lf 115462277578826)) (node (lf 19596116005) (lf 9150666052579048063176) (lf 9372062992111659581512) (lf 19596116005)) (node (lf 1564849) (lf 68727732084845) (lf 141303753916438) (lf 1564849)) (node (lf 114912724033677) (lf 3318163) (lf 7305658327697637818380) (lf 114912724033677))) (node (node (lf 25840603766799) (lf 8389369941) (lf 8855355982071061905448) (lf 25840603766799)) (node (lf 128104447402121) (lf 68727060930637) (lf 9371927890719907987540) (lf 128104447402121)) (node (lf 125908377215173) (lf 3318163) (lf 141300398456900) (lf 125908377215173)) (node (lf 5436465229) (lf 3441009) (lf 111060204470286) (lf 5436465229))) (node (node (lf 679959) (lf 106390194915959185433296928) (lf 9372026947921477763116) (lf 679959)) (node (lf 11879702671) (lf 7986896979) (lf 9372063014101892137072) (lf 11879702671)) (node (lf 57729259987013) (lf 3391773) (lf 1157560357721391178) (lf 57729259987013)) (node (lf 117661972979906) (lf 3506557) (lf 945847186716147748) (lf 117661972979906))) (node (node (lf 10478164998020239958028) (lf 15638241477) (lf 1135024762163740730) (lf 10478164998020239958028)) (node (lf 16510337190) (lf 140754200363224) (lf 1157554856002420748) (lf 16510337190)) (node (lf 1486246156383649867) (lf 3195205) (lf 17248993398) (lf 1486246156383649867)) (node (lf 1761367) (lf 9372062961325334003728) (lf 127554489745446) (lf 1761367))))) (node (node (node (node (lf 13355786375) (lf 65426781003799) (lf 9372026936926361485336) (lf 111063828348996)) (node (lf 10551960982613844549646) (lf 16577781959) (lf 1144050653250650170) (lf 10551960982613844549646)) (node (lf 8389107757) (lf 68727732068443) (lf 1157554856136638478) (lf 8389107757)) (node (lf 1053955576194228418) (lf 3342663) (lf 9076437670186895654920) (lf 1053955576194228418))) (node (node (lf 900812294652559497) (lf 16711885015) (lf 7379481348182792060968) (lf 1062960570519355466)) (node (lf 19730382887) (lf 9150666052578913616040) (lf 9298276018015710412876) (lf 19730382887)) (node (lf 1614019) (lf 1153061709118423230) (lf 17247928356) (lf 1614019)) (node (lf 8707854109071898132620) (lf 3514795) (lf 9224263826554996965388) (lf 8707854109071898132620))) (node (node (lf 96216999387271) (lf 6376087639) (lf 9150548923247225389096) (lf 96216999387271)) (node (lf 127555161366664) (lf 130307497500845) (lf 9371927891819419615318) (lf 127555161366664)) (node (lf 1026937276964839618) (lf 3514795) (lf 1157552660871446598) (lf 1026937276964839618)) (node (lf 5436416017) (lf 3211639) (lf 137448483930126) (lf 5436416017))) (node (node (lf 47830836387863) (lf 9445732885817342951584) (lf 9371846805035894243374) (lf 47830836387863)) (node (lf 3288670225) (lf 2023543) (lf 1157502079175065608) (lf 3288670225)) (node (lf 128107132035271) (lf 3227941) (lf 141301337981010) (lf 128107132035271)) (node (lf 12544200349672429731908) (lf 1135039060579942512) (lf 1044946171204288548) (lf 12544200349672429731908)))) (node (node (node (lf 1122313) (lf 135804653068499) (lf 9371864809538799108124) (lf 8707773038774536716358)) (node (lf 270361) (lf 66528037642313) (lf 9371873840927309676616) (lf 270361)) (node (lf 8523341855) (lf 69827243696219) (lf 141300532297750) (lf 8523341855)) (node (lf 59928551710789) (lf 3293515) (lf 91268592222216) (lf 59928551710789))) (node (node (lf 95118293082253) (lf 12765570287955625001034) (lf 927833887450021928) (lf 135254024044626)) (node (lf 1035923583082487942) (lf 8255266891) (lf 9298122896727891165262) (lf 1035923583082487942)) (node (lf 1613893) (lf 1056889) (lf 141298385190950) (lf 1613893)) (node (lf 52232104534087) (lf 3260771) (lf 1062926485658894348) (lf 52232104534087))) (node (node (lf 9346855575561) (lf 6376054815) (lf 9372026945722454507560) (lf 9346855575561)) (node (lf 1917102) (lf 9298240007367613317292) (lf 9372062999808240975958) (lf 1917102)) (node (lf 113812943986823) (lf 3440913) (lf 1157560357452955718) (lf 113812943986823)) (node (lf 16174948559) (lf 3424633) (lf 13556596758) (lf 16174948559))) (node (node (lf 14698143901) (lf 1925349) (lf 1080973869248479290) (lf 14698143901)) (node (lf 16174686383) (lf 1144050661371723990) (lf 1157536164036034568) (lf 16174686383)) (node (lf 8560262142083443769540) (lf 3211559) (lf 141302814376040) (lf 8560262142083443769540)) (node (lf 14564368595) (lf 1144052856904466556) (lf 950308) (lf 14564368595)))) (node (node (node (lf 40134926082057) (lf 1108007568621101254) (lf 8855193846986918133790) (lf 115462009143366)) (node (lf 1319065) (lf 1621361843598065704) (lf 8855419050058031251528) (lf 1319065)) (node (lf 12819226783) (lf 1144052860663447770) (lf 141303082745878) (lf 12819226783)) (node (lf 130305886871749) (lf 3391829) (lf 127552476479496) (lf 130305886871749))) (node (node (lf 112160656195725) (lf 9224371956933029675210) (lf 7896107275837910876200) (lf 112160656195725)) (node (lf 57727112241161) (lf 2056427) (lf 9372062995410194464846) (lf 57727112241161)) (node (lf 178126521434181) (lf 2105593) (lf 1157552660737228868) (lf 178126521434181)) (node (lf 8191291231262545068174) (lf 3244397) (lf 91268994875406) (lf 8191291231262545068174))) (node (node (lf 7674638256168252850316) (lf 14967070879) (lf 7896107278036934131756) (lf 7674638256168252850316)) (node (lf 15906218125) (lf 8255348851) (lf 9298276025712291807322) (lf 15906218125)) (node (lf 8486466154191170060422) (lf 3424537) (lf 1157554860163170378) (lf 8486466154191170060422)) (node (lf 50033618231379) (lf 3391869) (lf 16778215446) (lf 50033618231379))) (node (node (lf 1786014) (lf 1925315) (lf 1117005965339246650) (lf 1786014)) (node (lf 1564839) (lf 113643749955258445145505848) (lf 17248092168) (lf 1564839)) (node (lf 1663051) (lf 3350935) (lf 1157560360003092588) (lf 1663051)) (node (lf 14564368581) (lf 9371873810140984098832) (lf 8707755006783841157158) (lf 14564368581)))) (node (node (node (lf 92919001325703) (lf 8120901705) (lf 9371864810638310735902) (lf 8707908148962381332554)) (node (lf 19596148773) (lf 9150666052579048063144) (lf 9372081006510169096264) (lf 19596148773)) (node (lf 2105535) (lf 114852675792889672658419804) (lf 141300800765988) (lf 2105535)) (node (lf 121509793800333) (lf 3375457) (lf 91268860657676) (lf 121509793800333))) (node (node (lf 43432789811215) (lf 8389369885) (lf 9371864816135868874792) (lf 43432789811215)) (node (lf 128104984289417) (lf 68727060930605) (lf 9372026969911710318676) (lf 128104984289417)) (node (lf 125908377247941) (lf 3350935) (lf 1157560357318737988) (lf 125908377247941)) (node (lf 7583965263) (lf 3457393) (lf 115458251046926) (lf 7583965263))) (node (node (lf 1286297) (lf 2105567) (lf 9372080991117006307372) (lf 1286297)) (node (lf 11745419407) (lf 8255332435) (lf 9372081028500401651824) (lf 11745419407)) (node (lf 40136939708425) (lf 3440925) (lf 1157562556744679498) (lf 40136939708425)) (node (lf 119860996235458) (lf 3383707) (lf 11140382756) (lf 119860996235458))) (node (node (lf 10478164998020239958028) (lf 15906676933) (lf 1144031961552699450) (lf 10478164998020239958028)) (node (lf 8120639529) (lf 2056315) (lf 17248124940) (lf 8120639529)) (node (lf 1486246157188956235) (lf 3293509) (lf 17249026170) (lf 1486246157188956235)) (node (lf 48934106587159) (lf 9372080975723843518480) (lf 11141021734) (lf 48934106587159))))))
set_option maxRecDepth 524288 in
private def p12335 : Prog := (q (q (ReplayFast.packedGroup 6 0x66c02b818b096e0ff40378423090e094401f810b04ba021c0d6839e8337099420d4119866e0ccc1f68339066a000c00482c30d0203c413d82ca80930ccc19b833909ba09940918121037e072408c84b707fa066c024805683cf0cdc19983ed0001041619b833307da0f1c02f80010242047c04b8333066e075c211826504be000c08284b7036e060c03941d784c6097c091811f06de000c044410586660cdc19c84dd0032000c010801f07fa127422982a7007e0a4c282402d866e0ccc046808f0826017c2044025878e078c19b833304ca048c090812704fe06840a2802d020a023c048840907fa009402d4105866e0ccc016812703c609fc0a28263020a0874204836f004200020d6c3df06c5041601683c7032e04bc093823d065204140d681e703ae09720f3c3c7024e065c01681e304fe051419b833304ca097c0f384d9063e108c12881b5096d0c7e131806f00020194010836e83cf0cdc199826504be092412684b7084606dc026c04d0001075e08c8000835b08f419b83330652098c130825f07420d041cb83d703ce0c840ea82ff046e13640eb8215099d041619b8333020a121a08cc333066e0ce426e826504be06fc0e484b707fa01240db402d878e06840cb812f031a08f419482e1043607ac1cb839906820d0c1d083db06460c7c08c8109020e0ca42a6855b0a020abc0d6817d07120cec1a5802c835b06b40d7825c878f078c1e38127083d0f1e21f8037066609941318121048e09c413d816f078e0b8429e856f02620a4421d80c30ad6031a1e3c26504c605bc19b833302420f1c24e85310a6e0a4c0b0845309d615ac061443f86720cdc19984dd05c215ea20fc27f028d103e17b82e7042d0f1e19b833304ca098c097813102de12721bcc3d5078d0b3e3418163059d046e19c83350666046c1bc84de880319d409b43f5852a113a1f2c29108750eee132826302ea0ce419b8333080e10241a98400802b005427943798582117a08dc3390666046a1bac121023e001404b4353851e1a0c29b82cf82be151a161c339066e098c1328171054e0ccc24e840908a6005c34142bf86720cdc153833309ba101c227849b052a005c279411b857a0b0c22e407f86720cdc1328263024203040b88285053900de02a808106660ce4252833509560f9400080550052122419b84a9065209940918121081e00dc046823f021201fc1ae82bf068210fc153837901d2007402c8047008a11a420f810d01fe046a15fc2650246048400d82cf0181040e19c8337050a02f414f405589120a34099833307ca0cd42558339094a0ca412f81230242047c06c845b01ca0afc08384e50cd60fd40e482d307760f040008349068e0dd41a98523001e000c02a85170112107c23980850205148e09983390666129419a84ab0242036422d82bf0cd60fd41f2800109fa148c27a804f0a0e0024060852b016610fa335c33302420f94132812300b6190402b44898266122419983e502420364000825f0246047c040803700e20114044463d802213ca2b5c00500011226099833307ca0cdc254833509560ce4252845b057e15ac1478291091210fc29480008c6f18f4135452984ca098c09080230cd5148600680c489430adc136c33506660c620fdc26b0c6e05f2099c33506720b340688333066e12a425584a504ca098c130868505c21284123826d04f609fc0fd852105e60a3c244816f0c8a14fc09985288a43148433d85368d0b0ce4199833709521a14252468780120002342c33506720b340688527048e09ec13f856f0a7a0a3c14881350cea026a167c00900b10b36167826f05990a9e153826d05491a0e27684eb02ba13ca340c1210c82031233fc26306dd19f6035835506820d7403d43d9821208fc17c8323079a0f641eb467b8cf204e2099c1330cf30e0433bc36b013d198e33180a48ceb0da41bfc39d06fd19ce011800080fb042403e4671866a0ccc11a83168cbf0dcc32f814a8cdf1594197c05d0a31091e19c8335056a0b22078c0f1018108661978219048e09720acc12902b104ee0e8813a88af115c03f441b84be06ea09dc13b02e1059609381cd04aa106c0b28267030608a40a34461827609140d2441b8482090c0a34165839a059413344198836010401f84188837106c01e84608cdb049c0a2416582ca06da22cc129029e000222bc25d06ba0f641d041ff88ae116419781fe874b0d1c1d2825c87270e9c1c9466b818a00340b9466984fa051204bc09706de098c0924667856e09e2219c0f102490dbe04b806c814709ac1b780a2865b0424196420182560ae40c541ff840207fc12e4431856e033a196c32d047e046c03f837907b20d72216c339066e10cc216828f086119961ce83848cc70d941b6465d86720cdc32e433f867e0dca330c373029a197e19f83868cb706c432d465d85260a54264465b855a1946328826a871b0f241c6436b867e0daa32cc26b075e0e561dc83948caf09ac1b7c36f07aa0eaa1b2c3d306c9195619e817e8c6f18dc1c64653803a0162328c3b103020e3e1ce838e867b0e3c135833d0761193e00580008c9b0604325c14d071718ec1c54649831e05fc09c83890c8f0f4c1bd4645866e0ccc10882ee8c8709dc320c003000118fe135814d0c7b0eac31dc3d507050eb61d6826a8c730854177463787920eb231ac3d506dd) (q (ReplayFast.packedGroup 6 0xccc131800b0012085417781068157097c08f812300f201cc044833906660fa4026818a80d301a41a0835d06660ce419a84df021208fc046807a80fb0ccc19c82650242048c00f805b07f60f5c1cb835d066a137c084823f011a0cdc26e832904c20b8410d8323057601f40f5802b025e06a402a406986660ce4046833709ba0d5405584070442040403440ab8042146a00fc3330672007c047c3e9000101060208508810b02ac071407f824200b600680c080470ce4199825f0246047c22c800b096a13a4044803f0841007e1998339066a137c00f810901d5007e1998339066a137c00f823f01d5007e19983370672137400f84070202088419480230016000c004802d051a01fc17b82e7020d01fe1998339003e101c0478029066a137c08683cc805f018c25f402d84ca098c09080c502e60afa011c333066e0ce426e801f080e0884047802906520994131826104be048c08f808908420214073810500ce132c08581b7042a12d4011802d03b607d426a81a3006e05e403f85570a06115c08d803f082200bc1fd402d803e0204032402386660cdc19c84dd003e101c0808221011e00a419a84df057600b4011800f01fe12fa086c34106ba01f407540e786660ce412f811f02460224210801f080e039c26580670209039e12f83330672007c203811f02460224210810b04ca039c20d820081ff01ac07f835482170ce41998265024604840a9800702a212d402c849b07f6004c01f84e8820b0ccc19b833909ba007c20381010442023c014833509be146c03482e106aa12fc07fc34100c60d7403e841081cf097c131823304290216199833904be047c091808908420994131824d04a2093c26a84b50996054c10a8233036d008619a83330672137c19b84dd05c2018425f401f8242047c04b802906720ccc19a84df07d20cdc26e8001003e00840eb80190006113c153808708420fec07f84e30a2a14140738085065a03ae040841081d3153428d83390666098c12f8567042a014610284ca809301ac1e883a706b1011e0ae853f040614d2016c339066e0994131802d02e2011c13d8050808f098c132802d02e2008c19c83370666048c090802507c6126c24e849101d6138c0318061081a0eec0808053087603a402483f300b60164014832d00020114023841d021a119a075c02d04c60ccc1328171004a0cdc24e8121018e021a016c339066e0ccc132826302460484093827f005a05cc0a181a100b603ac26e849d07fa005422980c509ee0cdc199801308120dd4000401585260052075c27f024e0994131802d02e6050c0cb825f036a00b4132826302e609fc09381450242048c0a181a100b604140cb8339066615b4085849b07e6024407583330672126c0df83290af6152c2ac82d105ea06bc1df834500c60e8c206823f04b9042e19c8333051e0fec085816109ed042e19c833309da004c0308406820b0ce4199848f096a0fdc14784f300260184201402d84fe0ce419b802d00a30a741538051050a03c2016c27f00460ce419b833506660994131826104be00b4261813b03ea00dc16482b1056606d411b84b709b205e42ac402d851a008c19c8333065209941318123024200b40828133034204ec02d84bf09760fe40e480eb05a60ef41a183cf0232066c080810a83370ca4131825f081d046619982630442042e1b78404820b09fc0c68246805b008c146827f04c600b409d824680ff0ce419981c3037a12d2016c1fd024e0ce419a833306520994130825f0246048425f841f032e068402d83f90122072407582d3077e0d141d1802d097a077411b82b1063100b611c8218804b0b3c341853102c214da011c025005a0b84011826304ca05c419c8333024213e429e854d02be126c082843b018e09ec03f410586720cdc0588291054e15ba011c023005a0b8401283c706660994131810502de15bc29e854d02ba0f8c000410584f6040c0c6853d020a0a040834105820614bc19c8337053a0a7c0ad80b1026a00c61bd833b06da0292011c02d05c2009419c833700620014082827b020e0a04011829c820f047c07e402380460a7a082c26504c605bc08280870add0416002806f8242030a018c031005a0b84012833304ca098c12f81230242047c0b8805900de014427c856f0a1614f40b1808707e60314055841b01121062037c2650242048c0188059004a098c01683c7058e0dbc037408786720ccc043828f07e9021e19c833307ca126a037c26304ca05c419c833700de01fc153406f84c609940b883330776014c15f835307e6012421d40538242031a024c2910c7900c601682e1004a0f1c0f18339066e0ccc13282630246048408f803b000600240b8809700ca00c402d804901e20afc153835307e610ec14884f300220eea024c26304ca05c4199812100a2031415f84f90a5e149c1a980b3087500c6090811f012e098c1328171066600a4019803100a20eec06282bf06a60fcc0e4804880a30ce419b833504f60a7413982ca8093024410d82e106720ccc080804900a2014c00980eb09350126048823d066e0ca4131825f069a0d3c1a8834106860d141cb83d706ae0e8c0f4832300d601a40ea8107002608540ff402d804a0f1c11e81e3066e0ccc0168105081208740f380650102012419b833307da0ca41328261024604840d282b30232) (ReplayFast.packedGroup 6 0x98c04540618672018407382950522122a073c339066e12cc149848c818f01ac055c2330315025e1dc83ca80a7014c145808e80a7023c144807f011e097c13182890426025c0568052812f09d413282850ada098c01b808b8ad605ca036c33700d9018619c833700c101e6217829108ed013e19b804e80d701ac2a5406d80da01e4215828f084d013e045844b051e10e201bc337009e00da047c02b007609cc046c121023e021607180ce80fb097c132803b037615fc2a5855900fa06c4046407d810a152a027c33700fa1974027406b8362156201bc07d092a0a4421b402b8a1200ac1398018805700ac1438106805709cc19a8333063215fc2848107050215b4296808f01b6029c1b98377076600dc035802a811f09cc067408d866a0ccc25784b1060612b2024c33506660124017847f060611f2024c3350666012423c408b86720cdc24b84d3052a1122036c339066e01b201bc275066e1a0401b842d00b60a4c1488470810f15f4104851880ff01fc043854e80ff021403f40878a8a081c287408584060824288407d867201f202dc05b06720cdc01e8305085a120c14a846e807b0ce419b8335007901fe2b482050a3901f6222865d0925016e19b83330022021c02d8293093901ee02e856080f30a44149846480db11ac214829508c501ae1858313001d01a61d7826a80cf195c05240618882110c147843480b70cdc199808708a5015605a852480a709d400040518cc2029a027c28f088d01262628305098d01061d9826a807f0eac135403d89b6113414a8498806f09d413282630c8205ca017c315061a003a015c26b00470c44184800e803b04b403b81e104b6022200bc1d10486099a009c13103820652007c00f00260cd419983ef0002005c007833506660ce419b826504c60484005800902e2127c01280c1054d004e0018012802f0cd419983ef002e000200dc65f0149005e00780030012005c13e8339066e048408f80fd0502030414f4017866a0ccc19b84e107de004413282630036005c1478291093e11543398172802f006c19a833307de000400783350666048c13282630242000c00484f302e60314036849f08aa005c205401b801e0cd419983ef0c9d006606f80ce802b0a1c3224013866a0ccc009400f866a0ccc007801387de0002007c33506660cdc27080110246099412f811f003a127c1478013001e001c0448425002a141428a801b081600641ff803f037612e200dc08b066a0ccc19b84e1043e0044147832904c6097c080806709a2085c173804905ed005619a833304be047c0098005000e0994090801b07fe06ec071802a80270cd4199801d093e048c132826304be048408f805907fe0054006806d0112102c212801309d200f4071846c802b0054199833504ca0484091805907fe007419c833704be047c15381bb010a00aa00ac333066a0994090812300b200541ff401d803a008a015c335066612e4020846c80470cd419984b900460ffc091825f023e0224212803f0a11008e09182650242194a00ec26504be053c0dd401b86720cdc09182650242016400e801b054d008619b833305020bba00ac011066a0ccc13282630242031c0b98455002a127a00fc339066e0a0c14f40118022008400f812306660ce4132825f0242047c0118003000e015c28580e901120fec210803f096a06dc119807680470ccc19c808e8023008400f850106660ce413281210246007c02d83fb004213e4027850b06660ce413281210246007c02d83fb004213e433f84070022113c1f4800100120302010c33306720084208833509be0cdc26e82e1005d008600f833506660ce413281230242047c011805b012e0fec2038021006e00ac27380130022126c2278051059a046c27e40518242014c14d824701b10086199833706721374090811f0046025c203810104420994091801f00b60fec010833509be042411f805105c212fc230849b00260152028c265003e008413081a705760ccc19b833909ba048408f8023012e101c08082210246016c1fd833509be0ca427c83d900220a34029844e80470cd4199833909be042411f833709ba003c02884bf00c2101c110802280ab023433e405186660cdc19c84dd04360cd426f82e10042042411f808d003e0ca4132826100f60d7c1b08343068e0e641ee81eb064604bc0d2803703261402011c08d020219f2010c02306720ccc03c84d5046601a419c833307d2098c12f8123023e000400180070112085421084cb00ce101c01080e880470ce41998051004612fa028c333066e0ce426e8121023e025c203810104420994091801f00b60fec19a84df021208fc046832904c60b8403e807b06820d7c1aa83cd068601ac17c839900260a340f5849b025e05d2011c3330672048408f8069012e101c1328123003e016c1fd807909aa08cc1f4826304be000402880230022113c294807f0532085407384cb00ce1082011c333067209940908123003e016c1fd826309ce008c015813b00a9014619983390242047c04b840704ca048c00f805b07f6098c12f849b057e004c03f84f1042a0144276407986660ce41f4825f0246047c03c8249049a12d4210804d011101e6115807900e605dc19a83330672137c084823f011a0fa403d835b06920e6c11781d5015609cc00080e784be047c0918089066e))) (q (q (ReplayFast.packedGroup 6 0xcd419c83e7024200bc062800d000100be00c833506720f9c015826504be0612011c0fb0185003e098815b05260a3c0078337066600bc0118301090d00be00c82af005600bc2be80e500ce14b2081c33f01490396006808703fa0432017c01905fe098412f8015046e006400a83370666159411681b509b1004e00f8572801f04c4147815b003e0cdc19a826504c2003c00982c1094e068c33681e3055e00bc0d6803701d60b8c2bd402f85fe00ac19b833506660bbc0de84d7005e1212009c337066a0a3c1f58131055e056c00f802b066607040098577002a152413c82ef02ba05840fe853909ea031c321818d0276141a009c15b051e04c40d38029001e039419b8335055e071400f826504c20b6c034810502060f0400984a7034619b40f181c280270e4c00f801303870b8c2ba41a7803e0cdc19a826504c2069c27e84a70322031c29c400f803e003c2b941c185fe007c19b833504c2097c2b18237045a135a007c337066a0abc17f801f00560ccc13282610382129c16281a3020219b41d6800f035a135c0de82ee838306340c780c70a7504c6147829305fe056c146801f00560cdc19a826504c2155c15581c3031614cc0d1816309de001c04381c1094e0b0409884c1037a135c007804106d6026c28f41c1803e07042ab41c3803e155c0e081c3003e155c155828f02b601a4081866d03c60b8c2ad41c385ae156a0e0c31d0ab505fe003817e837f056c19b8335007a0a4c1478450837b098412f81db046d06ee0dc8084836f0bcc2ad401f803e006409480e3000106d619b833509ae0c1424041ad85ae06b20d7c2b504f106b616d8580834b04ac000419b8cf204d2071c121023e002c00680e2832b066c2be40d785b207940ec401f803e0acc067401f803204a40158339066a0994130825f056a09e413d827f01ae069416680d109fe156429d85250ada064400f809b06d20dfc09a815b02c613dc0c2c0070329035e15a80d70195007e00c80b1030a007a0d0c00b02fd066e00a866e832b021432081b8803f007c2b6418b8aaa150c0ae8532831315442a0815d0ae1003e183830f001d06160158184830f0c5c2bf4185816a02e4058852d09ee001405740b789ee15b405b852c830300340bfc129000105f615980c0803f09ec00f417984e200020bac5150a2604920b8c1e3011505360c7814c82df03b4092415785e60a5a0aac2f305c9042e1d680e9071a19940854149836205f2085c1b1021605220a7c3ad01d20e341bf814d82fe08ac03e814783c604e20a2c05d0b65050e02e85ca828318dc0a5413d831e07ea04cc27d0132031c111824504cd04ee0d8864b02f904ce0cf808c825f044c044411b80ba172208cc0b10135043601f837905d5042e0be815b031a031a084c1b10299004e11d8012820f0cac192410586620b42081c3b9078904061e483b681ff0f541da40eb87a60f0a074c3b104d5039e09380008133049c334405981320162063c1270285015e04c8056818304ac0c3408981260222054c127028102360938146811704b40ee40878252055a042c12902a901f609681de80f304ac0c5406f82560612035c12b0311012619b82fc804b0cdc17d402186660c9a00dc2af040608b432640198a96012407d8337009200ac012802103fa0ce400c826f053a0a7c0ad80b1003614b200cc019005600940968121023e09e413e808b0c820212024c019009204b4091826304be047c10b808903ba018c0384049820e002400c8033825a000200cc4a104be00ac19b833304c618e400c82b900910066047802500d6097c13280190376048c090811f00de04ac0c380cd00f20364019808900e101e60158339066e0994131827b032e0a74081817080df098412f823704c6084c2be807d0a1101ae04680198032041a024c26104be08dc1318213009215fa01bc3a904d500962a58037004a03ec296403b867a0604115803b00ab04b40f04037806e12842bf403b83fa18fa01bc0250a5a0154096826504be00dc15c80ab019e037c0dd403780aa15f416d80250a5a04b4131825f0ab2085c0f081dd04561a1c2848087006e0ad432d8572806f15b4012852d005609e4067803b015200da02dc38b0301012603f804880ab098c12f82130ada15f403f805505e615ea02ac337066a0ccc26684cf060a11ea012c02500aa09bc136857e80a319c42bf40258a96016c02a827104de028401583370666048408f80ad05de07f406680cf01b6038c02880a703560dc40c3839d058e0e1406c814b03321904012405b8a96015419b8333005602b417781fd00d609bc05080cf01b601bc053856d06e20dcc1ce8377070a0ecc0a5826b02b6008c02d8293085901ae157855880ab02b401583370666098c12f82ef042a04b413c82b70afe00ac0568263066e0ccc177825f042a04b413c81fd0572099412f81b50552152c2b6807900d61424320856d0a9613dc02a8161003501e619c8337029a0e0c1c283d5073a0eac1b8826b014a008c058807908e902b60508106811f00ac19b833304c6097c31c405180560cdc19982ef03fa0142045c02b06720cdc1328263024203040b882a480a708240a6403b84ca098c09e816e805700ac13a808f015a0002015c08f050a15b4047808b005600ec139827500a6023c145825f04ca06ec063806081170a2c142827504ca) (ReplayFast.packedGroup 6 0x41e09081070b1d048605980b50b2d047e13e8100823307c400940ad82ba0464056411584660452086c2af03620432036c09b00a201b400140cb80aa022c11581e3019503a608f80e8807706c401d411f8cca0dfc0a5811983fa05c409b41178326034c0cd40438466015413782330085045602a8043808601f2087c2690275043616f822d0ca1041e2fe80b90bbd0416200809e820307d400b4085846a01aa030c28b00c2021412a8012809f05b4063401f84fa031c0ce801e802f022c027801681db013c07640e7809e039a021c04f008500ae027802a800f013c0034047809e011a001c04f0005007e027801e8033013c00c4015809e0052009c04f0025003e027800e81eb09ec0d740ef855a0372076c1f703f2004a03fc05500fa088c12c821680af074c02b406b80fa018c03a4007800e01fc218404380d6010a075c11300e1036606c82b5019d015e07a805681cf0444077800e805709cc01540438446010a00bc66d011a005c03e407b856601ea072c08100e1038e175815b05e20a8a070c2b50572183a06ec625055e18ca06bc5d7055e173a065c2ad0c91016e0d8805b021103160698676818702cc331809c818309bc032407f8222000a03cc15f0295010e03c807f008502de08b8088805f082c0b4802e815f057c09b406b84820914035402b805601aa056c15d029500ae015807881570ab40a6408f855a04f203dc19700f50026004808e81470ae4035406185160182017c28b005d00f6113803c81370ae4067400b8256002a04cc209029502561088054812703b406c409182ba0502047c0df015d021e15c80c0810b021c0e6815880ff01ac0e58078808f038406e800e8057072c0158055008e01f203dc02d04aa01aa039c2290446021a010c115004101b615c80658222033a00bc253002d0136006804c80c300340ac4017844a005a02cc11304b60222028c2b90199013e049809500e101361458084808f088c021c259002500f61768024805b065c0be402b8486091403e402383e60dbc0324003800605ba00fc0030131005e00180168033000c0b24015800610ca009c00304cd003e0928003800604ac007802b00170ae413c4007856e0332001c0190252000400c8003001a14b2001c00f00560ce419b8003053a00640a8811f0142001a001c0190142047c0018151000f004c07e40038242047c0568015000601ec0ba4003814202b40098153001e000c0118121000e0314005825f023e0224071806d016e14240218414803b0b6c074401380560cdc19982ee801f004c007829b0a5205e2009c01d0ab20074007826f0056099412f8019005a02140dc80130196036c06f800f003e02c4137857b0a5a01340514013807a003c00c802d005602140d5801304fa007c058826f066a0ccc068857b0a4a14ec04d818f06d20d9c1c7810102f60b14115831d030d00f60278525001e0484061804701a2003c00e826f0032035c01e80ca808f007c01b83650232003a00fc01f055a15ca01cc0810071003e00781950031003e00f857304de0cd4199857b008e007c00e8559001e013c2b982ad0ada00dc07581550af5011e18e8046809f09bc2bd804d85b20b5c0288564801f15ec02682d905aa003c00c404d84fa14ec19c8337054e056c00e8559003e15cc0c7813506fe0ab40744047863215fa016c121000e00b200ec32f0aca09bc00e823300d500760238271030601f400e804d04ca098400f813f03520204039401d808e060c091811f0039011e1378271015500460cc80c0801f15f400a85648007003c19a8333009e0164008801f06720cdc19a826304be023c109807f099213342b98559057a097c02c8263011e084c008801f066e099413080030346128c023854a80070164047802b024e09e4154854b02c201fc001400f801e15fa02cc00f021a15fa017c00d010d008e14680d700c1004600c8129001e0044005802301ce0242011c01f0056199c2bc4011804600bc1468121018606fc11c8019051e0044125800f02b600ac132825f00b2001c0dd4091805e0a3409080c3052a0a3c00f833904ca09840d1813108790166147821f052a0ce41948265024201641f88091038e0e941f083390022097c08f8089082e043c083403d84ca097c06f81b8805f060400c40038276142400184f680470a3c008802f05d215f4011802f04d20a34007815b00560cdc19982ef03fa00f407281890aa2058427d80c7031a04ec28680038006039a072c33300460cd4047804f846a0c6a01ec02b06660cdc177815b0abe062c336803d011d008e094802f051a0a3c14a801105d2003c0ad826104be04840728015021a08dc011804e81cb00ac3338582805f003c00f802b005e03942bc40d78056048406b402f801e04140ad802f031a031c098c00f02620064086c129021904c62af818f0a8104360158666820b00ac156855f01cb00640948666805f195401740d7810a001c290402f801e157c0ad801f04ca098401781a30cda156c0f1802b066e0ccc179855d05de07f401e85530cb2076201ec3350666076c18d402f82b60a340158069018e0e540c5853302c613bc003808703fa00bc2a98015036e1572017c0d70ab5003e007801100260aac017830306020c7401e86550ab500f60ad818d018e004c017831d0a7a063c2ad402f801e0a340ad803d0032)) (q (ReplayFast.packedGroup 6 0x27c068806101b2013402d40118022001c16b862a8023002400580150c4600c40088608803b004400440158012030c2c98003056a189c05f8009014204b400880010c8218242d680c10066013c08b80a900be056c010400b80da00342f180070c2a184c16b8003000203842d0803706ca034c04f40098012050c2fd801f00da17e4006800b0be60754000859d0006005415a808b0bed005e02980f5021d002e2ff800b0c020034022801d000e180c16b803b01fe00fc2c7805100d617d408f85fc8017003400e80070c060b5c01b8365004e167c01f858f00a217d400b800a804f001c30182d700da17e402c801f0be9007603685f90b6e007404286028043009c0414015804200342ed400b8016041c04e40018002020403a801501ca095c04d81a5009602da01ac17700020056040800700ea039412b8237048600e406a812080030204075812d000200d400a405b819202fc07382a0806b029401a402b805603a202cc02b01d90156015806680a700ac0a440418056010201bc02b006d01460158062807f00fc320404f80ea022403840458026176a021c02b015900fe13b8002807700ac01f4005800a170c01d80850b8d00ee2db802b05ae00dc020833f06ca00b600d809f01a2029c06d80c880570aa400140258b620b5c2d7401d85ae0072011c2d70c150046003801f002100662d382d70b490046011802d0032014405f80108033008c0168051033202fc00c40118332010c008402380f2008c0158025008a049c320817f0c2e02fc01d4045803600ac01280bb0b2900ae015806502fe049c320805d0b6604342e6402b80ca02bc15780bb0035008e011802a807718b430e8631012a16fa015c62d05ae18c2011c2d905be01742ec4017801a005a010c5dd00130024002401b803600aa00ec2af0075006e006800b80261792002c01b0016001400685e48017004c002c0fb001616cc00d800b0046021400285b900ee1714010800d0412171c00e82db0cca01a4031809100a6025c2c28087050a02f405f804e800b003408a82330552015403e81fd03c601fc002806f031a16e409c837d06fe18ec2dd814b02be162400e80a28047007c00d400b803601dc022800b0b9e008c0fe8058808b03ec03b801b00b6011403980590c5101ce0fe802280b701dc00d820900e6016600182a900b2016a039c08d008a01cc030862480e701dc00d8085057601ec10480bf009a000c31582db003a023c01f80910cca16441bc80730c41023600d8045003e181a03bc08d0132006c0068003056a186c04580150b450166115805500b201da046c01b0006003404686048133006c0068611008b002c00dc01b0b7e011400d80aa808b011400d85d2808b011400d806d013219940038025003a18c2022c01b0302185a00dc14501f6011402e80b300da001c00d40b380ba06042e640ab81f618ba051c0050b0d026610481090c39025616b810a80a30ae4028401b81ae025400d85ce812b02d42e8408984ae0222049c0db01a20322010c0210b79005e13e801680d70584035408f8552018a046c26f0201022e06280aa80e702f4027406b8172055a012c0250c39019602e85d6809f08240718098808b01742ea4005800a0692009c02b010a004a00ac06b01ca08c40974013802616d400a81b10be201142f08003056a17bc2f682d7011d004e022802b025a19042f0858d0be201b40098064808b00ac00fc0bf0201005603685e88013037c00180c904e603dc00a8008802f005c0f6801f00aa08c4039819d009d007e1078045003d0146067809300a1020e14082a080cb17bc16b806382be03a2022c16d01b9010e0d9808c8057046c2f54025855e18c2006c1a10019004e02285e8801b01b40068013004a18a2006c00d05ce00ca005c0430056002a030c2b50005004e0128012809b09cc0014013802601260508032808b0abc2f84021855e171a009c00d010a004c019828704220254118808b03de00840244033806603f408980e48067030407e4013851a004a00cc019018d00be14080ee8027004c00685fc80070194001400d801a00ca009c013004b0844011c055011608c4031812f00e1004e009802500aa08c40978022804b0164011c0fd00e20204060401381ee0184106802f019a05dc009804d0372073c01280a3054d004e030820d005e059c0b580130106008a01ac0e5008a00d2057c05d0b1501e6081861c80af015c332837f015e01e202bc0b300ad02d605a82dd0c6d040e02e85ce815f07f40b880ae81970ab406540f583fa0e240458647028d032e0c7813b03fa032a052c0d5001d015e1b880a4804f015c01340ef825a03d2076c191029d02ee05980668147003c05d80fc810f170431081b10c31012602482ee8033021c00c80a281bb088c08c407380260374039827d02e501ce0f8807281bb07c409940d98c3e179c06985a881570e4405540618516022c0308054819b0a2404a821100c2022a015c23300550306088811d01b2032205ac203021101ee03d80dd055618aa056c657014d01860068060806302d40818031070e02b200dc1b1003502fe13780c1000502ae1c080aa815302fc0074073833e02a2030c24100e60034030407b82ee03ba008c2b90021000e0678003019900b613f8197005a01ec046c08d018e07340764035810200d2090c113001d) (ReplayFast.packedGroup 3 0x6c0018005000e002400082d70c5900260008630800b0b7c0038064800700dc1b28003001100060048001006e0d9401d86350059000e04f809300850006000801d000e1834000801d0045000600280010036001c00680350006006415a808b0c350016004801b000e04b401880570016003c320800500c20042007c59905ae166a005c00b025a00bc0088005008e1904140801b0012028405f80f90192003c06880f101e60a8414f815b007a05c408240118002001c0658017032200d4012400b80920022000c06d0016004c000801d0c0d000600880010b5500460058009002200ac0ad8055016201041b580310052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12335 : (runProg 5 (evenMask 217) (s12335,get4 s12335 0) p12335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h74 h75 h77 h85 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u85 (R u77 (R u65 Z237 65) 77) 85)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u90 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93) u121 121)
  have u91 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93) u121 121)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u90 (R u89 (R u74 Z1336 74) 89) 90)
  have u94 := (R u90 (R u89 (R u74 Z1339 74) 89) 90)
  have u82 := (R u90 (R u89 (R u74 Z1341 74) 89) 90)
  have u122 := (R u90 (R u89 (R u74 Z1343 74) 89) 90)
  have u27 := (R u91 Z1360 91)
  have good : Claims4 f s12335 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z2202,Z5020,(R (R Z7628 u55 55) u119 119)⟩,⟨(R u77 (R u74 Z702 74) 77),(R u113 Z2603 113),(R Z5744 u93 93),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u32 Z1432 32),Z3106,(R Z6092 u122 122),(R u32 Z1432 32)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3641,(R Z6704 u122 122),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z176,(R u48 Z2261 48),Z5309,(R (R Z7804 u55 55) u119 119)⟩,⟨Z936,Z2677,Z5801,Z936⟩,⟨(R u96 Z1656 96),Z3182,(R Z6380 u82 82),(R u96 Z1656 96)⟩,⟨Z1969,Z3759,Z7001,Z1969⟩⟩,⟨⟨Z310,(R u112 Z2375 112),Z5393,Z310⟩,⟨(R (R Z1036 u82 82) u92 92),Z2750,Z5850,(R (R Z1036 u82 82) u92 92)⟩,⟨(R Z1760 u66 66),Z3331,Z6568,(R Z1760 u66 66)⟩,⟨(R u48 Z2041 48),Z3831,(R (R Z7159 u55 55) u119 119),(R u48 Z2041 48)⟩⟩,⟨⟨(R u90 (R u74 Z501 74) 90),(R u112 Z2479 112),Z5543,(R u90 (R u74 Z501 74) 90)⟩,⟨(R u85 Z1188 85),Z2958,Z5872,(R u85 Z1188 85)⟩,⟨Z1828,Z3456,Z6632,Z1828⟩,⟨(R (R Z2135 u73 73) u121 121),Z3885,(R (R (R Z7527 u55 55) u82 82) u119 119),(R (R Z2135 u73 73) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2209,Z5055,(R Z7745 u122 122)⟩,⟨(R Z775 u75 75),(R u113 Z2616 113),Z5760,(R Z775 u75 75)⟩,⟨(R u32 Z1535 32),Z3112,(R (R Z6156 u55 55) u119 119),(R u32 Z1535 32)⟩,⟨(R Z1922 u69 69),Z3661,Z6747,(R Z1922 u69 69)⟩⟩,⟨⟨Z247,(R u112 Z2279 112),Z5336,(R (R Z7813 u55 55) u119 119)⟩,⟨(R u91 Z967 91),Z2681,Z5815,(R u91 Z967 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3264,(R Z6396 u82 82),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z1976,Z3765,Z7010,Z1976⟩⟩,⟨⟨Z333,(R u48 Z2403 48),Z5408,Z333⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u93 93),Z2781,Z5857,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u93 93)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3341,Z6584,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2050 48),Z3854,(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R u48 Z2050 48)⟩⟩,⟨⟨(R Z588 u10 10),(R u49 Z2499 49),Z5558,(R Z588 u10 10)⟩,⟨(R u32 Z1219 32),Z3000,Z5960,(R u32 Z1219 32)⟩,⟨Z1852,Z3495,Z6648,Z1852⟩,⟨(R Z2159 u10 10),Z4720,(R (R (R Z7542 u55 55) u82 82) u119 119),(R Z2159 u10 10)⟩⟩⟩,⟨⟨⟨Z158,Z2229,Z5189,(R (R Z7772 u55 55) u119 119)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2646,Z5773,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 (R u91 Z1603 91) 96),Z3118,(R Z6268 u75 75),(R u96 (R u91 Z1603 91) 96)⟩,⟨Z1931,Z3670,(R (R Z6859 u55 55) u119 119),Z1931⟩⟩,⟨⟨Z288,(R u77 Z2334 77),(R Z5369 u93 93),(R (R Z7829 u55 55) u119 119)⟩,⟨Z989,(R u113 Z2712 113),Z5827,Z989⟩,⟨Z1723,(R u48 (R u32 Z3284 32) 48),Z6536,Z1723⟩,⟨Z1990,Z3773,Z7030,Z1990⟩⟩,⟨⟨Z375,(R u48 Z2410 48),Z5415,Z375⟩,⟨Z1095,(R Z2864 u55 55),Z5862,Z1095⟩,⟨Z1800,Z3395,Z6600,Z1800⟩,⟨(R u112 Z2067 112),Z3863,(R Z7376 u75 75),(R u112 Z2067 112)⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R u113 Z2509 113),(R Z5714 u93 93),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93)⟩,⟨(R u96 Z1238 96),Z3052,Z6004,(R u96 Z1238 96)⟩,⟨Z1866,Z3505,Z6672,Z1866⟩,⟨Z2167,Z4795,(R (R (R Z7563 u55 55) u82 82) u119 119),Z2167⟩⟩⟩,⟨⟨⟨Z172,(R u48 Z2248 48),Z5225,(R (R Z7783 u55 55) u119 119)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2664,Z5784,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),(R (R Z3153 u93 93) u121 121),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u32 Z1634 32)⟩,⟨Z1957,Z3710,(R Z6871 u122 122),Z1957⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u48 Z2351 48),Z5377,(R (R Z298 u66 66) u69 69)⟩,⟨Z1005,(R u113 (R u85 Z2726 85) 113),Z5837,Z1005⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),Z6552,(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2027 u119 119),Z3823,(R (R Z7133 u55 55) u119 119),(R Z2027 u119 119)⟩⟩,⟨⟨Z404,(R u112 Z2432 112),Z5470,Z404⟩,⟨(R (R Z1147 u82 82) u94 94),(R u49 Z2901 49),Z5867,(R (R Z1147 u82 82) u94 94)⟩,⟨Z1817,Z3437,(R (R Z6616 u55 55) u119 119),Z1817⟩,⟨(R Z2104 u33 33),Z3875,(R (R Z7396 u75 75) u122 122),(R Z2104 u33 33)⟩⟩,⟨⟨Z671,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z5738 u93 93),Z671⟩,⟨(R u91 (R u89 Z1399 89) 91),Z3078,(R Z6020 u122 122),(R u91 (R u89 Z1399 89) 91)⟩,⟨Z1873,Z3615,Z6688,Z1873⟩,⟨(R u74 Z2180 74),Z4888,(R (R Z7608 u55 55) u119 119),(R u74 Z2180 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z2203,Z5035,(R (R Z7629 u55 55) u119 119)⟩,⟨(R u77 (R u74 Z704 74) 77),(R u113 Z2604 113),(R Z5747 u93 93),(R u77 (R u74 Z704 74) 77)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z3108,Z6140,(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨Z1899,Z3644,Z6712,Z1899⟩⟩,⟨⟨Z177,(R u112 Z2269 112),Z5311,(R Z7805 u122 122)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2678,Z5804,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z3184,(R Z6384 u82 82),(R u96 Z1657 96)⟩,⟨Z1971,Z3761,(R (R Z7005 u55 55) u119 119),Z1971⟩⟩,⟨⟨Z320,(R u112 Z2376 112),Z5394,Z320⟩,⟨(R (R Z1037 u82 82) u92 92),Z2754,Z5851,(R (R Z1037 u82 82) u92 92)⟩,⟨(R Z1761 u66 66),Z3333,Z6572,(R Z1761 u66 66)⟩,⟨(R u48 Z2044 48),Z3842,(R (R (R Z7167 u55 55) u119 119) u122 122),(R u48 Z2044 48)⟩⟩,⟨⟨(R u90 (R u74 Z504 74) 90),(R u112 Z2482 112),Z5547,(R u90 (R u74 Z504 74) 90)⟩,⟨(R Z1199 u119 119),(R Z2967 u50 50),Z5930,(R Z1199 u119 119)⟩,⟨Z1834,Z3460,Z6636,Z1834⟩,⟨Z2136,Z4588,(R Z7531 u82 82),Z2136⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2217,Z5056,(R (R (R Z7763 u55 55) u119 119) u122 122)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u113 Z2617 113),Z5764,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),Z3114,(R Z6160 u122 122),(R u32 Z1575 32)⟩,⟨(R Z1923 u69 69),Z3663,(R (R (R Z6775 u55 55) u75 75) u119 119),(R Z1923 u69 69)⟩⟩,⟨⟨Z262,Z2295,Z5337,(R (R Z7814 u55 55) u119 119)⟩,⟨Z968,(R u49 Z2686 49),Z5816,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u48 (R u32 Z3274 32) 48),Z6432,(R u113 (R u65 Z1704 65) 113)⟩,⟨Z1977,Z3767,(R (R Z7012 u55 55) u119 119),Z1977⟩⟩,⟨⟨Z343,(R u48 Z2404 48),Z5409,Z343⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z2782,Z5859,(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3372,(R (R Z6588 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2058 112),Z3855,(R (R (R Z7328 u55 55) u75 75) u119 119),(R u112 Z2058 112)⟩⟩,⟨⟨(R Z591 u10 10),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5581,(R Z591 u10 10)⟩,⟨(R u32 Z1221 32),(R (R Z3023 u27 27) u51 51),Z5992,(R u32 Z1221 32)⟩,⟨Z1854,Z3496,Z6656,Z1854⟩,⟨(R Z2162 u10 10),Z4724,(R (R (R Z7548 u55 55) u82 82) u119 119),(R Z2162 u10 10)⟩⟩⟩,⟨⟨⟨Z159,Z2236,Z5191,(R Z7773 u122 122)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2647,Z5775,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 (R u91 Z1604 91) 96),Z3120,(R Z6270 u75 75),(R u96 (R u91 Z1604 91) 96)⟩,⟨Z1943,Z3677,(R Z6860 u122 122),Z1943⟩⟩,⟨⟨Z293,(R u77 Z2339 77),(R Z5370 u93 93),(R (R Z7845 u55 55) u119 119)⟩,⟨Z992,(R u113 Z2713 113),Z5832,Z992⟩,⟨(R (R Z1733 u33 33) u50 50),(R u112 (R u96 Z3300 96) 112),Z6540,(R (R Z1733 u33 33) u50 50)⟩,⟨Z2018,Z3774,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2018⟩⟩,⟨⟨Z377,(R u112 Z2428 112),Z5416,Z377⟩,⟨Z1114,Z2866,Z5863,Z1114⟩,⟨Z1809,Z3397,Z6604,Z1809⟩,⟨(R u112 Z2076 112),Z3866,(R (R (R Z7379 u55 55) u75 75) u119 119),(R u112 Z2076 112)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u113 Z2511 113),(R Z5724 u93 93),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1242 96),Z3054,Z6008,(R u96 Z1242 96)⟩,⟨Z1869,Z3506,(R (R Z6676 u55 55) u119 119),Z1869⟩,⟨(R u74 Z2169 74),Z4867,Z7588,(R u74 Z2169 74)⟩⟩⟩,⟨⟨⟨Z173,(R u48 Z2254 48),Z5269,(R (R Z7787 u55 55) u119 119)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2670,Z5785,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R (R Z3154 u93 93) u121 121),(R (R Z6284 u75 75) u122 122),(R u32 Z1642 32)⟩,⟨Z1960,Z3733,Z6873,Z1960⟩⟩,⟨⟨Z300,(R u48 Z2359 48),Z5381,Z300⟩,⟨Z1022,Z2734,Z5842,Z1022⟩,⟨Z1749,Z3318,(R (R Z6556 u55 55) u119 119),Z1749⟩,⟨(R Z2028 u119 119),Z3826,(R (R Z7141 u55 55) u119 119),(R Z2028 u119 119)⟩⟩,⟨⟨Z405,(R u112 Z2434 112),Z5480,Z405⟩,⟨Z1148,(R u49 Z2904 49),Z5869,Z1148⟩,⟨Z1818,Z3451,(R Z6620 u122 122),Z1818⟩,⟨Z2110,Z3876,(R Z7492 u82 82),Z2110⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R u113 Z2549 113),(R Z5740 u93 93),(R (R Z694 u10 10) u13 13)⟩,⟨(R u91 (R u89 Z1401 89) 91),(R (R Z3101 u92 92) u122 122),Z6028,(R u91 (R u89 Z1401 89) 91)⟩,⟨(R Z1892 u33 33),Z3632,(R (R (R Z6692 u55 55) u119 119) u122 122),(R Z1892 u33 33)⟩,⟨(R Z2183 u122 122),Z4900,(R (R Z7614 u55 55) u119 119),(R Z2183 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z2204,Z5041,(R (R Z7737 u55 55) u119 119)⟩,⟨Z741,(R u113 Z2605 113),(R Z5750 u93 93),Z741⟩,⟨(R u32 Z1523 32),Z3109,Z6148,(R u32 Z1523 32)⟩,⟨(R Z1919 u69 69),Z3649,(R (R Z6744 u55 55) u119 119),(R Z1919 u69 69)⟩⟩,⟨⟨Z185,(R u112 Z2273 112),Z5312,(R (R Z7808 u55 55) u119 119)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),Z2679,Z5813,(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z3235 u55 55),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z1972,Z3762,(R Z7006 u122 122),Z1972⟩⟩,⟨⟨Z331,(R u112 Z2385 112),Z5404,Z331⟩,⟨(R Z1040 u92 92),(R Z2759 u50 50),Z5855,(R Z1040 u92 92)⟩,⟨(R Z1762 u66 66),Z3335,Z6576,(R Z1762 u66 66)⟩,⟨(R u48 Z2047 48),Z3847,(R (R Z7168 u55 55) u119 119),(R u48 Z2047 48)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2484 112),Z5548,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1216 32),(R (R Z2968 u26 26) u50 50),Z5934,(R u32 Z1216 32)⟩,⟨Z1846,Z3488,(R (R Z6640 u55 55) u119 119),Z1846⟩,⟨Z2144,Z4620,(R (R (R Z7535 u55 55) u82 82) u119 119),Z2144⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2226,Z5156,(R (R Z7765 u55 55) u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2628,Z5765,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z3115,Z6168,(R u32 Z1580 32)⟩,⟨Z1924,Z3665,(R (R (R Z6802 u55 55) u82 82) u119 119),Z1924⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z2312,(R Z5363 u93 93),(R (R (R Z7827 u55 55) u119 119) u122 122)⟩,⟨Z972,(R u49 Z2687 49),Z5823,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u48 (R u32 Z3280 32) 48),(R (R Z6436 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z1978,Z3769,(R Z7013 u122 122),Z1978⟩⟩,⟨⟨Z344,(R u48 Z2405 48),Z5413,Z344⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93),Z2784,Z5860,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3393,(R Z6592 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2061 112),Z3859,(R (R (R Z7366 u55 55) u75 75) u119 119),(R u112 Z2061 112)⟩⟩,⟨⟨(R (R Z616 u75 75) u92 92),(R u113 Z2506 113),Z5586,(R (R Z616 u75 75) u92 92)⟩,⟨(R u96 Z1229 96),(R u91 Z3035 91),Z5996,(R u96 Z1229 96)⟩,⟨Z1856,Z3498,(R (R Z6660 u55 55) u119 119),Z1856⟩,⟨Z2164,Z4728,(R (R (R Z7557 u55 55) u82 82) u119 119),Z2164⟩⟩⟩,⟨⟨⟨Z160,(R Z2237 u75 75),Z5198,Z7775⟩,⟨(R u112 (R u96 Z819 96) 112),Z2648,Z5776,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 (R u91 Z1605 91) 96),Z3121,(R Z6272 u75 75),(R u96 (R u91 Z1605 91) 96)⟩,⟨Z1950,Z3703,(R (R Z6865 u55 55) u119 119),Z1950⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u77 Z2340 77),Z5374,(R (R Z294 u66 66) u69 69)⟩,⟨Z993,(R u113 (R u85 Z2714 85) 113),Z5834,Z993⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),Z6544,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2024 u119 119),Z3794,(R (R (R Z7091 u55 55) u82 82) u119 119),(R Z2024 u119 119)⟩⟩,⟨⟨Z378,(R u112 Z2429 112),Z5417,Z378⟩,⟨(R u85 Z1124 85),(R u49 Z2895 49),Z5865,(R u85 Z1124 85)⟩,⟨Z1814,Z3433,Z6608,Z1814⟩,⟨Z2083,Z3868,(R (R (R Z7393 u55 55) u75 75) u119 119),Z2083⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),(R u113 Z2513 113),(R Z5728 u93 93),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93)⟩,⟨(R u96 Z1247 96),Z3066,Z6012,(R u96 Z1247 96)⟩,⟨Z1870,Z3589,(R Z6680 u122 122),Z1870⟩,⟨(R u74 Z2171 74),Z4875,(R (R Z7593 u55 55) u119 119),(R u74 Z2171 74)⟩⟩⟩,⟨⟨⟨Z174,(R u48 Z2255 48),Z5276,(R (R Z7799 u55 55) u119 119)⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),Z2675,Z5787,(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50)⟩,⟨(R u96 Z1645 96),Z3163,(R Z6288 u75 75),(R u96 Z1645 96)⟩,⟨Z1963,Z3756,Z6962,Z1963⟩⟩,⟨⟨Z308,(R u48 Z2360 48),Z5386,Z308⟩,⟨Z1025,Z2748,Z5846,Z1025⟩,⟨Z1752,Z3326,(R Z6560 u122 122),Z1752⟩,⟨(R u48 Z2032 48),Z3828,(R (R Z7148 u55 55) u119 119),(R u48 Z2032 48)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R u48 Z2471 48),Z5505,(R u9 (R u1 Z421 1) 9)⟩,⟨(R u85 Z1177 85),(R u49 Z2907 49),Z5870,(R u85 Z1177 85)⟩,⟨Z1821,Z3452,Z6624,Z1821⟩,⟨(R (R Z2133 u73 73) u121 121),Z3878,(R Z7494 u82 82),(R (R Z2133 u73 73) u121 121)⟩⟩,⟨⟨(R Z695 u13 13),(R u113 Z2551 113),(R Z5741 u93 93),(R Z695 u13 13)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R Z3104 u92 92) u122 122),Z6084,(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3633,(R (R Z6696 u55 55) u119 119),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2189,Z4902,(R (R Z7619 u55 55) u119 119),Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z2205,Z5053,(R (R Z7744 u55 55) u119 119)⟩,⟨(R Z748 u13 13),(R u113 Z2615 113),(R Z5751 u93 93),(R Z748 u13 13)⟩,⟨(R u32 Z1534 32),Z3111,Z6152,(R u32 Z1534 32)⟩,⟨(R Z1920 u69 69),Z3651,Z6746,(R Z1920 u69 69)⟩⟩,⟨⟨(R Z193 u66 66),(R u112 Z2274 112),Z5330,(R Z7809 u122 122)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),Z2680,Z5814,(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z3261 u119 119),(R (R Z6392 u82 82) u122 122),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z1974,Z3763,Z7008,Z1974⟩⟩,⟨⟨Z332,(R u48 Z2402 48),Z5405,Z332⟩,⟨(R (R Z1041 u82 82) u92 92),Z2779,Z5856,(R (R Z1041 u82 82) u92 92)⟩,⟨(R Z1763 u66 66),Z3337,Z6580,(R Z1763 u66 66)⟩,⟨(R u48 Z2048 48),Z3852,(R (R Z7169 u55 55) u119 119),(R u48 Z2048 48)⟩⟩,⟨⟨Z519,(R u112 Z2487 112),Z5550,Z519⟩,⟨(R u32 Z1218 32),Z2999,Z5956,(R u32 Z1218 32)⟩,⟨Z1850,Z3491,(R Z6644 u122 122),Z1850⟩,⟨(R Z2158 u10 10),Z4716,(R Z7540 u82 82),(R Z2158 u10 10)⟩⟩⟩,⟨⟨⟨Z141,Z2227,Z5164,Z7771⟩,⟨(R u48 (R u32 Z796 32) 48),Z2645,Z5767,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z3117,(R Z6260 u75 75),(R u32 Z1582 32)⟩,⟨Z1930,Z3668,(R (R Z6814 u55 55) u119 119),Z1930⟩⟩,⟨⟨Z287,(R Z2317 u13 13),(R Z5365 u93 93),(R (R Z7828 u55 55) u119 119)⟩,⟨(R Z985 u81 81),(R u49 Z2698 49),Z5826,(R Z985 u81 81)⟩,⟨Z1712,(R u48 (R u32 Z3283 32) 48),(R Z6440 u122 122),Z1712⟩,⟨Z1988,Z3771,(R Z7028 u122 122),Z1988⟩⟩,⟨⟨Z354,(R u48 Z2408 48),Z5414,Z354⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93),Z2786,Z5861,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93)⟩,⟨Z1798,Z3394,Z6596,Z1798⟩,⟨(R u112 Z2064 112),Z3860,(R (R (R Z7373 u55 55) u75 75) u119 119),(R u112 Z2064 112)⟩⟩,⟨⟨(R u77 Z648 77),(R u113 Z2507 113),(R Z5713 u93 93),(R u77 Z648 77)⟩,⟨(R u96 Z1236 96),(R Z3046 u121 121),Z6000,(R u96 Z1236 96)⟩,⟨Z1865,Z3500,(R Z6664 u122 122),Z1865⟩,⟨(R u74 Z2166 74),Z4732,(R (R (R (R Z7561 u55 55) u82 82) u119 119) u122 122),(R u74 Z2166 74)⟩⟩⟩,⟨⟨⟨Z161,(R Z2240 u75 75),Z5204,(R (R Z7778 u55 55) u119 119)⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z2652 u50 50) u51 51),Z5779,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),(R Z3152 u121 121),(R Z6276 u75 75),(R u96 Z1606 96)⟩,⟨Z1956,Z3708,(R (R Z6870 u55 55) u119 119),Z1956⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z2342,Z5376,(R (R Z295 u66 66) u69 69)⟩,⟨Z999,(R u113 (R u85 Z2725 85) 113),Z5836,Z999⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3309 96) 112),Z6548,(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2025,Z3813,(R (R Z7103 u55 55) u119 119),Z2025⟩⟩,⟨⟨Z403,(R u112 Z2431 112),Z5467,Z403⟩,⟨(R u85 Z1131 85),(R u49 Z2898 49),Z5866,(R u85 Z1131 85)⟩,⟨Z1815,Z3434,Z6612,Z1815⟩,⟨Z2084,Z3874,(R (R (R Z7394 u55 55) u75 75) u119 119),Z2084⟩⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R u113 Z2516 113),(R Z5729 u93 93),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93)⟩,⟨(R u91 (R u89 Z1397 89) 91),Z3077,(R (R Z6016 u55 55) u119 119),(R u91 (R u89 Z1397 89) 91)⟩,⟨Z1871,Z3613,Z6684,Z1871⟩,⟨(R u74 Z2177 74),Z4882,Z7600,(R u74 Z2177 74)⟩⟩⟩,⟨⟨⟨Z175,(R u48 Z2259 48),Z5284,Z7803⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),Z2676,Z5788,(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50)⟩,⟨(R u96 Z1647 96),Z3179,(R Z6372 u82 82),(R u96 Z1647 96)⟩,⟨Z1968,Z3758,(R (R Z6967 u55 55) u119 119),Z1968⟩⟩,⟨⟨Z309,(R u48 Z2364 48),Z5389,Z309⟩,⟨Z1034,Z2749,Z5849,Z1034⟩,⟨Z1755,Z3328,Z6564,Z1755⟩,⟨(R u48 Z2038 48),Z3829,(R (R Z7154 u55 55) u119 119),(R u48 Z2038 48)⟩⟩,⟨⟨(R u90 (R u74 Z497 74) 90),(R u112 Z2475 112),Z5508,(R u90 (R u74 Z497 74) 90)⟩,⟨(R u85 Z1186 85),(R u49 Z2910 49),Z5871,(R u85 Z1186 85)⟩,⟨Z1822,Z3454,Z6628,Z1822⟩,⟨(R (R Z2134 u73 73) u121 121),Z3881,(R (R (R Z7497 u55 55) u82 82) u119 119),(R (R Z2134 u73 73) u121 121)⟩⟩,⟨⟨(R Z697 u10 10),(R u113 Z2554 113),(R Z5742 u93 93),(R Z697 u10 10)⟩,⟨(R u32 Z1431 32),Z3105,(R (R Z6088 u55 55) u119 119),(R u32 Z1431 32)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3639,(R (R Z6700 u55 55) u119 119),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2193,Z4903,(R (R (R Z7627 u55 55) u119 119) u122 122),Z2193⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12335 ok12335)
