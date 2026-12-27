import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35340 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 801729253753634828) (lf 12416524455) (lf 12416524455)) (node (lf 1646791) (lf 738667311950757900) (lf 1646791) (lf 1646791)) (node (lf 136355549855912) (lf 9224443983734231646244) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 95117487743109) (lf 9372026932528314974224) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 945844442500841494) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9076473702282449567758) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 1098987168515063878) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 9371873825534146887724) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1107994370789785670) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 945846087204503572) (lf 122609976631447) (lf 122609976631447)) (lf 68727732084845)) (node (node (lf 85837127663781805736230924) (lf 9372026963314640552008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 8781397851398063046664) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 7453286328980669349910) (lf 16980353237) (lf 16980353237)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 15704998062) (lf 141296773791758) (lf 15704998062) (lf 15704998062)) (node (lf 1053962173398221003) (lf 7748434228663000907788) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68726792233005) (lf 7748542329347709157414) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 7527091320773662916632) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 909817295487451172) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 747675610717143054) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 9224471026222716846154) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301511) (lf 9150548926545760272430) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 1098993768604794962) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 909824986230177812) (lf 5973385289) (lf 5973385289)) (lf 140204578889919)) (node (node (lf 14966841503) (lf 9298239990318203011150) (lf 14966841503) (lf 14966841503)) (node (lf 1564857) (lf 909801898767892488) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 9002956946363166375958) (lf 14967038159) (lf 14967038159)) (lf 3408169))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 141296774512654) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9002920912068589207564) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 9224480013630762303526) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113811198697607) (lf 9371729701549977747484) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702859460787) (lf 1157533967026012198) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089988771796639890) (lf 9224263827654508593166) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372058511608756486326)) (node (node (lf 7896026205551422750854) (lf 8043618185729653817398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16845873339) (lf 6051162634893771505672) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978123) (lf 1098989367538040852) (lf 67626206978123) (lf 67626206978123)) (lf 3219847)) (node (node (lf 99517413531813) (lf 141296371245064) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963845) (lf 6051171644292049518604) (lf 13758963845) (lf 13758963845)) (node (lf 1810649) (lf 9224119724561060380708) (lf 1810649) (lf 1810649)) (lf 3424565))) (node (node (node (lf 7379454317793297612932) (lf 6715299469142098378768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 111061479538708) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 747675606019375118) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662547) (lf 1107983372787744818) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 9150512888952648220702) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 1157540564901183538) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 9076870019049658892302) (lf 48934106587159) (lf 48934106587159)) (lf 68727731871803)) (node (node (lf 14698127507) (lf 9298140897932261146678) (lf 14698127507) (lf 14698127507)) (node (lf 8389107757) (lf 7748308125674411048968) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 7453223278585886048278) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 819750800968704134) (lf 1071945231127920648) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 1098955282677137420) (lf 118210990497927) (lf 118210990497927)) (node (lf 958501) (lf 7748542328248197529636) (lf 958501) (lf 958501)) (lf 3293511)))) (node (node (node (node (lf 9463472261) (lf 3342675) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 909815644810723340) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 9224110704167666089996) (lf 13490512009) (lf 13490512009)) (node (lf 136355549610152) (lf 7305712385186817523750) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 95118293049477) (lf 7895909108658213191704) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686353) (lf 1071945232067444758) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 7305649321597894688782) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 8781596046065551425610) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 8043591159733843034158) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1157540566511796298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1107975676205760532) (lf 135804653068487) (lf 135804653068487)) (lf 139105067245789)) (node (node (lf 1302559) (lf 9372026965513663807564) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 7453286321284087955464) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 9002812831175090257942) (lf 16980353181) (lf 16980353181)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 747686058359308302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491869899) (lf 9076599801972504543244) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574767) (lf 9076707902657212792870) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863553039) (lf 9371864807339775852568) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089973376486105234) (lf 945846090358997028) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1522266157846528083) (lf 9224119712466432475150) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 1108000964973789266) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615985488019) (lf 9372080992216517935150) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 1157562557281550418) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 1098976173398310932) (lf 8120901657) (lf 8120901657)) (lf 9445881521099734106302)) (node (node (lf 270367) (lf 9372026969911710318676) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 945830695786921992) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 1107967979624955926) (lf 14966972575) (lf 14966972575)) (lf 3391789))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702671) (lf 1157559254183215118) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556295) (lf 8781596011980690964492) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 9002902918560800620594) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837190414786694) (lf 9371864809538799108124) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 846777897163571364) (lf 1157540564095877158) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972369429) (lf 9002920913168100835342) (lf 48933972369429) (lf 48933972369429)) (lf 13872528070710125068344)) (node (node (lf 84628054252200188107210760) (lf 9371864823832450269238) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 630578721870413832) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185290) (lf 1098993765584617492) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3416479)) (node (node (lf 94569275629700) (lf 1157503178686709768) (lf 94569275629700) (lf 94569275629700)) (node (lf 13691846788) (lf 7748272099076415275020) (lf 13691846788) (lf 13691846788)) (node (lf 1777873) (lf 801730900873592868) (lf 1777873) (lf 1777873)) (lf 3350935))) (node (node (node (lf 614413) (lf 7526983229984559317008) (lf 614413) (lf 614413)) (node (lf 7583703087) (lf 141303619682324) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 945833992576466958) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880243) (lf 9076897060438632464434) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638256168252850316) (lf 9372080983420424912926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 1157559256599134258) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 738672804676943892) (lf 47834326425623) (lf 47834326425623)) (lf 1702429936633724986)) (node (node (lf 14698373279) (lf 9372026953419035902006) (lf 14698373279) (lf 14698373279)) (node (lf 12685107357) (lf 7305649318299359805448) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 9002749780780306956310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 1035927981531652230) (lf 1157560353292206088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 963883583378350214) (lf 6567716507153875517452) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1892519) (lf 9076707901557701165092) (lf 1892519) (lf 1892519)) (lf 3457353)))) (node (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 6789194545579406164104) (lf 141296640294924) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 7748380185467472363532) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 9224173768856100552742) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523460) (lf 7895918115857467949080) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 168228903354419) (lf 1107974029086474262) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 8781388847497343172622) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 1071967769371443274) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 47832447049751) (lf 7896026214343152943150) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 1098989370558283850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 909818389160312852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606779068)) (node (node (lf 10551960982613844549654) (lf 8855401038958056620110) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325175) (lf 9002812823478508863496) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 891795196839772182) (lf 6376054815) (lf 6376054815)) (lf 3522847))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 1157522970298957838) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 891789699281633292) (lf 14027432139) (lf 14027432139)) (node (lf 1648379043718479918) (lf 9076743931454231822374) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 43433863667727) (lf 8855401009271242670104) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 1157559255659610148) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 801718806245687310) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421687) (lf 9224471030620763357266) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 8043708256622689763380) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622825) (lf 141304022384748) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 945864778902454292) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 1319071) (lf 9150666042126304673878) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9224317867551502254088) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 6567788577942053109796) (lf 778321) (lf 778321)) (lf 3506479))) (node (node (node (lf 110512261111941) (lf 3244411) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226791) (lf 1157562552718147598) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 1098955282677858316) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 9002920932959310135346) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 7895963155152276619294) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 1107976778603741222) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368595) (lf 9002956941965119864846) (lf 14564368595) (lf 14564368595)) (lf 16712130745)) (node (node (lf 828750302635278472) (lf 9150512902146787754038) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2056379) (lf 639585915219591176) (lf 2056379) (lf 2056379)) (node (lf 138003542139083) (lf 135247849947156) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 161631296618535) (lf 747686057956655112) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 675616911396077580) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 9224173767756588924964) (lf 1712289) (lf 1712289)) (lf 3473729))) (node (node (node (lf 1946296333) (lf 9371729694952907980816) (lf 1946296333) (lf 1946296333)) (node (lf 3288670225) (lf 747686058896179222) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 1107963581577723918) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 8781560015069509140550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 9371864816135868874792) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 909835987185123398) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 945838390622994452) (lf 119311441748167) (lf 119311441748167)) (lf 140204578660539)) (node (node (lf 119859250970780) (lf 7896134307331279798330) (lf 119859250970780) (lf 119859250970780)) (node (lf 16980091061) (lf 8781388844198808289288) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 7305658333195195957270) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 31338833174537) (lf 725162012774154252) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 675616917167456268) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9002956954059747770404) (lf 16577781959) (lf 16577781959)) (lf 3244363)))) (node (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 15772115119) (lf 1157560353560641548) (lf 15772115119) (lf 15772115119)) (node (lf 120410416455883) (lf 9076545758776975998988) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 8781541983078813581350) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707908) (lf 7895990173451506008088) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617462112403) (lf 801730904430362660) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 6567788565847425204238) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9003083075740035301450) (lf 2023543) (lf 2023543))) (node (node (lf 1252047979033116695) (lf 8043708253324154880046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 1157562556744679498) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1098969576328445972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69827243728959)) (node (node (lf 12819095703) (lf 8855419053356566134862) (lf 12819095703) (lf 12819095703)) (node (lf 516145) (lf 891787500258377736) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 9002920917566147346454) (lf 14967070935) (lf 14967070935)) (lf 3227943))) (node (node (node (lf 1188989886728896521) (lf 3309943) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 846773498580074636) (lf 1157536164438687758) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 9224263826554996965388) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090799) (lf 1125991174495895590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938927759) (lf 7895918118056491204636) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 1157562554194542628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133604958691475) (lf 7453376396575170412558) (lf 133604958691475) (lf 133604958691475)) (node (lf 9372063017957968363702) (lf 1126034055449444460) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7895918115861830975622) (lf 9298122882434240004148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107379) (lf 1157560360539963508) (lf 12685107379) (lf 12685107379)) (node (lf 16711885001) (lf 1126008766681628692) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 1351717) (lf 9372081016405773746266) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 1125974681821478920) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 747687705345048612) (lf 1827033) (lf 1827033)) (lf 3277107))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 91270269943828) (lf 16040583343) (lf 16040583343)) (node (lf 131405666967755) (lf 9076870017950147264524) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194289) (lf 9002956961756329164850) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 7896017198347805163550) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 1157533967831318578) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449557) (lf 1098956382189486094) (lf 16443449557) (lf 16443449557)) (lf 9445854497302812229816)) (node (node (lf 972878685320454280) (lf 9150548930943806783542) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074925) (lf 639585921125171208) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1108019656671526932) (lf 138003676356819) (lf 138003676356819)) (lf 3293449)) (node (node (lf 96218610196615) (lf 1157533965012746248) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167328839) (lf 891789696731086860) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990891) (lf 8781541981979301953572) (lf 1990891) (lf 1990891)) (lf 3162439))) (node (node (node (lf 24740957921293) (lf 9371864802941729341456) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 891801246972297238) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 7453160223793056235534) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727597867061) (lf 945864780647383110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 9371765739143089799212) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322675) (lf 141300532609094) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311441649815) (lf 747687700647411732) (lf 119311441649815) (lf 119311441649815)) (lf 9372081034555501002938)) (node (node (lf 33537050976269) (lf 8043744288718243676218) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 6567788562548890320904) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 8781397859094644441110) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 97318121824421) (lf 738667313360044044) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 6567779557548658819084) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999689) (lf 1107975676206350372) (lf 16711999689) (lf 16711999689)) (lf 3457357))))) (node (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 891801246301208588) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 8781388846397831544844) (lf 13490512009) (lf 13490512009)) (node (lf 131956832010408) (lf 9076897052742051069988) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 95118293082253) (lf 9372080975723843518480) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 1157540563022135318) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 9224047654872394416142) (lf 7583965263) (lf 7583965263)) (node (lf 7852433461) (lf 1107994367904022598) (lf 7852433461) (lf 7852433461))) (node (node (lf 1243039678521868309) (lf 9372026947921477763116) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 1157560357452955718) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 90167201529876) (lf 135804116164807) (lf 135804116164807)) (lf 68727329235005)) (node (node (lf 12684861581) (lf 9372081006510169096264) (lf 12684861581) (lf 12684861581)) (node (lf 8523341855) (lf 9002758780282980319240) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 7748434234160559046678) (lf 14832803997) (lf 14832803997)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 725162012908371982) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 801717706734059532) (lf 119860593524939) (lf 119860593524939)) (node (lf 13429788193594314162220) (lf 909818391442309158) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 5301739535) (lf 7896026202248525037592) (lf 5301739535) (lf 5301739535)) (node (lf 837769598330101906) (lf 909817293339967524) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948497) (lf 8781397854696597929998) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 9224480033421971603530) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118208171548823) (lf 9371909855430677545006) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 1157559258746617938) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 945853783786012692) (lf 8120901717) (lf 8120901717)) (lf 140204310388959)) (node (node (lf 105014031999119) (lf 9372026966613175435342) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 9002920909869565952008) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 9076743922658138800150) (lf 17114587351) (lf 17114587351)) (lf 3424553))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585039) (lf 1071945231530573838) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139655) (lf 9076707888363561631756) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 7453376416366379712562) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198828687) (lf 7896017197248293535772) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322573477) (lf 909818394999078950) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089990970819895442) (lf 7748542316153569624078) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 2039929)) (node (node (lf 1253401) (lf 9297996782744185028662) (lf 1253401) (lf 1253401)) (node (lf 12819325107) (lf 6124949611188743929864) (lf 12819325107) (lf 12819325107)) (node (lf 52232909905995) (lf 1107996566926999572) (lf 52232909905995) (lf 52232909905995)) (lf 3252619)) (node (node (lf 95119098552453) (lf 141301337702433) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295834757) (lf 6124958620587021942796) (lf 14295834757) (lf 14295834757)) (node (lf 1810641) (lf 7305712384087305895972) (lf 1810641) (lf 1810641)) (lf 3424567))) (node (node (node (lf 7379454317793767399558) (lf 7895891089861657165840) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8781505959783715618958) (lf 115459526115348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 801718802353127438) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1125997771565662258) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 9371873817837565493278) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307581975) (lf 97867340283954) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 9076897040647423164430) (lf 65426915254343) (lf 65426915254343)) (lf 69827243499579)) (node (node (lf 14698373277) (lf 9371927874227233570870) (lf 14698373277) (lf 14698373277)) (node (lf 8389107741) (lf 675614718144200712) (lf 8389107741) (lf 8389107741)) (node (lf 14698569931) (lf 7748371183765775745046) (lf 14698569931) (lf 14698569931)) (lf 3490065)) (node (node (lf 1035927981531660455) (lf 1157555955245629448) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 1125976880844013580) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958119) (lf 909817291930681380) (lf 1958119) (lf 1958119)) (lf 3342663)))) (node (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 909804099200434188) (lf 12416524453) (lf 12416524453)) (node (lf 1712329) (lf 6567788564747913576460) (lf 1712329) (lf 1712329)) (node (lf 16846282987) (lf 7453286337776762372134) (lf 16846282987) (lf 16846282987))) (node (node (lf 112710479093893) (lf 6198817661073102192664) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1157555956185153558) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 7453223274187839537166) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 9002956974950468698186) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 9297969756748374245422) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 111061479817290) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1125990074983677972) (lf 122609976533143) (lf 122609976533143)) (lf 139105067245757)) (node (node (lf 34636696838159) (lf 9372062994310682837068) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 7748434226463977652232) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 9224173760060007530518) (lf 6376087639) (lf 6376087639)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 1157516373229092878) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 9224173754562449391628) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9224281855247157641254) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3154370575) (lf 7896134288639582126104) (lf 3154370575) (lf 3154370575)) (node (lf 1089973376620322962) (lf 1157540563961659428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1522266157846528083) (lf 7305712371992677990414) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538391) (lf 1126015363751706706) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118208171532435) (lf 7896026217641687826484) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 141303216980076) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 1107983372787269652) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230)) (node (node (lf 270365) (lf 9372081013107238862932) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 8781596009781667708936) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 1125982378402873366) (lf 17114587295) (lf 17114587295)) (lf 3457325))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040468655) (lf 1107974028549603342) (lf 16040468655) (lf 16040468655)) (node (lf 43435743043599) (lf 9002956940865608237068) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762365821102) (lf 9076689894855773044786) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 927837191354318991) (lf 9372026939125384740892) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002857885867424759972) (lf 141298385125414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995624981) (lf 9076707889463073259534) (lf 51132995624981) (lf 51132995624981)) (lf 16712130805)) (node (node (lf 84628054252200188107194376) (lf 7896134305132256542774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1532083) (lf 8781280757807751200776) (lf 1532083) (lf 1532083)) (node (lf 121510733439179) (lf 1108000964973576212) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 98967322140804) (lf 141296371138568) (lf 98967322140804) (lf 98967322140804)) (node (lf 14228717700) (lf 639588120148426764) (lf 14228717700) (lf 14228717700)) (node (lf 2105561) (lf 8781451909986754379812) (lf 2105561) (lf 2105561)) (lf 3375425))) (node (node (node (lf 614415) (lf 7600770206279531741200) (lf 614415) (lf 614415)) (node (lf 3288703017) (lf 135250735710228) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 78072573493262) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 9224471013028577312818) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850312) (lf 7822230227550390878248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 1107983375673507890) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 747680004065902612) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140467)) (node (node (lf 14698373267) (lf 9298276005921082507318) (lf 14698373267) (lf 14698373267)) (node (lf 16980091067) (lf 7453223270889304653832) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 9076536757075279380502) (lf 6241869909) (lf 6241869909)) (lf 3293461)) (node (node (lf 1384489) (lf 725157614727577612) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278150) (lf 7305586270103599759372) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577847527) (lf 9224281854147646013476) (lf 16577847527) (lf 16577847527)) (lf 3490121)))) (node (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 12550791341) (lf 1071945231396356108) (lf 12550791341) (lf 12550791341)) (node (lf 5302231115) (lf 747674511205515276) (lf 5302231115) (lf 5302231115)) (node (lf 2056427) (lf 7453376409769309945894) (lf 2056427) (lf 2056427))) (node (node (lf 918820095555379332) (lf 6641584554839210524696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 168229171789875) (lf 1157560354231730198) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 9002749776382260445198) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 1098989367538319434) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252030385236410391) (lf 9150404811357684154414) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655861) (lf 1107996569813041226) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 945847186716147732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153060609204125884)) (node (node (lf 10551960982613844549646) (lf 9150548944137946316878) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 9224173752363426136072) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 9002902903167637831702) (lf 8523604047) (lf 8523604047)) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3211639) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 891801246435426318) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 8781541968785162420236) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 1071947978162143270) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87420906365063) (lf 9372026936926361485336) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 1107975676944629796) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 8781451897892126474254) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 1099009158747635820) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 9150512901047276126260) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 1157559260625666158) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 108858899480596) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 1319069) (lf 9372026971011221946454) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 1071931485487726600) (lf 1515681) (lf 1515681)) (node (lf 1056861) (lf 7305658340891777351716) (lf 1056861) (lf 1056861)) (lf 3162419))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 88520752545812) (lf 11745419407) (lf 11745419407)) (node (lf 61028197523471) (lf 1107962482066817036) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 9076707909254282559538) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26939175854093) (lf 6715398556030482104350) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 1157560355305472038) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 9076743918260092289038) (lf 14832804051) (lf 14832804051)) (lf 16712114393)) (node (node (lf 972865490711134344) (lf 9298086854736732602422) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 6051171642093026263048) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 137447141638164) (lf 14832853195) (lf 14832853195)) (lf 3383707)) (node (node (lf 161631833489447) (lf 1157516372826439688) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 738667307118788620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 7453376408669798318116) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497))) (node (node (node (lf 3020038157) (lf 7527091316375616405520) (lf 3020038157) (lf 3020038157)) (node (lf 7583703081) (lf 1157516373765963798) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 6051207674188580175886) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 9002920943954426413126) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 8043708250025619996712) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1157536168196784198) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 82470620020756) (lf 135804250415315) (lf 135804250415315)) (lf 138005018534075)) (node (node (lf 119859250954386) (lf 8043708259921224646714) (lf 119859250954386) (lf 119859250954386)) (node (lf 12684992669) (lf 9002749773083725561864) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 7453232285785140805654) (lf 8389369933) (lf 8389369933)) (lf 3293463)) (node (node (lf 26940786647049) (lf 1157507577001721868) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 9002686724887965515788) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 9076743930354720194596) (lf 16577781927) (lf 16577781927)) (lf 3260747)))) (node (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 1125988426924900364) (lf 12483674284) (lf 12483674284)) (node (lf 129206509478091) (lf 9224119711366920847372) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 9002902911963730853926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980976582788) (lf 6715425574329711493144) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 133602945179827) (lf 801730902282879012) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948557) (lf 7305658328797149446158) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 9076870052035007725642) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421443301523) (lf 9150512897748741242926) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639541) (lf 115459526328402) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1107976775717404692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69827243663455)) (node (node (lf 14966579351) (lf 9150566958536455831630) (lf 14966579351) (lf 14966579351)) (node (lf 499761) (lf 9002902895471056437256) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 9076707893861119770646) (lf 14967070927) (lf 14967070927)) (lf 3260711))) (node (node (node (lf 1188989886728962057) (lf 3342711) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1433647) (lf 945844441963970574) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 7748542315054057996300) (lf 14027432077) (lf 14027432077)) (node (lf 132507191861423) (lf 9003083055948826001446) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198713999) (lf 6641584557038233780252) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 801732003941990438) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361377491) (lf 891790798793261070) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372063017957968232630) (lf 1126035154961088620) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7896026205551489900690) (lf 9298239976024551850036) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107379) (lf 1157562559563251828) (lf 12685107379) (lf 12685107379)) (node (lf 14564270233) (lf 945866977925742612) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 3020234789) (lf 9372063014101892137072) (lf 3020234789) (lf 3020234789)) (node (lf 2105505) (lf 9224479997138087886856) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 8781397866791225835556) (lf 1827025) (lf 1827025)) (lf 3309875))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452239) (lf 141298384551956) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300559) (lf 9076897039547911536652) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 9076743938051301589042) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 82209907356971112272592904) (lf 7896026205547059920926) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307680279) (lf 909824992068845618) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443482325) (lf 1107963581578444814) (lf 16443482325) (lf 16443482325)) (lf 2056315)) (node (node (lf 10671595667) (lf 9298122883533751631926) (lf 10671595667) (lf 10671595667)) (node (lf 4094074909) (lf 9002650693891923230728) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 6125057705276382412822) (lf 14967070931) (lf 14967070931)) (lf 3391755)) (node (node (lf 100616656707719) (lf 945844441561317384) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393167559) (lf 945832893064839180) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242262246) (lf 9002902910864219226148) (lf 16242262246) (lf 16242262246)) (lf 3211591))) (node (node (node (lf 42333143965709) (lf 8043708236831480463376) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 1157533965952270358) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 7748308128972945932302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 9002956972751445442630) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139004497941) (lf 7600977387255553949740) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 1157555959406379078) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 801730896981164052) (lf 135804250415255) (lf 135804250415255)) (lf 9372081034554964132026)) (node (node (lf 51129237020685) (lf 9298122885732774887482) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 7305658325498614562824) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 9002758787979561713686) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 101716168335525) (lf 1157515273583230988) (lf 101716168335525) (lf 101716168335525)) (node (lf 1477229061658451976) (lf 7305649320498383061004) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15503794345) (lf 1125990074984267812) (lf 15503794345) (lf 15503794345)) (lf 3490125))))) (node (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 1157533965281181708) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 9002749775282748817420) (lf 14027399367) (lf 14027399367)) (node (lf 136354878521512) (lf 9224471005331995918372) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 112710479126669) (lf 6346382606463792283672) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 88520753250326) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 6125057700878335901710) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 1126008766681940038) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1243039680132481045) (lf 9372080991117006307372) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135801968320663) (lf 1157562556476244038) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1071946878649925652) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658288700)) (node (node (lf 14832345229) (lf 9371900864724097204300) (lf 14832345229) (lf 14832345229)) (node (lf 12819325111) (lf 9076545756577952743432) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 801723204292198422) (lf 16980353229) (lf 16980353229)) (lf 3440925))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1157507577135939598) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656686547147) (lf 8781451896792614846476) (lf 128656686547147) (lf 128656686547147)) (node (lf 1957999) (lf 8781559997477323096102) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 9371765728147973521432) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376620331187) (lf 945846087204503585) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1728595) (lf 9002758783581515202574) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 1071972167417954386) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879239) (lf 9372026949020989390894) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 1108000967859552338) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 97863783038996) (lf 5973385241) (lf 5973385241)) (lf 140204310257855)) (node (node (lf 122608365592727) (lf 9372062995410194464846) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564833) (lf 9076707886164538376200) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1071939182069121046) (lf 14967038111) (lf 14967038111)) (lf 3457321))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567662002190) (lf 1157555955648282638) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028331806791) (lf 9224281840953506480140) (lf 61028331806791) (lf 61028331806791)) (node (lf 9372026984762366017742) (lf 7748524321546269409330) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 783713206245908614) (lf 7896026204447548293148) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 1157536166049300518) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954113170) (lf 909805197302775822) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 113643749955258445950812216)) (node (node (lf 13745439023113) (lf 9371846809433940754486) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325107) (lf 6567671468958578475016) (lf 12819325107) (lf 12819325107)) (node (lf 67626341195851) (lf 115455969345556) (lf 67626341195851) (lf 67626341195851)) (lf 3318163)) (node (node (lf 99517145063557) (lf 17247862817) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867525) (lf 6567680478356856487948) (lf 14295867525) (lf 14295867525)) (node (lf 2105565) (lf 7453286336677250744356) (lf 2105565) (lf 2105565)) (lf 3359035))) (node (node (node (lf 7379454317793767399556) (lf 5829873768000938803216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288719401) (lf 17247862804) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 891790796242714638) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 9003083062545895768114) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316511015053) (lf 8855401012569777553438) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 141299190431794) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 9224470993237368012814) (lf 52232641470487) (lf 52232641470487)) (lf 1702429936701104218)) (node (node (lf 12550660243) (lf 9150666024534118629430) (lf 12550660243) (lf 12550660243)) (node (lf 12685107381) (lf 6125057697579801018376) (lf 12685107381) (lf 12685107381)) (node (lf 16846119123) (lf 738672809508896790) (lf 16846119123) (lf 16846119123)) (lf 3522833)) (node (node (lf 1035923583082487942) (lf 1157559253780561928) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 6051207673089068548108) (lf 118211393151111) (lf 118211393151111)) (node (lf 2023655) (lf 8781559996377811468324) (lf 2023655) (lf 2023655)) (lf 3408201)))) (node (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 11342749833) (lf 945844441829752844) (lf 11342749833) (lf 11342749833)) (node (lf 1777865) (lf 7305658327697637818380) (lf 1777865) (lf 1777865)) (node (lf 16040943819) (lf 801732000385220646) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 6420178589958019465240) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 1098966829831716886) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 7748371179367729233934) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 9076743951245441122378) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 9371756733043346669614) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 141300801044554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 801731996492808212) (lf 135804653068439) (lf 135804653068439)) (lf 1153060609606975708)) (node (node (lf 52228882882575) (lf 9372081008709192351820) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 801715507710803976) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 7453376400973216923670) (lf 6376087631) (lf 6376087631)) (lf 3473695))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686285) (lf 801718802353233934) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710733) (lf 7453376395475658784780) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 945847188461338662) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5301854223) (lf 9298086838244058185752) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 141298250907684) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 7453286324582622838798) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 9003083080138081812562) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 9371765743541136310324) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 141303619682412) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1125997771565187092) (lf 14564384969) (lf 14564384969)) (lf 9445881521099197104318)) (node (node (lf 270361) (lf 9298140915524447191126) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9002956938666584981512) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 9076870023447705403414) (lf 778333) (lf 778333)) (lf 3506477))) (node (node (node (lf 92919001325701) (lf 3195259) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524477583) (lf 1157560353694859278) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556239) (lf 9076743917160580661260) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762097385646) (lf 7748542335944778924082) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 927837191354310790) (lf 9372080982320913285148) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098981675520925874) (lf 1157555957258895398) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158293) (lf 945833994321805326) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554777)) (node (node (lf 119307280507017) (lf 8043708257722201391158) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856947) (lf 9002641686692668473352) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 130849266565140) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 98967590576260) (lf 725162012505718792) (lf 98967590576260) (lf 98967590576260)) (node (lf 14228750468) (lf 9002650696090946486284) (lf 14228750468) (lf 14228750468)) (node (lf 1777825) (lf 9002812838871671652388) (lf 1777825) (lf 1777825)) (lf 3408193))) (node (node (node (lf 146240012664844) (lf 7895918111459421437968) (lf 146240012664844) (lf 146240012664844)) (node (lf 3288702993) (lf 738678859641421846) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 1071934784021889038) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846315699) (lf 7748542346939895201862) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252833928) (lf 7896026211044618059816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669491) (lf 1157560356110778418) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907527) (lf 801723200399654932) (lf 65427317907527) (lf 65427317907527)) (lf 140204713140459)) (node (node (lf 102265185861778) (lf 9372062982216054931510) (lf 102265185861778) (lf 102265185861778)) (node (lf 12685058221) (lf 7748371176069194350600) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 9224110709665224228886) (lf 8389369947) (lf 8389369947)) (lf 3162391)) (node (node (lf 22542605918217) (lf 88520081440780) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 7453160222693544607756) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 945846088949710884) (lf 16040911047) (lf 16040911047)) (lf 3539273)))) (node (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 15772016813) (lf 1098966829160628236) (lf 15772016813) (lf 15772016813)) (node (lf 6107553867) (lf 8781397853597086302220) (lf 6107553867) (lf 6107553867)) (node (lf 1925323) (lf 7748524314949199642662) (lf 1925323) (lf 1925323))) (node (node (lf 918828891648401540) (lf 6715371531134182948888) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168229171806259) (lf 1125988427595989014) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 9076536752677232869390) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 1107996566927278154) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1252047977422454807) (lf 9371864819434403758126) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639543) (lf 1157560357721391178) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 91266713174036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 86441664369572614550765582) (lf 9298122896727891165262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 7453376393276635529224) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 7748542320551616135190) (lf 6375989279) (lf 6375989279)) (lf 3162407))) (node (node (node (lf 1188972293469110281) (lf 3252619) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318390243469) (lf 1157533965415399438) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 9002902897670079692812) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735787) (lf 1098969576329019430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387271) (lf 9372080980121890029592) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 1157560355171254308) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211795902611) (lf 9002812826777043746830) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310323383) (lf 1126030756914511980) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 9298086853637220974644) (lf 118209782145159) (lf 118209782145159)) (node (lf 1531963) (lf 1157560360137310318) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1098987168514752532) (lf 16711885013) (lf 16711885013)) (lf 1056889)) (node (node (lf 1319065) (lf 9372081014206750490710) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1098953083654602760) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7453232293481722200100) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195187))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 141297310679060) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 1125976880844734476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 945853785531105330) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 26939175854089) (lf 7895990176750040891422) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 1157562554328760358) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 9224317870850037137422) (lf 134705007206611) (lf 134705007206611)) (lf 16712114361)) (node (node (lf 972878685320454294) (lf 9371900852629469298742) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 6124958618387998687240) (lf 4094124061) (lf 4094124061)) (node (lf 16846135515) (lf 1099009158747635732) (lf 16846135515) (lf 16846135515)) (lf 3178761)) (node (node (lf 161631833538599) (lf 1157522969896304648) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 747674506507747340) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 7748524313849688014884) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 3020136461) (lf 7896026197850478526480) (lf 3020136461) (lf 3020136461)) (node (lf 7583703057) (lf 801729254424723478) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 6124994650483552600078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 9076707920249398837318) (lf 8389599349) (lf 8389599349))) (node (node (lf 1466515) (lf 9372026945722454507560) (lf 1466515) (lf 1466515)) (node (lf 105015642841255) (lf 945864784204152902) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 1098960780235292692) (lf 119311441748119) (lf 119311441748119)) (lf 9372081034555501134042)) (node (node (lf 119859250970770) (lf 9298086856935755857978) (lf 119859250970770) (lf 119859250970770)) (node (lf 16980091053) (lf 9076536749378697986056) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7748380190965030502422) (lf 8389369885) (lf 8389369885)) (lf 3326231)) (node (node (lf 10920724719606218145800) (lf 738667307118895116) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964745) (lf 9076473701182937939980) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 9224317882944665042980) (lf 15503777959) (lf 15503777959)) (lf 3293515)))) (node (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 15704899756) (lf 1157562552583929868) (lf 15704899756) (lf 15704899756)) (node (lf 129207314784459) (lf 7305712370893166362636) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 9076689888258703278118) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 7896017195049270280216) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 1157533966891794468) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432081) (lf 7453232281387094294542) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 9224444004624952574026) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615582834835) (lf 9298086850338686091310) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639529) (lf 141301337915474) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 1125991174495322132) (lf 1777753) (lf 1777753)) (lf 69826975227999)) (node (node (lf 12819095695) (lf 9298140911126400680014) (lf 12819095695) (lf 12819095695)) (node (lf 96718788214909369626001440) (lf 9224263824355973709832) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 9224281846451064619030) (lf 17114587355) (lf 17114587355)) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060967) (lf 1157540562485264398) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738445) (lf 909804097791148044) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485263) (lf 9076897053841562697766) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 96217938911367) (lf 6715389547731715719196) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 1157522971909570598) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954121427) (lf 9002902898769591320590) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9150697582724241866934)) (node (node (lf 7896026202252887867526) (lf 9372026952319524274228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 1157562559697469558) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 111057922768916) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 3557105701) (lf 9372081028500401651824) (lf 3557105701) (lf 3557105701)) (node (lf 9445588753034933305504) (lf 639588114242846732) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 9002758795676143108132) (lf 2105567) (lf 2105567)) (lf 3326259))) (node (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 108862456250388) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 9224470992137856385036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1071954575231909938) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 9371864810638310735902) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1157536166854606898) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716114) (lf 1125977980356362254) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979483)) (node (node (lf 12550660253) (lf 9371909859828724056118) (lf 12550660253) (lf 12550660253)) (node (lf 8389107765) (lf 1071931485487005704) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 6567779563046216957974) (lf 138003676356811) (lf 138003676356811)) (lf 3408145)) (node (node (lf 127005875314855) (lf 1157540562082611208) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 76973061865484) (lf 127007486189767) (lf 127007486189767)) (node (lf 958573) (lf 9076689887159191650340) (lf 958573) (lf 958573)) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 9150512881256066826256) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 909815645481811990) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 675618016679084046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 9076743949046417866822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 9371864818334892130348) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 1098987171535028294) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976631495) (lf 891802890870751252) (lf 122609976631495) (lf 122609976631495)) (lf 9298289549712696230074)) (node (node (lf 10478164998020239958036) (lf 9371909862027747311674) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228309023) (lf 7453232278088559411208) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 9076545764274534137878) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 11342766245) (lf 747686058225090572) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 7453223273088327909388) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 9003083054849314373668) (lf 16711753897) (lf 16711753897)) (lf 3539279))))) (node (node (node (node (node (lf 9798992004) (lf 3293523) (lf 9798992004) (lf 9798992004)) (node (lf 11879653541) (lf 909804095509110796) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 9076536751577721241612) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664419893416) (lf 9224480012531250675748) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 112711552868493) (lf 6715317487938654404632) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 141297311383574) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 6567779558648170446862) (lf 7583965261) (lf 7583965261)) (node (lf 136905641320629) (lf 945866979670638666) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243039680132513813) (lf 7600869301964008489006) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 7010591510958326464662) (lf 945866983227408458) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1098968476816801812) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792886373586534460)) (node (node (lf 990895282853224588) (lf 9371909871923351961676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 9224119709167897591816) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 8781451902290172985366) (lf 14832738461) (lf 14832738461)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 738678859104550926) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128657491853515) (lf 9002812825677532119052) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574799) (lf 9002920926362240368678) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 7600896311467144855576) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089971177462849682) (lf 945846092506480676) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 50033618231379) (lf 9076545759876487626766) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 1098993765584830546) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782161559) (lf 9372062977818008420398) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 1157560358258262098) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1071954575231434772) (lf 8120901705) (lf 8120901705)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843072142) (lf 9372081009808703979598) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 9224281838754483224584) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 1098960780235997206) (lf 17114587343) (lf 17114587343)) (lf 3375405))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702695) (lf 1098966829294845966) (lf 11879702695) (lf 11879702695)) (node (lf 52232104534087) (lf 945832894810177548) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762366017710) (lf 891810590002561074) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 927828394321764486) (lf 9371765730346996776988) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460773) (lf 945847192018108454) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8781559984283183562766) (lf 1744981) (lf 1744981)) (lf 13872528070710259286072)) (node (node (lf 84628054252200188107210772) (lf 7896125297933001785398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 7748263089678137262088) (lf 1564859) (lf 1564859)) (node (lf 67626072694859) (lf 1071972167417741332) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 98967590600869) (lf 1157502079175065608) (lf 98967590600869) (lf 98967590600869)) (node (lf 14228750536) (lf 7305550241306580729868) (lf 14228750536) (lf 14228750536)) (node (lf 1810593) (lf 7748434241857140441124) (lf 1810593) (lf 1810593)) (lf 3506491))) (node (node (node (lf 122893) (lf 6346391609265000529936) (lf 122893) (lf 122893)) (node (lf 3288719377) (lf 141303216979988) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 909805195020632078) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577880275) (lf 9076870038840868192306) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015049) (lf 9372026940224896368670) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855654) (lf 1157555958064201778) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 9224480000436622770190) (lf 65426781003847) (lf 65426781003847)) (lf 1702428837122097210)) (node (node (lf 14698143891) (lf 9298239977124063477814) (lf 14698143891) (lf 14698143891)) (node (lf 12685107373) (lf 6567779555349635563528) (lf 12685107373) (lf 12685107373)) (node (lf 16846119115) (lf 8781388851895389683734) (lf 16846119115) (lf 16846119115)) (lf 3178773)) (node (node (lf 1035927981128999046) (lf 1107974028146950152) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575865450695) (lf 6124994649384040972300) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1892551) (lf 9002920925262728740900) (lf 1892551) (lf 1892551)) (lf 3424585)))) (node (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 1157540562351046668) (lf 12416524425) (lf 12416524425)) (node (lf 1646729) (lf 7453232280287582666764) (lf 1646729) (lf 1646729)) (node (lf 1958123) (lf 9002812839971183280166) (lf 1958123) (lf 1958123))) (node (node (lf 112711552966797) (lf 6641539518842936737816) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 1157559254720086038) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 738668411462385678) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 9224317903835385970762) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447000599) (lf 7600878309163263246382) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1157555959674814538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 891803990382395412) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606975676)) (node (node (lf 10551960966121102950414) (lf 8043744299713359953998) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819292319) (lf 8781451894593591590920) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 7748524306153106620438) (lf 6376087583) (lf 6376087583)) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 801729253887852558) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504204) (lf 7748524300655548481548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1648386740367253550) (lf 9002956955159259398182) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5301985295) (lf 9371873814539030609944) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 1157555957124677668) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 7748434229762512535566) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 9076897078030818508882) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 9371864822732938641460) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524441) (lf 141303753916524) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 909835981346619412) (lf 16711885015) (lf 16711885015)) (lf 9445881518900173848766)) (node (node (lf 270353) (lf 9371927891819419615318) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9076743914961557405704) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 9076897045045469675542) (lf 778329) (lf 778329)) (lf 3359023))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221927) (lf 1125988427059118094) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271330887) (lf 1071933684510982156) (lf 61029271330887) (lf 61029271330887)) (node (lf 9372022478413690945710) (lf 909824988512075826) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187857) (lf 6715371534432717832222) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 1157559255793827878) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12544308438262711230484) (lf 8781596013080202592270) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16712130777)) (node (node (lf 119309428007063) (lf 8855364996966898057270) (lf 119309428007063) (lf 119309428007063)) (node (lf 16845856947) (lf 9224002615577585745928) (lf 16845856947) (lf 16845856947)) (node (lf 14832853203) (lf 134148204101652) (lf 14832853203) (lf 14832853203)) (lf 3514795)) (node (node (lf 1368103) (lf 1157507576733286408) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9076437672385918910476) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 9076599815166644076580) (lf 2105553) (lf 2105553)) (lf 3440961))) (node (node (node (lf 1155085) (lf 6715398548333900709904) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 1157515274254319638) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 1098956382188765198) (lf 122609439662223) (lf 122609439662223)) (node (lf 16309182643) (lf 909835983628353606) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 9371765736944066543656) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 1157562555134066738) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 891795194289242132) (lf 65426780905495) (lf 65426780905495)) (lf 139105067032763)) (node (node (lf 119857371906194) (lf 9372080996614564446262) (lf 119857371906194) (lf 119857371906194)) (node (lf 12685058205) (lf 738665112927502344) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 6567788570245471715350) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 26940786663433) (lf 141296639574028) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575865442438) (lf 7748308127873434304524) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 8781596025174830497828) (lf 16040911015) (lf 16040911015)) (lf 3195211)))) (node (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 15772115117) (lf 1107974028415385612) (lf 15772115117) (lf 15772115117)) (node (lf 1486237360290627659) (lf 9002758782482003574796) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8389533805) (lf 891803992932794406) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828892453732493) (lf 7895963151853741735960) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816619602099) (lf 1157562553255018518) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 9224110705267177717774) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 1126010965705195594) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047979033067543) (lf 7896134300734210031662) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639465) (lf 1126010968322555978) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 1071947978161569812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69827243729007)) (node (node (lf 10671546511) (lf 9371909873022863589454) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 7748524298456525225992) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 909809595349286934) (lf 8523603999) (lf 8523603999)) (lf 3211559))) (node (node (node (lf 1188989885655154697) (lf 3277175) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 103915460010125) (lf 909815644944941070) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 9076689873965052117004) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090831) (lf 1107976775717978150) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431687) (lf 6715326497336932417564) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 1125990077601628196) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410819158163) (lf 9076599803072016171022) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968363734) (lf 1108019656671527020) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6715326495144419672198) (lf 9150548929844295155764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414197357364871227) (lf 1157562559160598638) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368537) (lf 1107994367903711252) (lf 14564368537) (lf 14564368537)) (lf 1056881)) (node (node (lf 1319057) (lf 9372026973210245202010) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1107960283043561480) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7748380198661611896868) (lf 1827037) (lf 1827037)) (lf 3227955))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226767) (lf 90168610816020) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 9003083041655174840332) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 8781596032871411892274) (lf 16175194321) (lf 16175194321))) (node (node (lf 44531361882121) (lf 6715425577628246376478) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796951) (lf 891810593559330866) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416787) (lf 1071934784022609934) (lf 16443416787) (lf 16443416787)) (lf 136905641107641)) (node (node (lf 7969822190145161576584) (lf 8855401025763917086774) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 7748272096877392019464) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1108016358136594452) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 100617059377319) (lf 891801246032773128) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 801717702841499660) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990887) (lf 891802893421166628) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 5167620109) (lf 9371765723749927010320) (lf 5167620109) (lf 5167620109)) (node (lf 11879702701) (lf 1157522970835828758) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 6567716508253387145230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9224281872839343685702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1728659) (lf 9372080988917983051816) (lf 1728659) (lf 1728659)) (node (lf 105015642841239) (lf 1157540566243360838) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 1107967979624251412) (lf 135804250415303) (lf 135804250415303)) (lf 9372081034555501134010)) (node (node (lf 1286173) (lf 9371873833230728282170) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9224110701968642834440) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 747680008763654166) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 10920724719606218129416) (lf 738678858970333196) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1477229061188665352) (lf 6125057699778824273932) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175128777) (lf 1071946878650515492) (lf 16175128777) (lf 16175128777)) (lf 3391821)))) (node (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 15704998060) (lf 88520215658510) (lf 15704998060) (lf 15704998060)) (node (lf 129207314800843) (lf 7453286323483111211020) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501005) (lf 9224263840848648126502) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080514063) (lf 9297969744653746339864) (lf 2080514063) (lf 2080514063)) (node (lf 133603213615283) (lf 909817289648668705) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948553) (lf 7748380186566983991310) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 9076897073632771997770) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118207768879251) (lf 9371873826633658515502) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639513) (lf 1157555960211685458) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 891810587452260372) (lf 8120901719) (lf 8120901719)) (lf 115457138711704186097745982)) (node (node (lf 14966579343) (lf 9371927887421373104206) (lf 14966579343) (lf 14966579343)) (node (lf 1564861) (lf 7748542312855034740744) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 945838392368316438) (lf 14967070879) (lf 14967070879)) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 61027123585063) (lf 88520216379406) (lf 61027123585063) (lf 61027123585063)) (node (lf 990906280989769868) (lf 8781559983183671934988) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 9224471006431507546150) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113810124955783) (lf 7895981168451274506268) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996995749) (lf 891803996489564198) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380739747986) (lf 9076689875064563744782) (lf 981902380739747986) (lf 981902380739747986)) (lf 9372063017957162926262)) (node (node (lf 7896026205551489900678) (lf 9372080995515052818484) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548475) (lf 5239505895649074839560) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 1071967769371164692) (lf 1794139) (lf 1794139)) (lf 2105585)) (node (node (lf 1315079681447624741) (lf 9372081032898448162936) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14295867593) (lf 5534662810227242549260) (lf 14295867593) (lf 14295867593)) (node (lf 1826977) (lf 9076545771971115532324) (lf 1826977) (lf 1826977)) (lf 3391797))) (node (node (node (lf 7379454313395251101828) (lf 5829855753602429288464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 141300532297748) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 738668406630416398) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 1098976173398786098) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 7896134291938117009438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 945853789087875122) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 9003083042754686468110) (lf 1761367) (lf 1761367)) (lf 69827377979451)) (node (node (lf 12550643859) (lf 9150566945342316298294) (lf 12550643859) (lf 12550643859)) (node (lf 4094009373) (lf 1125974681820758024) (lf 4094009373) (lf 4094009373)) (node (lf 14967070923) (lf 7305649325995941199894) (lf 14967070923) (lf 14967070923)) (lf 3440913)) (node (node (lf 100617059360903) (lf 141296371859464) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 1071933684510261260) (lf 113812943986823) (lf 113812943986823)) (node (lf 892965) (lf 9224263839749136498724) (lf 892965) (lf 892965)) (lf 3260743))) (node (node (node (lf 86321394720901) (lf 9371873810140984098832) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686313) (lf 1157536164975558678) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 9002686725987477143566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 1071965570348187718) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 8043708252224643252268) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 1157559257941311558) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068499) (lf 909817289648668692) (lf 135804653068499) (lf 135804653068499)) (lf 9372076526007534436538)) (node (node (lf 10478164998020239958028) (lf 9372026955618059157562) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 747672312182259720) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 9224119716864478986262) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 11879653543) (lf 1157516373094875148) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 7748371178268217606156) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855944) (lf 9076870031144286797860) (lf 136355549855944) (lf 136355549855944)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p35340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2c00180111f761cfc39e873b0d1e175c2ff442f8e7a1cec1da83af0d2e1a3c1e6866300260b221cdc7390e7e25a42b88949090e1cec4b786190ae61cf44b68731076a0ebc4f2806f085e1fdc3fc87490e9a20a442c8655073609bc139870711f223bc3398679125a3f2e0e082d293cb1ce42b8894913ca00ac2e783bb077203b47e988768ae315c47e58b2d077e1ce439e873b0b9616f4347865d0cc22cbc58e840115f21444273895c9f971ce439e896d0e7625bc33b83bf12a93f0639d873912de0d8c2ba81af0e7a25b439886c91fa220fa2b8c7390e7e25a439d896f0c3623e47e089e500561cf44b687310b9617141dd83b5075e0efc4aa86770a4615c4364883f0e92202c2678159114a03f47e54fd38e721cfc4b4873b12de1864508807b1f7e231a4f2cfc11faa27927e8c7490f0605fa7e3cfd71e9205527e0c7390e7a25b42e583bb076a0c7c7ec8fc693cb1ce439e896d12aa148c39d896f0cee1cfc4b48fd30c32252430d88f90e620ee41d786c910821d2c3af840f1f8a279443b82750d2e1a3c7e885d71f8208e27e8c06f010e21dc0d78fd09fb30c7418f88ef00b222927ebc5cb07760ed40ac4fd58e721cfc4b4873b12de0efc4a486191fa7103c4ef4fd1891e03827e7c275091e19527e6c35d0e0d3f2e463808f030d3f261b185750d921c1c41f885710a93f1e0ac88a49f8b173c1dd83b9010e03b27e1c051000d3f060e086008c9b3d5c41f464b8c9a17543254fbb8e720ebc2e283bb030e231c53485cb076a3eec7de88a501f603f44968955059a13741a5866f05553ef62e583bb076a055400b81589f771ce41da83af1f7a001c534801315620b4c7dd4fbd8e723efc7de88c69f7f17141dd83af030d3ef639c85cb07760ed41d780f501de0b340aa8a69125a03ec4524fbb925a0ac45748fb986960a8a7d8c66b1f610d3e336834f01ea0aaa7dbcb0508922cda772c6631dc93ed61a7816c9f6717b41f7484b832e05ba01cc0390f2a1d5642587549f631cec39c85650de93cde3cf8f3707ad3ebe16e87409f5b14141f74fab804a0fba7d4c0f7000d3e9e2a384ae9f4b1ce42d385d29f4709fc0e082109f1316f439c8f8882bf057c0034fa190821b1a7cfc1b306d20e141de4f9d8cbe176a7cdc7db07ad3e6629984dc9f2f124c2cd8f951f1a174c20c853307993e562bb857907993e362498f8d0ba53e4e2f481e89ed71aec7b586b90cce001c1f085129f230b844514f8f8cba1ae27c6c3ff08ed3e2e1ef80069f1311dc23e860d0c8d1aee35d85d70d7d3e1e16e8d1a9f0b19a41544f838ea2206a780c1d7060d1dbe780876e9f031d2c42047fb90ae202a3d6c5730c4208a421787ad10321fea55cc84f0edd27ee15c839d0f7e215c3e649f793f627dc1de4ab7956e2ae41de4f7f836a3db42e583bc8f8317f4347478583020ae43c288430f813df633285da9ef7197c7854f7983820db41654f7786da09fc1de4151836a054252cca5914b60ef2445c1b1036a222a7bac5dd1c193dce2f485da9ee338142ee8dfa9e473c8c3b74f6f8bba378a7b6c1b502ad3dae2f985f10052001a3a3c74703a13da679187969ecf1fc44014f658bba308a793c4e91e4e0f5a7b1c6150bb53d8630785da9ebf183c7ad4f5d8c2a10a27adc5eb0bb53d663098f588f8b216c3e24f59869a08827abc8570f053d561ce882d105e1f427a9c80310a320d44284f5188020f9a7a7c23101213d3633485da9e971e6c3b8c8230ee1268639f873b0e72269c31489a0922b1cfc39d87391252249430c89149e93005c00680069e8f0ee41d78013002208e27a2c5cf07760ee404380e89df7199c77d4f438cda0d3437b4f339e660f527a0c8110fc11d1e3cf84b10e8e202279fc015018d3cf63c987949e771d1c3cf4f398f3e0f6479bc7470fc51d063a081d49deb0b7c77a8f209e6b1cfc39e85ff0c020fc40f583d503a23cce3f088110f393cc62f185fe9e5f3c941ec4f2d8bc6176a795c4e71e530f64793c4b11e4b1f6c791c84f10011fc641a87f09e430b7c14a4f1f802210dc1e64f1d955e177c595476790961d9a4a7c62d0c52253a78dc5d70e7a1cec78d84b1095e131c34785e51672139c2f38afe9e37175c39e873b100e1d143dd829505260b7c15686910bca2ce278cc2df09ce3c2278bc6790cee3c561498f07095d3c4e4088806900b208c4024f118e7e1cf439c896d12ca189c4a84f0f880217fa786c1eb03a53c2e30985da9e1312c414a8f07900e20443dd4f0584820752781c2df1ddd3c0642787b49dff2cd42248b029dfb00440034efb8e7a1ce41da83a70d6e1ae428383069df3074c3a0c7970e821ed414a4ef781fe29a277ac1d51de73b043da4ef185221ed43a0879703a53bbe16e8a929ddb1ecc3c9c84b0f253bae39e873b076a0ebc16486908f73208c3dc4ee9807e03aa493c6a1124d3b9e34f89a49dcb1cf439d82c30d213b8e40887f49dc300840034edf9da61fba027c04f02b13b167628b329dbb3b3c57f4edb81e23b6600e80069daf00540034ed58baa1cfc39e83b9076a17fc300840f04213b4e42787da9da307543a187989d9f177457c49078e7a1cec483891b0cf22472766c99f0c522662765c6b705fe144a764c5d91d8f14142624ec58bba2caa761c3d707e217fa760c84f0f2d3afe22483d89d7b1cfc39c82550c8d) (ReplayFast.packedGroup 6 0x213c41948f1895a3c1c14848dd85c20e6a464c73d0e7217c435c48a98f361ee4148462195f22c742738b2e8c3b1cfc39d87390c4218744de48a58bb21a3a43ccae5165e0ed41d3894890b303b444048498a261ada3dfc73d0e761ce44df869f1369187630e89048f5724a431589a68c431cfc39c86208f4f0ee41da83af074e00640118f7e8f432bb47778ad28f0b1cfc39e86088c43186431089028e070ed41d380ef061508a633c8ef6831f1b243df8857107d062e39f873913121cec4c6861703162b940c78aad0e7208a449782b114c908a61da83af0591062e114818b0b5b103c1e445718e7e1cf42f482030c01062e0c582290ae2277c39c83b9076a0ebc1d38a871efe22a40a28a6483171e142d68023003e062a2d6c9df031e2ab439c83b9076a16b20c5c73f0e7226242e783b9077603ac43c82750e62123c32a882d0e9a205c3e8882b0e96210452089c50e7a262c39d898d0b7a0ed41d783a7150e3dfc0d388a911ba14a418f818d03161b242da870307391e160028229031e1ce439e873b0b9616f41dd83a70036005c00a892d150e069c59688dd0cc61a4434787f71152042c086839b130e0a5c28984b302e907de114818f0e7e1ce44c4873b131a0ebc1dc823911fa07dc43c88a51f7e23222d6c211159607b4478424385ba0e6a0fbc3b90452173c1dd80ed01d2005400387390e7e262439d898d075e0ee40c7823911fa186c55683b514ca03d40fb8ae48453063c39c873b131a1cfc4c4873d0b8a0eec1dc83af0452090c11c88fd0c3628444ef8187119201e443c804900961822121c229031e1cf439c898b0e76263439f89890e62172c1dd83b500de002449689df1382056430d88a911fa14a418f80810d9221e44248275091e03843a887648453004401583b50772063c39c822911e20844000873b131a1cfc4c485cf07760ebc11c80ed11fa21e430d8a1100f203444648a4104a6086c0ae80c4845300ac39c85cf0b960eec1dc83b5002203b43d0887883ef0b24158892e831f07dc007818f039208c40fb418f83ee003c1e48739031e015c4b68878831f07dc00787390e7a262c39d898d0e7e26242e785cb0b8a0eec1dc83b5075e063c33986790cee24bc4c281c111fa186c4ef815909ba0b3453288a901f2051404a8007150e0074075418f83ee003c03781b90e7a1ce44c5873b131a172c1dd83b512da21e40c788c9013215d41b181c1125e0c6c11480fb048508a60d58784831f173c1dc83bb01d602740fb806f03721ce439d898d0e7e262439885cb076a020c47e826f0c360d844e289df04521e9c3d587530e9a1e1c42c815914ca1c1c45481450b5a2a1c0c7819711b925b606781f7001e08c404a49698e62255641f86c8922b183c75e47a58b9e0eec1dc805701d907de39c85c507760ebc0fb8955030e23220fbc7390e7a262c39d898d0cea1cfc39e86010bc61ce44c588f1063a18244b181b90e721cec4c683af0b8a0eec0c388c906c615d40d585cb076a1e9443c81f700561e86016824382b222a20fbc73f0e72262424782730e76263439883b9074e07dc3d087a30e921d2c42a875f0f9e20ac38380df073a194c04e824304c624523d2c73f0e722624139873d13161cc42e783bb077203b4015805503ee22a43d285290e9a211436449558e722554497873b131a1cfc4c485cf07760ee40e081c5041a23f407688a510f1258e39f873d0bd207f430049558e7a1ce44c5873b131a1cfc1da83a7055a19e44aa8b2d1dca1a4457285d70cba180459781fd1293252456549558e721cec4c6873f0c2e26224a4c309128b0b7c1cd492d8e7a1ce44c5873b131a0ed41d786730cf20b4c49748f98f06215c3bb48ef876a0ebc33982d2914b05dc111861b00f2026c50848778e7e1cf430080590bfd20a636487e987f6211441787e88ff3179435c47e7801e001a243c0b912510e6e39f873d0e761ce4398896f12d225b41cd89450916149c47788f904de186c32a882b0e961f9c1fd87f900de1ce424388a5073625142e783bb077200ac01780ed10ed1fe639c873f12d20e6c4a2848b0e7a25b439d896f11de23e430d873104de195441487490f521fe45968679125a0d841da83af045206e416948ef8e721fe439e896d07361cec4b783b5075e23bc33c892d05a61cfc39e81c10c1123be39c873d12da121c452831f0ff21cfc4b4839b128a149c245873b12de1cc459686c90c3221144a4874d0fd20fec39c8487114a0e6c4a2802b005e3f1443b44878ff223bc24385cb0b8a0eec1da84dd02aa3ef47a380f3000d23be3fc87390e7e25a439e896d0e7625bc2e583bb076a0ebc47c861b165a19e449682d302b2231e006820d03911fe639c873f12d21cf44b6839b128a149c245873b12de1cc42e583bb076a19cc3fc88f904de186c1b08655105220ac3a4874b10aa210438386c90aea15b418f88c712c622940b08fc68ff31cf439d873f073617fc2eb86910bd21824339873907720ed41d78fa3038200ac11c80090ff222943fb82c88ff301bc39c873f12d21cf44b6839b128a149c2458731063e1b24420874b0ff206b43af88c7010621dc13a80e08ff301bc39c873f12d21cf44b6839b128a149c39d896f0e623f247e0861910ee021c4a447f78b960eec1da81551f7a15c60788006890f1ce439e896d07361cec4b789550cee)) (q (ReplayFast.packedGroup 6 0x2cc00880070e7626f439e89bb045224f433c87450e9703d41214745938a016c39c873f116602cc008800704521cf439d87438d2216c639f87390b9616f41da83a70cba1984187851513c915ce08789b284530ed41d780f5059107d64d482291279063e204805c80b7016c06dc73f0e7a03662f38f0e80b702cc39c873d0e7e26ec4e288b3063e14a40d6873b137a1cc42e585c5076a0ebc02d802b00120524003877d0e9e211c36486730cee19e44d4893d09ba03e4166405b8e721cfc2de83a70776016c0d388e7144a29ec53985cf077203ac0fa88810476098c05385e31e69016e5398a7b01b208ec02d818f001e08c412d81c9151607ac0e887990e862084317405b813a02cc39c873d0e7e26ec4e288b3063e14a40d6806f0056002407181491102016c02e877903d60fc43a581d10ebe1e7406d8745090a1f841ea40d98e721cfc49281f5013a1ce439e873f13762714459831f0a5206b4037802b01c60524440877904ce1d2c3af80d883eb29cc05987390e7a0ed41d3818f001e08c4003821d039a086c14e85d50bb20c1c53b839b0d723c0a0c7c9cf14e61cfc39c83b9076a084453781ed11e902ce39c873f031e00f4010801d016a02dc4d1864b016629ec545844914fe185410e8087084902ce39c873f031e2714459803d0166239c05b89a30b2a02d4492837f0042007c00e809d0e7a26ec18f8529035a1cc453286990b621b1a01ec73d0e7e173c1dd83b901d600fc01e8608831f1ce439f873d07720e9c44081f5031e00ac00a8017003600640228981091a15cc4928f3104c515ce39c873f0b7a0e9c1dd81a711ce1cf44dd89c511660c7c29481ad00de1cc413380a501c228943af8a650e961a647d043618e7e1ce42e78f890c95063e39c873f1102271445982b9031e260401783610ae61d3639f873d1e6115ce4e489d90e7e1ce42e785bd08fa278c22989a286c31cfc39e801d003e273c53285e50bfd063e0fa87390e7e220439e89bb138a22cc18f8529035a1cec4de8731076a15cc04e801d003e063c4d184850e9a249405e88e70b2a0d841cc826d12063e8c49e86790d9216c641e875312d90d8639c873d0e7e26ec4e288b3063e14a40d6806f0e620ed41d380dd0ebe0d843a5837d0b611d3639c873d0e7e26ec4e288b3063e14a40d6806f0e620ed41d3826701ba1d7c1b0874b06f616c6420839b0d8e1a64187418f8ae6007c04e81f50e721cfc4e288b31102063c39e89bb063e14a40d6806f0e7626f439880bf0182239c492837f04ce0d8406e80d90b6212240a2818b032a0efc3c389a90ea619dc41e86c886c31ce439e873f13760c7c29481ad0e7626f439883b50ebe1d843a5874d10821f44364839d0cf20d8449e8fa3120515ce39c873f138a22cc44081f50572173c2fd80010b7a0ee41da89df0ae611dc7c4843703b2025411882108ae707d439c873f11021cf44dd89c5116614a40d6806f0e7626f439889a307ca249432580a904ce291451a80dd089e11243b08a390e9a10dc40b818b0ae616d21f2c73f0e720ee41d381d904c60d5e307864485730014000873f0e721cf42de83bb074e009401081a711ce179c1f285ff13663e2c08689a3014e28920fac7390e7e22040028001138a22cc0d6806f11ea00b413882b90f0a07d43a5875f01c20364242809d13463e2c4ef41f584e200b439c873d0e7e26ec18f8529035a1cc43bc87a310820524084835703ea1b1c0e7869914c90d5e00280010e7e1ce42de83bb074e3e2c01089a31392069c05388e685731ce439f888111ea09c44e288b3005a1cf44dd831f0a5206b40378731002a005c00d801906ae03843af874b0ef2210415c814886af1ce439f873d0b9e16f424289a308fa089e2f18600831f1ce439f8881000a000439e89bb138a22cc18f8529035a1cc40c7822709121214246818b134626047c587a911ea00b40a589cb0efa005c00c83568f53000439f8739000a3e2c39d89bd0e7a26ec2e785bd008a277c1df85fb018210dc4d484750cee191c4528a68831f1ce439e873f13762714459831f0a5206b4398826704e209b449288f5120607640c7814b13961df400b801b06af1d3c52a88470573299434c86c6844f1ce439f888100021cf44dd89c511660c7c294806f0e7626f41dc83b5150e00ac017802d130223d45478211031e240c04a82270cee0efc4d442278e761ce439f89bd06c206e439e89bb138a22cc18f852900de1cc4364883f0e921ea4113418f80560ed41dc87390e7e00b447a8a8f042206e439e89bb063e14a439d89bd0e620d5c7d1893d0cf2063c15c4a8f8e7e1ce42de83bb074e007c01181d91442069c49280a511cd0d5e39d87390e7e26f41da836306ba0d5c465893d12fe3e8c0ae801f03b2239c51080a512492a1e0d6814b01c21de4421875e94cb1cfc39c85cb0b7a0ed41d38519061e27964d9810f07350f9639f87390b9e0eec1dc83e500360f844d180eb1302220401780a71391277e39c873f0b9e0ee41dd80eb110216f424284891346062c21b8476938b3ef44c580ef000e27062e583bb076a00240ac498b87760ed42e58154931313a44d9418186c606024c3c6791f99090e5748acf076a0e9c5478307048526163a687608243172c2de83bb076a0e9c0908f6d002a069a4b6c7870325252642d8786925b1aa447ec7b51067) (q (ReplayFast.packedGroup 6 0x1cfc4de80d712fe05cc37080f50235035e29f8055021205dc39f87390b9616f41dd83b5074e049407a816f034e055406b88b301f603f449e89a9052e0a7c1cd810f136602fc39e87390b9616f42ea86b90a32119401083eb03030f0c00341218b7a04241d383bb034e1cfc39e87390b960484010801f1166144c35b8a64817f16f402a8109074e0eec0bb816f034e109c21480bf00b2001a092c6151eba049406b412b862a0dec1ce40d780aa042402d873f0e72172c1dd83b502aa27bc06b88b2824b0154084873f0e72172c2de83bb076a0ebc0aa88b301f603f449e89a9059a1a242ed84d7023e0e6c08789b307c6144a08fc3b5074e0c1c2f9830a8237104439d87390e7e26f41b185750e7a26ec39883b5075e1524406875310a61c143398679059a24f206bc7390e7a1cfc4dd831f0a521cec4de83630aea06ac02d87310b9e0eec1dc817d0f061d243bb8813029616d401580d710b1034e02a8109131502ce0aa88b280b31cfc39c800d07820f144c089a90166046a02ac11f00aa1d2402d873f0e7201644f981251e92035406989a9077e2602092c05b01de27ca02cc1250e721cfc02d83af0772016411c89030b9e0eec03c8225110229bc076812781de3d22092c7390e7e016402a874910aa1cec4de83630aea1cf44dd8731130e1c1c477893c823f016402d873f0e720ee41d7818b0472240c30e807d142100fe39f873900f600fa02cc059081e047a01fc881007e001a091c61d0315047e02c820d0f09016639f873900aa1d2406a89a90f06047c02c87390e7e0eec1da85cb02b222cc07d893d0b9e0ee402d80ed110226043c280d3038201e4481411f8e721cfc2e783b90776016c07688810e7626f42ba81ab030201ec0fb83bf1302046e39c873f0b9e0ee41dd805b01da22042e583b502b2272c01788b281ab1ce439f880b0e7626f42ba873d137619dc29184cf01671cfc39c85cb07760ed407e80b281a71ce439f85cf07720eec02d80ed1102172c1da89c7005e02ce0ac88b280b31ce439f85cf07720eec02d80ed110201543a487830e7626f41b1857503560efc0c5807b02fd015639d87390e7e26f41b181ab00b61cf44dd85cf07760ee43bb883f016624f402a88b30a520c7c0a48147005603f407689a9110200b401788f5130201640dc81c1120601e413683bf031612243d640598e620ed41d7811a80ab172c1dd83b502aa016c39c873d0e7e173c1dd83b900b22204076805300aa182202cc7390e7a1cfc4dd80d31366035418e805911e9035639c873f016624f406989b30e721cfc398883f0e7a26ec28f85cb07760ed41d7815901aa002c08dc2d30ce61b2206acfbd076a1ce439e873f1376147c39883af000e1fdc09582cd0ce61b1202cc3bb076a172c0ac8fbd0e721cf439f89bb0a3e204c39d89bd0aea06ac3988059009a260424685b50b22239c08d800681a71ce439f87cd0e7626f41b181ab0e7a26ec3988123023e049c09288e707360c541be839d0e721cfc39e85cb07760ed40ac80d301aa2204029860881ab1cfc39c827111ea013400340d38e7e1ce402a8059110209c447a40b38f9a1e243bb873b0e721cfc4de83630356016c39e89bb0e62173c1dd83b9063602cc45981910b5e147c29389b31302262c091812711ce0e6c1be839d032a0274074888101aa1cfc39c85cb076a0e6413880d311ea065402c88e702463db206ac7390e7e1cf44dd81910a4e260428f89b30b5e1ddc05988b306361f343c4873b137a0d8c0d5805b0e6227cc091812711ce0e6c1be839d032a09c406a88f500b2271a0c8c7390e7e1cf44dd831b0e7626f433c896882bf1cc4364412b8e721cf439f89bb023e04744d9869f073502ce18d81ab0a5203ec0a3405b8e761ce439f89bd0e7a26ec03789c5116606b4294831f045224f402d857300b6004439c873f0256239c05989c5116606b40af81f5000e25fc429816106f21d4c4db87870b1e06420fac73b0e721cfc4de873d137608a449e867906ba0044059873102be001c4bf8161136e15b4370870480b71cec39c873f0e7a08a4008812b11ce02cc4e288b3076a0e9c084810d021626cc1cd805b06161acc00380f70d2207d202dc73f0e722714459812b11ce04344d981090022016c05985cb0b7a1e8c3bc85148f471cf439c85f305fa19a435c422980b6258c11480110166001a3bcc0f9000d1d8639e87391f1d193639e873b09ae1984347412b816604ac07a8efc825702cc1da83a70256193418581291df91d3e5588a6905622ba2326c0b31dfa1ce439f86990e7a26ec4e288b3063e14a40d6806f0e7626f4398815b01ee232c0fa857506c619cc0bf864d0d8904ae02d87390e7e2714459873d025617cc35c865d0cce07d639d87390e7e26f439e89bb0b9617141da83af059a13740fa412b873602cc0958efc8ae7232c2ba80fb030223e40a3412b8e721cf439f89bb0b9616f42b9869f136604ac07b85148ae71ce439f89c51166172c2de80ef01ee2a4c28a857280b702cc008805b0e8b03bc00347438e92255202dc01101661ce439f89c511660ed41d7805b000e1d143a185b10e9703d416645b18e7e1cf439d87390b9616f41da83a71dca16c4183868f0736043c4d984b50a26232428a47438e7e1cf439d8739127a1d0c39d87390e7e26f439e89bb0cf21d2a3a2c7390e7e) (ReplayFast.packedGroup 6 0x1e403780b7007a220c13a848f0ca60384312802f005a260c47b85fb031a269c1f2829e831b173c2de83df08f902de03c806f0e761ce439e89bf0ce602147de88b5063e1cc429486c91082210c415875f035a00fc04e807b110602d405b8929134e09a4241862b0ca501ee13a848f01b901e639d87390e7a26fc33980851f7a22d418f87310a521b2442088430ebe06b401f83bb0b8a0ed41d78187119a02fc4418275091e0a640c6809d003e037406f807900f600bc0168905131a260c47b8fa3077e1a5a0c6c03f0e721cec04280bf110609d4398873d137e19cc7de88b5063e14a43648841108620ac24786530c4a173c2de83b9074e063414d8025004611f413187aa853f18ac494429b85360344510814514490a6e4f7814513e5063639c873b010a02fc4418299007e123c1d785c50776061c466873d137e19cc7de88b5063e1cc429486c9108e20643be8841108620540d685bd074e27244e389cb029205ec08485b5034e06344744299807e09d4398873b0e721cf44df8673010a3ef445a831f0a521b2442088431056123c32986250ebe06b41dd85cf0b7a0ee41d3802b0036006400b801501be069c23e826311d2269c0588928817f0eec2e783b901da00540744085810a103c05f426f821a047e28c89b4817f0ebc1da80850e7e1cf4304820d0e7617fc2eb8691059202fc39c811f0fee22d208fc0850e7a1cec39c8983005619cc4df803f0e620c7c0fb40bf801a021605f8085023e1d1205fc085017e047e1e083c3085d02fe04284010e761ce439e83bb076a172c0ac88b50b7a1934289811f0cc61a4411480bf12de0a6400342298e7a1ce42f286b6823f172c2de85130e7a1ce408f818b0cba1ada0c5c73b0e720ed41d3818a810b1cec39c873d137e19cc1dd83b50b96056445a831f0e6214a4364884710321df442088430f9e1cfc2de83b9074e260c30485ff0bae17942f385e90d2208447d18ee5038a2414184887912de18744c680850257146405f40858e761ce44b7803f04de1cf44df88b50a520c7c0d687310776173c2e585bd077204240a4802f110603b40758085000e2334079835f0a2204ac243813e83ef122c293882883170c2c0c541f581ea001a0cac6611dd5047e39e873b0e72172c2de8513023e25bc0c8c6bb017d062e05f896e82fb19740afc5e50bb5049628281388243003420183c882370d2c15540bf8e761ce43df80bf1369035e5768f09164d035632e85da81a7100c03040bf821e2a4a059c73b0e72197c30986f680fb179c2ed405b8ea21e4202cc31d1eaa195202ac401079500fe39f87390b8a0eec1d7805b007e061c465403f80b61ce439f85cf07760ee41da83af074e0154084803f01da3dfc44088b30236062c03d89c7028a27ba01fc05900b6173c2e280d7007e06ac39d87390e7e26f42ba8363005603540bf80d311661cf44dd8529063e02fc07d893d00aa042402d85cf07760ee41d7807b00fa220448180e9002a08e40058ee50382001c2d8825303ca047c0f0403f83561cec39c873f137a15d41b1802b016626a406a817f01a622cc39e89bb0a520c7c05f80fb127a172c2e283b5075e1374166800d01f2046c0c5803f0791046e2e2805900b6173c21f40d580b2016c2e785c501aa035e21f81f681ab1cec39c873f137a15d41b1802b016626a406988b30e7a26ec294831f017e172c2e280d50ce6137407d893d076a0ebc16680f9001a016c21583c901ae00fc50840d78e721cfc39d89bd0aea0d8c01580b31352034c459873d137614a418f80bf0b96171433983b501f624f41d7800d08560f2426e82cd01f2016c380803f143a184c1a585650df503563c18749107e1ce439f80d311661cf44dd8529063e057a05fc1ab017d02ce39c873d0e7e26ec39d89bd00aa04241b185750b960eec1da80b30a4606ac18f80fd017f052c47c817c80b3016439f8739017e26dc2b1805501aa042439f87390b9616f41dd83b5074e003400380150036069c28988e71366043405940d58ac6042439f87390b9616f41dd83b5074e000c07a816702aa239c459810b021a0e6c4d9830b023e144c35985db080610741e440598e7e1ce405f89b700aa04241dc83b5075e0e9c7bf88b300b203d40b388e7021604341cd89b30616047c3598f6280b31cfc39c80d513521cf402c85d70bfe1cfc39c80d51352046c39f873901aa26a402c873d13760ee41d383af076a01540848f7f11660c7c29480bf136e158c2b3873b137a0d8c2ba81ab0e62172c2de814502fa1e0c3a4883f0d921b1c33986790d3224f433885150536279206ac7390e7a1cfc4dd83b9074e0ebc1da805502123dfc459831f0a521cec4de87310cee1d0c06a40598e721cfc1dc83a7075e0ed402a81091efe22cc2e783bb00b603b444080bf136e158c2e585bd00b2001c06b811b005a23d415c85fb0a2604844d9810d11cd046e39c873f0b9e0ee41dd805b01da22044e3807b077e07da06bc7390e7e0ee41d383af076a04247bf88b30b9e0eec02d80ed1102172c2de8981005e0ae44ee85131312276202cc7390e7e0ee41d383af076a01540848f7f1166173c1dd805b01da22041e18981005e271c03d805903ed02fe39f873901ae162c4d980550212172c2de858d13460e9c1dd858f11ce069c23285130a7e03dc30a80be81af14fc0bb873b0e72)))) (q (q (ReplayFast.packedGroup 6 0x25dc36e897483ef18b4315803e83b30ee41da83af074e2c145988ab7089610b411288fa80cb1cf439c80410cea2692031c0650002018a0c8c373028d063614080e88317167439741619226249c490415786ee1c420a4c4990af2174a0a3c1b3030d04ae00685ac823f16dc2dd843e81f714b42d084930ba5038600e80c481bf0acc15b8d1e815308e410d409b803a1d1203cc6650ded014e39e873f0c01010602080790e761ce439e89bf0776173c2e585c507720ed41d7800d0022004c0c380ed05a605644668883127e22d407d8a69139619f401789ab0786260a020c04100f21cec39c83bb0b960ed41d78053000e005400f801d02ae22d405482cd0486026c49f82b514ee05144ea40a98e721cec1dd83b5008200742e5801502ae22d400f80db0e7e1cf41d380a905aa0c3c2f286690c0217fc11481eb07e2137c06f80e1016e29cc0a289d281c329ec0a289d881bf296c52f80b79e6e074a054c7390e760eec1da8041003a172c00a8157116a036c39e896f03221cf439c85cb0b7a144c28c866f0ff1026e39c873b07760ed4020801d0b9600540ab88b5003e036c39e89bf0b7a0e9c183896f0136043c4da85130a32179477d409b8a520c7c0d68731028e29dc539877d05be206442386c680a7026c03c873b0e721cf44df83bb0b960ed41d7805314d2103c0ac88b5015226ac33e874b127d026e0028053081e026a054c0790b96171426e84b901f212d407982290315014e03c873b0e721cfc39e83bb0b9617141da83cb0bfe13742f280f9096a03cc0c581551169010e1298220808301042008042808b199c114404380821cfc39e85e70bfd010602080790e761ce41dd85cf0b9617141dc83b5075e010c0758883008a014c0ac8187116a233405480fd01f626ac49f84dd0ef20b32029c0450e721cec2e783b90776010c07588830b960ed40ac88b50026014c054c9ef13960344510404580821cec39c83bb0b7a0e9c02288e9034e00443a24085886e024a022c73b0e7202a403785cf07720eec02180eb11061cf44df803f0b960ed40ac88b5002202dc4c180df005a23dc2fd80851442297c05280a7008a3cd4533891514b5037e02187390e76173c1dc83bb01d6220c05485cb007e1cf44df806f076a056445a80b71306004439f89c913b2272c05280a7008a021449489a713c6190430040b78a52123c13a81af005e03841fd87650fae1fb2054c0411dfa1cec39c80a91306173c1dc83bb008603ac4418041000601e439d87390776172c2e285bd076a056445a874501ee058401784dd0a2626e44ee89ab094e26d2054c0410086172c2e7801101361ce439d83b9077603ac44185bd076a0e9c0ac89cb1442297c45a802d008a1d1447b8a67034e295400385fb06c223a408580f51e0225ba04dc0790e761ce41dd85cb0b8a0ed41d78159116a001c07b80f51f320b344d580ff127d021603c873b0e720ed41d788cd01fa03ec4d5893f077e0b4c0e0809a80a701e439d8739077617141da83af030e0b4c46680fb127d010e2078042808b1cec39c85cf0b7a1894229847d134d010e39c873b008622d439e873f0c12080c02988831e62173c2de83b9074e0112021c04302121cec39c873d137e260c293803f091600ac0d6831f02921dfc3eb87ed07f5010e39c873b131622d44c1802b0e7e1cf4304820d00861cec39c873d137e0c7c03c803f0e620ed41d782d3127e02140fb40438e721cec4c588b50b7a0e9c1dd81a711d2260c015804314dd021639d87390b7a0e9c1dd81a711d20adc52a80438e761ce439e89bf0a4e00fc24587310b9616f418f810d136a146434c87e90d8d010639d87390b7a0e9c1dd8085002e069c47481a90032006c015803f0e7a010c4c1848b0e7e1cc42e783b9007a1824441804104ea22d405486530c4a011623e8263008902a639d87390e7a26fc18f8527007e122c39885cb0b7a20b4418882f103221143bd87eb0d8e05241fc869909de047a042c73b0e72010c4c183bb0b9e172c2de83b9076a0e9c0758883010a009c0128157034e22d4474802f139202943a682631251021639c873b0b9e0ee41dd80eb1106010c39f873d0b7a0e9c304874d08fa01140ec8262808b1cec39c89a7007e24a431580a880871cfc39d87390b9e16f405b8883010a11041ef8477031a010c2f180df1f11010e042818d0c4a0f7c01f87390e7602dc441848f04ea06bc39e89bf0e620eec2e585bd074e00ac00b80450086069c47b88b511d20c742948653105a20bc422877b0d8e052434c826e81bf08ec05b873f0e7a0ee41da860103b2084406f812b05323cd44e980d113fd0a664ec80d1140904ae0008231086e025206fca351e6a28aa042c7390e7602dc441873f07720e9c4d3808501be008c05482630bc60d5a054c73b0e72269c39f89290c9602a452240df8e761ce44d380df010a02dc441873f0776172c2de83b5074e055c0d388b511d2029c4e48a45005a192c47b85fb07c9037e042803f09061ce439d80b7110609d40d78731077616f41d3802b002e069c47480a70ca6037c41888190ec502de1dd85cf07723ba2042c00500021cec39c803f0e7a172c2de83b9074e1894315892904c61e9c0ef80230032009c45a896f1ed604aa03cc73b0e721cf44df803f0e6219cc0428fbd116a06b418f85290d922104421875f1056) (ReplayFast.packedGroup 6 0x11f43a4829902c2175c1dd83b50bca03dc3a5835107be029401e81a702d21314098800703861dea052c5e50b5a013201ec04d074e1d241da85e5061202741dc8263053207ac39f873d0e720eec2e7848d0d420f643f088110f3a00f410680eb014900f61d38749076a1794184804d013a0ee4131848d053207ac39f873d0e72084401e80a5814a1df434e894f03a62b3201ec299009a027401e8049000d1e0e46d80a710e91d262f487488eff2b4c1208b34814b238c052887e8efb2384052887c8ef7003410846a18e7a1ce43508ee707351a8634d86a112a11d0e1dd85cf077203ac00480e8853317a4026809d07720e9c3a182988ec71d8c14f42998bce0a642ea8161009a02742e785bd0bc611f43a585e50b5b01ac58a42998bce0a6434c85d502c2013404e85cf0b7a0ed41d385ad0612178c23e848d0ecb1a7c3a5c56308511236487873d0e72247c34e891a85331a642ea8221009a02742e785bd076a0e9c2f185e708fa16b4184848d159a1d2c4d0835115aa1c5c01f839b0c2e0a62246c699074e0ed4184873d0e7e18241f885e70bc60cd40b0804d0baa3ec412083df15ce0b7c24684df07ae1f6c42787b51e4112361cd816101ee16f42e7804d013a11f439e848d0d3e252c3b1c69b12a115b6411883682c3179c2f4816086c315b44cb41618bca013404e83a70772178c13185bd0b9e11f43a483b50612172c28885d50e7a1cec39c8221066a1d8c1ef875300b21d4438384530482058448f891b123a2bb41b08b268ec71754026809d074e0ee42f182630ebf0d441104753813a0e9c1dc82630b7a173c23e85cb0a220f7c02c8453063d1c1e582870716791d463a88ad28e972b042298acc8d3f1d2c34f8afa8ea32b042738ac88e9b098c2c5474b889a114c5794749809a02741dc83a70b5a1d0e2f182628e0f139c59447058b7a173c04e847d166e2bec58786c50dc3112c32546c595f6139c58f469f88962c3a026c5e900991a2609c8047018919e60408238809b179c0264399832e0e6406345af8b8a16f407b85688917122c528427584ea09bc39d839b04ea1b7c4b044b5874e0ed41848b37159a2cd45738b0f05be12d407b8b1e896b0e6c39e873b0a8e25844af86df0d363c22026c5d70baa1cec39c804d06a21bda026c04d096a17942d746558c52189c14f464b8e761ce44ca89970dba263a320cf3303a90a6e39d8739053609bc4be86dd12f518ae58f84e9151516be07a85ae82c7058c1ec461d817e1f722fdc835104116be1a585d70b5d12e639f8739166a2c5459384490a8e12e22d8cafb160a2c0c57c87170082185c01f45af8baa0ed41d3821f05560c3c00e8f47000d16b62ea858a8b1b096c2c5c34b0441048e58a8b0d0e2e048a25ac5e5096912e6766891885371cec39c829b12f112d65288a4d0bc6291438b8041007e185c520404d8bca0132023c9c10776173c1dc8046885f27047df404d8b161cfc39d85cb0b7a0ed41d383090bc60f7c026851100b2121c1f184b50736256c4ab842f0e2e189c314829f15a910be1d383b506120e6c1ef85cb0b7a144402c8b3d15a62bb4593842f0971121e00e8486885f0e6c2ea873f0e7a1cec11d86290442259c4b2833506c31b742174059874e0ed4184873b166e2b3459a8ae7163e0b7c273839b12b61b7c36e8f08809b0f7c1d383b50612173c2e585bd00b208ec07b804d0a320f8c246839b08ea013c291871706c22c62291c3a7076a0c241f1839b0e762cdc5668ae70702256c25cc6df0e81013e1d383b506120f8c1cd873b167a2cd45698aed162a11242c686df12a501361dd85cb076a00740cb8007026e013c0268158809f1cfc39e83bb0b960ed4027860889072cec2ee8b3087bf0e9c1da830915f62c145818ac109122b620b1c7dd0e2e02fe41a88210c6501661d383b50612175c2ea85cf0b9616f41dc821d044203dc1ef851907c61234262847502d2058c06580cd017e0054118808704220164241838115f5120e2e785bd08ea0e6c39f8f11129e1a6c25c4381966a13bc545405987361cfc39e873b0e62256c4a5891112b2255c46d88c5128e23b4241838104d206a41b1861900b1147e25a8523160512d628f84b48b1f09143c788190f61162e2f2858a8b1b1cfc2c6431f8e7e1ce418f89168b1b1d044a7839a8b1729442f1848a8ae708ec3a0456d92961a744c945298e7e1cf44d8869d12ad148e57b84eb14f5147e27384ef150512e64878eff16290f8e1f18a730f420b8455e44b5964e13a454944a78dd23d4c258448d8bae158c26243df832e00741ef80e089170e9c1da8309148a28ac5268a3109131c5c4a2448781de065c0a0442f9e2e3c6a216c0ef032e05d21fdc7170c663b444104047808e03b21fcc84f1f350f96408880709610f8e3d082df05ca29da1efc00707330eec2e583b5026e011c0ac437b962a2bcc39c85cb0b7a0c5453f851909de248a1bbc7170c650d867db8aef06bb2c142e585bd0a322a5c27782e11295058639e873902c10d5e38b88dc863f265c314899082c3058418f869d0d36244218fc7390e7a05841cd869f12450c762778996862b00740cb80cc8573213c40f429f9e72075214dc9ad0dbe26ba14ccacb165e0b7c57242758e760e6c4a086dd128509be37186e10081090e112899f0dbe2672114c0110791089639d873912e6)) (q (ReplayFast.packedGroup 6 0x1640528677007a0eec2e583b5003a03bc0cb869d0eca09ba024c03d0e7e1cf41dd85cf07720874070808101da01240258606808f09d4023808d166e2b5452887cf0d11023613a83a70772011c13185c50b7a15a42e7847500b2029433b803d0e7e1cf439c83b5011a08843e7833501de05f410e85ff0c020fc425482110462070c3f6843f079a131c1ea87db109e1ed440080d70d7e137c2568ac90d1228f206bc2d50529011e02c80a50cee173c13a85bd08ea1a740cb80ef008d023601e873f0e7a2b345738b1f161e151c04684df0962200442787db1d85023601e873f0e7a1ce435b86bb0cba0b543008b3303d6074c3ce87971022213c40387b5095e1a0c148405984ea173c2de83b5074e035c23e8059011a00fc212829b061606ec59b8aef167a2944229835c853700f439f873d03ef008c0778762837709d44b185bd0b9e11f478e85cb0a220ed41d3830b0a3e1c0c3e68453146229341ab8a24807f00fc068cb1900d6294201fc2750caa1f3c2e285bd0ad2258c2e7847d0b9614440fb82250a3e202c01180ef000e1d0c068803f164e2ad425c85470426075c47f81bb11e500fe39c87310e2e139c27684e3008200fc4cf887f1386150424785b5102e20bc4168fcf0c363d1c48040d18e86008c01e836103ce04f45938a4d040627042a389e91432034443d408d80b2258c2de85cf04ea035c23e83bb07720ebc1d3829b084a03d41a5821f0472023c046816d000e008c0d3429b8b7a173c13a847d0b9614441dd85c5074e15a432a829b0f9e2cf41b0834b01ea0bec0d381748cab17142de85690b96144459a8705148901662de827501ae172c288865500b2122c3a984530ea21a26120877a8cab035c13a83a707721d3206bc5cb0b7a144406b864580860d2c34440d78b9616f428882750e7e0ed41d3864500b20c2406b8ad515de2cf438382df073619544ab40d7874e0ed4322830904ea172c2de851100b2121c1d383b50612172c2de85110e760f8c28f839b12b61c5c36f86dd01ad19162e585bd0a2200f439f873d076a0ebc1d380f50696191410f830f0c02176c15186631f951eae00e8763800e0f042ff448980b20c24244864b95aa2bbc59e82df0ec512261d383b506121eac3258449162a122456e464b8b9616f4288864b090e147a405cb1509ce2c223fccb0515ee1ce42e285bd15e615a434f8547133d1fde518806b15b91fd6129801f01991fb639d8ae115d22b7457285470e0226723f5c42902d20332052c03d0e7a1ce42e585bd01491bce37985da8d43184c35046c584ea2cd4309804d0e761ce43628b1f0f62291434f8f290a7e1e423d8c5cf04ea16f423a87b08fd3173c13a85bd08ea00f42e583b5074e2b345698ac515aa1124309804d06120d8428886a18cd6176a1b0c6a10e7a1ce41b04299807a0a62094c12906151f5e58a87d180d629323e7c69f089228e23e6c73b0e7226544b886df132d1efe25d85da8f6300f41da83a7085e0dec18547038b9616f428882750b9e0cd4344847d085214fc3818717164e29343d6c4531e511c0e39c899708a6129c51e4689807a0ed41d38253003e10bc1858703032e1a24003437b84a60c520fbc5cf04ea16f423a864b0d3e07dc2248a39162a094c38b837a8f5717142de86db0ad2172c2888751158a112432547a980460502217c253003e07a214dc5cb0b7a144436d85c50ad20a6c28f802305f603c409e834b085e05ca14dc5c50b7a1b6c2b4834b05351e9e129801f0bb60a840f4476387362cdc39f873d0b9e16f423a8b19129e3edc3b146b384760c52023c01d000e031c023826f826e1acc09c40798e761ce403c42438b8a16f436d85690b9e09d423a82250d3e11242168a38844b0894137873b0e72090a3d0c8110fea105a3cfcae705be2cd2097c3bb0b8a0ee41da83af074e0d2c07a82ab02ea05cc187812f032e001c131821b0112061a322c197003a05b409c842f885e001a254c0171f8509d601e89150c1e09d4322817d095101461dc83b50422005c02887448c8b183c39c803d0e7e19142208647047609d43bd878782fa3b723c2ced30f6919de01e873d0e72172c2de83b5074e0c1c28986be84eb00f4307891504ea19dc01e891504ea2b0439c873f0c1e1914220873b15921d441ec87db109e1ed44008785096212b429f84c70f0e1e461a886fa8f0f2af401e873d0e762b541378293055a1a5c33885da8f0b00f4307891504ea176c33184a88cef00f42ed866109532b2c2ee8ace84eb173c39c803d0e7e183c32285bd0c8e096c23b823b088224541da83a709520c24310877b16062c1456c82df03aa1e743cb8811109e201c3da86770ac609d433ec3350e8119de16f839b0e7a1cec57b8f2104de1b7c258869b12d5188639d873906a2159c37d44a9807a1ce439f860f0c8e19142de823b08821cf42e5804d069603d410f86010bb63cd40f586630cde2c0c5828aff15ee14440e8879d0f3e20443e4880710761e1415182d50952177431044a98e760a6c353853f095219f433b89388f0b07042f08a9c8ef700f479a476590ee05623a4c2d509be0a7a34ec03d0bb50a6633785da82c313bc1ec40a58cd23b2c35c4053807a014a026c73b0e723d0a01ec5e70bd20584026809d0baa173c2de85e308fa1d942ea804d013a0e9c1dc85e304c6088410e85bd0b9e) (q (ReplayFast.packedGroup 6 0x17fa023c03f04ea00f439c85cf0b7a0ee41d3804715f62c145818ac107be1c5c33785db0c2a02cc23a8a3504c61a7c120891e808f00fc13a85cf0b7a011c30a804f00a311f43a5404f808e00fc2b180470c2a00fc01e873f0e7a172c2de8427009e146407987aa809f011c01f8615084e00f439f873d01ee12fc1df85fe809b08ec1104047807e09d401e873f0e7a1cec2e785bd07720ed41d38475008e17642ff860107e207ac028830900f20134027826309161a7c09783d50fc220443ce808d06c2123438b84b3048201943478ace811b2b4c3bf81d0809f16f402685af074e0ed402883090b9e09d423a85cb009d013613a805100f20e9c1da8309007a1cf439f80470c0217fc2e785bd08ea00fc1dc83af009a122c34f808d044a0f8c10b80f3095208443268013059a0732026c047007e03dc0264051807a1cf439f80470c0217fc2ec803f04ea0ee41da83a701f202cc131834b05520aac10d830f03820142059c03f01f200f439e873f0c0217fc2ec83b9076a0e9c1a582a905560c3c00e84a9000e0714108404d807a1cf439f85ff0bb200fc2e585bd098a130c28c801d0301011e2e782750b7a11d401f803d07720e9c0268263008e122c34f807901661efc13a85cf0b7a11d41d383b5009a011c184848b0d3e04a2097c06b161d02ce1d383b50612023405985ad007a123438b824100ca2b3c096c6610bb504a601e836115a61dfc79a40b38f3e2b32046c73b0736254c36e894c80f30e9c1da83090c9501362e782750b7a11d42e583b5074e011c184804d0b5e013e03c8519009e2c3c59a8b37074e0ed41848acd0f3e0e6c38c809d0e62121c1b085230702110c29482690ca60914413885b0f5d01361d383b5008e0c242e782750b7a11d401f85cb009a03dc046804f874e0ed41848487009e0f8c1b0839b08921c5c58c404d874e0ed418485cf04ea16f423a803f0b962b343cf84b5009a023628c8079803a0e64003404d8e7a1cec26284870cc20e0459989590cea256a023c299007f00fc309804706a201e2023c03f008e184c01e8ecf1f3a2bfa023c0470b7a013401f86130b9e09d40464047809a00fc3098047007a094c021821d0de6258c1dc83af084e029621b8238809b011c4b185cb0b7a144401f8613009a09d401e873f0e7a173c23a87b1014a1f3c1a880b3044218040eb836101a32ce42f08ab4814b011c362803e808f172c2de8511007e184c02682750b9e0ed41d38309008e2bec56c8b0315820b7c1cd862108ea0d8478886270d3614a2046c47d00b3159c214405387e20f5a023c047007e159c309873b0e721e42023c03f0c2601341d383b50612172c2de85110db609d401e873f0e7a0ee43f483510442098c2ff8601090e0fc40f5851f07c602da01fc2750e7e1cec2e785bd076a0ebc01f8afb160a011c0528ad900a6258c54e8059011a11f430a817d15fe0b2c57c82b30e02010449d86271269023601f8059146a2bdc02380a515b22c1413a8afb0e7e1cf439d85cf0b8a16f423a8af30ad2151c34f87f9044a26644cd899d066a18a478b891915fe08640be405980a6011c01e873d0e72172c2de842f011a0c142ec884880a700fc02380530c2a1e1a029c047014a19dc01f8ac1160a2bdc13a8afb0b9e17142de83b9074e11d457985690a8e014c51a82630d3e090448c4053807a1cf439c801d0f0e176435b86b9026604b40294047807e09d42d8403f807a1cf439c85cb0b8a16f402385d90c2a15a401f86b70d72144c099812d026a014e1dd85c5075e001c0b78011030d00fe02980470c2a00fc13a8053008e185432a87cf0b9616f428885c50ad2173c23a803d07720e9c131831f0ea21c1c79a84b90482139c51e40538b9e09d42de80470c2a11d401e873d0e7e18042ff85d90e72172c02c86b70d72144c099812d026a014c06340598b9e09d42de80470c2a11d401e873d0e7e18042ff83b5074e0164129801f085e1fd406487a51dfa03d409440598b9616f428885c5008e18542b485cf04ea11d41da83a7091216f42e280470c2a15a413a85d9025d011e13a803d0e7e1cf42e785bd00b2011c046847d01a210940fb8963014a00f439f873d0e72172c2de83b9076a0ebc1d385130d761804780843701af08e410e40d1808e0234068803d0e7a1cfc02c8739008e035c18285ff07e2258c35f84df0ec217142de85690b9e09d4046847d014a06ec3e7824307a20cd43ed884f0fda1ed440081c31556178459141c3895a0a4c341874e83770ebc1da82cb15ce2c7c5878a4516662abc2a3844b056624c206bc5c50b7a15a42e7827500b2011c046847d014a00f439f873d0e72172c1da83a70a261aec2ff860107e23c0406b8b3716522a5c3e784e9063d035e39e87390b9616f428986bb0b9e11f405281bb0f9e0c7c11283d5066a1f6c42787b501ae2b842748a7683772c3c522862b0dc102364b18275007a1cfc39e85cf0b7a0ee41d78253003e010c10e85ff011a11d411c84371dfa05ac213408d807a007c12981e50fea03240b280539dfa1e92023c059014a011c0be82750b9e16f41dc83b5074e023423e8263084a10a4110821d1e8a14fc19a816900a63de40dd81c308a629242ee8a4083871cf40e18ac914562af4567890713423c5c3be41c38e7a1dec12089a1149219d43408932837705f413a8ec4811b) (ReplayFast.packedGroup 6 0xffc00883ca8f7f19ac2b280f709851ef61f886028f63033406387af84f603b23d5c0f105511e963c282908f47050c030479f8a6205623cbc60b1e591e462b280f70df51e3e17082948f0f0db413b83bc8eff17b41f5477d941e28341de477b85be0a423bac32b0ee714dc0aa476b89361d9614181ba8ec70ab40e547618ada1e6a3adc2c303951d0e2f487428eb304dc3abc5310a211d4e27582e502311d4627383d68e9f15fc21f474d892a0faa3a1c1fd03c91cfe16182a68e7b082c16281ca8e7712740c6473987e2137c1f6473589ae1c12398c0f905551cbe0138021193d1cb622481608c8b103c322472b84062dc237ac6ff0dea0dac0ca4729864e060222ec45d0cb51c9e07c82a88623130c25e800309be014c1e5430d86220e84186471f8bba35a238cc5dd1be11c4e20083c88e23135c1e6470f86620602386c011001a2d2a383c3f107911c1638184c28ab315342ac85d28e07000c1e646fb8cd6131237cc0e501211bce10081e48dc317a410082ef03cd1b6624d81ba8d9312540dd46c78bba324a362c5dd1bb51afe0ff81e48d3f05bc0d981850ba51a7626684ac8d37003402f4689804e172a33bc40f079519d600684030795196e1fe83ea8cab10041e346538bce10041f5464d8df6176437c464b892e11d2322c00d079518ae24883c88c4f136421f83c68c43137c2e5c5e70b95186e17281d4873315b41cc43d188820f42303c66d0bb5173e1ab87c68b9710041f645c58bba36f22dec01107960f24295857f0ba516d630185ff066216c629781808b5f0cd40b645ad8bbe36ca2b8c2b305211506256852987e2148e26383ca8a3f10ac26383cc89db07ac0f344e387920f341f884c707ae12e679284ac896b1eec14844a9832e0382247c1e903ca0674246c3230615122e16281fb0395122614880ff0959120e24e80ea88ff17bc12781f903c911e621e83cc87c70e3c0d343df89ce13ac6af43d18e2a193a1e1c37503290eee26682b511e10ee600983cc876b03d415443af802607321d3c2910ede045a1cec0250e890e6e22583d887331aa425887150a7e1bfa069c00d01a50e061948f7686c31cd4364435d8e6a1b1a0bfc1ab02fd06be399871e81bb06bc06e414b835a052a1abc8190f1d0c7e3e487bc85971f243ba429b90221dca14cc8110ed50a3e408875884eb210c3e1406d90ae01b2137c857101d09a641a881c848b213c3ab4243903616d2112c8130b69064e3e9839c80db1d6c03641918352064a044c0890321062e39c818a82af1cec0ab418d836e0632042c0110109086600983ca80f706bc03d41f7804a3eb20ecc3291f45070e0078f4e81db06dc07640eb836e03aa074c1b701d1069e0d881a683771cfc32d4159836a05620a9c1b502a505560da8154832b1cec38941878e721cba0c0c73d0db104d60798ec8825f1ce439641298e721caa091c7390e51034639c872681671cec388408d8e761c3a03cc73b0e1901461ce85b51f061f52027c5df1d0d01263e5839c808b065c063404189ce151c794403f88fe16ec23c403d807a00fc02086671e1600fc0208667007a3d8c0228b05007e010439e803d0e72199c35c82750e7e1cec2e785bd076a0ebc23a804912c61e8c54e8ad90c0215c40ca8af903ae076c57f82cb00f20acc3808a350d3e24d2024c045008200f401f8efb00922be42ee804f15fd0116020803d007e199c7b1873d008200f439c803f0cce1ae416a804509be09d439f85cf0b7a11d402889630f4617fc3008571032a075c0ed8079011a1f3c1ec87db109e1ed442680f70906001c1e18f470986086c29f83350fee1b9c14786810e9d02361d783b50596173c2de84750e762cdc5738a45155e2cac59982b30d3e1c0449a40798776173c1dc80c901da019607b8efc80a31cf4020803d0e7200fc33386b905aa011426f873f1df601242ff860107e207ac05b8acb0bba2b3c027cee51da9012601f8041007a011e33385da808300fc01e86a1007e09d40238afb160a2c0c38b80410c9a2bfc3808af8808f00fc02885d90c2a00f439e873f0bfe011c03280f30046023426f860100f2075c16a83f1009e09d402480071e8e02cc10d87cf066a0f443ed884f0f6a0a543fb408d8302130203cc04700ca008c01f80f3007a1cf439f80510bfe0fc42b886150b7a173c13a804908fa258c0f4823b042a001c1e08011011a04a426f80b30f9e048c1e887dd106a20841bb87d080cb014430a804f076a0e9c185807880a3019401f85bd0b9e09d4024805080cb011c02783b5074e0194185803f004603cc0038963007a1cfc39e83b9075e18040eb801101ad019613a8049008e00f403c802303ce00fc032800712c6080c04684df01661f3c0f4823b009e16f42e7847d0e7e1cf42ff819507e20f0400883d10fba20d4410812906ee0342094c3b9075e08e458c8a5103b22872059c04904ea2c3c0358a44811b0eec2e583b502b204f203cc5bd0b9e09d4024847d0b96146403c87cf06c21f5a03cc5bd0b9e11f459a8a450d3e0d82032c0f7007d013e0238963007e0ed41d780f90cde0d2c32682d305510126023803f04ea00f42e785bd076a0e9c129801f085e013c18580f3000e012430a84750629012601e842f04a619140998048809f011c01e801f085e00fc39f873d0b9616f407c866f05f6001c28c84c10786))))) (q (q (q (ReplayFast.packedGroup 6 0xac414949a3836e06cc0e18aa70bbe2c6a4d0c9cd03da29b24cfc06907660eb41db83a513fa1df409280f713e2105c46787ef14023b0416e81d4933b08ec0d881b3160e2b0c0928a7d01ee266e0b688cf066a3ebc56d4125836206d40798124933328240e189959542177c5854991885626424c9c6cb0d21264600281b3036205b419a801d0042007c00085bf036e17442e3853f119e0d442b4898f00d22634065844108ea105c30787f3043a011c3dc88ab13220a544c982dd157d263619a81b7036608ec10980911319264e2df85d1088211d420b860f0fde1fcc76987b9052a011c4c882dd02c22b424c8ca711e422a42023c5eb008d263e1d283b3003e007418380210b7e06dc0d885d115862bc453e8b1715b60b743a0829504761ed43db80cb1da62144220847507b2058437484df16261c542f586670d8126364f889fd13173ebc500478192921e021c1c597070606424c4c6cb0c09261e0d9816e852f0a5c164498386520c840f3498185a20cec185497f832e10b4077897d82da21b62be81468813102400d83ea8d0f18043018539065a1a1c0c086690599146e436810b10c5145e28d85b90a2d25ee00b8140845310dc11449798bb217540f481e7054e0aac1c3827906520b0416842378a6614ac1f64235846a08dc168497788ca10924bac3db12661f342bf821892e717cc7be49718c1a11ac212496f80460c040f4496d89d212b24b5c59b08f925a62f481e692cf079c1c6832100792596118821e92c702340ca85b70af6061c37f49618af602ca4afc49701d9071600081c503c92556115895492b7087c110822f0456256612882d0921b17a40fe832d064e24340e54955845e17a40fe82130e86078c000838503960c8416848538462214a48fc5e51059214e10e821f10a6247a4a2c5851289254e30a8951872a0e2c110494f8a7214d410c48db8c2a0e3446d494d872a1f3a4a3c64d0dfe197c0ca49238026185448c81cd0392087c1b28922928b21dc059894386d6087a4a0c391025124ee30a89319262109249ac599077a14b42958218926703ec2d082190a560ef2498c013079a109c3e685330b3615dc24983bc925318542128f5d07d60fbc47fc59911fd247e00782310ff2245c48f81cc9243000410f821d0392073448c83651241247e1b2891e924f183c10e492586a205ca491c61511ce0874490c387123f09e4168491d8b0e051a48dc583028d24660e683290391082600582090391245e118800f0ff20ca40e648b9804e22e2130c01f0bde09840f449158afe0ef2489c1c906da072a488c1fd0bd20724486c00103cd242e01383ee9213151c2584907892211ea482c22f0386003c1b781cc9207169c09747cf8b4e1f3a3e3c5f50f8d00ee0a2803a91e7094c00f860f0bde23cc021490184420d9c10e4283848e0a0c10e47d184061f4247fc52d029123ee30982550ebd0d061a0821e91f310d41ff83bc91ef185447ac5f5004e0884479c1e5043a0e14477c32311c523b611088e3043923ae1c7813311d316940d348b78c1e09542f788e9116e0e240d3821d004607a40f282ef11c522de30788b691d316a42d5864e91cf185410f48e384fe0d9c16848e187b61ada46ec1fd0bd2181246dc3850441232600f88c8919f06c40d9834b02d923360db81b11193094c06248598be22162455c8ab145e019c4648a00915706dc0d881b3119a031406580e111560014010844114ea070c56b8a0100d22b6c0b7853f0ac6232c56f48cd836e06c40d98213119a031c002816c919b084c0db81b10366110445581c3140201a456d816d02e2158c23280ef0a7e2b7c56b8a75119713a479448c9846222ae54c85df15c522460db81b1036a22ac43180a7112122ee33784c0917317d41f548b784aa088245ac11907b222ce16587e2912b14ac449c5a10779222633682a88cf30a0433c488385860a92440c0ed10ff09ec10e47298d5a1ca243ec60b0bc63e7243dc0f30a0e199c26048798c2a088410e8367050208e243bc37501650cce29e833302b1216e14480ec8bef18e42fb85da8c7318e40dd4859804a143c1f740fd912623ac07e88ba827f1034302413b8276001409f48578ac2109a42ac6651eb5214e10e8387043d213e2bc857f0985212604c8093050203aa3c3c20105e2079a01ec03d0f0d16f601e85bc8d3f00f434f4559807a15620a4c03d029103ee01e80fa908f00f47cb4381807a0e02422c03d1f3d174e01e8f8c877b00f42e942d1807a0ef2167c2d107520b3a421c53f088210a2420cf13095d20fe29f8f5c906f09043a0483588aa1ff60c8805b0ff906be1c181ae906322e40858888905f22dc0868886905b1994785482b81c60172414c61306a2087a413c0130391208e46788ed021a225206dc6130ebd00f606d803c9043143c184481f81ea05d240ec02703cd206e40284ae9033062440bc23b0199205601181e490271c5c2534811802a3ea2407c019000d20362b18426901710dc2124807804e0fb23fcc231001e07223fbc3c7002210fa351c7170d451fb616f829e8ec707ac3b147e988560f1a3f0c30b03cd1f6e00d83ec8faf03e426247d5809603b203fc16d00fe03123e9c4c707711b7648689090dba242a3e8c01903c91f3e32181868f9b004c1e447cb8baa101c1f6852f0bfd1f2613e81ba8f8f009c0f447c389b2) (ReplayFast.packedGroup 6 0x12bc00988010bb6001c15c865d02d603bc0518a170442284c50d823b06ed13b603b898b018218b44c580770182208404b88cf133621ac2fa8027005e10640d881b30a7e0ac427684c7079a000c0b6833505261eec7898621096113b62578f150ffe202419a8793063e239c148822305aa13b40df482187660eb41db83a513ee019c51340c1836e06c44644077805e106420f81b7036603044bb80771452019c04289fc80ef00bc20c841f12ee0edc1d2846304c6025c1d981b7036206cc0da853f1316233c110899b066a05ac4108307108227ac51182dd1e1221c4417810d00ee01c44344871836606d44508077110d21060338871142518b64f68067143d03064c58abf005e106420f8097076606dc0d881b3074a06d429f886b1406233c56b862d02da0cd406080e1060e21cc53c462d919e2b5c4358abf036e06c400280ef018a29e43168a5d04760b740be81d515fa1e74266884082030b740ea879d0f363c4c3dc84b1095e0a44080882e818306c40da823b01821d0416a82dd026e29e2439c2dd1e1220bc03b807110e520861d981b1074a06d40128137104204e2438c1b1036a019c12087411dea0b5416e8a1713e2143c09d402f8c2a00ba051c067112100be0db81b3014602140174783836206d44ab88e5021622c23a3c4eb1e1119f609b813b004a1442017c097036e06c429f802f012e12942e685bf076606dc0d883a50a7e1d1c33e8067142e233c50088710a2a0c2c4f884eb05c21e0a438c1b1036606d4077816d066a3bd44fe802310b304dc09c82d509be3c2233ec747012e16fc0d881b3074a14fc4f58a4b0ace233c0948a4f145e2244077816d066a19f443888589123233c5178a4b094a17342df83b3036e06cc1d2851514460c2c27582e1118921c643882551dea28a2438c3b7074a098c5218717094e137c273890b146521660db81b30c9e290c38b88c100e221c23a3c0970b7e0e9429f823b0142292c2b38221043a233c0948a4f066a22ac33e864f14861c5c25384df09ce13ac5198fab144519f62f485e714523c64435403193fa019c514402f919226644c780cb018e08ec00e862d0a360e941d9830f094a17342df8511005e12c44008ed31d8200c45688a17152220c40ea4031836e06d41eb867d139a00c401988628cfb06dc30d89fd13a220c401888748c5b0e941d9830f094a17342df8511036e06cc5018b0114f22afc27582e5118900be25285cd0b7e14440178b0114f22afc2758746805f0e941d9830f036e146c25888011da62ae476081d113fa29c44e8883107ae21d401781168a37139c2748a90814705f42f285db012e14fc4c58669014617940d881b3133221644cd851b13d627c4050862d0ca60014013816d0cfa27f2316c2dd0c5a27f228dc0671446146c16e8a290c5b009c329451b80ce291c44884df1ea1028e33484a50b9a16fc0d8862d0fea266c435851b0a26028c0338a47144613a441888918776287a418c1b7036206cc0da8830814721ac4f58a15014627c228dc1b1036a008c0778305026d028e03384a50b9a16fc0db81b1036a042427485131122263428d810b0146237a4c6c3bb13d921ae5018067146518b633481b7036206cc3168a03157e2b5c0338a330196031c11d8005003a05b453c83351f5d18b633484a50b9a16fc0db81b1036606d431689fd1576019c51480c7000a00740b6851314e20cd427488311e1118b633481b1036626344cd862d066a05b4077886b00ce28544f887b713d921ae5238a23143e1ede27482dd077518b6334899b0cca17944c880a1148e293c357862d05aa0a543dd87b71e262144257867f0dcd1abe27482dd1e1102860db81b1015602bc050886a8c5b08ec33281b1036a293c511813b09be1abc794864f148618b425349918cd2266c0d881b513221d0416a82dd027627c40338a22933728040338a2e9323179426f86ab096220047698ec107ae07441f881eb0c09263625285cd0b7e06dc0d881b3036a032c063823b0002001400e816d0a2626344c884e90962200476081d5106320c4038851a93232a343bec5dd1509025e3be80971642177458d40978ac6025a4c7c1b703623cfa3bec77d012e252e30a817c8efb263c04b81b703621df4033894b133223242b18af5119e2b7c59283b3074a2b1c18482df132126660db81b1004211940634991964a17342df81b7036206cc0da83cf0a2204ec54084ef118b21d403888c49297158c51d47838f06252a467c0f5119d263e04b898b836e06cc042477d87660eb41db83a50ac61df204bc097036e06cc4c58a3700ce26624c5c09700d201ac4f58125836e06cc0e18a270bbe28fa04bc3b3036e06c40d983ad076e0e9429f8991012e183c12d8221018a032c070821d066a0004002801f00421104049812500d2280c4f889fd0efa233c45582dd052a1ed40238ed302c2285a092c1b7036203140028221066a2c1c3af88cf131d025e2df81b7036206cc2e8809708ea032c06387f504760004002801d024a2b0c4cd8a7c824b06c40d9806902da233c4c6409793220ecc0db81b103660eb41db83a500420314466823b133a01a404b89fd0efa049407b89f102da233c19a898a812f06dc0d881b3012e024c109800302d926460db81b11322031c22080c5047610ac2df85d10a7e233412d8475133a267c03289a2934b)) (q (ReplayFast.packedGroup 6 0x13344b64a8781ea348a541c4ef05c222d253fc32105911e8e0f587a294f708ec06d435f86be05fa53bcf4b0ea502c6521811901620752539c2f103d129be3f18809108529a60778cf294cf0b5408c4a658286041252fc0ef1ab9297612989b694b703bc6b34a5585c224b2529cf411485294615a81049497038c0028003149529361a6821e949720ac0aac15500bd29262db85c308e9291e17e842e948b0bf435e4a4389d20f62520c4e91e5e25b251fc4e907ad28f612a81e89473139c1ec4a378b6e17042894a35845a087a519c50507d910ce21983bd08ae1092518c701024928be2308432890702442418098945706cc0db809094530d943934a258402078a510c1ff05a1287617e81e294330db41b288e6942f3c1c25649dd871a00f2495c50908f51f861d183b103fe1f8246cc3950d71235e1c282d0886710cc4ee489d83d212340f24893885221cc449489b8032079a086c92b11ae043444d488f911e2364085889c911f0444087888e94270e4c0d34a1185aa078a507c395025d28262bd8078940b09544804a0381f20bf415349ff8406018244ac4630852225421249f781f20a9a4f9c025080e13e41f649ef84ee098a4f5c5770afe109a42bc2b30ef5210e1ec8843096118b62b088570c5a10a21dac34b0769143e28789e9804a0fb24f2c3510dfd1ba638a86e893c70a540ea804d866a01324efcf2507a920fe220883e868308cc1a049dd88720ef24e3c8ff08512606116824b04391a1e1c289808bef175c343427d84fa17da03fc00100fd23e61fe88f891eb23d43e349c58922271a42ac6611389182e3058854910322c444048f791ee1f1a415c0091055268e2f289a28fdb17943f648df803e237a3ebc66f0fad1886206862091e703cc763426191e6098231cc2770c711e1e2f28786916f06c445b48578c22215a441c6631105207e1a5881e88bb17b422e40d38036034a4ecc615084d26de01189b6936703c44d946f187161bc2460c3731181242e2fa890a8813179c2044859872e2162403c5f5100d1ca6297872890b7128c42d48bb81f222ea43bc58510ed1cc630a82208e4f19bc39846e180461b822c4c66f0e4d02262c1808882af16240ab495983ce07a40fd81f912b12756003805d01de0556197815493a70dd44e7c58101650d06309834093970aac4e4c36505a5271e24983c8938b135c26089c380060f2a4e0c45304820a7a4dfc3a307620c1a4dec0f1054d26ee27783d6937317ec3cc49b78be60c140f449b38cd20bfc15349b18cc61a4a3fdc32b05990a5e1d883ab052d1dde24984248de31bc4267c59d025d052e0a584cf0ff61dda4d7c4e709c526b62f985da8f9f1bf432686650f9d1bae37585da8e6b198439a40d58bd603524d5c46b09d926a638b86a890eb04340858874934f06c40d9817093471b2c2ff47ed8d96180225cc4b907b1165e27387ec835f165c0d749a18c261bfa4cfc60f02f9267621b80111016109c4bb884707912656190830e932308dc1de498f84ee08e24c6c0f506760aa24abc339043d23be19588e58a6e056246fc25303c9231630a84249183023c48e48b1850203b226dc4d909b60ef2450c60f04b6088244acfb311fe1dfa448c30504c1221e1f6849307dd21ce2138491085121c62bc843e8fb7100c3ed484b8006212a434c34b11cd21662d581289083002c76b483181ee1d2c2b1882f8bb21312410c25704920b4223cc01108f11d7e07a82a906420aaa383c43708451bd630886f48df70e140e688ef03951b9e30982210dfe095c12d81868c5b1244335884f0cd61bec44a84c28c4313441e545cf89ea12fa276c60d0851063e0048ed6824b151c2578f530dcd040630a839f0692254c4a340fd8042031a04bc379066e173c0c8402f8a7e06d41d285c7036606c40db83b30b7e025c252802f0ad203f4092818f1192184c414835111561d7c0b6823b01de0c1c276806914fa2b0c0808a6089db06c40d981b513da27c408089fc831f06cc0d885bf076606dc2e883b7036a0044464861306a2070c3af816d04b600140dd80c708ea063c108816b8bce1004301412581ea3ed2049c003012503f60178077036e06cc0e1899500d6049203bc07700ce01ac5044077946e01a44f5402f812e14fc0178441083201dc07e84c702d612bc4008ed30e0e0f520b5c53f012e00bc20f807701fa171c2e684a5098e1104000800309da1374310817d0a3503f60178419079a00bc20c83b9074a0edc0db81b3010a0ecc1d680fd13ee01dc04b81b1036a14fc000800313da05ac0b688cf066a266c15882930f763c4c25884df09d204e44f8416b8006000407e81b70366021403b83cf005e110404b84a50b9a16fc0d881b5018a08ec0b58139026e137c28882d5060a0a7c4fe416b81fa06dc0d9808500ee00bc22080970a7e232c4f840fd805e10641dc81b70366021403b8441012e14fc3168001000600340b584ed036e06c446488cf07660edc10881b3075a06d41648f2909d229c45368a5314ea268415880fc89db06c40da84ed027105ae0d881b3036a233c0b6899b066a21640b5462d805e10641e6462187b23c9425544ed89be3ca20b5c067079e12942e685bf0a26288c27488311e1101de017841909da0ee403b898b018221ac01384ed012e159c01784630bea107c22084a50b9a171c29f84c709ba) (q (ReplayFast.packedGroup 6 0x1227e7c02305f607827e6c34b04353d7e3348f5e9f9708ac123821c9f930014000866305860a9c7e3c6fb05513f1633080050982000436b4fc38cc2130a31cc1fd0396071c00086390e853f060fe85e9122218e40f14fbf8cc2135c2604fbd8bae175421384c3098a15fc7ddc52b11253ed62bb852b0b320ef236bcfb5079514f636b853d027a04e41c783089f4b21cc7d284289f6f1a4435e836f14fd0c9e19083270d2123fe47f843501f610a27dac3cd11fe130a7d9c59b07793ec62d0847a9f5f0cb4302491587960f2429589148e9b10143a685fe9f5b10dc1e44a2f8476162a4f1c277145d25364a6805890a318544f146e990a21ba27d1ccd700ce313a594c79d0f762ca2708c5e7138d278e27482dd13c52ca659481d4929b184c4a646378bda18da3f0c5e90fc109f624f827c80ff000c03f4ae98bce3842549c60d152518b6308862c93ff00644ff425d8be60972523c5f3148d29ce2f98a72949b00845744a3d8bde28f2502c60f1409280e3338a0293e7184c526482b802a20aa287c5e713e509862f387da818317c4287405f81820982004c00901c6005402f49fb865208420f8c1f103de27ea517c1750726098a219c4330abe28ba7d0c53f066a06240ba4f9f8a7e05d2219ca2f0aa610ca7cdc01f000d3c060e68f0103912bee12a85ef03c9123621788df00862334246424b84960b42466c5f3003e094c4668a7315f53e6624f8764944317a446f801f119a09741008a20838b071c0e281c89f2f18447ce489b8bd2080c44d4f83803e184c2f48f829f1f083400581ca95f7237c129825d11d9271e2328021138d2b7e0108ade8f7b03bc6d746318c621ef2553cafb01e22a9a6c9c0ef1b252c0e3098b029f1b110425c4f8b8fbe1f8c3dc8f899e760a363bd828d1e411ef67698ec107aa1ef40e84f83919a094c02188df043a0d2410088e29eff139c7bec2df13c7278c5374f79888201624f2c61113c9016630880589c9703d47254f7781ea390a47ec6950d1e0ab4361829111fa1a9a7b6c5f310593bae2f28f7c942f139c50b84ad10022024760831f051a1dea0d6c6a707e21b0c30241ab835606b2146c2ad051a3baa0d6c1ad0205285e2738a171e413dae0778d5e9eb703bc6c84f558c1e38927a9c6151bc50976181825d03d13d3e30a8e6e9e8f06a40d681129e8b3a040be8e829e87126c79a4f3f8a8e11244654b2385ba2c8a246c34709193b0e1658f3b1d853cde3028f35850e06ea677c0ef19dd363e27382df1b1e12b241fc83f09613cce30680d495af185456b49938cba264a798c17d1aa1259e2f489669e5f1974365868e9e4b19744d6474785c21d1a14eca61053a33fa78ec6691e3717947b14f198bd2080c46f418b92a6062a4a6c94d01b53c1e2758f069e2f01ac0338c1e9e2301a461140eb850a03aa786c5a301a13c1e1728ae09e07198c2ed45738ae6087a3dec1eb0f793c0615681eb1de13bfe1cb81868ca30b8427588f08c6319443184efb81de356a77bc0ef1ac93bbe16f8f049dd73c340e54ae18a8e26a457084b09dd3051408b4ee781de365a772c0ef1b513b760778d729dab03bc6be4ed18cba3d8a767c0671825225630688948edf1dbc1484ecd80ce3312765c14505222a6654c81049d93154c4ec4ec789f20fa2762c5a3025d3b0e30d80ab0ea52b5656a817c9d7b03d46564e6781ea318a6a3c0f71a8d352e07b8d4a9c23101c36985fe938f0fac4e383ee95ab17642ea8e110d960f6c35bcad50d6d384636589a30c0a0a1c3644ac39586214c6074d8f9e262a3a678c0f51ccd2d2e0778cf6967b03d46934b3b8ada26a2424c58310912ce63088428966f01ac0348bc2966b03d47084b3381ea382a598cdbf0cba36f247ac2550c1e23d2597c0ef1ad92cae32e8b2a965b14fc4ec4b2b8d961a4a4e3c99908ca271c4bb4b29852a08ec19a8730964f06144244b2383a61d8c14848e181ea394a31bc17d0c6e18f432e89a30d962382590c3f1007528ae5158b04963f08c40e64b1d8d961ada58dc0f519f52c663098220962b1b2c0e6869313a61a42589c2d110422c3e1a3821a961b0cfc119821a961719b478549678e8607f40e5896703912c2617281d2960f260c01e4b058c1e214a581c853145708c4515429d800608c448b81cd053a0afc410821a960303dc6f94aff81de03dc6c74afd856a376a57dc0f51b092b1607a8ac494bf03d452f4af99b0203e46ca4af781de35a257ac36505992bce1728d2a95e30ad41484aef828a041244ac005112a118c017842895db11bc22f83bc95d3142423783ee93ab275402f49e58ace109a4a6c94d0ace2792573c79d03a52b960018a01115628aa571c0f51a3d15ce10e83350ae52b867898838945f10a4517842695bf11944cc892895bb0b745474ad985ba3c1256bc00515252b5635e839112052b4e20c88b911fe242a567c2e113512b3627b83ec959723040b84ac99a4203e469d4ac7899a12ba562c0ef1b012ab607b8aac958310542584abf81ea348255ec0f701de358a55dc0ef1ac12ade6cc80f31d152ad607b8d00955f03dc5574aab81ee2aaa4f1cf3b063e278a558c33511412abe0778d9e955b03bc07a8d82955703bc6784aa781de3612550c0ef1b112a7651f8f2512d92a663b387b2952f0dcc10f4a939142096c23587ea951f1e743dd89e29517) (ReplayFast.packedGroup 6 0x5c419a89cd07660e9411d82130c860954183802d021e028c3a089fc80e706c40d9802f02de00140db80c70d3e10dc20d81b1036600bc0b8816f000a06dc062869f0426031c23585d1076e06ec22086350c6e03d44e685bf074a094c1a88897025e00b4314807315ca27f4087857280e706cc07e811110be05140398071104622f2016c1b1036600bc0b780050c6a27342df80f70b9a18dc289800301fa057c0be86bb134e0f2c2fe810b112a04444ed885f005a01cc03889d709d222fa42fc111139a16fc0d881b3005e05bc07b85cd0c6e144c07e81b710ea06dc0d881b310ca01d44334111939a16fc0d881b3005e05bc07b85cd0c6e144c07e81b7036a221443188610222217a442c1b3036a01cc0388884912b27342df81b1036600bc0b780f70b9a18dc28980f5130e27b234fc637036206cc017816f000a2c9231bc1b1036600bc0b78005000605c40db85d10b8e18dc06380c508ca084c048843f00061c4a31bc69f036206cc017816f01ee001400189cd0b9a16fc2e385cb00aa194c28a863709b91a7e0d881b3005e05bc00285bf0ba227842e8869f0eca00bc0d881b302de03dc0028171139a17342df8f5d042e403450a469f805e06c40d9816f01ee001400189cd0b9a16fc0db85d1076e024403b88950c2a3d7410e81bb0d3e17d450ac4010b96176c2ff86ab0a291df61a88b1700d601a40db81b103660d4450d8a4f0efa02424edc0f701fa298c0a289da941b10ac20b48d18002172a467c5e71ea10f761ee83c8913300842e54897939a0ecc0db81b1074a233c46483069117406c0d981b7010a28ec0338a0c90df003476b410f81fa21bc568410b8216043a411c0fd07660eb41db83a514d60b9452c410b821603f2087c0fd036206d4411410b82160444087888a821703f40d881b5112e042c468478381fa06c40da889901fa06c40da8782940319a40af49f180062baa4d3c5cd0b8e199c32e84dc9333131c54e4987942a03f44e683b303620eb41d281b514020c1c16682b50219226646a810b1131234e2f286c08efb084c062469f876e0e944cc88d28a371c5c4ae40fd81fa10ac2e685bf03621744017851b01261a7a28dc02f01fa10ac4e689f100d2276453e40fd939a1df454681b7036206cc07e8a7d130e27c401780671eba288c30a88c9119e1104232901b02de29c400280c5047605f428d498b84aa249a2a0c5410ea1261e4e680fd131629f207ec41101fa405a0e1c5e71ef503f64e6877d151a06dc0d889a7152a2a040e1802101fa031c0628a89088208ec20b87ef05720ddc56a8a90838727344d381b7150a10443be8a8d0b7e06cc2e885c7164a00044c385690bbe135c1e681c314d9261e00289869503273429f8547150203dc4c3477d939a1df280dc0f70ac6261a80cc3f10431405e4e68a2300d629f253cc5e71615234e23182628a37273453c88d30a360a7a568c2e115a140561a9809694eb19b41a682aa91a727345488a7105be29d228dc9cd0a36234c5404b258b7e06dc0d885d1018e2c9406249a7805e0d444d34ae7851e2b9a809c4c7117540463078f2ca01f0b5409b4f0b80020f2a592c25b08e9029e0db81b1014d2c4633585ef1e15261e0d8898695d70f142614a1f943e0ac451341c3838610fa56dc6650c22057a530c1ed03a1279e0dd87ec939b03bc0d881b31399278623d865293a3100410c40c18802030231ac1b7036a0034207805c8bd717ac35c86350bfd2736017816e921f2b6c53082b51621234e27484ef164922360fe85e903c521be16e82e515d51e0e08781111119029e487886f014e234a07ec1b7036211c407e4093836e06cc04940a5875a0edc052462993ae27444f089cd0b9a16fc1d983a5061e14640c389e705ca13bc14f87830c522572806c5bf0ba2179c2f1847ca01719a4153473f8cc61cfa804c57f09b93ffe0fd82bb1ffe072a803c5a10a2907762eb81dd054d26c616189b0a00b19bc07c83891fa528a645983d6943b0bf45148a028b0317cc50e454d811a06542a685811fb5400e0f3827903d14006046896109aa02ca298c5310a6e13027ffc0010006079c2eb82a691130a1407645498a5616041de433d871a0e1c1d0839f05a60b2433182aa84df0cf44444225844a09bc2a44ffd870a0c3a7fdc307061617cc0f24ff99ff2010c466834b06153fe6183830f0696162c7c2803d043d3fde1b9821a9feb08c410d4205845608140e44fc78cc60b0c7e34ff389d612b2291c52312d93fc655c81129fdf0dbc0a34fed86de246a26ac4d51f853fae1bf819091af0c8446b4a99899a0ad454c8af093bb0c844f989dd1eb1097e12f896e9fd30c1401181e69fcf198c154410d911e043212cc40b0c05093e12781ff03c5092e12c824a8507183c2f782830c8d3f9602f849508ea17d446f81ff03753f8e1ef84e91bb91e9e30a87a7008526464c8847c9fc318541a1825104413f7e00981ca9fbb18544ad4fdb8cde03e42614fbb93d63eea3e4c4950c761f227ecc615043925ee16181c691df03e443d850705fe26cc4bd88ef0275071612381c4932b1c9c4ca8588952f2a5c0b64fd78a2e145429683ea9fab0a0404182389fa70e3c1554fd1845e0afc10f85d9039a000c15441c583f2071218bc353062d27de33789f683c3007c0f04fcb8cd20aaa0e2c22b1f9617540e24317862e)))) (q (q (ReplayFast.packedGroup 6 0x632592c4e709592c865b785dd16e5097600f825c963b0e141c7816c962f17cc0fd82f103c52c4e2298a3a960f2e642ee8b9a960b0b9447b47978cd61e5a576c30b073e0b32575c2e91ffd261e15d803c86b30fbc32d8986832709ac1ac819290bf0d9442f4ae58b3612440c649518456254408e4ad38a720602281c27907620e8c30985c6881316844454261801a09843228121081214ac2bf85a1138a063209cc4010bce140c33383ed07ce0004002805502721312568c40f00c12a762f28b1c87d3142c23083e8952f000c1488ecb0f6a131c1228b21079503f6207800d0c8a03f44074a8585522a141554a9580260ebc0e482ad03d62bbc01d8a91898e4062546c1610f0b1e143c744f38cce130c260854b09e60632544c563086e10c421a84d1031a0f84418c5a50b5220c21f0c17502de0da448e43c18ac6219c1e0800715120efc1f084be951310c421a83cb09a2063427e846107cd0f0621a800113e20f041f685d909e221d2542c3210e62239c46d803c950301843b98218903b17d440e4a7d82022642538c9190496249a2e8c8b9100e12442e84a6d81c2256c0664a6b8f9218223dfc16f13b605ca098c13102e902263df856510520d44044817294b3087c10e8347067e2962531c351114124962b3892494b3091c08e4a558abe066c0b74a4f8fae22147ed4a3b82c213bc3ef856d159d23be07888ee94670aac15185d90366087a513c2fb0f8d288e07a82a90ebe00f21a7c66d069e218c1da4a1f864604724a1c1a70e8b005c3a243638aea0d8c0bf493b8b9214bc403847c8e07009420086530b96143c2d0845709b6063421a83c688ef166c23d4427926624ec675408d811a0dd44a1412989a60f1c38185c30b6e0f6c23c83cd0e0a000400685d70bb219ac3338427149211dc12d85c307b616dc2e08519149211dc50f885b01da191c1d18128943f065c0624a1b8bc2392250ac1ed13ff0b7c49147038e0612fa198c0551e1e05ac00083310b62172a4fec52d031916fe1c285be93db16742b44897912e1cfa4f0c367069204721b0c40d07950c6e18d836093bb000c1e447ab86121eac18749db8712069a4ebc84b0135273624c818c8147127405149a786ca0e1c08e499d8bd2008c17d86630ba6176a4cdc4d10319264630a805901b6159c1a887ce8b6b17542da49879e3e21843834979836a109a4bac00109a214ec1e5496785ca13bc08b486b89ae21aa4adc49711111eb627387ac92b30eac1cf821f0436183c131495594aa1e3a49dc2e11f0d217642e8357070524d617082dd170924ce16e82df19ed1cde6b88d7d09ce35d2139c73704e60122498cdcf0bbe3982494c5e119c5248e1588ef09243177c6d449159a820ac4728462b87560ec416641398b3615dc26886fb031a06d431540778272050429b8076921f00740cb81388ed32bbc0a28ff10ed123be4778507014a05a43eb4091803a024247fc025146523e616e88f783aa3d2c08c439791ea16ac1cb88cd00be061a47ac5ab072e184c307812e91e70cfc54b48ed845a091c10d44898f6a2004244454189ce000c3da87bb1da63c4c2a048e39e3e202c2638f8c91af102c1e448bf8b420f24248888a917b198426b86d685a30f2421d82d08daf1b5c26048ab800a032244dcf3903a100b60168ff8912f00b47e34895805a3f2236bc02d0dad224e0168b06849700b4125488b805a24522a4c02d0a9122160168fba90ff00b47d24875805a224a435c02d1f89219e0168fbc90cb00b47ee4863805a2772430c02d1f69217e01688d690a700b447f4847805a2642219c02d0865208e0168966904300b447a47b1805a2c4a3c1c02d16091df601688528ea700b456946fb805a2bb2316c02d0c59136e01684da8dbb00b44ac469f805a267211ac02d04691a1e01686868c6f00b44ad4635805a2082314c02d0df5174e01689788ba300b44ba45cd805a25522e3c02d11d916fe01688e28b7b00b449a4559805a248220dc02d12650ef60168922876f00b449d43b3805a23e21d6c02d12510e9601688f6870300b4498403d805a00f2168c02d0b7906de0168558829300b40a440fb805a03ea0dac02d108d06ce0168380836300b42e9418d805a0ef208ec02d05a1043e2188424814f00b4053811d021e233a08ec3fd08620f22088c02d00420fa4087cfb50851043630d8f690959042e3a988190c3503f644d89ff023a0c943b940a7878a1092052c2ff1f95028e04388b08143067c3d8409381d2063443f4091832e121c042c13900ef0c940ac4073805a03cc00684030a0a0fa41f685d707ba0f2c479884f092213447d940318882290a017c5f31e9900b60d881b3005e05bc01680930c6e00144ec8b2500ed00b631b81b1036600bc0b780f5000a000c0b88335139a16fc1d981b7075a17442e383a500e600b404880850446085c3be847706a222ac118821301660b2401882d506163fec14a815f02fa07ac3d986b10f26028c0df86dd0142289a051c1b1036600bc0b780f5143e01ac4874031836206cc017816f01ea0ecc1d682c9139a16fc07b85cd0c6e144c07e81b5021a287c0508783014d00b603981b1036600bc0b780050c6e03d407e8077133621ac4458f5d0c2a1104016821d014a1d0c01882dd14a62a3a016c5d10c6e16fc01780771eba11f40d881b302de03d44cd888b0c2a) (ReplayFast.packedGroup 6 0x200427487ff0ece2ae412280050006051408b811505aa0fe41f883cb006e131c0818aef0bd2079c0f58035019e027c03880c701ea2e6c42e403780de000c1e583c91f5a131c2158037009317bc0364037828a1ffc3b3810315de0d6c4008ab909d2045c189811506fa06a416a880304d2091476983cf000a014475f83d9015a113c0c880370f1a25241ab85b30aea261402480dd006a033c03d826d018e188c66240dd80920ab40f58273032607cc7ef862320690146122800500a20014067809f018e03d45cd8cb305623242018c8011da600c2036c005147a09544c5860f03ca1bcc2df822080a300d40f58968806720047698033148500de3ff876710022ae40a2810315de045c08a835b06fa06443c0817e806713a44008ab9048a00142208051006601a4209806b0886111c0368215028a045c08a837d03221e243c689491eae26140d583f1007600dc13880dc835705143ff8767000a000c1e583c9098e040c57781ab06260d6c1b1817f0b66012411e80c7194628ac07a8c850562326211ec1450ffe1d9c40182691002091401580cf014600d454a826b03e609cc3118db8842b345c0bd8c6080db2004769800500060f5c1f8817907960b7416c82e3098e01b459e8e6702f7096c066406d8ffe1d9c4008ec1157209140a2810315de06ac08a835b03221e244a48f5702fe16cc02481ef03a2099c01a403380a21104274880115723b4c03683d707e605e4171803302f6051408a8595106900ce7608ab9015a02bc08a803303a105ee40084e91da60f5c0bc82dd07e200ac10a41799d822ae408b803303a501b622084e9000a01b46888d170c1a202c5ea806715263182036c801157209140a28117022a1654056806d08aa0fcc242803680db0df43fe40518882200476984e90ffe1d9c4198ab90056000c75f8453089e111451f83f107ea0f2c263805100da05e40a28aef022e045418982b1056e0df459981910f163e0413a831b05ce1a8c02c8b3482f3000c1e480051a2205e4630406d90023b0400281ed03a6074458482dd047608f4066806d18e2319c78e8c6280db1ffc3b38801048a0514081803500e20374036875c80a320047698a3f07e213a475f8ab90ec601440bd8145022e0454171819100da1e220bdc00302f633fc7d68bd282f700ac0bd821580060f240028e67157e05e606680c71f5a10c43d74051800620047698a3f07e20f2c26383c907ea13a4789802b000a01bc028817902f6399c06680c7157e10c41de8215110105ee404831f10023b040018b2282f32c6c67f82dd1651014640087ff0ece2ae4122814502062bbc0d5811712ce01c40bc817b055a0c4c16e82e3006a07ac0f78fdf00a22acc5518f1d15351d8e00183cb098e1ffc3b38801048a410c630903f190a05140818aef00e21d8c01a504380060f243ff8767100209140158005019a031c13d849d014603b47d68d11152a36d2820c5dd1bcd40fe0028003207e3eb45e18b9b178140fe6458b9b193928ae5158bc2a07b00140018822a07716842d1864ea073177c650503788a6112c74850359bee378c2248dd690bb2f041588bc4835f21740d75033892a11ea818c5e11ce540be2f08e2695fb124423e84f70319037e57e8e4901be370a718cbf505ba30a2249c4930c05368e0f589228e6f1cdc6d18e1d09d238c26d1c4eb09de38526c1cda305be360a816c5df1aed0c5e4a4831695fb2bf415882b31a692bf657e8cfca05739542ef8dc6a053177c6c250278bc23a7a812c5df1d29408e2ef8d508dfb177c71b4387872a0e1c37b459d8dfa167437b5021870e00f247ec2e111f9086610c82c88aa3166c2a884570319407e7da901d8ab60632469c3b7086210d42de841b1eb91bc607c82ff014a141c37888d29f77280c17e85f31f75234e33788d294470d2c2c58a23043d0c0e18182f102391bb615e82c102391bae37686ea88130014001840907d9406e33384c4a03304ac322840f118e3e3c1068087202f1dd4031500d8c2a1df2801c53506c13ffe12d821d014603223bfc0210efd1a462ec861302ae1a4252cc3a9046629627fdc0270bea07927fcc563101a108c2ec846108ae130c26287bf0a56160c0c64ae985be074a198c5e7080217fc57486cf0a6a0cc2384c709087d3fc627782e513813f7610f864d0b0a0f0a7c3c4011f0d23a6044835101b6001c0ba80bd072623a2676cdf1056a371a399cd691aba0ad46744593926633b2121c7330b26090a7e5c38f023918ae31581c68ddf161405944a38dde2582144c4a30512178c0dd4fc981e6008c33782fb1f760a9a7e3c5bb0b92144a7e2c0fb07913f0e218818c8b3f00042cd859f01992dce0018001060a2dca143c6cb0baa268c302828704213ef62298a409f77260c3934ec589ae3f0a087c457021d0e2e35e86b907163b124c1d00303d2260c4d34fb5898a130c7d9c4fd159b134c0c64693886a10c423083b30be22b340c64297852e217a292c5d70d25052e292814a821b13ac0864fa58796268c24d84da9f1b197436586bd09f614340c64f8787da22fe45f83ea9ed30fb480383ea942716a40618a129ea3126c44542d180220b424f8c4d70cc20f1c4f883ca86d3275c2168369028d148e51f83f10a4533de0098ceb8046208a4cec0f113392e6e0098822970b007477e4b73827a0ccc35e4b6f8afe)) (q (ReplayFast.packedGroup 6 0x2b4607d8228957f3aa438b8eaa86b30d6477e486781ee219a189c4650625161e2c387be95673f8408e4a9d80020f2254dcd99174605146a04a8994da06324e6c01109ae1c4453689cd07952a0621d87cc94db134c23c4a4d9072291614d8ee89457170c2e484dd13db0ff41e583c70002124432d49858bce10042514875821e14bc0c6859910e9214e07985188e6b1cd442989f09307179c7ce4981886a3f0a2a8c8c50aa227623bbc777078d25a62b582248fab0c7c3c7427b81360c54063827b0fa91bee01286530a1e1bea4a9c0f1032e10b40b682a306de21b2443cee91e461a72231c5e7110e118c1f648678ac6219a4a0c4b11e463ba2358c6b1128125462ef8c4692930aac1b282a6890b155c242476185ca1d8430d493b85ca2c243b0c7610d51118e203818c814f118c20080a71e16194a053c60d08c6029a054c38d070a0e8c1cf80a883f307e40fd811c921f0b1c08e421588020852474c3cb20120f2245fc343023922de3ee88030a450e6e16f8b288493139c1cd403d8492095c01e89a7043d218612383390239217629a88ba90b3142c2cd8faa86430aa4155899506420e7c16946b389be404a2a6c1d508821aca137c0f90a9a0dc413748499fb603dc2c48fed02e520d622580408ffb139c53747db89d20462223c447054d1f4600e80cc8f530ca44d342338466256239dc0870e751e361ba898e8097012c25080ec8f173374742844b1d2d075e19181d68ebb1854029845b0eb91e262ec85d50dc2080436886bd01d618143c0c52d0a2509f62ea82010da218042ec8b1704fa23723bfc9ab12e211ac450825b02d2249c05180ca815702ac47b80af116902ae05587e3015a0f62055cf3b0156075220fc2e902390f7642c816d02ea15f44f64359800a000c21b8f1f04520d64211812107ba08dc1fe846508c221240c64359800a1a7c2ea841f06b11d8e0338bfa8ebb3c7c114880b091327ac299842988d206321efcf1f086e12dc4ec418b87be03dc0c5404d85be01321efc0f501de175404f8005000617942f483df1bba36fc6b58d091b9e13a416e8a6f05963cec08b8ee903a6050c2448b7487bf17a407a80ef0baa027c002800307be10a46e18d5d19f636c41728a6f05963cec4b38ee903a6050c5b3848983d62b42214c0ef013e0f7c2f485e50bc610a46ec8db319fa357c16f85d7129a2ca46ef829b159e045c4198488885303bc04f83df0bd2178c2ea84291df636ec67c82e114de15041658295052216ac08b8353091203fc41984b91f7a2b3c2278096885303bc04f83df0baa3df2026c1d5009a3c820c5c5d70baa027c55e8dd502123cb40af85e901ea145c6f78b011b6e371c18684ef05ca25346fa8a3b0e2e11044ae818b0851133e267804308820cd454646dd959e20e4419829b0cef122408b462387fe13c41f645ff85ba0b846df45bf886e25c22d9c467031916ae27582e10231168e2668f148b2b0c0c36e457592a604ba27bc6051e8617fa267c6151eba1fd40b4804289473cdc2ff44858a960632238c6cb04e21af41c884ce88ab13dc1f3444793060aaa113c659044d104e21f857f0ced075e13c81d704210fe608b8f4b03a90fd658c83410c690fce18287a887d31f6c20188be87830034540437d803a29b21b1c57b03290d6e2f28f8c86af183c7ff431b8aca23a2189c0f71ff10b9e29c893a85c70c8457642d9845e2542048c0ef012104462328110814316ec05042b782123f8a14ec0f707810a0e07b8a8884eb17cc522427381ea3ee2044c003011109c632e8a9c84db00941f4411b81ea046a135c0ef121d01ce00d807284d3091c141424f8bd2093a102c00b0409099e19c8fd084bf003c581423d864616fa10ac4710efd07ce1b584a283e315e457240a581e202920d5c5e90fa106a62f7825e832716ac77f41918be229320bfc60f130105ee02f88b682f307b40f841678d9619743478371165503ae35e85a30d71015e250805701d5037608e8235040e209a01cc03903a1027e002800300e3179c7c3406d879217947d289a30d9616ec79b40519f8e218201bced302f20f5a01ac00502f500ce297818c806320042748ab90066062408c8115028a00c401a803700a201a403882dd00da3442038cabf00db059c7ae405197aa0b7407a8bd6806f200455c84e90066062408c82d500a217a44008ed309d200cc55c8189022a05140188035147e0fc401b403590022ae42748033031204540a281191da600d4029806d0c1e01c475f83d91a2234f422982dd18ce34842ef829c80db20042748ab90066062408c8115006a014c0a28ed300561df403680711d7e33fc03dc5df1a7901c668b82dd167901b6036806b00e231840b288a080e3001400183d705ba0fc47338fff079101b668882dd05ca178c6908f4d1a85014e30a880a806b200455c84e90066062408a814502320b54769803507ae2004769800500060fc47d6804900a63afc69e8b9b0bbe33fa029cc6d00a317a4217403589d2000c04e806b07b228fc22983f11f5a22dc69f403389d220047698053006617a400183cb098e00cc018803510023b4c27480511f5a01c4036807b00d63ef469f407b98da3afc6334071806600c43fa405180060f240158005006e0334063849d0f5d00de00183cb098e01b401b80671f7a2f7a01bc0051736317c2ef8c6a806b) (q (ReplayFast.packedGroup 6 0xb9445a50738bba32c2838c5e11a911d2636582710e921ae2837c5e1174541b62f08d9886c70d8c37b506b80d6013a4c4c5e5131141a62ef8e4e9d4f177c75350678bbe367a753c5e11d4d33662ef85e119b141962ef85e11d25218e3368862a0c7177c66250618bbe2e8282fc5e11ca112f63358561097941766f889478bba37b237ac0150efd023e2b389e500b2023c32644bd9eba276437a8435138603ec25e40c38c9a279402c8567128e023e1a880db1052030c0478170946b13a416e80aa928f073c4a3408b8136022c4eb494793ca10e42b380590c220d041a880db020228d44a3864304c524964f28925011e20a2058c2dd14de2ca41658f3b1e8202c2655c843056212d24c8c5df1b211e3616e84e9053d19362b3835101b620a43c68991072a19322a8c5510c2221d24e3c34f1955137629a84dc8d8f17c44e3455d8d8e323a2a8c55d0aa12cb64c08b2ca0b732240538c90a0b32fec0538c02a0af3bac6e750558bba3732421cf131e82139c42150538316176a2a8c9810aa141460718532a09f31fc0be8c80a09b10947ae504b8bbe3aa26abcd5502fa355a824cf411e2614a2823c5df19b53ade2ef8eb68a532c942948750a08b177c65850438bbe314a37ac4310afe158437a503f8bbe351281ac4c70c89408630d8e5a90eb17242e080a7130a21d457a501d802210dc0da8228a03317842ef8e808d6b177c61842a58d6a0a92244c48912f308a4008843712f2202a244c2291e3e202c4e28488a027177c72350098bbe32ea2aec4610aba3d72801c5df19990e1e1a689f31eb21e341c34fff8bbe39e239ac73516693fe62f08e589fdb177c72a4fe99de615c27f1c5e11d59249e12d89269fa30b9430d879b0733175c2ea88050731352e6a5872d15553f160798b849f8700343bc4fb989ce27027d6c24106ed3eae45481d493971e240f4848d0d9e3e2c00289cb20153e2e17e844703ce000c2fe88e8891b19747c5430191be1234217825305de0c042e34387870e1bdc2ce81869f1b009c0b586890ca612542d0882108f53e2e36581e894eb009c04f8446943b007c77e46bf89d62422126c01f049a1afa430c0f905fa28747af87270e0a0d0c3688581823a21840ff858090c7218c53a4f8788920f527c0c4db0d1d3c3e4e184d914952bbe0108070959b3d0475f414d881e0532560c261080204ba382c66907160aaa377c66709ae059c79786ef12c21c12318c2b105210bfe05282ff07150ae615c86308e1f131c7f9416b82d63c3c198870e952311240204a0f89de29321f4c00d00360fa244dc4e71135218e1a68863055126de56083d88ba317443e647ff89d629323e4c5f31fd226dc4d980a503fe1ea22f5c7ff0ece2bba13ac6cb0cba17cc17e899d04ea03ac7e387810bd6128a0f4c5f30d721af40758a0f136e07a47e3878115991426365865d0be6009c34487c90e9a1e1c28481ff1522136c0b34f4b96761f7a526ca4d13511f2601386531ff61f240b54a918be60c0c08e88d90f8d111e33482fd088d285e3768fe6816f13a416e80b68dd713a416e88f0829b0034572814d11d104be2f2865d0d9605f4143860507420c8c19480eb0d7217ac4c986eb025d244e0098f8b0026285c5488750912b13ac1728ee91e962c221c8c6cb072209c213ec5f30cce176c00981fd173609f47ef891310d60b323bacf8f0c8a1dd444a49f7802e001a44ac20d0256103c80c811f13361274031474383fa0b0c44a897b0b12084c3a148b391663ba24b3c16705922caa446c88d204224423bcc86b0ef11ce60a28966862f0c5c14843918d7a0e4439e83068c5327dc31485888c3b3afc224861c851f0d2c052415583a61e74147829b00761ce4774405d82aa0172299c5370a66017237ac66b087e135c268861110fe1bd25b7c49116dd3df616f82dd1b3500ce2cc803293fb16644fe453d8a5e1b3429e4af392fa05d22c9c93315e6164a2d3c2dd1e7103462d380d09e733ce40e94f438bbe2e6279bc5e11a513c8e2ef8e62910b178473544c38cce130c442901a9e1713ac0028ed315723b041ec84410215254e1a589528a6314c40a94a0980f228242698fda9dff1414079802501092a764688712939f0dd44b089d886270ff422b8313079120be54e880c89e7199c2798557098516ce07b882f1019116622c85b286d70dac4e74efb8022026277ac4d30ac61f5c7e287069ccf0db416983b1047110a620583c6884b116c2144313800210942ea83ea826b158c4068423026a0c4a69fc5330a5a22ea68bc5b70b721372684c8c513b2166c22c84da8a97152c0948422836b23140da89d882830ffc1e34085810a0502667c0f7199e12641df83ff203a12fa25bc4b713853356079801d00ed266e2bf899a967b175c2928b3d0d1d011600e8044999f15e42bf84be996700344084c6d82d23d72633c66f01f22a121b8c87701660dc41d74bdf999e335438b8cd2967b0dc40594b3589ae198425e480f801a203a581c2dd1d952bd62e589850002400a4f4c3af12322bd21f6c3ed13d200143df4b0184823bd2576c43701ee0f82572c01700c12b36000888a953b176426144218a562b321edc5c7043a24041d18238821f043c27e84f11302115c1ed8fb3078d043e27e84f11302043c2ea842107fa2a7432d442189fa13c44c084850845043e08784850841) (ReplayFast.packedGroup 6 0x186c15888a88993027c57f44518b26184c775820f036e016c26480ef06a2036c450823b0ae20ac483f85f908a236b22fcc0db0476184c77584490f1a177c77245718c263bac14589330ae22a3c2f08f7b0a4a3d046ab87910892290a264c20f0b26027c26482b101b608ec2ef84511eb513262c9809f0c263bac6778d3706a2036c275823b1fa217847bd8d3488a30b747d543f5a0a2292a1c3c4d70c89083e0db859300b6083c3098eeb070e0fd455680f706a21d4472d88a10f3a13bc5668e5687eb0e1c309820f0b2603dc8458e44870f03d42c9420f836e164c02d86131dd6083c1c3845109d203d41a880db114208ec1fa8645098e12e4086844919e111461c3820f0b26184c77580f501b608ec04f8ae31c963924266810c870f083c2288592841f164c3098eeb036e016c43e8f7b09920e1c27480f506a2036c11d8fd11136103c107806918510e1e26485930c26260c7bd8eeb1c960d441c380da8993164c2ef8aa688a303d42f08aa087330fc484041b78b26016c06181b70c263bac84490270732184c00282df013e40c454785731e820a6c22884ef02c226ec08c844107e206244ee89c3018e12742bf8087087d11462f08ab68733184c775902700060b7c04f903120922a3a1c3c4eb122906de2c980c3070e0e643098eeb036e3a340798f7d1a86248c0f685f9174906de22880c30b26184c7758399070e0a2c32f800500060b7c5478f4105321e8c26484d70c42270c188840b036d1e8e322840f098e135c69d82b112461e8c08244518186184c4c184508bf321f432284d702623a321ccc3870b26030c1cc86131ef63bac8128525a0fe363c15684c70a4a17e44e14399813e11421c3c59301860e643098eeb130623841c39069159203e40788f59173e3a3457c823b09de0b940a283f8870f030c2c983990c2621f4775865f00b6191420784d709b20e1c72648e19cda03e472143998186164c47086131ef6177c1cc84e71c9e03c41a68f5904763f446cb491584763f421c3c61301e2292c1c348e18b26030c04f8f768def064c37b459380b6022430980c311c2245477589c70b2641c42f08bad142a3aba2c9c6131dd6016c1a888a11052022406d80c311c224544e38521044608ec4948a068ae3164c0ea879d0f363d043dc857119ea35543968d588a4300842f384010a4205ac7b4876b046e0f1a503c6fb0bc22e8c50a8e9e938f184c77588290446036c11d8351114202244c189c7125240fc2ef8ea9142a2ea2494ca0714160ac42ef89291766165c5db4a0b8bbe35446a685978892165a503d0870bbe2e644ebca151d05271e3098eeb00f6177c5d08a151d2924a60f681d11e7a06fa48ac86f00b51fb64c48f990fd9238606d823b00b60d444508089069e184c061886f1dd6238482f89151ff20fd62f08b911cca0fd4734491581120d3c7fc86131dd621bc1a78f370bc22e447248e6903da148444a8d8891c3184c77580db04760d3c4c1901320d23fb444dc5df171a397473083f583da112444d420f87ea083c0044857a0de07b449182dd20d91bee2f08d408cb3275c2c183688aab0b74491415583da0b740aa452180423bf420081970df615541f089d70b060f1a13dc19704f5132e0de81d2899339347468b9f05be07b44918d3a88a3177c73744438bc234d21ccceeb1d290e0e32c823884870084112c01100e104c6207800d00d9016e112813101de03d407b805b195e31a463d82b105ba184c06d8eeb0476334c454861a80b704c411280c3000a000c02d807107323194228852080b703bc07a8005000631dc6318ebd145a01c430980db138e3bac11d84e9196e2c143b082e5021a0e0c14f84c90996016c22182428f23247c5a54225818604c411280f720d51d4630980db1dd608ec8104225818604c400280030ea201ac038822510ae41e23a8c0f5000a000c0358ac50c2601c477587511d8623823a8d07d1eed12062ef8b58882b177c5db4131890204c484683990bbe0224666439981860e6420a85df123e336a20ac2df09ce177c1f281ed037a2d6481a88f087cb074c79c879d082a0f921ccc61306a2036c775823b19960b7c27381d50bc21e6c66483991ef512068468131090214842f3882d1ef624a2290c91f197d1206228848118ca07b430989831fd231ba240cb5104c23192228c2df05620a443da8ec10f2104c6061908d122a0894228806b0186073c48f81311d19114603582df0f220b7c3cd87b905220ac48484225844a01ac48f9024844b1b6c273806b14f63d0478980670ea228e42948b250962120422880110a4215ac5058a07044929ee16f879d0f212456035908d0186215c83c85e7105a3dec8134857851629ec3cd87b90ef6215c1588d2f0bce3dec48a4a7b85be1e4653d81d48acb06247cf408986a215940448790a123073c69d81318aca1e5c4f14089811204c272fc5df1cbd423e0359044a11b0d3c822806b2111397e2f08e5e93c70d4406d89e31051422e4c18ff89d671784732431b8bbe17847594131863604c4003508981860d3c83447498bca1d22055c4e90155421e2ef8d3294ef29dc58450858bbe3532841c5df18f9355e3098d56a103131c4e1507f8a821dea83ec8090fc6000c2948e52a0f70fc409750798c263bac73a5077999217746624fe985be3fa4574404d9e760c7c026507589de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c36034809f1dfa410a240c23705be016c068806b090207b457489230f3a01a4789870d000200840128055098e3fcc7d38c828e1b027c2e58efd09be24245f1448181a208dc03582df00b60984034870d00421202386c09f0b9601c477e84df169e2cfc57082150e1908de3f48237127a00840358ca6927b01c40088069183108de0138236925f01a45e747e981a21fa400080270042009402a84c7125e01ac630492f856219440358c748fd301c400885cb0ca6168422084df0802179c49e80d1046e24bc2a389090bc2200c0348b370fe2305c22f841709b61fa2497c0710cfb00441bec069183508de49782b1127a01ac03880110b96194c2d0844109be027c20085e701a2098403985df06fa151c4848069100620243f8831f082e0a4421582d5078e207411b82011ed2056433e819717950df603880110b96179c145826119ba094c217853102660df2497c06b00e200442f38069125e2ef2562c2e10ffd24f649e85e10bce01c40088f7b127f01a460b493d88222b8a497c28b04c2237c1298ac50ae52166216819710b22b623d1c4df01211cbe7898908836f10b40db40d180e6034404f806b191a0084345cefd0c3301a45ff4331867e051c0b740d181a201cc035833103da186406089c70bc2368416e89231a911866039904b01a201ac19881ed00e6027c16f892300d2177c564802119990cc604f826100e62d5c0108efd00d22d1a068c07301a20854410806b193d0346039806b0e5e03440398071002203660348c1081a301c400885cb0ca6168420085e7082209840398ae301a2237c217845f1fca22244c2833111921ca436581971ed103462e586530b4210042f3807318d2241c3d1847b05620f1c06c8a2b0d1a1b2c34580d117be24fc666892f0c3224f2571c5e70c263e0c7b689831f192b662b4857d02d90df61be8ffa95a7177c7164ac99dfa2f6a562c19706f9275619f821a8ee701ac0348bc48a6714cc4ea405d801a100c00d84d900ba12743b94ac18562194255bc5c9093a2752556c4df04d529ee158877a8e1718d458c46f786a2036c4148613131e23cc38586f6818f01cc02283ef018e067c7eb499b8bbe388a192c11d04a225ba184c31f1f1109ae1358487064a02a418441398bbe36d2039c13900e5242e30a86768f1b0b9452646578e2e1d822b9c0210bea14c20d8c2dd0ae501ce0398215036114c6129842f0de602a418544bb801e2c7a231c5df177106c6039802108c6179c22f84010b9614c40d884bb13e114c6039802108c6179c29842b385660ac453d453188be1e4432940d19e1a03441f741b7836e0c2a22fc02108bd13f638b895489e335ec2ee8d7688db03e4337853088bb019c61e41359d3e177474a41298022043e0338bfc80e704d409c85e700e6043c3c6845d133611b432b800109e213f40c681290ca5043e09c810e9173201c48584610765115e2b1829c880b115c20288b8949f158c5274aa78bba393a550c4df097d2a765698600951f37146da8ad91bc92a0664e805b19150ff61fe8a80864303e433783208ee703a41d882850ee6034a53dc2b51b790ace67c82b31a3129de68385dd1a05196e16f8f00821f196c08748ff801e08c478046239aa217746ac445d8cc2179c435862308b907de0348bc080e707dc03988fe821f043c0b58789119e12543c84a758bc239a2231c5c10b7213c423140d79202035a4cdc16b00aa11b432b899a88db05ac32b846c94cb0d2c40f826712f9117622e81b09497183c33b4a2d8cde0d2c08d80a91329288e0078896941717643be427b803a09ea209c49b082511c62f284709137197458a410f821e226a2a4c5b70a9121d630a887485ff19a417f49cf8bea29d2430c5e910c121de43b89ce836b06d41e44a0980223bd23c4c5c915e90bc61788788940f168457e45058b6e14124e3c509158109be1378a0882d7179c0b5477788621dda4cdc4d11f650dc62c283709277158c57642e78b720b9a244c0110911111e2f984468b67158c2d9454b886a152a14ec615149d01462598050826b0a7409a437386e63f52189c43106251ea613c87a880b706e402d49339ca2197472949298cba3eda48ac6131fb923862f98b72836303dc0d8489b8272179c32d816b09fa1e8a32dc5e710d6196a3d1c7a3000240cc32947a388023d4438947918bce05ac4c286c9076206023c6c09f0272179c198816b10d6198422e81b088db172c4678a9d000211b44cd80548e9b179c3a645ed8bda3d823a8c2d306da256233bc11b14460e342c5458780d632122c1c86b1df915ee16a811a8a9303e42a785831fb514162bd85491fb506c680f854f1f6901ce012850500e6188c6678eff0b5206c226ac0f709a904a62a780f70b0e04a22c1c5830f7d13562a784d4836306c42a781288cb7172c32984d709fa27b423d45f98bbe38322c9c86317f115c67898a3f07330e644b6445f88be196a086c23b02190fd6002800307e913263ef8ed30ee219da157c2af012d022607b808888a3131c53241af89d624ec0d78a76841f09ec7eb41b7833a05d202dc5930c263bac107828b08a2016c55580f701de036c1588d8304763eaa02dc4c908a2164c3098eeb041e06dc02d82dd06a2036c450823b03aa1e744548f410562352c6a344c988a2164c3098eeb041e027c26482dd01ee036c73e8d310476) (ReplayFast.packedGroup 6 0x17042dc85688e3b00742208315008a02843d785c3057315a41b4413d817a2b6c30a80bd027a358c15c86cd991a25e42d5c06717fd0ae67a48615051623345c28db71a021254220845b032e2204070823b0bca05f415c8ced0f6a0a4c19a897c892b2e147a4819a827b02f41e7813d092a16ac3668d6502621c7a366cc7300523bf435dc06717c91a9e30a839f0756098c48045ab92960f3c2938565802225aa293c5270bba323c0338c00897329bc25c831f0d060a4a293cc9309f7019c6024199833205a439889ef11cd1256179833287e719743668f80866718546b283058bba05f46b442f3970a21bc30a819711e6066c220845b08d22204070863505e6121c26f84fb165a3ca20cdc615118a01142188880827b125430a8f2513b618544078f25060a008c77e852709be0fcc09e819b066615d435d452788a60f643ef8067100a301434e8bd2892b1854466844f9e4a157205ec7ad0b56125405e84458db637cc6f082e109de112439688b5151a1f7c3dc856d05221aa41a9871d00d6025a05ec4451bd21124465806900d614fc6038c9506a2036c0ba80bd1df9111627486130db60b842b28449089e11146788aa3153e32fc6da804d0fc6202441d8a3f12da12c4353852712d1159654683350ac933c62248453191515964658565150532fe50e8cbe892b12544aecdf51be637842248a3a892b340c678810905160c3468184e9092a37ac6e08449119641d47d08a8c892b0b841e781090a2e1c5c24a895d066a0f72681ce071e7e37a2678c109051633c44dc8cef0baa010c19a8495151a11246f54cf188a628ec0358dea99df287400f85308b5724942d587ac905f2b3c42188388b57185441785ff0b56334e6fa8df31b6e333e27789a9009a20ea2d5c5ff0c2a13a45378f3b063e0a5419a8731047607542d58dbe905f18544178df51be628ec2678453191920be41785ab195f32547de84c71e3e2f8a2d5c4e90c2a29bc18f82cb0f1e16ac19a81890e62239c47188f3131d20be30a828b060317a418047ad905e32bc492861306a21eb46b18de112fa2cfa3d6c3510c261eb46b58de912fa2a060358c948f5b036c11d83510c26165c4be89e30a7e1eb479584491501165e6ad85971ac125f65c28197085a23cc4be4caf995e20ba65fcf830c9532be492861306a2010c6574cb7967e3782657c64b1dfa008c641cd6118f701ac6394c6980d2301a325c64b03ee322a492c9250c991d66234875897831eb44dc4b479bd6134c6da4aad9782358a4b5c09b086e014c4ec89c512d520be4178c63168e2ab2631cc631ac52ab65568df51be636dc6f08423191a2e1430c4aad85162ab47038de90892151c0358f29192a137c5c2826a955b2ab45c289b900d637ac2118db4955b0a2c1e78aad04d631dc1b485b718d131de2cc856918d317042884b47968e358c6f080230d152d1e5a38c639ad635b45488d60968f0f3c0118efd000e0dec6148aad8c9626e65a38c8a8c9701ac087437b84a609ec1bd819701c2167c325482f905e358c6f98df50c2a0a2c4dc8db708460b7c0268c8d10762e1455689a89373049c30a80231dfa2ffc0338c8d06f6065c22d89b8985332545f1c067180d2f7e30a8f7e977332140338bf6905f2ee45e0882f1bf21854421839b1b712f0630a8d6b1efe356a417c615024e20bc5e08b8512f12f0630a828b079e301c0338c9504d600740cb84df11e629bc4bf831f066a0a5416a87590b420282417c61509ce210c1cd88391b821a8c2ee86c311c636f441784d90da6170459e4bb98c2a0a2c4708d6b09ce238c2f48be50602019c63949b991022322470c0231dfa23846038067192a094c0cb887901c123860118efd0c2a20bc425cf730bd21b4c338482f89fa1104795853f13b226040cd83e089fb23147ae855f1301125627784fc88473bbc4dc849481173b6404584228cb313bc0b144238ac6065c1f08659105d022e2b1808b10950616333850711c1022e04581850b66108c27a8424964b2db45928b768eb300740cb8759090d2e4645e893c96e70f1c0f8c49d03e20112210c40b08412d5e00f8fa88f1b13bc3c644b389a22e1413d84b301212d2e2f48fc8968f2a4464b4b3f80d6323259ccf6f1bcd09ee0778659032e0f841b483c70b86292413d4b278cbe3dca592cb6b15222dd258fc42516712c5621280a0960b0bc44b34aff85c22932369c5c9081a1b4c2514afd860a123257cc4e713512bd66e685dd1b912bb616e8a3f09d21322570c65d08a609041ea87490fba02fe38a80be941303dc2b18ec4939327246fc49db8e3e35924e4c5dd1c0526f61148f1f07e226624d9c5dd07e204bc6fe479f8bca0034207812b026213dc36788e887171b2c1c542ff8bca0bfc4d980a50da21b2c4e4407780ee0f1a2dacc010bba30122a6c5b505aa1aa441c883b1e823cec2a683d88b6b00740cb866301ea26f42438137057a1e7a269c4530482058a24ac4531f590cee50480f9149e158c3f48fdb0fae3b1442484d305060cec0a3842302de168423e80fb13b6125437885b495b30b541394aa18ac61d2c406844105062a841ec4ac98f5e01123f4c5631fb61f5c29584d305061fa2504c43714123c7a279c4d70eee13ca49ecdf70bba37f23f4c42508451bc607c866f0a0e1bc4262470d802210f45934481890201ac3868021208d)) (q (ReplayFast.packedGroup 6 0x17740ba84711ad114961e683c9098e0fc44ef8fa689a7095c09182ff06510f6e4b58db4865335746e2826505ef2e140348bf884af095c0918c6303ae0f3c1948de915020bae1a58b85032e254c13d897d02da0bac17b85d90afa3fbc3d5432989ce0ca44dc806b168d0ca62738f49170a0c9438b8a911b6a378c2a69040864b146c6f5425782460f3c12b83250f920bf424689da864b35746e28a5d04cb01ac643425798c6075c01180070022192c0eec2fb04a610bc7e785d503ba0ca41ed41d79ba2373c5488dc482471854091817d1e3a2bd2091c1d709d2042430a83cf0a2e29bc79d826511c6048c6e78dbf0c2a162c434823b131e075450c8ad8824713a430a88e314de3cec42188251072134c30a858b10d2149430a858b10d20c9411d825710ee1c5c30d862f024626d430b8db889a737446d882e515f109960eb82651b9e13ec657426583ae13a4084861511c6099426944fb8c2a0d2c021426589d218544718843107217a43d38f0304ca157452084fb0cf617743518dfa89a72fe403385e919de321a0ebc61503ae05f42f28f4d15e911161a5897c83af075c30a84450c2a0f3c2698dcf0696162c434856512fa1496353898e89a71854273884311c620e42738615079e0c9457c82d50a4a1a9c26985458b16263c43444d39b62134c64345258eb21252192cdd11bf619dc2ee86631c09075e0eb86151b9e35ac7f082fb0cee162c434802304e6175c44941d783ae185419284459aba359433b86630e3d0c9619284e70c2a058c11d858b11c10c9630a844108a612546438265047f198c33b41d78c2a0f3c6e88d6d05f6162c434856504e628644c741b189d220ba025c04b0362075c309823f1dd6111455e43178dc217a4192423f83ae000c11f88b709d2138c3f885fb08560c5c22484170a7e0d4406d823b0c661c541bac9150cbe268218bc6131bc63bac3098de90bba379c7bd85e90a4a36d211fc6131dee036c077823b1dd635ac2cb85dd0bd23e7457b41d7862e37840eb895d128e2cfc2ea8ded047e0dd46db85dd1be20b7404e8ded089237d45528aa90f3e19045b684df0b4d08fe2ea8ab51bda11246fa8545047e137c1ba8db705ba17746f886418bb21754002800300da1b2c13883f10d6e23d440b864086eb10bc46f82d503d6094c55a828b0f3e28845b6833f152e086c1568ced06ea264a11fc09d08922a945548ebf0fbe1dc43cf8b6d1dd208fc16a842f1b6d19fe79f851b80d2302225cc2e10db90c5e0eb831709d212e479f86e31d7e342c26482d505ba17942178dc08973075c18b800309d2138c14583cf1bc617746f3879f02fa01b444383bf16090c5e0018d0305c213a418b8f3f0dca3afa18bc4e91bd62b3c824883883af2af477b83171576075c0778c7a83af0014001828b165e12e455d80ef0cba11242a38f2909be17940af827102621b2c03688f50d6e1af420587f5019a26fc0eb89e6862f03bc63141b1809618540d88eeb036218544a3851b0cfe0c5c0d8467f836218544a381b10b0e146e0d8861502fa3bdc25cc5dd15ed06c600181b1011e06d421b864c836312e428d81b11be637d45898c8c836313a400181b5036232bc33f82e1148628ec372c4c91a15146e1e784b90212145c30a875d017a17fc669810905160c342ff861509d229bc79d831f052a0cd4398823b04ae07540918dbf0a36370225cc003097206d421b86e501de1aea372c0ef18e519fe22084fc89731d7405e80ef155906c60018361081a062c29a84f6817b18540028253008621e40b280c48097012c25c80bd196d04f60358de0817b012c25c813d017a185464684530cfe1a9c6db82dd048206c441b8641066a0fc43988229131d19fe792905c8973012c09e80bd051612e467888cb0a7e19fc7b689e28cff33c452187e31e761b8c6458a8f0dc62ce433f8f248dc73cfc38e467f99e2290426383cf05e2259c2ae806b0c3f41047a944b98c2a3bac18bc61502fa0994465853f0aba276421a8f5d140e18540468a4109d225e4182887f09f6177425c867f1bf61b8c4da426588a61572025c13d017a247c025886f16da37d454f8de10c3236dc5528aa9013a37b418b85a709be09922d3c2dd089200dc11f87ef109a1c6c20b861f0dc90c5e2248df5154a2aa404e854504ca137c11f4265851637b44948718847f0b7401b85a7116a0a7c3da82651fd608fc18b82948c33287430c4a9f8c2a251e4a3817d1be1012e43785870096290c3ef87b9119614fc274809d151a221c79f85431b820b7445a8295202a0a42443cb6b153e36d2025c441089221bc5b584e90bca2a7c6da8253143a007c7cd8a21085e03241d582d519fe216c02588871346379a54fc4e905ba00dc3da8801052225b41568683098e2cac6f34a8d84a6288419f8ff702e5161e2c3844108d2232c29f89d913020c1620683048b0f3d7429f8f2707e2231427e83058bca1b3c27b413d827a02f448f8305190632dc7a4864b0022001c0118cf112d2161c145896b0a8e3ca426f8929147f01ac2ae4929925205f24b5cc8b1bc617746f3907b15c1161e2c38db492d337ac38ec06b192d0c16145871d1ac635842248d6d0a8e3ca426f8d65060a359438f89298bb2175413884710d9623d40b7815712511c764378b850e3a1ebe30c8de08e3b1c741e7827b0a7e3ca426f80910f5b) (q (ReplayFast.packedGroup 6 0x169c600427b81ee007c1298a1d14e630042ee84d31809012e07f8009009603dc0fb8011117a28fa0fbc06b03ed012e22484110012133c180827b0a8232cc025427b879e09ea0f0c043068e094c10e83b104fe00b40f044cf801232cc2248411079e17541bd84cf009615066d88dd11b9e095c6ae404b81ee112402585ff0a3e28ec6fc85dd1c0621ac77e8c688a3f381c5bb8d0b02c213bc459404b9ad635946ad8d6d05be012c2ee84df1f7e35a2267c5d504f60dee07b8cef16ae28741bd40ff801203fc267851f0cce03dc0af864b002222f430f451f8012378c65980f70a3e17746f384d51d8a3efc097840b13f9147e00f825314e617746f384d389ae259a259ccb301ee12cc43d44cf801203fc261c6671e350bde07b8563098503fe00480ff05ee37146f58de919e2322c51d84231ac236d407980231dfa192a17bc009079e058e30a8162859718541e784d70cc21cd4165854b13861ddc2ed82f38aae063429c8b3c82c7158c3a5880d10e611f4418893a81ff002407f81631bd637a40e78009079e32cc5b5827b09a6358213dccb301ee2e1413d826b0966156c2a784f5031a102c5b941638c2a058c6e88dcf1b921c5c1798d5d04ae13bc3b084410476014c398887918da032a179c29f20a90b2e26b86611d8a3efc2a58f630aae14642978b3c853f03cc26b8ec51f7e152c3bb855709ea06320b1c61501ee219c7b1866115421f8c02689c881ff03fc6e2802f1b6103fe00480ff1bd637a46da8009003e33fc1e780f716ae32cc77e8b6b06f635842778afe81ff18540178dc11b7e03dc045874b1ab6110451d40bf89ce08ec0b1409782c608ec37085e90c2a25bc2e38814811f07543a480bf0f31012e7a58ebe805f18541804009809603d40178dcb011e3794255802f1b96025c6b3808f1bde012c07f8dbb05ba0a7c6ff891f09d237947008547121201a41f28f270062300c0f583f100122dc214fc2dd09d2000c7858d051002132429440ff805e37bc6e580971ace13a40478de5009603fc7b68e01121200c43cf8b7081ff094c6b38dcb1bfe0b842a08295066a010c58c85d51c02237c165872a811f012c001802f1bde025c6b380ff1b76023c64881b5086e075a07fc4e90c2a0b7456e8a6f05363c4c18f811712da0a4407f8d04812f012c017810914b5012e0178def0096025c6f2829f1ace12ac274886310de38045b8890910023b4c1658dff148e0f5c4d98df6859713a448488011572010422082cb1b760b9401b42cb803e094c3fa8f930312299a14fcde5053e0f6a04bc02f012e324430a897903ad025e0178def009618544378b71012e359c27d84e91b763c745378dff05960b9417940978326012e0178def0096379417b8097095701ac64840979ace13a46e5809d10de2dc42558dbb05ba00dc3da8801052a0a4448484b106a638042a1809701b608ec47c44ab943a02c217bc02f00960bdc1edcc91065301ac6f242f7805e012c6f2829f970a02c60348c02809700bc6f78dcb0c2a012c648829f1ace13a417b80b11b750bde4078b710c2a0bdc6ff8f2512790bde274861505c21ff416582f39dd2341214fc02f0096324401783cf0aca075e0338c02809700bc6e58def0096359c0478dbb17be161c6ff408f9ace185426788cd1bfd012e0178dcb005e2e1443786151bde065c0cd845b110223246dd8bdf05e637fa017c04b005e03d40018dc7011e37142248a5f09d20ca452187dd0fbe1fc44028b1b15160d4406d8dcd0476197c30e8715134214fc255851f082d023e6e3800314be023c64381b5086e048e0338bf8811f023c3ae8dc90c2a374405e8db1024617748298dcf0cba3732091c2e5108620e457c402f809600bc09188631b8d048e025802f10c6012c01789251b8a099401789251b8a112430981231aba290c03487e30b263cec06d8a1d047636c430d9056824700bc49282f71b8900be0918dc7005e378459f81d71ac637846fa84490c3236dc12b8df308920a7c26f86691bda0f6c238871887b719a41a5875f076a19dc40f817311ea0dbc13882d2853f19a46f6811b05aa0a7c79c823b03d617747e687ed1be1095e27782e51e9605820ebcde1167e2e143d7402f8246371c0eb8257191a00bc6db8ff11e3a37ca017c615005e323422986151bea37cc517865884af075c0918df51b8e21bc5b684fb1b6e3c746f9878d1a01075e30a81230d9a048c6e38d630327185422241238246095c274832903ae064c334854d07b63cfc6e08c970af627021edcc8b07b640d47de454d8246095c19481930cd213a4437854d1e7e3afc5bb87df0ee2046c16a8ee91a151536437812304ae0ca40c9866903ae13a46da815f1ea6153479383f1025e41022a6c6690a7e207c1a5811b076a06240ce81730ebe0b5447b836f047604747e6827f0fda187a0c9c1d70246095c1948d03032621bc592854d08923cfc7958dc10a7e41d40c4881e8a9b37ac292cdb509a71e3467f41d78246095c19481d70cd20bf408d43299ba23cfc6e241d784ae048c0eb832903270f3c08485171a0613a4371803f19e22f046f5853f0e2e207c0c989968653203c5928d0309d2094c50e83250cfe33fc526858b05aa175421742578246095c19484d31ac201ac6398d6d1ac2359422485470cd23ca403484df17ca00441a58525060a10f421d818d033e) (ReplayFast.packedGroup 6 0x7c039804b01ee035c77e814f1ba5034e0688de080ef01dc130818a8037185400d800d01a6100c18980070222270a0c5c0770096377c025818b1ba6012c6ea80fd1b66049c6af8f070f3e37720c5c615009600340c58c8908b606d20c5c04b10de375c2ee818b1bb61914095840f0bb61a1427b4077833201dc1ac826500d2090c5fc41ff8bea237c0ff831686b301dc0cc83c500220e74121871d07da03440358359191e32542ee89c719250fb60358b52878b07dc28d80d10767179c200889908be128c26f80690d8624246008801106617743518c05138e301a0ccc077009633f46e18dd500962da46ef806b191206646d9806917f6004404d8dd71abe3c1c16e8ddd0bba376c32e801102be01b4365819b098e0efc76582ad13261a444e98098833711e47978167016506665b4806b1912007c129814f1dfa2c347b58ac5144237720a7c06917f501de0a7819b00ee37146438199024501de0cd814f00ee3784646861500ce1a7c5ff40778336053c28f807719fe37ac5b58db51916019c5fe8011073a3584562814505ba142c6f44077833201dc5a980671681066630a869e80ef150403b86a706260ecc1e284610332154c4b0818d07e6149a1e2c5f109fa0ffc22a43b398520d6435d8ac500ce2f4a1accc5f158a31ca0ccc461062627641d9891d0f7e062c20440778d4e185401280ef06b2001c2a1846100ee27644c08693128a0ecc48e83c509f20fb42eb81990aba15345f141998a7a1a3a03bc54308c203bc01283130aa6066420c818d07fe13e403b454d93b224740b98067066a2c045fb4543804a13f41ff8ec68a83185464b8067181210cc3e18f708a4b0094268451f804e0504112850f821e322a27fcefd021d11f62cd856886630cc40ba4141804e17d41898359074a0eb4230847d142613fc2a98753031a211c0a044ff88c20c4c4ec83e10766102223ec5f5004e0eb4230831308fa27642a9818d07fe13e4403447d917213e44c0419b829e066c2328dc48337053c0cd84651bc1066e23e814f0336119467f8b6b08ca36d427f80c11ac2051416e850b9532271c6f344ff88ca36d40108de90e2e0b7c5628abb1ac23bf40cb826b09fe137c285853f0ad215f42d7881289ff10b4135833509be24b414a44658c2a38420cdc0211bd61854232897715be0d6436384fd033625147b885d71c0e13646b684eb11f911f60a785f501ae117c6f08cff0486094c3e382d516d63fec0108889119203240cb8d610ae6051454c8ad51bcd053e0258dd3009633f40a78c89092a157c3b180538022014c4e2847c89e7012c0338c88892b276422dc4370ec5053e0258dc316d2375406b8db309e6154c2af8575029e357c0a282dd16522a6414d8ddb1dd2137c13882b6829f18540778495170a00740cb897d08b6109447983351102038411d86350e82053c80744f38c2a27647ae8873086a10dc2348945031a0da46af814505ba2ca454c829b1bb63ba41f982b681af1854129801f008612243f5845b110223240cb816501ad133e2be856881d3100c1f486750626133a069c01b06260034093840306b2001c4e189dd0a66017407488e9050a14dc06944d18626194c38180c10a1e1e42267c5d5022112ae5648314809713cc02581dd0955012e0ee80090096133c26884f3064201a41688c0289e70774004804b0cde242c6f244d183ba13446f284ab0012012c249c66f03bd11d623a86c90925133e025800906773b6c07c866f06960ed40cb875f085a05b42a78fef06de18d403f41b3858218d47e681b30fd9077e129867702360ed47e685d505ea06cc46f41dd8012012c07c88630012012c07c866f03ba0cec0fb80111dfa0d2c08d83b50ef21d7c26982d303be2c3219dc009009619bc267833b1916019c5fe84f309a50cee0258009079e0cea267c009009603e44078861169619bc268857b099d134e1a583b50ebe1d42268c009009619bc30a8f7283bb002402580f90cde21bc0ee84d3089201a4268834b02360ed416a832105a22f4c15680f917ca21245a0854f1fde05b40c487690d6622d2190c34b064228b4279c0110ef1134e004804b01f221bc0ee866f09e6134c27f851f16d636d467f8de9028a057c7a9852500221de430f45258012012c07c866f0696046c1da884905aa153c7f7816d0312044c3b8879b0bba074c0ea8de703d608ec3f68fcc89ff002402580f910de13fc28fc0090fd2012a27fcdeb0a4a2daa279c1dd09a1134e004804b0fd23582268c04b00121bc407c83cf0fd20baa0eec009009603e44378a4709f628740ee84b705aa133c22484d10a3e01a45a08c07141e2f4a268c06917c9133e6f58b6b1bd233fc5078d60896f19bc08d43df8cd60bce3098f728097002407b804b03c237940048069180600445c841e1801218540f0866b20a618b20f0c04b001224f407fc66101fd035e12981e101ad0b2e16e8cce84f713bc56740ff84f603fa025c0090112012a14fc62d07be12f213dc4d70c2a1cd47b1854b0eee13cc17984b681ff185414f82ca809703fc13d804a8967141c43d819719a909ee004827b05a207da13dc00901ee0f3c20884b310de01a413d809d099e0b46333801101ee1b5c26882d12036156c54484218876235a168c4ff08420b42267c06917f22fdc6048be5168216d44fa89f901ee3b147df853f09be)))) (q (q (ReplayFast.packedGroup 6 0x13a004c05300be002402180bd1fda050481f85f311be07ac21782d505622a5c2ef8398828303bc83340bd817a17a402180ef04a6017c00f85310de622740a08b0d049a0d1c0ce81ff0f6223241b9817087f30b843d2872c87a701dc6f7439981fa2ea2029c053013e010a180c0771c01014e02180f500a501ee0db8dde80a7014c03d901300f6014c02181b70602151c1e990868603014c03d85df1e9e0c0203dc05300be0ffc021807b1e4641a41cc80ef20510e662748f3f121200c407e8b8e80f701ec1cc854700be0f4c20484e91e7e242401880fd16b90f4e00182b107a60cd40b282931e2a1fd43dd84c708823b8c50683cc87a70ac41298444873303bc1fc83c509d20ac420c833502ca0a4c3fa87b50f7611047698f1307320f4a20cc4e904a6017c11085d5085e0b542ef84c91d7e3ad203dc41f00f6094c1588419066a1116110821b0baa088c21788df05aa07ac3188eed037d107e077810c80a7017c029441985620a4c3da87bb1da615c2204c5df14d10ffe27d802e817b02f402143f98bbe36aa1f9c5df17e102f63ae80bc87db034c6e3400980123752101c4e71b5d07fe524847c83cb166c05041918116014413840ed803e0334062895b03c9022e12e801f049a1e1c0b3811c808701fc0458ee101da010c0c88253074a2a342b485790aee1952021c01f04a617d437987c70ae60c2c1a3804281db01fc0458253074a17d40ff833f10b1022e0458f9b119a185407640538012014a076c5f311be094c02f801f144209341018a8d161a167c0768568811700bc129805f01150f162ef8d52836f177c74241ab9dd20ac43b7410d8bbe365a045c24d0bd2007c7c986f30356022c0a08687149211f40db408b832e0214045810c876713a44a0439b8bbe3aaa1acc5e9088e3c0c1ac85d280a7014c6ec435985ea0ba41ac41ad89de06b44dd424d8bd209321acc687142d0c965148ee886432a7430142f98bbe01da13bc4d9078d08b62f48199109507762f085df1b4d06662e486cf02df103425140ed8b86292407680c88283007c24780cc821b05d4422816e811731dc2b485b9012102162db85c10a22021203bc10d00e618940ee808b02820434039862503ba01dc1a5833b18ce374c6eb806917f606646ee81b30d890666086862500ee1a6419041418c4a04342498076821b06640a08de1167e189403b810d033205046f0802101ea1a2a0a0c1410c4a043403b816384ee058a0a0c1990c4a01dc086822d191a04f43128140845b189411641998c4a01dc0868a790c4a0662157c82506ed08b601085f5139e094c22f8a2711322614329852f200d06ce1a580f50cd23e1408d875f05f208b20ccc0770332073c08681b3055e0c940e7896906b201ac6398f07073632521acc0f5004a3bf40fb4325821a06640d98077062e0fa40e782af12d22dac67f8325004a35841ac8de9073719a44e384d2864b01dc08681cf055e322c07a84fe836701dc07a80211dfa0c941d981b2862f17542eb8676836701dc01080f51dfa0c5c13b886f06962dac67f8d6106b237a42f886691f0a117c08d875f015222644c281b30e510d6617287fe864b008407a8efd04ee0c9219ec0691bd50c5e1a580f5088a065c4bf85d902da0dbc4c64277869603d454285d715bd098e13180270bea03d41d286151fc221a41d682471126284c13988f3083d066603b810d033209dc64282af05d701ac6da42af86961a9c30a88690e621a7c4c7427781ea00842328efd1b6a09960348bf6833301dc07a810d004e01fc77e81f70331098e1a580f505f6289c40e81df84a228ca0ccc07701ea0434013807f02823bf4287414180ee01fc0a0810d80ee0d3c0258dd51bbe014c086804b033201dc025834b01ea077c3348f8502361d7c17c8dd700d22fec2ee8ddb045b0b043768635045a3f320efc0f50822012c6d98ddd05d63c1c6af410d821a012c6e9805300ee058e07a861510d2162c13b826311b60cf4139410d8096374c0298db31baa377c03b80f503260d2c78e87311abe377411d82b70cad014e025807700a6374c0cc807f84a6077c2ec858a80a7012c03b84fb191212542af804b00ee13ec02984f317f501de03f808900ed01fe03f8261009601fc03b81631ba604340ccc06b19110436309800d1baa3b5c07e8db30c8a3bac7b584c71bba043406d416380fe012c03b80c301fa36ca03fc1630332321c03f80770aa2090e0358dc4833301fc0cc816300ee184c4c18a3e8333058c03f80770316184c2f385511306322c67f8de71b6a20b415a8de91dde3bcc3bd418b8aa22b8a0b1c07700fe184c4c1807d013e1994290882880ff01dc03f804b191204442b3849480ff012c6e18dd516d201dc7c18db30c26027467e86db06a2036c11d807f05ba05143a081d507f21e743cd84e505361ee408982af052101fe6af8f6b12f901de025807700e6022c03b80f710de01dc03f80730096022e64480d7022101fe025807700e6370c03f8db31bbe01cc0258b6900e6012c67e808b1ba603dc0348bfb1dfa21ac0a7c6c51bad022e07b80730c2a130c433808b1bba3d8c6af871705be0e6c0268661028a0a6441d8ddb14a219ec35240d780e6058a03fc07700e6012c06b8c8900fe04460358dd280ff01cc2b184948087094c586801f008601fc47685d5033a1bcc08e40d780ee) (ReplayFast.packedGroup 6 0x642f48b0b00d6139c1e7803f0bd2006474990371d223a5c4ce8f031e561c5c28b853f132e23d440f408d803217a430a8f03053d0126046900910420122046c08d012f00642f782550c1e4044502822106860a8412780ac811b023402480190bc2177c2f4806b1ce63d3c781408d8bd2012400c86151e064062024c019139e006402480270ca6100434481850b42241c13b899d0a29012620280270bea00643298401139e13447b482e7094500be00c866d05e5006604b8019190e090c04b8019190e407409140198092025c134802318e600645a980fd10d6324c017804b0c1e040464b8c8f011a317c167815307590406024809704d2008c63980fd06e600ba07ec0970092323404b80fd0092322c017804b04aa183c47d8221192e0cd42a3874703ee05ec64a40fd84d2012404b80fd074a323207ec02f012e012c12a8731066a01240118c730c1a03f42278c9481fb1f543fe404981fa00bc04b804b009204040ca8a05200208f44358023034e0b3c0a9806b16d637ac6b08de319fe379c1d6c1450e020ad444f41a7805e025c025860d12f200bc04b804b0c1a04040d380f30ac61d2c406887308ce0a0c21a85cf0319069e080802f012e012c0a3c60d01ee158c3a5880d08ce24ec21a87bf034e0e7c0a34195820200bc04b8372820304041d68195012e04f21d6c101032a00bc04b8011009608f412a860f0046088419a83ad00d6012c3078de31bd23c9482043ad80d635843c7831f048d06560178097045a012a080c06b012e04040ca810e84d300bc04b823d009506560178097009617bc306806717fe09540ca8a0513160c7c3fe8239180e09a413f872303c61ac4796434188ce26020cac5ef04aa28144c5873104720cd413f81948203025c080810e832b284414a416789d2139c6cd410182ce04020bfc9990799025e04b8195208905ee2f7860f04aa28140bf8221068e05ea0cac06b03290c0e1f8806c832b025c0ca42478fc6202429441958bbe393c80e8067184505ee18180ad944a047204bc5df012e02b40ca817b01ee160c0ebc069179505ee04b80ad032a00bc0bd85df0322333466e860f047a09544cf85470046088466d8c7d066a1d1a0c8c5df079e333466b8cdd15223cfc66d8afd18f905ee0eb8194812f02b40ca80970bbe28246624097815a06542ef81d7198a177c0178615203a3c94666809719ae09541238a051316088401183470321025e30a8f250c4a18542ef8cdb19ba212c27381b109fa31f4220809682cf197c1a040ad80d6065405685df141203dc2c1845c815f1b2c330868f02ce4002056c06b015a177c74385df203a019c62340ad80d600bc0ca81d70bbe0f3c057860f02f6095411e80d50442008c19a83470a2e0eb474a8d970f0a02b21d6c23d0046262c502901d0323064411c40af8bbe0f3c05783ad206e2bf42468d3d1b2e0b5427484c914850eb62ef80671d220eb46cb802301de3bf461e43ad89d2114c52187df0ada3a5c5678e94815f177c30a901d1e4a019c7d18c5518a6114c0d884e7012e2fc2056c4e7147202bc05688d4868318444d6894c832b33642f0829f0bbe01ac74941018c9a279421c80590ace18441a080db06a204040ca87ce874b158c06b89d902f624ea14fccd90bc2177c80e806718a108062f0820081ff0a7c07f42018bbe2ed20ebc613164d04462ef8d4e805f00bc0eb8c89022200bc0eb8c89203a1d8a0ebc02f004e075c11e807707b5075e100802f03ee00bc0eb80a70a1d075e03b81d7192108b63068978805f00bc1169008872f03dc407437b9ce63d3c1bd415392ea054a11ec60f04aa2bec51e898b047a0882116c22d005e177c0358e6e8617135c78f422da03a08b2123c255131628f457d823d0e6108de21b85630b6629b45688706845b00bc03386b483230ec4185824e805f064411b802f045a32b401382250ee508de0138225046e064478b4237805e08b630a8405014e17d42008689045a057c35584a2845b101405380270bea01cc20084d10fc23da40dd87cb045906461f983970322091c41081cf046e14240c242479042331a0c8c625030a14240c84201874a091c12885f5004e0eb430a80a714b210cc08e840705ce080453543f3805e0e5c013807100221a2432985a109be17d40398821030a11ec4e389ed0e9a120426386c3009e12b4400883300ce311461f86a318850e5e01385f500e6029c18984010d12194c26884a308c214bc28a86ab1ec506462409062831701dc5b84185804e17d403986890ca628ac7d8402f805e062c47d804281db01dc682402f831617a43098f9d2031007e00480f700be3c640ce802f083217cc00f8a1d01da1104224825311be032442d88890942268c18d40ed943a00240ce85f304a610bc07682d50312061445a84df00d23efc2f085df18a106160c2806907e500be20c819d00121074084802f0be601cc50e825301da0e5c2f085df1d260644546441d883206742f980090cce3d8c52e810c830b06145ab441980be012a204d0131b850dde224837687ff17842ef8eb88733065c0b6437b8cc23dca0f0c1e11b850dce588804a833b017c2f4802f001201cc1bd4141883a10a424240d180ee37da05ec0771bc900267c1800880a7178475b404380ee3762004c04301ea014c0048253074a0fb47f680530012094c1d283ed01a2)) (q (ReplayFast.packedGroup 6 0x231c7c7840f0256191439d901689e72f2404d8bee897313ac25c44e5986a312c4898c5a86ff34d42ee8d3283df0b7457881450f6a2ae47608ee9022607540e9859106fe07bc2c78fea89a3151c56344c9880201b20bfc6cb00da0fc41df817e898b135c38883711e5d130e0348e42897b197c26b88bd0e220f2c07984bd023e1264438843f0e122cd42e0868f096f1b2c28c449d97e2026c5e543bf86e20efc3474497979e244c5e444959302124e26d8360851b004c3ce87bb06520a345fa809b179d06de16e84e9099206dc194448f802622f2246c2dd09d2291419444818a0e11f633082e7098904b6433812c808b12ac24e804488f31b2436c88c488e3199c0af446580d624ba230c24b0439117616e8ef884f308ac0e482790435116e31a811d03460bd222bc22f067e256222ac63504390bd63e880e1092e220210ec22105ea0872227c22b0239111e11a81c8888b2784385443985ba23fa1a4c6650c260d2439083628867065c00e813686c70d8c37f430986121ff21ccc399197510be73d841f8bba39e220ec5dd1ca9106666d89131999101e74585dd1d0d1016661891319950fce125864e86e70dcc73742f385e6391a1f6caa71ca10f8e11582070c550c760d0831c87bf16e423484fc87bb18542a2403d807a08721edc44907aa3b7c20b43c19e2e32b2154c1ed17490a9e1538ffd05510eb6106840f002a0f021d2c7f90462081c3d843998bba32f20a6c20d02990e5e465837b87a2129a1b9c5dd1ce50ca63ce87bb16450c762af834702e90bee125860f14e2088417ac22b068e0472179c5dd1c9108de2ee8d98828f08dc0a341998bca0662178c0ef12f9031e01080c685d701cc51542e9802627a2173c65d08e10a860398f6884eb0804590426981de0e62069c07301a507c62e481f084c733642ae424f87fe3dc20c9c0ef0325090e2e1870c845b014c4e441f781ea29920f4c5bf0459070e0dc8480833b170c282417b81ee2a1a091c0091b6d007e00f8018821f067400c400980120062021c043021e32340398c890096183c09186611e59053e3068f2c821f010c087814f1912012c43e8122829f048c0e1810f8032010c64280771922183c091810f029e010c64b8019190a043c03b8c910246183c06a8c9509ce2424404804d0bc63c0c643410f8086325c03b905b1916324464481230c1e006464280d50bda32543318c8703ee08a4008810e829f322c79981e9192a2f7c643412380861572087c39d18e5010e021817b024637541e980a707da089c82e40438032010c0918db300ee36ec05382ea8087048c0a7810f008601ac6e9806717f63c7c21b8d08821f043c09180770652185434f806720b1043e053806b0c1e053c06a85ed1bd2198c6e2804d1012043c008839d00aa1c3c6b04229809a202435f42278cc617b20a7c06b029d061603b8dfc829f2ce40a780a700ee24f20a7c123029d04f647486ab11a1048e0bd8019030a048c6db813d1b8e198c525804a827b04f40258f331be60b7c3068b291e82089c1f883d50882202c2d54227845216aa091c06b024507a62f18f0282470064091818503d236fc6da84e70096183400c88e3177107a60258f331b69048e035812283bf0cfc11941299e263d0441f83d88247061402581292022198c6e2818500964044331822d024504a6025860f030a077c0f48de9009a04a412341e9a03a2f7c5f141df933e012a0cac04d048d06160c2819483b716e423384fc836f3c4c291419580d62ce20bdc17b032a19840399011008506560bd8073029d05ee00c804b02f618340ca80c30ac236e439a85c4832b012c0bd860d006606520d3c60d008d00ce33084d70e6a176c3bb854b090a2cf429c803310a906560bd8185809608b40c2419188ce3d720c2c0670b6905ee0358de3009617746f381618cc24042080c161009a1f8a04bd011009500be2a384a68033025c017804b00860064017810107b500661318018820300bc03b408d8096010a024c0771acd00be00c802f011a3eec024886b19b102360468049003200bc5a59082811b0424024802f00320234208810119b10236024808d20c5040607c807309aa160c7628fbf0ab61464078c5c91a7e189a024c049003204040174049803200bc5a58049005e006422b85df00d6365a024c049003200bc17e84b68093012400c802f02f60234084866f01f20d2c08d83b50ebe0bd42a4818509be1f5c2ad83e301e205b20c2c06b0cde046c16a8e9b08a60e5c1ec8ba51166350a0bdc06b02f6177c0468049003200bc33784ef206e3a4474b816102361f7c16a8b3a82f70f7c017415385ea0ba40ed8227023904062f7866f1ec103c61b7811d11da3fba056c073036d01260358019005e115c03985e10bbe0dea01fc615047d00be04b80ad0092040480183cf007e0064017815302f6419c18b80f082f703d41a583dd079e042428b85df1d4a3aa455f90370639054e2f9866905fa272c5004101815a006430a85e91e063a9a07ec5df0bc2353a056c049079e006405685f30cd20bf40af8f5f16160bc413a819903d23e2c00282ab12920d0c2c040ad812e012400c85e91616023405680fd19ce33846658f3f190203c6078802305f63e4c0f3834b03bd03f62ef806b1d2902b6024808d003217a458580ad0bbe33640c88cc4815b012404685e10bbe) (q (ReplayFast.packedGroup 6 0x3d9209ac135046e39ec62581731cb200e430a8013076e0ef421a83c303223ac41748ead05e63abc02684231076334413d844685e70edc21a80130bca05bc03383df19a10ba60a7813f0ce10a6e00983b70a961884218848520990a0e37a8a92826b08dc217813500720edc1de84350786064209ac1730072107430a80130a36177475582830ce204d40a7804d1d4a019c41d8ccd04f6026c6cf4283876e10d409f830509fa10940338ccc827f17941de822f076e185423081db04161b4409f8980846f00e446980bb076d07be4f280590ace0d4406d864306e906462b38a7c826b177475440cf8aae064205dc0f70ac60a0c25f4039846e02ec0f78231001e04d40b981cf0ff20ebc174877d122e1e0c0f58ff50baa0b3411d890506de08cc06780e301322e8c21e816f0b72147c01c423783de02ec0b98aa711fe0b7411881cf075e0ba448b82cd0466177411b8ee706d502ee0f7834d05360bcc118800f02e6073c1d782e9122e3fd41668905046602ec05a80070ca610e46c942f385e60d3614d81ef026a282c118800f02e6073c1a688ff05aa0b7416f877d0976245c3c187f90baa0b34482836f06ca08cc04c8ff5016a001c3de843d033205bc47485fd01d50d36118800f02e639643fc83af05d2097c48b878303d63fd473582cd1cca08ec2a3836f0892074404c879d08561e8214dc13503de0a6c1b18373099a05cc118800f039e0ebc17489171fea0b344828233016a038c77e8aef0bba0d3429e8f5a86e708c40078173039e0ebc1748917059a08cc577841e86c70a6c179c17303de08c400781cf075e0ba448b82cd05e608ca14dc1ef0462003c09a81730ff20ebc174825f0efa245c3c181eb1fea1754166823b06de074404c879d0bba10f47a08f1302de16e447483f107aa112475284d11d69085e2a38f1483df07bc14d8c41042e14c4739421782e6394409a8e8b12263a7c00985e5042e0d8c2078f8f041a3ebc0a642178026085a14dc1ef053614c41b9429b82e604d40f7801307da101c2ee87b7187a08dc10bc09b00ce41da0f7c1ef042e01a42988c34842f04d40f781730a2201a41e7801309ca312c48f8c5d00d62f3404d8bf309d21cbc19441ef83de17740348531186107be0f7813500d217740098c470f6e01ac24e41ef82e613fa09ac173039e143c0f78135001e08c425d891705d20b34780823305ba0e5411b413583de15140b985291746004c62080731ce6143c07b80671992026c6cc8a9b05ba0ca4780829b045e1ce408981350312199c0af821715e515162ee81ef187a17740f781730a522e8403983730026143c2a28e9505be2bc403387b520ee2ae404d87391b2d151607b85dd03de05cc2948ba10026143c33386d7098e14f411b809b1d9914f615a8b028a53004c463820d1f1e103c3ba822f0ff62b920f7c0f700e605cc0e78013000e086c0f7852900d230d2294c01300e6073c0b980f7000e086c0f785dd00d230c210dc2310976245c174821b059a241405a81de83df03dc00980890a1e07bc294853d00d601a45e68c5710823b642248b4d17e628ec0a282dd0652316c780829b08e208bc089821703122bca294c01303de03dc003850f0c1e011c2ac822f08c2183c009806b00d22f341468c5b1db23d0402682df0bc6082c5f9883b035907be07b80130112143c15a81ef00d601a42ee8c55189e2f2c24e844910820b7451d8b491d96314c26386670dad07be28780f70026189403580690bba2f2c24e81ef10822d22287c50f0462003c0b981cf075e0ba448b8ff5059a241411980b51f51143e0b9850f1ca214460348c268a1f05cc2ee8f111c9d13fe2ee8f10802f103c10688c70256005c39d869a8987004c246c199080223a2223c09b1b410e56079836b803a1f9a1b1c237091a14a21a6caef160d0bce57782f28693177469a42a59a4a1774694418782e6130c60e417382e6184c1a68349030e0b0c7f388831eb2000c1c68279143e1d6a0c3c1730cda184c1a4834d06c60e541b582a5030e258c2ce42a582e60a94585436b86d62c2a1d6c613069a19b41a48363072a2594009850f16160a941b58186872b0e547ac436b8c260d34336834906c618fc7ac4349845e255a152c34d0c2619b413389f31eb20d8c1a4898705490d0e0078446829b05341c9416f8a8a06344a7816e82e705cc19cc2c30cc60ed2193c4ff0586198c39f8fe706860ce408e83270daa0dac4d84393875a13e210fc34b043d0c8e1338fd90e6208ac45f41738a1205cc133861503ee21a42c5822b072604744c3827306463f7a285c34b02361d7c7e5417382e614263be85d9068905ce00985090a1e144428583af057e05ca285c5090026143c288822f02e7142c0b9454991563f4c0654173869605ca2a2c5c9081623a22a1cfc70f02222a2a0c3690b82024229ec06918b90aee15d820b039514e62a38fa71ece105a298c0130bce274438982eb0e9d07d601081f4846f08dc6cb4529974617745d0452799e6177467a4521899a17ac545451f87e223a228dc5dd188d14467ca856882e703d40b9450f9a2e047c1e6450b923624741e645098cde141e27d8507069607dc3af9005023a004c13c4507857e2632282c5dd186113fe115820712f513ee3378345801e0d2c133891702363fd413c838d02390aae1a282aa84db09b426d44f9841a) (ReplayFast.packedGroup 6 0x26469080b50bce0524007823101ba0ba20a4c1d1016b052405c80991a5e05cc69080390efa097c2ea80dd032202d20a4c173017202646908d2f007205240bd8d3b122605fc6a1417b82e602e404c8d21007205844cf80b59a76244c6a140998072083404c800f016a00e421081570e7a1df411887830baa231c06e86d302b202e43c18231001e073c32d88ff05aa109c03581a318e102660e880b904f6026405a80b9046601a40bd423380d22f6a05ac039016a08362f38186816b08cc10681730172347c11a8d2304be02d45488d2c846b004c0b78038846705cc05c8d2b041a00e4114c77d0baa0372106c0b902e601a45eb4207912a36020c3c1c113a2100425d878307fa1a3425140dd8f0612ec12f8a0b02ae0e8c36580dd030e3fd205cc0b90072081c25d878304170ff44e8868d1309081e05c81d180720706039801313a210041ce871309b2047c7d2851516de233a0dbc3510dcd068e1cf81a30c6a0074066813b1492106a0c3c38d11b103762f2865d10be0e2a05cc0b904be03720abc00f0e7a08d41a181cd040e243a0a6c8c7041a3e3c322840f0eca06da06ec0b9029a00e43fc81eb09760b1c1568917141608c400788c7040e0374241817702ae2c3c11d81d10f3a0a6408384c7030d05360a680b883231fe4505800f0e22135c1b881878f820f2a0a6c03909760b1c48b83a4827f03cc24041358c1e1cf409f845708c102e60a68135185a02e40338cb8817304d401c80130e7a02e40a680991cda08cc73b809b1b1a0b7409f8e711e0212e40c88e74826b053405c8187026a01a40358bc6826b01a400980390e7a026c09a8beb18720b740e08c3309723c040c88c36838300e4307899f045230da0c3c14d002600e4034818681c7004c07141b78d1a18220a4c013117a198438884d70c4203cc08f83cb029212f41df84b71669061e617816f81ee22f20a6c0b9013205bc0c3814d036e082c0bf81c0841700e44cf81c180ce10120dbc013007202e404c816f030e05340db8913041605fc0e04233839200f2105c99f038107261158503039106de00981b68383026c6cd414d829a019c661414d829a004c01c873d0382247c01e8e8d0456196a0e0c01301363a3c744801300721cf41c98d95173e0b743c68f011d1a06463f681c11135053600980390e7a267c0a68e8c830f00e461d89131886267c0bf403d8c2600f4117844482df01a40b7403d807a07320b7c099017205bc0bdc17b1226004c0bf8c59089201ac232809b051a294c5fa417f802600e439e865d00da179448f86cb0816226c1df82c7079a138c26d84df01d609c416a8725089e3c020bdc01300721cf44cf806b092e04fe09f892682df004c0b7817b00d613ca0bdcc490892004c01c83291e821cb41ea8303189905be00980390e7a267c626814d8cb604fe11782fa826b184c414822f08a902e60c380130072038c00980390e7a02e404c8173039e01a47268b89026a0f0404d8d8102a213a40a2813f1ca6145c18682e5114504fe009865d123e05fa09ac60f0782249c12d822f043902e600980390172038e1068f8f02561914207868d0826182205cc173183e0264610801300722d1439e80b9185620a41a8806b045e1c2c5e240b9802600e40b9854700d62f1404d8be907663cfc1728e31133e309204cc013007222f438884d701e6047c1e5849910e210fc59a85c10b0a3cbc28c40398072064404c40b58f06349a04cc13500721fe41fe87831e6a04fa01cc039029a0dfc05a84a50462003c01c8173039e1df425d89170f061fe42ea82cd03d624141b7836501323fd4119823b0172038c0e8879d1e7610f41238f411e2605bc31185230b72149c0ac850d02760b5447f82a4816b00e40b981cf0976245c166890506ca3fd411980b50fce05ec47f82dd1555053601c814d1a6600e40a683488413002c4fb414d829a04d2102c20500163f644738209134e07320a6c615007205cc009814d1a520a246a4830910a2356467a806317c20ef4115822f0c2a019c637877f08b611e40af820b0bee3f7a144cbe100ce0a6c637414d802600e40b982f30bba34944288cf317ba019c04d8c6a80c708347c7840f029a0cb419586090c0a0a2403142f3876e234c01c85dd0176351209ac13500722f840348d4085d3196c6a1427b80d22f6209ac0390bba34f40348bdc807300e430a877d026a00e40c8c0a702e60f8c23c813f80e6130c0b5413580720edc1de84350786064409f827b186a05cc01c83e3026a12941748479046e019c65e427b80720ef41db8435078604fc09a827b032200e40b983e3094a0ba423c823700ce0e6213dc505027f04d409f82f302e600e4252830510a22f7c03383e3076e0ef421a83c303220ba436c82370c2a413c13d8ce2860b0ef41db8435078605cc25283e303220ba436c823700ce32d2179c03902e604d42528c2710a213945f9891f04f717941db83bd118210d400982e904f504fe01c8135027e0bcc3db85dd094a019c0b983e3076e0ef421a83c303220ba436c82371182004c20c8c7d0bca09ee077827a85e700e41db83bd086a0f0c0b983e3094a064417486d9046e019c8394237877a08bc1db861507be11544c0820b129e1034304413f80720edc1de88c1086a004c25282370f6e2f7c2ee8bf118a61794077813f04f729540b7423782e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7be28b8f9083cb177471341d783ae384c2268e1883af114c2258e24827f04fc0d8c04b1b65054e1c682aa827b13ac0d84129994207c40948c9d027a097c59b413d827a04a41068369027a19cc0948c9d193601a40a98bc3194e0a6c3c18ca282530d440138ca10252252c653412983ae0d4401385df0086004c39e8c9b06d2327c0f78ca909ce26bc0b985b903b6328c30a845709fa0874094844104760aba0ebc1d719320d4401381ef19520da464f80a71946318400d8ca116aa177c021801309921c0c6538ac518e9075e1a88027194219cc2ef8043058612ec5e18363007e009a0a9c027193a2cdc81c8229008502be5df806918f10146044807301f219bc0a985e511de075c01386cb20221c14057847d00a223ac40f41d782a6075c17e801883af07941b4415381f2054c1b48039008617842ef8027033b01cc65d80ff0b06075c66241818cde03e426b8fbf1d8a102c347819d13f9054e337801915d609f42f481fd1ee60c840c088dd093e18e47e08b9b104e0afc0a98764830316c442e8180864b19bc1da427d8e8600620f3c4ef05c20c92013c263007232940fe802700d21fe45e640279992098c01c8013194a33ac63f8039194a009c66884f916b631bc0a2826703ce338a133c2fd04f9079e01c8ca503fa3f7c156802719a201cc65e84ef0362099c65a41b185c20e9a013c1b119ca0cbc3088ca5003225cc67181e718fe2e6c2f481fd004e181c7ef8cbd196a0ab442182e10969079e1978ca519ee00620d8c1b118fe098c01c801319d632920d8c2630c2a00e41de81e7194a08ac1108479197a099c66f8cb50362338c2f981fd0b9a1804486886483cf00e4652840103cd071e42f81c6855703d41554369827a03dc247903900850d8e0348c9c827b04f465042fd95d60bf4501888d0e4d0d462ee8ca0865f00e402d80428657010c3bf834285df302c0338c9883f3036c2c58dd083cf01cc2e8800883530cac00485ef1f91008e011847f0352047417785ef035207e40f34315862a0a04254432b8032224408741cb86560cbc0e5434d81de10ca18ac31512be12a20f7c0590ace07bc07789e284cf07141338aeb15650b8e57582e284430d1c4c582550b9a0882171c1fb09162c5c0f182e303950d264f584dc8193003431089810255005600a825b08d621e406443478032233403f810e818700e4061434380ee36ea196c2251b69017e02f8018828f00343a28cb3028d0ca601c82dd0086132c14840d181a2016c01c804b14c6010a068c329065a00e402d80d100b6184c2ee898303090cb602d8039011a0ca601c805b0c4a0ca401c805b008608542ee887d1bb50ca60218dd7042a37da184c5df1d7506ee0b5898503760ec40c085b10f110c1610a8042860703bc042cb850109084e033894d1835069610988270f520eba09dc1a502750c061708ee885f73a1402d8dd680b327942b3805906a2036c4148a13159502666b885e7013e02640108adf1dfa35cc174c06917cd026663a809900d635ca04cc313014e18546bb85dd0bbe35ec04c8d5a84ef09dc0f48be684ef0a0c0338c74844b09dc09f85f3037200243508073003e40643778008827f09dc09f82e9037217c403982250802271c175819911d200042e5892b0ca508960dc8021138e089481782cd0042089403485dd182d0bce5bf85dd170504f62ee8ca480fb17c476883130c2a01cc200807d130a21d409e413f827e266c174c2770c2a05f416cc5e1054b177c71a413f84ee247c09f42898bbe385a09fc289027e09dc2f085df1c2e38e46bb8e351e7e1bbc716413f851204fc13b427b82fa38fa09fc5e10bbe066471a8e171c7204fc09884491c5a01ac2a38ca10f463ca213bc1b9021e17e413d81b9021e09dc0e1899a84ef06e408786fd0bbe06e40878e170bbe06e40878e330bbe09ec0dc810f1c4606e4087827b0bbe0a9413b8737159a1eec16c82910562345216cc2e11aed09de0dc85e104ee0acc1fc8d7a84ef03dc2c18fbf1d8a166428c85c90a5a21c413b42a58372043c13d85df0bc20a9471a85df00d6328407781b9170a3d24042865f0ded0a960dc810f054a177c7e282cd80d2304a152c0f30bc206e4087806b194a160c59b429b99522a4464f427b84f606e408785f884f706e408782890372043c13d86fd00e62b4c2ef85510a4a34546bb84b91c710a36653806718310a262ef8e3284f706e408786fd051217842ef827b1c2d0a2630a85df1a2a385c15882891aee0a3465089791d9d0a3630a88430f760a4c19a82f085130b84655427b9c5a03fc71a426d8706192211ac04300e608546f7423380720c020c2c039030907c62ef804283cb00e42f0804283a3177c66e41a38bbe2eca0d0cb091e76091a042c01d032e02141b481e50ad1064601c905c82ff16640c6851903e210a20bdc313014e02620a4c06719b504861de822f076e10d4218861500261cf416c814881d3019c658405d8626048433a840301d209b402e409980fa27443428984807300e404c80b5877a0edc460822f0456004c39e811d016a05ce2188494829318542f183f308ce124c22c40a3877a08bc11580130e7a04741db843508620a0c31a814d0e62028c1c480cb08d2124c21240b9877a08bc1db84310c2a0f7c22a84db13020b144a78696816b157c0d0834702e1026605c803902e6) (ReplayFast.packedGroup 6 0x3b440ba4181a07a09da0bfc0091ab505be0b680f5037205bc03985df003f35dc00f8d9082df06e4004902c82db05b44a581dc82db00e4199416981ee35d20a7c2e509de26a207ec0fd14ed044601c81110bc229da088c0390222341a0a0cad3024504de4118008826740f400440ff838a18540fe822108f203fc48881c711cd03fe2f481fd0c021734486863681e70214063c5dd1c2d02860108073018e02841f583ef0942083a078c2351ba902b601c82d2812b0ef40c3408b806605d2044c5dd1a2901962ee8e32808b24343004033941200cc07b8fbe806702b40b0808900ca00cc36d866109ae01cc04580450b6e16ec2cc89f1044a02341b8843f0f821fe2045c4f501290116330808b015a03c4044806500e614644e6818d01e63d24248848f008a043c0e0836881f301a460640f180e61704429884e815b0584044808b00ca135c03983b9021e04fa044c6612022073c04a866109ae03cc26084f50a023b1401c808b00ca00cc36d807309aa02b40c6817f0baa2cf420586d5078e251434a8089059102b60e780950cc2135c07984c109ea14047628f490072022c03280330db601cc26a818d02fe102c1e3849b09ee096436a821104fe0eac05682190d2902b64b081f312b10256045866109ae01cc07b84d5141222f476284c10b3214642e4852d0fed022e01986db0ddd02261b6836512b1019626b808b058222ec01986db0cc201942e0852f01661a3a032c08900ca022c15e84d71fb622ec2cc80f91f8621ac039851902b202543938169026d025604584d7117602240328fdb0b3201cc28c80f90b060b04436848f052e04cc0b6408b89ae3f6c330869503e61622044c0f9091e21ac00c824d133a0d6203dd08719f9019607c848f1f8604bc36581808067198426b807300660194504807b1d8a13042c1848f0b320224087851909aa03c2044c08b003101ee019808910d601cc07c8b9b003e02b46ef40658066135c079887b091e267408740338066019450480dc80cb00cc044867d02dd00ce03980390066016c3cb808c806701cc01c807b10d600cc03280fe806721ac032866109ae02543f18311006603dc26084df07ae0fc41e388710b9203dc33084d7012a1f8c18880330dde01cc26084df07ae0f641f883c7109e05fc2ef878a8067198426b814f061600cc04a85d50fc61b4c0a0831081ff198401c82331812053c19e40958cc20c7c1c386ef012a03fc0c190110465060e79d81ed15d20c2207fc03916be2eec53d8b76812b0e1c0c18095169e03fc0348ba68307058411940959e7607b40e982d51e46198408d400f81ba029448b800f120a0e92007c91704621fe4142800f0f61015e48b82310ff2004c3e680951df6015c0c183a4801f38b400781cd058e05d20cfc5dd1c5905de2f081b082eb1774042414d8b5a385a05dc0bb0b65040e0bb88c10fa6040a09cc0f70ab6067c0ba4085829a0374052814d01ba24fc09c81c91c3608c44938e3b029a0374224800f010a383c4148e3f03ca38bc1ca8d7b14760b4471e41e59e7e026c6bd41c9810a085401082251b7a072460b809f0fcd07260a6818780d20372042c14d01ba0214052c06b025102160a680dd127e021470d801103e902161a78e3f01ea0d2c0c3814d01ba021433785890cee292c3af8d1909a60b4c1378e3b067621bc1b6836f089235ec2368b831f9a05b40a288f5142622b445786df114d02161e7834f1c7e03d41a5814d01ba38bc0e48d7b024e029471e8835010a04a20e4c34f1c7e0d2c0a680dd09d23cfc4848e3b100222847af8ed30252092471e41878a1205340c385311c35061e00981870cde18a415f84fb00260d2c0fb82790a15061e0c38129029a070603580dc830f38bc009814d01ba3b6c6bd83ad1c7e3cfc71d81578c1e16320a6c2a51b7a0edc1de84370456305c0338129050611e411b41399c6a177c6de40e3801a051c40880d681bb266c6da80bf817e303c06e80e31c25037605f8c0f04fa037471040bf817e061a06ec0dd1a21038e03781c10a6103760ab81c8817f388c05f81e5144604e205fc20d017e179411280dd1b6902fe712827d1c42382c00880e316fa38a41128db504be12ec715820b1a22053456280bf000e35cc00e8128841b388c2ef87831b6907961458b32829b3b740088db504fa3884709873d01c62df46888109028a13a40a882290419038e0a680e3133636d2071c0e31c460794031414d801a108471185dd0bbe389c6da8783029909f60f28e2283af019c09441c9830e382c7118b33069e0c9c09c415782ae061e0c38e2682af388c03781570bbe038c6da415796fa0f3c03784a500ce04a40ab81d7124e096c4cf81c9062a38a439b87b51ae62ae418041d79c562df41458e25044a36d4009809b1ae62b142748e2909c6197436583bf00d90726493825b133e228418a8e29066a1e3c6b941878bba388a0abc87d00ce04a401e832d05162ccc431403d8026072439e803c817f019c5618f550baa303c1188783030e03740ab8e1303ae38a405f8b0e83cb09f407c81390026225c0f2427d8272079413e829b1c52004c262429b9c16177c6da80731c2609f400985dd1c4e198426b88bd0e2203cc1b88d7309de23f213ec27d04be04e213ec27d0bba389c247813884fb000c0f2807309790876264848c841b35cc7058e29061a)) (q (ReplayFast.packedGroup 6 0x14001807100da1eec78984af0a7e02648438039000a000c03883f100da00dc04989c3098e1eec78984af0a7e026400f84ad09c23fcc3d9879301ce0a641588b03020e0fdc2b787e51eae01d40df90190bbe07ac4c48e828133010c4d5808c80eb01d41af406d803e270c26380e7000a000c038809305ba00e40368d2f1ba618c415887bb16060a645ca8da300c101b607a8037003e270c26380e700060f24215800500e2024c16e80390132034469c85391f4e1104400880915723b0418f8291052a01ac06f833518ca042c450806d1a6d039e049801f05ba00dc00284e912da2904400880908822ae4760831f0232075440c8328818b024c07a82b101be023443e8dde8133270c263800307920014038801f007200dc0498099018a1bac4b682b11e26012c3078adc818b034400183c90856270c263800500e200e40628093003e0b7401b86310f763c4c0348fa71871031601b8043011a377c12d88a1124e178c3078539067e1104136409981a2131c01c8099018a024c00f82dd006e18c415887bb00d62c0c14c8f13020a3e9c0a18b9d10563302062c42b098e00dc00f8109000a010c0468ddf07ea14e422083568133131c01c80370126007c08480050dd6290415884410086012c1fa8356812700d407a80c50bf2031400f800301ea024c01b80eb01ce177c04c8b8d03da0682075c0c5000a000c03880f52025039e062805b0126177c00f803709d203d45c680eb1cc503160498005000601c40628037003e03d40218dc316ce13a402580310c1e2b5c12d84b11b8a151c0fc4093800a000c03880c501ea1024322840f000a000c062801f021214cc04980430096096c49383f501ce183c4808238812719142078005000604ac0498ab70afe177c21f86450126007c207810901ea0fd4727806b1961024e0958431021a1854322840f000a000c03880c501ea14cc049828307be078426d8e5e818b007c01b8035007203d4002800300e238242748e0d02121774042873d1a1a0e4c5bc8031028a148c4b687d90fbe131c3aa87670ee2270c54a8115081608c411788b103120bbc31a80c481d700c448440d9806603f201bc0f7006d03362ee8b7e817f177460940599baa00e470a403781ea016401b8dc701d6348a01bc03700b240fc55a4037806e01640998d1301d6048a05cc65d003e042407a80030bca0e4202cc039000a000c4118e2d02ea02fc00f810900b240341db8c1106e202e40eb40bf817e003c06c403782d200dc06640d3814e034a066c0f7032100de00f82dd007205a407b83d302da0a543da88331d823b4c2f1803716da0fa46ea81d303d6103c0d689891be500de0b4803900ee03c400f814505ba0a543da8ab90226062401c83d3008600143a0823b006e137c066816f0e7237ca0b7c2710c7a03520b6cab1008505a607b80eb81d603d47f640eb82d205b204fc5e5013e007c08480030cba1b2c075416d8372002456940eb81d6150c35e4169803e0b7449181ed03d60ac414887bb0bbe0a645d48061800a000c207864508a201820b2c1db02e502f60218215017904de47281590a76270a086c615091103be0be8c5281b7177c79880fc8133177c07a8e4f1cc2252c72f401f81de007a024c0430506023200fc0f7003e367c01a81690072177c55e403581ee04ca00fc049026e0014001801f1b2e00d404c804b0072208c06e4099826e007c0864035826e001411e8d730072177c55d401f809203d40028003006a361400f860f047a35dc01c81951dee3b9406a81dc803f03d401a8049079e001400180991b5603440b7801e8133012401a8da5089200142a38a9100d63b9463e8099007235dc0e2825314e609740b6811c813333cc07a8d8501ee0f3c025801f03ba0ac43cf85e50cba1b2c7948b6309be07b435e808785aa3bc201ac049013200d404380af8072060a043c0f5000a000c1128d791046012a01ac005000608f401a8039026a05d201ac0f5000a000c0f889271142096c5318367066a059401a80c5138a11cc1408239010e0f3426384db0bbe297c5978733042d0266024862501ea026406d80d1044a012c0578253007a05d2057c25f026e02ba04cc0490c4a0014001809900d6177c0258823007204a204cc6250302094c04c8d7f0bbe08ca04cc0490c4a000c54885df0bba012c01c80851daa0264163889a8303189402485df0bba012c0b68099807200140018823010a1cf41d282e8809300140018049007202620b6c22f13a901260b68049060a357a0b6c005000601c44c840af815e019c0358bec8133208c04c4137830a060409b80a702da03d46d48d851b22007c6b28cf3056241fc557418583020014001818c830304dc0c28039030106162ee81370006177c0218d6912e226ac2af8172826f04dc01981a70bba070409b8033034e02142ef8184838300140b680f50006208c08741a7800a000c6d28da70bc201dc0c6c03902df208c6bb4137800a000c09b816d000605bc01c8d75013235dc6be85dd010a26bc21b8be702e605fe03383df025105be0b7816d02fe35946bb8da91b3e33cc1588a1520fe2d8c00d8d908307177c025417f8bbe01220b7c0f51b0e36140998d6f00720be20b6c16f02da05fc0398033034e023413384f082ff05b40b7817f000a000c2f2818d1046060a0c6cd77038a0ef411785948307) (q (ReplayFast.packedGroup 6 0x185407f83468053018c014404583f617a40224063894a03fc0044037814e058a014c03700fa00a42ef8e0d006e01f42f0803f010900de00180b5077a08ac117861500260e04252806300ea0aec191811d034a092c46d8a850ed600dc0ec85f680eb02d40428f750053129430a80750052029c18989d1130a05ec1a4402980ea00a470b80b502e900a60018075005221bc10484f8805301d400983bd045608bc4698615070200a404481730e7a16e408e815911b604ea044c003010a01d400980070052007409486150efa019c05f4029800601d40098007079e00a403a82830c2a0e041de876b046d01d603e828b044a0a0c094806700e901f60218283068501d630a81b9068e01d414581e9044901ee2f085df010a00cc7164079814e01f2038c60f08c101b6008842080c3029c2924023804606a201bc003054500d632e808e8063043c135402b805600c41be80dc806338e400185df0bba37040428013076e0ef439e8173045608bc18e811c805700c4118802b077a0372018ce390bbe3702015c0031dfa282c1a2821b09760b1c48b83a50149007e10a8342800b0084052400380f20014001807100c200d40498037094a007c0848031010a00ac39b806d00f60ad41dd8521126901ee01a806100620224042402b923e00aa018c079000a000c0388061006a00c45bd8d0f00da027c0a6406d803e018401a8079000a000c0388b7b1a1e051401586db006e024c252810901ea0c3439b8e1d0a2e0b8409e88a3018a072c0a84031805601b448f8061006a03740018037003e00ac43e803112da131c0358129079a13a4258853f0cbe01ec0158005000601c4030803501ea097c09f407b823e06da036c003006e007c015887d006225b42638361079a13a4258853f0cbe1b6c03080351f2e01b421a8b1f0bca084c0944031803e00dc27480790056018401a880100623b4c5c08ebf14863de406e407980560014001807100c200d407a807900f621f409f407b806e007c0498645098e01ec4b68809063e13a403c840f00561b6c0308035094a03d400188e905660b3c28e85350a6e14ac32888f1052624dc44782d705b60d740ad883d11861f141aa833680f701e4002800300e2018401a807b1b6501e60158037094a007c0848063007a13e2015c005000601c40308035006e129404c802b014601e46d9806316f501e601a8061005602140738099012600dc252801f01ea000c27480b701ba02e4095840f0c8a018c21a88e91b720acc16780790a561c0449c40b980c200d4051802b05e502de051803500c200ac042806b02520334015809900c200d401b84a5003e0424207864500c60fd413240a3806a01840158085006e007c05184e900621a7404440a3806a01840158085000a000c03880c680570014001807100c200d40498037094a007c08480f5014600ac05b873d026e03ac6878145013e0c3439b81ef1c39027e00f814501ea00dc252810900061cf40028071006a02e404f84df0a8628dc7e385bd0b4a0b541838ee9070a1db40b887550ece040c54a40eb806e007c05180b7000600ac073800500c200d404984e9006225b448484c701ba26f44e183cd06c210d40b983f106e23cbc58a8129051a019c0f38bd4816f039c04c8005000601c40308035006e007c6d981b1006202da051c099000a000c0388061006a007c08480a30362010c5b2812b081e3c3c5fb8165030d028e0738005000601c40308035006e007c084873d07262dec05180dd1e7e04d45c040a3803e018401a8005000601c4084873d07262dec0368b4300ce028c09440e78132018401a8037094a007c0848dc101ce2e1c7c78393058a018a073c037003e039c01a8005000601c40308e1f09d200c44b6869d098e02141e680eb01ba01b40b9817f183503ae0018037003e00d4002807100c2387c018896d098e0f344e180e709d21a7404280991b8201a460d877d0ff20dc42fe88a481cf00d40308d1c8133018401a80f50132089430780e71c82178413d40e78132018401a8037003e024c03d80e712da131c3228b8713860fc40f38d1c81cf00d4030809901ea0894307807b012600dc00f8031170e191426385e104f639045608d1c8133018401a809905b102de00f803709d2018401a8003016d026600f803700f613a4030803501ea000c1128099016f25b448484b1098e037429f83cd06c20d04276409981ea018411280350006026406e828302ca06d204cc809063e00dc00f80f500c208944cf8035012601ac2a3812911420cd44d287471a3501ee01a8005000601c4030828880eb177c609406d806e26f400f4061812600dc03a801f00f62bb4002800300e20b7403686310562177c49187bb03d607b414c8061173101b6049803700ea007c03d8aed000a000c038803901322da4207804900d9026601c8005000601c40468093006e01d400f807b15da0b740a28a991bb621f46ef8099133e0ada04cc093003e0b7401c80371dd22ae440089090092374a03dc075006e007c04982dd007201ec27480e7016e0f5c79387df0ad61dc43dc8f470fb6045c148829506f20c6434181bd06a6052c52b817880f700140018071007201ea03ac0f5003e0014001807101260b7401c83f113860f2426380e700da10c403a829101be136c2af80990c62421a03ac039006e0fc44e184c701ce) (ReplayFast.packedGroup 6 0x5e00b80050072012c0158033021a25440158033002e002c01e801d000a00e402586150186177c7528eab1b3e05f41658ea8803b043401980050072012c30a8109024e177c5d4817d142a007201ec02b0066005c00280391fda012a015c017000a00e4025800b1cbe008e30a800500723a9c238822d142a038c13a401f800a00e402580230051005e00280390096177c00f8017000a00e402580298bc20434628401f802e002c00f8029000a00e4025861501860c6c12782631402028c116827503261e340ee4029800a01bc01c81cf013a1a9c1ee4023815e001200fc01f002e001401c8e5f0095007e00b80050072012c5ef85e1045a066403384fd004e11a421289811d91005e00584a5000a00e40258615007e0434009801710a22f7c2ef817d003b001401c804b079e36a40938bb703da019c4918cdb05aa0f7c01887570699005e00280390096185425283cf0186177c7318e5d02fa398427388430e2e019c41c8cb10d52053c1ef82d51b0a0d343ab84868027043430a85df01de001430a8bdf09ce238c611400b800a00e407680170bbe002c30a801301fa036c5ef823f1a4900660cb82f48027002c30a8005007203b42ef8d330d3e38445ee806718d5002e002803901da177c0058d3c801f179417686d1018d002e0048005007203b481f8005007203b400780130016016c20880090bbe0064692801d15223c1c0358d3318d633cc05180c500f50076002800f0072408c0764019800a00e407685df001e3544002803901da003c0e1801300162a44699400b80160012007c00f0027001401c908501d9003e0078005007203b400980171e7e177c00c812719e50066002800f0026005c01c80ed0bc23cfc2a3844900b601ac0348f2909be00741f883d507b61f7c2158805095e131c00c83cc803b11242a38f2909be00e4076806900d6178479f805b039e00743f98805095e131c1e58011025e2f8200ec449082e10ac1e4801980222f845de8bd105ce150200bc009000a00e481f80ec8027001401c80ed0bbe34cc0028039138e03f2007c005007203b4005c05b078900260198111000b0014005800f00120064039807f044a0232007c005038a002c2f481fd0ff2003c11785cd0026047412881e3071e03aa009c045121a3e6446e400f800a07f4413400b800a17bc11e8a0500be0954011800105c601c2002c00b01ba02940098029001e007c3398005079e005c00580dd003a36c40d8860f0bc6298c450825b0056001c19a85471ab613a43a384a71e1236fc598871505aa1b0435c903b0a5e144a00ec029001e001400580dd003a089430785e314c6228412d802b066a40b42a384e9072d00760098029044a001e00e81970c1e096c493808f095219e40034013803e00a40078005001603740098007007a08c4505825f0efa1e0c48b84bb00ae00ac2ea82c7087610f42a3806b0252007431a87b11fea2c3c37c89bf01ca057406584411206106c02088cb0d8235f201ec013000e003c00f8005001603740348b37003a2f9c0318c151e7e00f40154063803e004c09a40298052028c00f8339069e00ac331800f000a002c06e834b076a292c3af82c10c6a3f340ec83cf0362177c71987ed152238da007c017001603740348c110282005c005800e803f005c00f819f0109007e00580dd00d2021405f8085003e133416c8005079e002c06e80630362010c6dc88a114c60cd4518802a80c7018c073401f85b2007c0738cf900c7142410d401f817e0212002c063003e002c00280dc803f01d40318065003e010a032c08900160374031806504490226073800b01ba01ac0948063069601d42f080850cc6027c160811b0ebe25fc05489c7061d01ee1a58317014210b4134846f099d01d6031800b01ba004c57780a480cb085405240639c2e16b400580dd00c608c407c40638026002c06e8d0f00c61ed43dd8245053201ac09480a301362dec54a8d7080c703cc1d782c7055a004c48c80991c12002c06e80950526303419a8ff50c6a029200bc073002e022c70b4017802e00a600580a501b9005e00b8033010a17842ee800b01ba249c16682311b71005e00b80330109005e039817700ca005c335802b0cce19bc014800b01ba1124009809b0bba383471b8a3b1aed00a600b8a0b00162cdc06e4017802e004c2838093098e177400580dd1c1a2dfc68a82b500d604a404d8d771d9601a41708c1305a238da00bc089002e13e200ac77f00fa0052005c0750052002c14e85570191002e031807500e6002c09f8075028e00a2005c02900ea185400580890efa08141178563101a035c03880b5019e0e844a14029817600a403186150efa01ec19540bb80ea01cc031861501ee385c17b8563101a1d2c5278e37016a110470681890b522a0c4c080bb09ea35da07bc06300ea18542ee812d010901d6014806300ea30447168437076e177c091400380060a9a07ac003163903c6001819c81d7000c57940e780063bf2066c0030661031e0018704818b000c5c240b98006252205bc003201502d600183e08147000c437402d800600b204fc0031fcd026600188968127000c36b408f800623ca044c003108101f6001818e800f000c00340758052018c30a8075024601f41c083bd0ed608dc0eb407d805201d4091802900c638b42ee8121010901d60148ad300c7)))) (q (q (ReplayFast.packedGroup 6 0x183c2f18a010b160bac200816b0c76194c4678001111616e4474403380123a9a016c6ad017202b405b4029803200cc0148663007e40440168009000a00e40218663202200fc1a7805707360024331811b05aa00142ef8ea5206e090401a83fb1d51015e00480050072400c021402d800a00e4021802d20c6001401c8043005a006400280390086015c2ef8cd71e7e2a4463e828f19b5015e002803900860d3c0e8402d80d6001400c834f02360b5405580571d3a3ee40164057800a02ac2ef8e91206e365c12083fb051e3a52014c0330052001401c803d80d6098a014c0050072010c131803d00ce00a201ec0050072419402140338032001401c8033003a00f402b860f0096419400480050072015c307804b0bb20d3c1a583b50ebe02b41b7831b07fe3a9c1348f3f03b9015e0048005003a0d3c01c834b1402087c2c588a105e2088c11d804b14c217840f687950f321e6c3c985fb0ada06fc156827305aa015c02c8fe31d5e0ddc758405983da17841f284e90405015e0048ea11d323a2c57c8e9e807b006400280390cc6404402581ed0cc600141a583b502361d7c15682c105aa18d40e98fcd0f2a088c3c981be8067028c145803d00ae0074145803d003200cc00280391ebe012c2ef8069169100ce019800480af001401c81b304e9014e05e8077016100b61a7828b005a0a3c6ce4051814e005a024c0050072073c13983b50152176410f89ef0b150116051812e8077002405180c50956170c2dd82b88063002404887ad0a81006600c8031002e177c73780190bbe00ec051806b197500ee034803b0032177c002803100162e6461881ed00d600444918cbb05ba026c6c8403b8032177c01d8e468063006401d90130c1e00c406a80190bbe3a0c0028019008a285401885df1732011e2f1860f0bb60014322840f0d0a18140f589fe808b421c00c4031a032006601d8047000a00e402180491ba6370c0468cfd1142034430783351bbe151c00c80d501be168c6ed4019800a00e40248dd3008e00ec6e180d11bbe151c046804311420cd46ee82df0e8e3c246af84df0062006404d403b800a00e401d804302ae023201dc03b0016183c2f18f03088500ee0048005069e011c2ef803b203201147418663007e40447378e7f1e0e01ac6c88cbb01460c0a01dc0091ebe177c002834f0072073c50082ff001e17946c890190f3e0a1c3658b9907e2031c0f6803a808f002400281cf1ffe016201dc2d515ce00ea022c03905f500f6002801f8012007c00e803d01462e2a01ec009007a0d3c01c80a316da01145d585e30c1e17847818bac808b00245d88b97175e112412b830316c100f600480a3173d007e00e801f014600ce01c906116d5007e00f8033007a0114051803916ce016c5c9404589ce151c0208a910882028c5c784b10bc6183c450825b0c9e200c19a86e8807b0d3c01c834b1142012c01e8a910146068a01ec0a308c500ce05180391e862da200fc0a3003d00b6729834f1d45007e01c841516e9007614180168037194c7d885ca8013006c004801d06760142004c01f0bbe002400e803d01e2009a00cc92704b60204254401584b60062004c01b005a00cc05180c50966002401e801f002a01140348b4c808b001450a806918b5006e00d801f00660772016c02d003d00f62f0801e8057183c005401b8036007c00a80330bc2177c03482d118a1007603580148037007c00a800500d600ac307801b007a175c330801d00a613bc2f0802704b6228419a8e5f02020f444aa403da02200ae0028039002a10440358109039e01cc015866f00a20c9408d834b062e265409c83a302a603d458780a9010601f42a489fb08e9007600e801e8057001400a806b003e01cc019800b006e00ac50d4037800a0b742f08923004e07b40518200805729d4759844900b6095c44240238bc60e0c323401f803e19840028039012e008a00fc01f000a00e402180230096228419a860f008e00ac16e845d15ba0a540f58f410f6a20cc11685e3035900ae01580050072276a015c005004600e4025860f0086096c48089270136065c33c80e0803f001401c801f00662bd2011c073000a00e40468dd70bba05846ed401f800a00e4039808d003719bc8084015800a00e400d801f0046010c00a804a8047008c015802d8066397a015c66f2022005c00f4023803e282400f80050072129401180d8803f007c0199064803f001401c80331671006e002803900e6007c00e80430036005a00fc0731ba617840198e72803b01cc01990188037001401c80151ba5005e00b801b000a00e40e78036802f006c00b8615000a00e4046823f2031006e00b86150016001400d801d003e17842ef8e111d02391c0be89d6803f185400280391c22023200ec01b000a00e402181ed0bbe178400580170c2a043400e8a1512460b747a285df00f201846d4401d8072010c2ef80e91845006e00b8615000a00e400e80430bbe043400d8e5f171a0174723401d814600742ef818a803b38445cc401b8016005c30a80050072010c06b85e10bbe043400d801d003e01e40be8e80803732ec00d8b58803f3a0c00d8bb6803b001401c80430562177c16f8fa311523bba00bc01d002e007a014c5df0051005e00e801700de18540028039039e21a41a583dd1cce0e7c1d486a704e60bc4016401d807e) (q (ReplayFast.packedGroup 5 0x3600280390086012c450833500021abc6748d690e66168a003c001001a001c002803912610036011801f001e0064003800d0026177c0a48c5280270014000803900de177c116802500263a52012c5df00d6336a011c009000a007c02d800f0032001c006801d0146008c181800b000a028c00e80251242000e16e84e9000618c2012c167174a3df40d58d9a8047028c00288a1066a0054490845d05520b7427480030529005630780a30029007e0078019001a001c0028039008601dc6ff801d0146183c53188a11bd2381c19a85470d5e35ac00ac0c50029003e00380050072003c0218077042a37fa007c051000e070c812400d800e00240028039209637ca003c00d000e00240008005007240aa003c00d000e003c004903e801f0024002800705be00341588a150bbe0a443da8ec1001e007c7538ccd1e0a011c752401f80122ea2007c00901462ea2003c009000a0b7c006803900860f4c68080d31142028c00c833516da0a543da8ab90e72001c6b1400d801a003c00f800900a2006400b85e3003a001402d80010bbe3d8c338800101d2004a00fc009000a0034007805b0002008c00580250032177c01580290146007c0f688950606361c5488d8a804b0034007802500522bbc00880250bbe0004788402b8002393a011c00d001e00040118215005241a2011c00d001e008c01280298002423a012c00120d1008e00c80050072183c312800f00b6000404e88a104b6007c19a81ed000e009401182071a4100960008005035e362a011c4e70bc601041e8802e801f00040028039008601dc00e8dcb1b8a178c3078a63042a228412d8dd100320cd42a3804109ce0dea006c00d000a00e4021800f011a2bbc008803e801f001401c804305be183c10a89271142096c0268019067e20ec27382470d52004438a8022801b001416f800f001a098400c8247063e0134318802a801f001401282df001e07b450a85df1a7a070c00c84e707c9003e012800f20c10096002805117be0062007c00505be070c035801909ce000c3188f2100162ac45a840038f6a1eec7698f13136d00060148035000600242e485bb000a00e42f382eb138e003c0008025138a1454467400f8bce27b403682eb08be1d343468048800700a401a8261000a01441a7803900062bbc01080110802179c2e589850a5e014c334800f138e00b2029c00900420d3c03d82a0807f0014028803900a5000e00281cf007e039c00880250012261410e805503761a3433186d5000500fe028803f0037000400d403f8802014401f805708f611dc2d4881e80af0c5c1f3403f911616dc2d28599019900d60048029044e) (ReplayFast.packedGroup 4 0x90c059806d132629fc1ad4003800a267c00580170072073c0018aed146a33141f880448027002403785df000a267c00b805b00ce006c0348d97032e004c01d401b802e01a46624015801a005400e829e802b00440078019000a003401c85e10bbe419407e800300d6077401380c500d23142009c1ff14920332008c00d006600140068007133e002c0088013001201ac03489510bbe002466680c51b3d004e00485550bbe07b40988ba88023001c4cf8017001a0024027400f8022003c0028039000e271c01e4011801e00140288001001a001c34c8039138e0304009815f002217844994013801217c40028039138e0bac028860f00360872008c005001a0144130885700a21bec006400f800a0034028800f042a002c01c80070be203040108261138e00442f08ba302aa3662008c00120bd003e0348007001a00140008039001e2bbc00885e1138e309a007caef0022001410a800b0182027401c80690bc2271c01b8bf2801b001c0028039008601dc00e800d0032085457780bd002202c2006c009000a00e402180a30096183c305801501aa417400080050072003c0068dd11a1635b43db8e04801f001401c8043003a00046e28cff1ac21edc6f3400d800a00e4021804b11420cd40008547001a33ec5b38d5d1b9a133429086810249))) (q (ReplayFast.packedGroup 2 0x16c01c81cf0bbe000c009801b0016028c09783f1003a2fc46d28dab03363e1c2a384c710361f7a00ec0c5006200ec52480fa8017177c0018009000a267c00582b10072073c3cf812f081601ac5e58b5918fa090c0f6808706b5006e0028007133e005c01c800d0bbe016c00081cf1b2e049c61e80c503be) (q (ReplayFast.packedGroup 1 0x3c00c805b000200e40e7899f002e39747318e4f02623cfc035812f1b0a007465840098012000472a4003800a0054003899f002e00440078019001a) (ReplayFast.packedGroup 0 0xd0002000c72f8007000600342ef8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35340 : (runProg 6 (evenMask 217) (s35340,get4 s35340 0) p35340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35340 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1024 116),Z6058,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6954 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7563,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z285,Z4900,Z285,Z285⟩,⟨(R u96 Z1241 96),Z6266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z7066,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2964 50),(R Z7788 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z478,Z5487,Z478,Z478⟩,⟨Z1403,Z6594,Z1403,Z1403⟩,⟨Z2228,(R Z7208 u74 74),Z2228,Z2228⟩,Z3163⟩,⟨⟨Z697,Z5785,Z697,Z697⟩,⟨(R u32 Z1581 32),Z6814,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z7345,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6104 u74 74),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1918 u97 97),Z6985,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2754,Z7605,Z2754,Z2754⟩⟩,⟨⟨(R u5 Z303 5),Z4993,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1293,Z6370,Z1293,Z1293⟩,⟨(R u112 Z2074 112),(R Z7102 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,Z7816,Z3018,Z3018⟩⟩,⟨⟨Z543,Z5574,Z543,Z543⟩,⟨(R u96 Z1440 96),Z6642,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R Z7240 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3250⟩,⟨⟨(R u77 Z766 77),Z5833,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1644 96),(R Z6858 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z7380,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3509⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,⟨Z1167,(R Z6152 u118 118),Z1167,Z1167⟩,⟨Z1977,Z7013,Z1977,Z1977⟩,⟨Z2832,Z7632,Z2832,Z2832⟩⟩,⟨⟨Z345,Z5114,Z345,Z345⟩,⟨Z1340,Z6416,Z1340,Z1340⟩,⟨(R Z2133 u97 97),Z7144,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3051⟩,⟨⟨Z564,Z5658,Z564,Z564⟩,⟨(R u85 Z1501 85),Z6717,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2303,(R Z7269 u74 74),Z2303,Z2303⟩,Z3320⟩,⟨⟨Z920,Z5874,Z920,Z920⟩,⟨(R u98 Z1751 98),Z6887,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2477 112),Z7500,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3566⟩⟩,⟨⟨⟨Z191,Z4739,Z191,Z191⟩,⟨Z1193,(R Z6202 u74 74),Z1193,Z1193⟩,⟨Z2014,(R Z7040 u74 74),Z2014,Z2014⟩,⟨(R u113 Z2927 113),(R Z7725 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z379,Z5289,Z379,Z379⟩,⟨Z1376,Z6508,Z1376,Z1376⟩,⟨Z2193,Z7168,Z2193,Z2193⟩,Z3115⟩,⟨⟨(R u77 Z651 77),Z5700,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1534 32),Z6772,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z7312,Z2338,Z2338⟩,Z3395⟩,⟨⟨(R Z983 u81 81),Z6014,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,(R Z6914 u74 74),Z1800,Z1800⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7539,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3706,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z6070,Z1029,Z1029⟩,⟨(R u116 Z1854 116),Z6958,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7579,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z290,Z4915,Z290,Z290⟩,⟨(R u96 Z1247 96),Z6278,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z7086,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,Z7799,Z2982,Z2982⟩⟩,⟨⟨Z512,Z5516,Z512,Z512⟩,⟨Z1408,Z6604,Z1408,Z1408⟩,⟨Z2232,(R Z7213 u74 74),Z2232,Z2232⟩,Z3190⟩,⟨⟨Z724,Z5813,Z724,Z724⟩,⟨(R u96 Z1601 96),Z6831,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z7350,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,⟨Z1121,Z6118,Z1121,Z1121⟩,⟨(R (R Z1923 u69 69) u97 97),Z6990,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2796,Z7610,Z2796,Z2796⟩⟩,⟨⟨Z310,Z5028,Z310,Z310⟩,⟨(R Z1305 u81 81),Z6375,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7106,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7825 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z550,Z5586,Z550,Z550⟩,⟨(R u96 Z1450 96),Z6652,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7245 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3259⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5849,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6864 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R Z7390 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3528⟩⟩,⟨⟨⟨Z179,Z3864,Z179,Z179⟩,⟨(R u85 Z1177 85),Z6160,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1989,Z7018,Z1989,Z1989⟩,⟨Z2836,Z7702,Z2836,Z2836⟩⟩,⟨⟨(R Z349 u69 69),Z5164,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1354 u74 74),Z6424,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2140,Z7149,Z2140,Z2140⟩,(R Z3078 u52 52)⟩,⟨⟨Z590,Z5679,Z590,Z590⟩,⟨(R u85 Z1507 85),(R Z6726 u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2319 u13 13),(R Z7275 u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3331⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5960,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6894,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7517 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4775,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1210 32),(R Z6224 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R Z7046 u74 74),Z2018,Z2018⟩,⟨(R u113 Z2934 113),Z7730,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z403,Z5312,Z403,Z403⟩,⟨Z1388,Z6524,Z1388,Z1388⟩,⟨Z2204,(R Z7174 u74 74),Z2204,Z2204⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u77 Z660 77),Z5704,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1548 96),Z6797,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z7317,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R Z988 u81 81),Z6024,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1813 u97 97),Z6921,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7544,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3756,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1036,(R Z6084 u118 118),Z1036,Z1036⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7587,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4931,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6286,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z7091,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R Z7808 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z531,Z5526,Z531,Z531⟩,⟨Z1412,Z6618,Z1412,Z1412⟩,⟨Z2236,(R Z7219 u74 74),Z2236,Z2236⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z747 u13 13),Z5824,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1605 96),Z6836,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R Z7365 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨(R u85 Z1127 85),Z6128,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z1951 98),(R Z7004 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7616,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z320,Z5043,Z320,Z320⟩,⟨Z1315,Z6392,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7123 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3038,Z7831,Z3038,Z3038⟩⟩,⟨⟨Z556,Z5627,Z556,Z556⟩,⟨(R u96 Z1457 96),(R Z6688 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z7258 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5857,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6868,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),Z7490,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3542⟩⟩,⟨⟨⟨Z183,Z3869,Z183,Z183⟩,⟨(R u85 Z1185 85),Z6168,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1995,(R Z7028 u118 118),Z1995,Z1995⟩,⟨Z2840,Z7709,Z2840,Z2840⟩⟩,⟨⟨Z354,Z5202,Z354,Z354⟩,⟨(R Z1358 u74 74),Z6442,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u98 Z2164 98),Z7155,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z612 u74 74),Z5684,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 (R u77 Z1512 77) 85),(R Z6731 u74 74),(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,⟨Z2329,(R (R Z7285 u74 74) u118 118),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5978,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6901 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7521,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4825,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1218 32),Z6242,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,(R Z7051 u74 74),Z2022,Z2022⟩,⟨Z2942,Z7772,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z5389,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6570,Z1395,Z1395⟩,⟨Z2217,(R Z7181 u74 74),Z2217,Z2217⟩,Z3147⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5726,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1558 96),Z6802,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7323,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z997,Z6038,Z997,Z997⟩,⟨Z1818,(R Z6927 u118 118),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7549,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),Z6096,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1899,Z6969,Z1899,Z1899⟩,⟨Z2748,Z7601,Z2748,Z2748⟩⟩,⟨⟨(R Z298 u69 69),Z4973,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1283,Z6358,Z1283,Z1283⟩,⟨(R u112 Z2067 112),Z7096,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7812,Z2999,Z2999⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5561,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z6628,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R Z7224 u74 74),Z2240,Z2240⟩,Z3224⟩,⟨⟨(R u77 Z762 77),Z5828,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1629 32),(R Z6851 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z7374,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3856,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z6140,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,Z7008,Z1959,Z1959⟩,⟨Z2817,(R Z7626 u118 118),Z2817,Z2817⟩⟩,⟨⟨Z334,Z5067,Z334,Z334⟩,⟨Z1333,Z6400,Z1333,Z1333⟩,⟨Z2119,Z7137,Z2119,Z2119⟩,⟨Z3047,(R Z7847 u118 118),Z3047,Z3047⟩⟩,⟨⟨Z560,Z5641,Z560,Z560⟩,⟨(R u85 Z1497 85),Z6704,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2285 112),(R Z7264 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z883,Z5868,Z883,Z883⟩,⟨(R u96 Z1656 96),(R Z6877 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z7496 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,⟨(R u85 Z1189 85),(R Z6182 u74 74),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2006,Z7032,Z2006,Z2006⟩,⟨(R u116 Z2873 116),Z7715,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z374,Z5241,Z374,Z374⟩,⟨Z1368,Z6500,Z1368,Z1368⟩,⟨(R u98 Z2176 98),(R Z7164 u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3101⟩,⟨⟨(R Z617 u74 74),Z5695,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1530 32),(R Z6743 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z7290 u74 74),Z2333,Z2333⟩,Z3357⟩,⟨⟨Z968,Z5996,Z968,Z968⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6908 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z7535,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩,⟨⟨⟨Z261,Z4875,Z261,Z261⟩,⟨(R u96 Z1232 96),Z6258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z7060,Z2026,Z2026⟩,⟨Z2959,(R Z7777 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z452 65),Z5453,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z6584 u118 118),Z1399,Z1399⟩,⟨Z2224,(R Z7202 u74 74),Z2224,Z2224⟩,Z3154⟩,⟨⟨Z688,Z5738,Z688,Z688⟩,⟨(R u32 Z1575 32),Z6807,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z7328,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z1016,Z6047,Z1016,Z1016⟩,⟨(R Z1843 u52 52),Z6948,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2662 116),(R Z7559 u118 118),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1025 116),Z6066,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u98 Z1848 98),Z6955,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7564,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z287,Z4903,Z287,Z287⟩,⟨(R u96 Z1242 96),Z6268,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z7067,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2966 50),(R Z7789 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5505,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z6596,Z1404,Z1404⟩,⟨Z2229,(R (R Z7210 u74 74) u118 118),Z2229,Z2229⟩,Z3177⟩,⟨⟨(R u77 Z705 77),Z5788,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1582 32),Z6815,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7346,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z6106,Z1095,Z1095⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6987 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2758 u53 53),(R Z7607 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u5 Z304 5),Z4996,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1301 u81 81),Z6371,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2076 112),Z7103,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7817,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z5576,Z545,Z545⟩,⟨(R u96 Z1444 96),Z6644,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R Z7241 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3254⟩,⟨⟨Z767,Z5834,Z767,Z767⟩,⟨(R u96 Z1645 96),Z6860,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z7381,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3510⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z1168,Z6154,Z1168,Z1168⟩,⟨Z1978,Z7014,Z1978,Z1978⟩,⟨Z2833,Z7697,Z2833,Z2833⟩⟩,⟨⟨Z346,Z5121,Z346,Z346⟩,⟨Z1342,Z6418,Z1342,Z1342⟩,⟨(R Z2134 u97 97),Z7145,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3052⟩,⟨⟨Z565,Z5661,Z565,Z565⟩,⟨(R u85 Z1503 85),Z6718,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2306,(R Z7270 u74 74),Z2306,Z2306⟩,Z3322⟩,⟨⟨Z921,Z5926,Z921,Z921⟩,⟨(R u98 Z1753 98),Z6888,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2478 112),Z7513,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3575⟩⟩,⟨⟨⟨Z192,Z4745,Z192,Z192⟩,⟨Z1199,(R Z6206 u74 74),Z1199,Z1199⟩,⟨Z2015,(R Z7042 u74 74),Z2015,Z2015⟩,⟨(R u113 Z2928 113),(R Z7726 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,Z5291,Z380,Z380⟩,⟨Z1377,(R Z6514 u118 118),Z1377,Z1377⟩,⟨Z2197,Z7170,Z2197,Z2197⟩,Z3121⟩,⟨⟨(R u77 Z654 77),Z5701,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1535 32),(R Z6774 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2339 77),Z7313,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3397⟩,⟨⟨(R Z984 u81 81),Z6016,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,(R Z6916 u74 74),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7541 u118 118),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1030 116),Z6071,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6960,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2718 113),Z7580,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z291,Z4921,Z291,Z291⟩,⟨Z1254,Z6280,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z7087,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z7800,Z2984,Z2984⟩⟩,⟨⟨Z518,Z5519,Z518,Z518⟩,⟨Z1409,(R Z6610 u118 118),Z1409,Z1409⟩,⟨Z2233,(R Z7214 u74 74),Z2233,Z2233⟩,Z3191⟩,⟨⟨Z741,Z5815,Z741,Z741⟩,⟨(R u96 Z1602 96),Z6832,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z7352,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u85 Z1122 85),Z6120,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z6991,Z1924,Z1924⟩,⟨Z2797,Z7611,Z2797,Z2797⟩⟩,⟨⟨(R u5 Z314 5),Z5030,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R Z1306 u81 81),Z6376,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7119,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3028,(R Z7826 u118 118),Z3028,Z3028⟩⟩,⟨⟨Z551,Z5592,Z551,Z551⟩,⟨(R u96 Z1451 96),(R Z6676 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z7246 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5852,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R Z7391 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3531⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨(R u85 Z1178 85),Z6162,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1990,Z7019,Z1990,Z1990⟩,⟨Z2837,Z7703,Z2837,Z2837⟩⟩,⟨⟨(R Z350 u69 69),Z5189,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1355,(R Z6432 u118 118),Z1355,Z1355⟩,⟨Z2143,Z7150,Z2143,Z2143⟩,(R u116 Z3080 116)⟩,⟨⟨Z591,Z5681,Z591,Z591⟩,⟨(R u85 (R u77 Z1509 77) 85),Z6727,(R u85 (R u77 Z1509 77) 85),(R u85 (R u77 Z1509 77) 85)⟩,⟨Z2326,(R Z7276 u74 74),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z5964 u74 74),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z6896 u118 118),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),Z7518,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4776,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1212 32),(R Z6226 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,(R (R Z7048 u74 74) u118 118),Z2019,Z2019⟩,⟨(R u113 Z2936 113),Z7731,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z404,Z5345,Z404,Z404⟩,⟨Z1389,Z6526,Z1389,Z1389⟩,⟨Z2205,(R Z7175 u74 74),Z2205,Z2205⟩,Z3132⟩,⟨⟨(R u77 Z663 77),Z5705,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1549 96),Z6798,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z7318,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3418⟩,⟨⟨Z989,Z6030,Z989,Z989⟩,⟨(R Z1814 u97 97),Z6923,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2612 113),Z7545,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3759,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1070 85),Z6086,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u5 Z1875 5),(R Z6966 u118 118),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7597,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z295 u69 69),Z4939,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6288,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z7092,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R Z7809 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5529,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z6622,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,(R Z7220 u74 74),Z2237,Z2237⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z748 u13 13),Z5825,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1606 96),Z6838,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z7367,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩⟩,⟨⟨⟨Z161,Z3852,Z161,Z161⟩,⟨(R u85 Z1129 85),Z6134,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1954,Z7005,Z1954,Z1954⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7623 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z331,Z5053,Z331,Z331⟩,⟨Z1316,Z6395,Z1316,Z1316⟩,⟨Z2110,Z7124,Z2110,Z2110⟩,⟨Z3041,(R Z7843 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z557,Z5629,Z557,Z557⟩,⟨(R u96 Z1458 96),Z6692,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5859,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6874 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2463 48),Z7492,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3553⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,⟨(R u85 Z1186 85),(R Z6170 u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1996,(R Z7029 u118 118),Z1996,Z1996⟩,⟨(R Z2865 u52 52),Z7710,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z356,Z5223,Z356,Z356⟩,⟨(R Z1359 u74 74),Z6444,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2167 98),Z7156,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z613 u74 74),Z5685,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z6734,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2330 77),(R (R Z7286 u74 74) u118 118),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3341⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5980,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6903 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),Z7531,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4840,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R u32 Z1219 32),Z6244,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,Z7054,Z2023,Z2023⟩,⟨Z2946,Z7773,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z5392,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6572,Z1396,Z1396⟩,⟨Z2218,(R (R Z7183 u74 74) u118 118),Z2218,Z2218⟩,Z3150⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5727,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1559 96),Z6803,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z7324,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3428⟩,⟨⟨Z1001,Z6040,Z1001,Z1001⟩,⟨Z1825,Z6929,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7550,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6098,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1900,Z6970,Z1900,Z1900⟩,⟨Z2749,Z7602,Z2749,Z2749⟩⟩,⟨⟨Z299,Z4979,Z299,Z299⟩,⟨Z1284,Z6359,Z1284,Z1284⟩,⟨(R u112 Z2070 112),Z7098,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7813,Z3005,Z3005⟩⟩,⟨⟨Z539,Z5563,Z539,Z539⟩,⟨(R u32 Z1426 32),(R Z6634 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,(R Z7225 u74 74),Z2241,Z2241⟩,Z3225⟩,⟨⟨(R u77 Z763 77),Z5829,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1633 32),Z6853,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z7375,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3857,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1148,Z6142,Z1148,Z1148⟩,⟨(R u98 Z1963 98),Z7009,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2823,Z7627,Z2823,Z2823⟩⟩,⟨⟨Z336,Z5075,Z336,Z336⟩,⟨Z1335,Z6406,Z1335,Z1335⟩,⟨Z2121,(R Z7140 u118 118),Z2121,Z2121⟩,⟨Z3048,(R Z7848 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z561,Z5648,Z561,Z561⟩,⟨(R u77 Z1498 77),Z6708,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2286 112),(R Z7265 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u50 Z896 50),Z5870,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1657 96),Z6883,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z7497,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R u85 Z1190 85),(R Z6184 u74 74),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2007,Z7034,Z2007,Z2007⟩,⟨(R Z2890 u118 118),Z7716,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z375,Z5252,Z375,Z375⟩,⟨Z1372,Z6502,Z1372,Z1372⟩,⟨(R u98 Z2179 98),(R Z7165 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3105⟩,⟨⟨(R u77 Z645 77),Z5696,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1531 32),Z6745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2334 77),Z7307,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3363⟩,⟨⟨Z970,Z6002,Z970,Z970⟩,⟨Z1796,(R Z6910 u74 74),Z1796,Z1796⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7536,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3644⟩⟩,⟨⟨⟨Z262,Z4878,Z262,Z262⟩,⟨(R u96 Z1235 96),Z6260,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z7061,Z2027,Z2027⟩,⟨(R u50 Z2960 50),Z7779,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z471,Z5473,Z471,Z471⟩,⟨Z1400,Z6588,Z1400,Z1400⟩,⟨Z2225,(R Z7204 u74 74),Z2225,Z2225⟩,Z3155⟩,⟨⟨Z689,Z5741,Z689,Z689⟩,⟨(R u32 Z1577 32),Z6809,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7329,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨Z1017,Z6048,Z1017,Z1017⟩,⟨(R (R Z1844 u34 34) u52 52),Z6950,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2664 116),(R Z7560 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z6068,Z1027,Z1027⟩,⟨(R u116 Z1850 116),Z6956,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7565,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z288,Z4906,Z288,Z288⟩,⟨(R u96 Z1244 96),(R Z6274 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z7082,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2975,(R Z7790 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5508,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1406,Z6600,Z1406,Z1406⟩,⟨Z2230,(R Z7211 u74 74),Z2230,Z2230⟩,Z3181⟩,⟨⟨(R u77 Z706 77),Z5801,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1599 96),Z6816,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z7348 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z6108,Z1114,Z1114⟩,⟨(R (R Z1920 u69 69) u97 97),Z6988,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2787,Z7608,Z2787,Z2787⟩⟩,⟨⟨Z308,Z5001,Z308,Z308⟩,⟨(R Z1302 u81 81),Z6373,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7823 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z547,Z5583,Z547,Z547⟩,⟨(R u96 Z1445 96),Z6646,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R (R Z7243 u74 74) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3256⟩,⟨⟨Z769,Z5836,Z769,Z769⟩,⟨(R u96 Z1646 96),Z6861,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z7388 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3512⟩⟩,⟨⟨⟨Z177,Z3862,Z177,Z177⟩,⟨(R Z1172 u21 21),Z6156,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1983,Z7015,Z1983,Z1983⟩,⟨Z2834,Z7698,Z2834,Z2834⟩⟩,⟨⟨(R Z347 u69 69),Z5132,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,Z6420,Z1348,Z1348⟩,⟨(R Z2135 u97 97),(R Z7147 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3075⟩,⟨⟨Z567,Z5671,Z567,Z567⟩,⟨(R u77 Z1504 77),Z6720,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2309,(R (R Z7273 u74 74) u118 118),Z2309,Z2309⟩,Z3326⟩,⟨⟨Z923,(R Z5934 u118 118),Z923,Z923⟩,⟨(R u98 Z1756 98),Z6890,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2479 112),Z7514,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3589⟩⟩,⟨⟨⟨Z193,Z4751,Z193,Z193⟩,⟨(R u32 Z1206 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R Z7044 u74 74),Z2016,Z2016⟩,⟨(R u113 Z2930 113),Z7727,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z382,Z5299,Z382,Z382⟩,⟨Z1380,(R Z6516 u118 118),Z1380,Z1380⟩,⟨Z2202,Z7171,Z2202,Z2202⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R u77 Z656 77),Z5702,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1546 96),Z6793,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2340 77),(R Z7315 u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3399⟩,⟨⟨(R Z985 u81 81),Z6020,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z6918,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7542,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3733,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1031 116),Z6074,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6962,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2719 113),(R Z7583 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4923,Z292,Z292⟩,⟨Z1255,Z6282,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z7088,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,Z7801,Z2988,Z2988⟩⟩,⟨⟨Z519,Z5520,Z519,Z519⟩,⟨Z1410,(R Z6612 u118 118),Z1410,Z1410⟩,⟨Z2234,(R Z7216 u74 74),Z2234,Z2234⟩,(R Z3205 u118 118)⟩,⟨⟨Z742,Z5816,Z742,Z742⟩,⟨(R u96 Z1603 96),(R Z6834 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z7362,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3464⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨(R u85 Z1124 85),Z6125,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1934,Z7001,Z1934,Z1934⟩,⟨Z2807,(R Z7613 u118 118),Z2807,Z2807⟩⟩,⟨⟨(R u5 Z315 5),Z5034,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1307,(R Z6384 u118 118),Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7120,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7827,Z3035,Z3035⟩⟩,⟨⟨Z554,Z5597,Z554,Z554⟩,⟨(R u96 Z1452 96),(R Z6680 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z7247 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5855,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6866,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),Z7393,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3533⟩⟩,⟨⟨⟨Z181,Z3867,Z181,Z181⟩,⟨Z1180,Z6164,Z1180,Z1180⟩,⟨Z1993,Z7020,Z1993,Z1993⟩,⟨Z2838,Z7705,Z2838,Z2838⟩⟩,⟨⟨(R Z352 u69 69),Z5192,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1356 u74 74),Z6436,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2146,(R Z7153 u118 118),Z2146,Z2146⟩,Z3081⟩,⟨⟨Z600,Z5682,Z600,Z600⟩,⟨(R u85 Z1510 85),Z6728,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,(R (R Z7283 u74 74) u118 118),Z2327,Z2327⟩,Z3335⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5966,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6898,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2483 112),Z7519,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R u5 Z218 5) u13 13) u21 21),Z4778,(R (R (R u5 Z218 5) u13 13) u21 21),(R (R (R u5 Z218 5) u13 13) u21 21)⟩,⟨(R u32 Z1215 32),Z6238,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,(R Z7049 u74 74),Z2020,Z2020⟩,⟨(R u113 Z2937 113),Z7769,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z405,Z5357,Z405,Z405⟩,⟨Z1390,Z6528,Z1390,Z1390⟩,⟨Z2206,(R Z7177 u74 74),Z2206,Z2206⟩,Z3133⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5706,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1556 96),Z6799,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7319,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3422⟩,⟨⟨Z992,(R Z6034 u74 74),Z992,Z992⟩,⟨(R Z1815 u97 97),Z6924,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),(R Z7547 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1072 85),Z6090,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u5 Z1886 5),Z6967,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7598,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z296 u69 69),Z4940,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6290,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z7093,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R Z7810 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5558,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z6624,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R (R Z7222 u74 74) u118 118),Z2238,Z2238⟩,Z3211⟩,⟨⟨Z749,Z5826,Z749,Z749⟩,⟨(R u96 Z1607 96),Z6848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z7370,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3854,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1133,Z6136,Z1133,Z1133⟩,⟨(R u98 Z1955 98),Z7006,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2815,(R Z7624 u118 118),Z2815,Z2815⟩⟩,⟨⟨Z332,Z5056,Z332,Z332⟩,⟨Z1317,Z6396,Z1317,Z1317⟩,⟨Z2113,Z7125,Z2113,Z2113⟩,⟨Z3043,(R Z7845 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z558,Z5630,Z558,Z558⟩,⟨Z1466,Z6696,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z7262 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5862,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6875 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7493,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3555⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u85 Z1187 85),(R Z6172 u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2001,(R Z7030 u118 118),Z2001,Z2001⟩,⟨(R Z2866 u52 52),(R Z7713 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z359,Z5229,Z359,Z359⟩,⟨Z1360,Z6448,Z1360,Z1360⟩,⟨Z2168,Z7157,Z2168,Z2168⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z614 u74 74),Z5692,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),Z6735,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2331 77),(R Z7287 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3351⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5988,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6904 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7532,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u5 Z255 5),Z4843,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1221 32),Z6250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z7055,Z2024,Z2024⟩,⟨(R u50 Z2957 50),Z7774,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5414,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1397,Z6574,Z1397,Z1397⟩,⟨Z2219,(R Z7185 u74 74),Z2219,Z2219⟩,Z3152⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5730,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1560 96),Z6804,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z7325,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3430⟩,⟨⟨(R Z1014 u52 52),Z6045,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1827,Z6930,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7551,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6100,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1905,Z6983,Z1905,Z1905⟩,⟨Z2750,Z7603,Z2750,Z2750⟩⟩,⟨⟨Z300,Z4985,Z300,Z300⟩,⟨Z1286,Z6368,Z1286,Z1286⟩,⟨(R u112 Z2071 112),Z7099,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7814,Z3006,Z3006⟩⟩,⟨⟨Z541,Z5564,Z541,Z541⟩,⟨(R u32 Z1431 32),(R Z6636 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,(R Z7226 u74 74),Z2242,Z2242⟩,Z3228⟩,⟨⟨(R u77 Z764 77),Z5830,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1642 32),Z6855,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z7376,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,⟨Z1155,Z6144,Z1155,Z1155⟩,⟨(R u98 Z1968 98),(R Z7011 u118 118),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2827,Z7630,Z2827,Z2827⟩⟩,⟨⟨Z343,Z5090,Z343,Z343⟩,⟨Z1337,Z6408,Z1337,Z1337⟩,⟨(R Z2130 u97 97),Z7142,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3049⟩,⟨⟨Z562,Z5649,Z562,Z562⟩,⟨Z1499,Z6712,Z1499,Z1499⟩,⟨(R u112 Z2287 112),(R (R Z7267 u74 74) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u50 Z898 50),Z5871,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1658 96),(R Z6884 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z7498,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩⟩,⟨⟨⟨Z189,Z3885,Z189,Z189⟩,⟨Z1191,(R Z6198 u74 74),Z1191,Z1191⟩,⟨Z2009,Z7035,Z2009,Z2009⟩,⟨(R u113 Z2921 113),(R Z7723 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z377,Z5284,Z377,Z377⟩,⟨Z1374,Z6504,Z1374,Z1374⟩,⟨(R Z2185 u74 74),(R Z7166 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3108⟩,⟨⟨(R u77 Z647 77),Z5697,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1532 32),(R Z6760 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z7309,Z2335,Z2335⟩,Z3393⟩,⟨⟨Z971,Z6004,Z971,Z971⟩,⟨Z1797,(R (R Z6912 u74 74) u118 118),Z1797,Z1797⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7537,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3645⟩⟩,⟨⟨⟨Z267,Z4880,Z267,Z267⟩,⟨(R u96 Z1236 96),Z6262,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R Z7063 u118 118),Z2028,Z2028⟩,⟨Z2962,Z7780,Z2962,Z2962⟩⟩,⟨⟨Z472,Z5480,Z472,Z472⟩,⟨Z1401,Z6590,Z1401,Z1401⟩,⟨Z2226,(R Z7206 u74 74),Z2226,Z2226⟩,Z3156⟩,⟨⟨(R Z694 u13 13),Z5742,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1578 32),Z6810,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z7330,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨(R u116 Z1019 116),Z6050,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1845 98),Z6951,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2674 116),Z7561,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3704,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u116 Z1028 116),Z6069,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1852 116),Z6957,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2679 116),Z7566,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z289,Z4909,Z289,Z289⟩,⟨(R u96 Z1245 96),(R Z6276 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z7084,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2976,(R Z7798 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5513,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1407,Z6602,Z1407,Z1407⟩,⟨Z2231,(R Z7212 u74 74),Z2231,Z2231⟩,Z3184⟩,⟨⟨(R Z723 u74 74),Z5806,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z6817,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z7349,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z6114,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6989,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2795,Z7609,Z2795,Z2795⟩⟩,⟨⟨Z309,Z5004,Z309,Z309⟩,⟨(R Z1304 u81 81),Z6374,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2084,Z7105,Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7824 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z5585,Z548,Z548⟩,⟨(R u96 Z1446 96),Z6648,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R Z7244 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3258⟩,⟨⟨Z775,Z5837,Z775,Z775⟩,⟨(R u96 Z1647 96),Z6862,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R Z7389 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3527⟩⟩,⟨⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R u85 Z1175 85),Z6158,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1988,(R Z7017 u118 118),Z1988,Z1988⟩,⟨Z2835,(R Z7700 u118 118),Z2835,Z2835⟩⟩,⟨⟨(R Z348 u69 69),Z5137,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1351,Z6422,Z1351,Z1351⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,(R Z3077 u52 52)⟩,⟨⟨Z588,Z5674,Z588,Z588⟩,⟨(R u85 (R u77 Z1506 77) 85),Z6724,(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,⟨Z2312,(R Z7274 u74 74),Z2312,Z2312⟩,Z3328⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5956,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6892,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),Z7515,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4769,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1209 32),(R Z6220 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,(R Z7045 u74 74),Z2017,Z2017⟩,⟨(R u113 Z2933 113),Z7728,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z385,Z5309,Z385,Z385⟩,⟨Z1382,Z6520,Z1382,Z1382⟩,⟨Z2203,Z7172,Z2203,Z2203⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u77 Z657 77),Z5703,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1547 96),Z6795,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2341 77),Z7316,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3412⟩,⟨⟨(R Z986 u81 81),Z6022,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1812 u97 97),Z6919,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7543,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),Z6076,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6963,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7585,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z293,Z4924,Z293,Z293⟩,⟨(R (R Z1276 u17 17) u57 57),Z6284,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R Z7090 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z7802,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z522,Z5524,Z522,Z522⟩,⟨Z1411,Z6616,Z1411,Z1411⟩,⟨Z2235,(R Z7218 u74 74),Z2235,Z2235⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z746 u13 13),Z5823,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1604 96),Z6835,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),Z7363,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨(R u85 Z1126 85),Z6126,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1950 u34 34),Z7002,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7615,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u5 Z316 5),Z5035,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1313,Z6388,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7121,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z7830,Z3037,Z3037⟩⟩,⟨⟨Z555,Z5624,Z555,Z555⟩,⟨(R u96 Z1456 96),(R Z6684 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7257 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3262⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5856,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6867,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),Z7395,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3536⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨Z1181,Z6166,Z1181,Z1181⟩,⟨Z1994,(R Z7027 u118 118),Z1994,Z1994⟩,⟨Z2839,(R Z7707 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z353,Z5196,Z353,Z353⟩,⟨(R Z1357 u74 74),Z6440,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2162 u34 34),Z7154,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u116 Z3086 116)⟩,⟨⟨Z601,Z5683,Z601,Z601⟩,⟨(R u77 Z1511 77),Z6730,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2328 77),(R (R Z7284 u74 74) u118 118),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3337⟩,⟨⟨Z936,Z5968,Z936,Z936⟩,⟨Z1765,Z6899,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z7520,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z4814,Z247,Z247⟩,⟨(R u32 Z1216 32),Z6240,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R Z7050 u74 74),Z2021,Z2021⟩,⟨(R u113 Z2939 113),(R Z7771 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5362,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1394,Z6532,Z1394,Z1394⟩,⟨Z2209,(R Z7179 u74 74),Z2209,Z2209⟩,Z3141⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5707,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1557 96),(R Z6801 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z7321,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨Z995,(R Z6036 u74 74),Z995,Z995⟩,⟨(R Z1817 u97 97),Z6925,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2614 113),Z7548,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),Z6094,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6968,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R Z7600 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R Z297 u69 69),Z4946,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1281,Z6292,Z1281,Z1281⟩,⟨(R u112 Z2065 112),Z7094,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),(R Z7811 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5560,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z6626,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2239,(R Z7223 u74 74),Z2239,Z2239⟩,Z3222⟩,⟨⟨(R u77 Z761 77),Z5827,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1608 96),Z6849,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R Z7372 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3855,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1138,Z6138,Z1138,Z1138⟩,⟨(R u98 Z1957 98),Z7007,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2816,(R Z7625 u118 118),Z2816,Z2816⟩⟩,⟨⟨Z333,Z5061,Z333,Z333⟩,⟨Z1327,Z6398,Z1327,Z1327⟩,⟨Z2116,Z7126,Z2116,Z2116⟩,⟨Z3046,(R Z7846 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z559,Z5640,Z559,Z559⟩,⟨(R (R Z1490 u13 13) u21 21),Z6700,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2281 112),(R Z7263 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5865,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6876 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7494,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3557⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R u85 Z1188 85),(R Z6179 u74 74),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2004,Z7031,Z2004,Z2004⟩,⟨(R u116 Z2872 116),Z7714,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z366,Z5235,Z366,Z366⟩,⟨Z1363,Z6498,Z1363,Z1363⟩,⟨(R u98 Z2170 98),(R Z7163 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3094⟩,⟨⟨Z616,Z5694,Z616,Z616⟩,⟨(R u32 Z1523 32),Z6741,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R Z7288 u74 74),Z2332,Z2332⟩,Z3352⟩,⟨⟨Z967,Z5994,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6906 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R Z7534 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4848,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1229 96),Z6252,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z7057,Z2025,Z2025⟩,⟨Z2958,Z7775,Z2958,Z2958⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5417,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1398,Z6576,Z1398,Z1398⟩,⟨Z2223,(R Z7186 u74 74),Z2223,Z2223⟩,Z3153⟩,⟨⟨Z671,Z5731,Z671,Z671⟩,⟨(R u96 Z1561 96),Z6805,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z7327 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨(R Z1015 u52 52),Z6046,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1842 u34 34) u52 52),Z6946,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u116 Z2660 116),(R Z7557 u118 118),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6102 u74 74),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1911,Z6984,Z1911,Z1911⟩,⟨(R u50 Z2751 50),Z7604,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u5 Z302 5),Z4989,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1287,Z6369,Z1287,Z1287⟩,⟨(R u112 Z2073 112),Z7100,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z7815,Z3009,Z3009⟩⟩,⟨⟨Z542,Z5565,Z542,Z542⟩,⟨(R u32 Z1432 32),Z6640,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z7239 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3235⟩,⟨⟨(R u77 Z765 77),Z5831,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1643 96),Z6856,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z7378 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3506⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨Z1166,(R Z6150 u118 118),Z1166,Z1166⟩,⟨(R Z1974 u118 118),Z7012,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2831,Z7631,Z2831,Z2831⟩⟩,⟨⟨Z344,Z5096,Z344,Z344⟩,⟨Z1338,Z6414,Z1338,Z1338⟩,⟨(R Z2131 u97 97),Z7143,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3050⟩,⟨⟨Z563,Z5652,Z563,Z563⟩,⟨(R u85 (R u77 Z1500 77) 85),Z6713,(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,⟨Z2295,(R Z7268 u74 74),Z2295,Z2295⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5872,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u98 Z1749 98),Z6885,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2476 112),Z7499,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩⟩,⟨⟨⟨Z190,Z4734,Z190,Z190⟩,⟨Z1192,(R Z6200 u74 74),Z1192,Z1192⟩,⟨Z2010,(R Z7039 u74 74),Z2010,Z2010⟩,⟨(R u113 Z2924 113),(R Z7724 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z378,Z5286,Z378,Z378⟩,⟨Z1375,Z6506,Z1375,Z1375⟩,⟨Z2189,Z7167,Z2189,Z2189⟩,Z3109⟩,⟨⟨(R u77 Z650 77),Z5699,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1533 32),(R Z6763 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2336 77),Z7311,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3394⟩,⟨⟨Z979,(R Z6012 u118 118),Z979,Z979⟩,⟨Z1798,(R Z6913 u74 74),Z1798,Z1798⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7538,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3647⟩⟩,⟨⟨⟨Z284,Z4882,Z284,Z284⟩,⟨(R u96 Z1238 96),Z6264,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,Z7065,Z2029,Z2029⟩,⟨(R u50 Z2963 50),(R Z7787 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z475,Z5483,Z475,Z475⟩,⟨Z1402,Z6592,Z1402,Z1402⟩,⟨Z2227,(R Z7207 u74 74),Z2227,Z2227⟩,Z3157⟩,⟨⟨(R Z695 u13 13),Z5749,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1580 32),(R Z6813 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z7331,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨(R u116 Z1022 116),Z6052,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1846 98),Z6952,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7562,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35340 ok35340)
