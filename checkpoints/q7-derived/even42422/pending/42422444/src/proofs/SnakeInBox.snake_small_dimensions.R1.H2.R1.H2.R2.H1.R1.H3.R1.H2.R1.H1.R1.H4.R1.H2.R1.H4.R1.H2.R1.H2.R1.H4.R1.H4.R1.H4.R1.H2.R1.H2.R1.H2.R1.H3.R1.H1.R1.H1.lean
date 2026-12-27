import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40378 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3506473) (lf 9224263847445717893170) (lf 1138823)) (node (lf 100617059360903) (lf 8043600158137004769310) (lf 100617059360903) (lf 100617059360903)) (node (lf 499761) (lf 1135020364251758670) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 17248993398) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828891648401546) (lf 3178861) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 6641611587432091074604) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 17248124940) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 108861046964236) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 756683910691487760) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 8043699246124900122670) (lf 12282405043) (lf 12282405043)) (node (lf 61029271330831) (lf 1318934) (lf 61029271330831) (lf 61029271330831)) (node (lf 136905641074869) (lf 891802890870751254) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51131384569877) (lf 954846692342661144) (lf 51131384569877) (lf 51131384569877)) (node (lf 34638576115755) (lf 8043699252721969889338) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 1157533967294447658) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711701987074490430) (lf 9076843009546522525732) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1188989886728962057) (lf 3359035) (lf 130855037943876) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 9298077834343338311710) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105529) (lf 9298276025712291807322) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1157562559160598638) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3375481) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 810742499382820908) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813212455051) (lf 1157518572252381198) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441399271468) (lf 801718802353143822) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 30238650343447) (lf 9150404794865009737744) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996995733) (lf 981880383795314734) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532684431) (lf 882794047985975322) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306077785) (lf 15838576662) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1302559) (lf 7379472334386467536924) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 9150566947541339553850) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 11946696754) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 9224416980828165046342) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 6420241649148895789096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14228750533) (lf 1157515273314795528) (lf 14228750533) (lf 14228750533)) (node (lf 1827037) (lf 8560090965708674318344) (lf 1827037) (lf 1827037))) (node (node (lf 7600842271574581174406) (lf 3506557) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458746027) (lf 927836089694666796) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 1157562552718147598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958094) (lf 107761669537806) (lf 1958094) (lf 1958094))) (node (node (lf 972878685320454292) (lf 79173293834256) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 65424633258007) (lf 98964503134260) (lf 65424633258007) (lf 65424633258007)) (node (lf 7583965257) (lf 1157533966891794468) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 97866870046746) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999903581619609754) (lf 7600977378459460927516) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4094074909) (lf 954873080621727816) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1157560357318737988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408145) (lf 134151559610406) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1206988891270283277) (lf 3391829) (lf 130857453863016) (lf 1206988891270283277)) (node (lf 102266259726474) (lf 7896107275837910876200) (lf 102266259726474) (lf 102266259726474)) (node (lf 48933166964805) (lf 1157503178955145228) (lf 48933166964805) (lf 48933166964805)) (node (lf 974953) (lf 6567734521552385032204) (lf 974953) (lf 974953))) (node (node (lf 97316510998665) (lf 684626316653428752) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702993) (lf 7822239238048180518958) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1157555956050935828) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 9224480000436622770190) (lf 2056439) (lf 2056439))) (node (node (lf 120407194837147) (lf 7600815246673852039192) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 954863185017077814) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 891803996489564198) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067245757) (lf 8560036937906308562980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 160532187643941) (lf 6641602572536254922782) (lf 160532187643941) (lf 160532187643941)) (node (lf 4228341807) (lf 981896877409255500) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820175514) (lf 1157552661139882058) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3359007) (lf 127554758180906) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13355786375) (lf 3244331) (lf 130853829984306) (lf 13355786375)) (node (lf 100066833784966) (lf 7600896314765679738910) (lf 100066833784966) (lf 100066833784966)) (node (lf 96718788214909369626001440) (lf 116556689178708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 1071984265468428392) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 783720901618548780) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 1157559254048997388) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 127552744914956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525703317) (lf 7379472327789397770256) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 927837188266770478) (lf 1482805) (lf 1482805)) (node (lf 131405666967755) (lf 141303082745878) (lf 131405666967755) (lf 131405666967755)) (node (lf 69827109511255) (lf 11140382742) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 1134990677437808664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67623924949019) (lf 7896134307331279798330) (lf 67623924949019) (lf 67623924949019)) (node (lf 135254830153943) (lf 17248370730) (lf 135254830153943) (lf 135254830153943)) (node (lf 1056889) (lf 8560054953404329705510) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 9076843027138708570180) (lf 92919001325703)) (node (lf 128104984289447) (lf 8043735266125826129950) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445588753034933305504) (lf 136347898544240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1157562559697469558) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198713999) (lf 3473785) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049777679) (lf 8043618180232095678508) (lf 61026049777679) (lf 61026049777679)) (node (lf 113263389532298) (lf 1157536164438687758) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906472108) (lf 6272586617472006963214) (lf 15906472108) (lf 15906472108))) (node (node (lf 5838725143) (lf 8043618164838932889616) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025301) (lf 95665968250926) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781587041621250719886) (lf 1157536165243994138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 113643749955258445950812216) (lf 16778215446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870927) (lf 7600842270470639566876) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001260109979) (lf 102263038017594) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384969) (lf 1157554858552557618) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 9224254833649393369126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10403045515) (lf 3457353) (lf 9076870049835984470086) (lf 10403045515)) (node (lf 1342104577880981547) (lf 7895990182247599030312) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5839069255) (lf 1157532865501102088) (lf 5839069255) (lf 5839069255)) (node (lf 1826977) (lf 9002902895471056437256) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854093) (lf 3408255) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384938639) (lf 9298140892434703007788) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849541) (lf 738678859507204116) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040706222) (lf 9076689875064563744782) (lf 16040706222) (lf 16040706222))) (node (node (lf 2080612379) (lf 6346382606463792283672) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841255) (lf 9297996782744185028662) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448521) (lf 17248321572) (lf 14027448521) (lf 14027448521)) (node (lf 16980599003) (lf 108861986488346) (lf 16980599003) (lf 16980599003))) (node (node (lf 270367) (lf 963856090620674076) (lf 270367) (lf 270367)) (node (lf 8389107741) (lf 1135017065582559304) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 13288874054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 9076843010646034153510) (lf 3522833) (lf 3522833)))) (node (node (node (lf 86321394720907) (lf 3359067) (lf 134156257230956) (lf 86321394720907)) (node (lf 59926403964941) (lf 9150512894450206359592) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 1157509776025010188) (lf 44535120437257) (lf 44535120437257)) (node (lf 909383) (lf 6567788564747913576460) (lf 909383) (lf 909383))) (node (node (lf 7674638256168252850316) (lf 7600761199080276983824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 819750798149206062) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132620) (lf 88521021014038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 91269397528596) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820747) (lf 7527046284777389129752) (lf 120407194820747) (lf 120407194820747)) (node (lf 8120639513) (lf 9298140897932261146678) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 17248337958) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345131228) (lf 97867541135396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98967590600869) (lf 8043555122140730982430) (lf 98967590600869) (lf 98967590600869)) (node (lf 4228309023) (lf 1117004866230616140) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1157555959674814538) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 135251339690026) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 891803995215036551) (lf 3391789) (lf 8781695112063214223410) (lf 891803995215036551)) (node (lf 57727112241189) (lf 837756400565698590) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564833) (lf 981902374967394390) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1157562558757945448) (lf 6376087631) (lf 6376087631))) (node (node (lf 1215997190170869775) (lf 3457393) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 6936768500368374268044) (lf 7527082324569524437036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 1157506477624295438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355079848104) (lf 135249326424076) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 116558702772373) (lf 9297933711458680799248) (lf 116558702772373) (lf 116558702772373)) (node (lf 64324987297813) (lf 8043735274921919152174) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609439695047) (lf 141304022384662) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826975031351) (lf 1062947375842476054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572230805) (lf 7526983236581629083676) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 9298086856935755857978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1157555957527330858) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7305712385186817523750) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 127556637229126) (lf 110511187435657)) (node (lf 97318121808009) (lf 981871587702292510) (lf 97318121808009) (lf 97318121808009)) (node (lf 178125984563269) (lf 141302814277665) (lf 178125984563269) (lf 178125984563269)) (node (lf 778333) (lf 9126985736) (lf 778333) (lf 778333))) (node (node (lf 96217938911367) (lf 3244411) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 7527172396562072010796) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162635) (lf 1062938032275816462) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523751535) (lf 90169483231246) (lf 8523751535) (lf 8523751535))) (node (node (lf 84628054252200188107210772) (lf 900799098767605776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6936804533563976614036) (lf 819754096684089396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1157554856941944858) (lf 1712209) (lf 1712209)) (node (lf 136905775456473) (lf 7305658335394219212826) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882882575) (lf 8043591149838238384156) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 7600977402648716738632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 1157562555134066738) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 8781541983078813581350) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624369291) (lf 3195211) (lf 130855440597066) (lf 13624369291)) (node (lf 102816082665643) (lf 7379517376979811090472) (lf 102816082665643) (lf 102816082665643)) (node (lf 113812943986823) (lf 10805641224) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 129751499767816) (lf 1810593) (lf 1810593))) (node (node (lf 82208726765350394861289480) (lf 5756068777307456864272) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959783715651726) (lf 1135001672554086444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793849485) (lf 765700457271476244) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279995991999184976) (lf 129751902421006) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 6107144219) (lf 8043483061248158040088) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 9150503894947532996662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027399313) (lf 1157559255659610148) (lf 14027399313) (lf 14027399313)) (node (lf 2072701) (lf 111061009776666) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 981870489130188828) (lf 1319071) (lf 1319071)) (node (lf 16980091067) (lf 927853680941187148) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1157554859894734918) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473689) (lf 9076599818465178959914) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479093899) (lf 3318163) (lf 135255903092846) (lf 112710479093899)) (node (lf 97318390292645) (lf 963862686750916648) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 765700456734605324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 581671) (lf 93467883945996) (lf 581671) (lf 581671))) (node (node (lf 221205) (lf 6862900443329807499280) (lf 221205) (lf 221205)) (node (lf 11879686313) (lf 837765196658720814) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 141298384551958) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 107762072190996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 7822230218754297856024) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622839) (lf 9298276005921082507318) (lf 16711622839) (lf 16711622839)) (node (lf 1098997070629994644) (lf 1157555957258895398) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445872510601273245884) (lf 8560181053094384680996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 6862972508620426952734) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 9298122896727891165262) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 15570575464) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 9076861027243566923818) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 40134926016521) (lf 3277107) (lf 9076689904751377694788) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 7600977379558972555294) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1548449) (lf 1135024762298269782) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1157562559026380908) (lf 8523604055) (lf 8523604055))) (node (node (lf 87420906365067) (lf 3178869) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 8043591158634331406380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 181424653697099) (lf 738678859104550926) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 9076870017950147264524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087519273109) (lf 783705508455759888) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 93091568025198314593222676) (lf 954858786970566702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609439694991) (lf 765700457674129434) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577650871) (lf 1044943972181000214) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730837) (lf 711654511487467548) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393259) (lf 8043744288718243676218) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401625) (lf 1157532868319674418) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 8781451911086266007590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609030) (lf 3195205) (lf 135253218738246) (lf 900803498022609030)) (node (lf 128104447385737) (lf 1134993975838375966) (lf 128104447385737) (lf 128104447385737)) (node (lf 116561924391109) (lf 1157502079175065608) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 9076545756577952743432) (lf 761937) (lf 761937))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 9298077842039919706156) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132458639373) (lf 1157559254183215118) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856700463) (lf 97866064740366) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307280490633) (lf 9150512881256066826256) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 918833288486420532) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 1157516374705487908) (lf 5436465169) (lf 5436465169)) (node (lf 9445854496202495295672) (lf 9224119719063502241818) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550765582) (lf 9297996768450533867548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 927851481917931592) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1157552660737228868) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 9076707902657212792870) (lf 3211535) (lf 3211535)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 8781695125257353756746) (lf 24740957921293)) (node (lf 837765199746654346) (lf 8043618178033072422952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113263121064070) (lf 1071945231127920648) (lf 113263121064070) (lf 113263121064070)) (node (lf 2105553) (lf 78074720927756) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849055752) (lf 7526956208386795044880) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288719401) (lf 810743598894448686) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 10805739540) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279994892218925104) (lf 137448483930126) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738740763) (lf 7600770210677578252312) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655861) (lf 927841586313281590) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 765703206922960934) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 135250265948186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 9298122895628379537484) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051466) (lf 1157560357452955718) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440925) (lf 8781541985277836836906) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552868493) (lf 3473761) (lf 9076870068527682142312) (lf 112711552868493)) (node (lf 95119232770189) (lf 1116985074618597416) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 1157532865769537548) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161833) (lf 8707664920497642422284) (lf 7584161833) (lf 7584161833))) (node (node (lf 417819) (lf 8043492064049366286352) (lf 417819) (lf 417819)) (node (lf 32439284441139) (lf 9150485876150976970798) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330891) (lf 107762944606230) (lf 61029271330891) (lf 61029271330891)) (node (lf 16980549845) (lf 130851816718356) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 900803496814116888) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254295) (lf 801734202965245994) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243663423) (lf 129753378816036) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1324087980348211239) (lf 8043591150937750011934) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819226783) (lf 1117005965339525198) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 15973228654) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 9076680887656518287410) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1130630) (lf 3522857) (lf 111062620389426) (lf 1130630)) (node (lf 819750800968704134) (lf 9150404802561591132190) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 499745) (lf 963886876946251860) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 16778535034) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453707914) (lf 3244397) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318390243469) (lf 7527055302971760164908) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 1157552656979132428) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 8560181039900245147660) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 6420241635954756255760) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 9298077843139431333934) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929465358) (lf 2105366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 11006148630) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85835946946058649289785356) (lf 963853891597418520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67624193450035) (lf 918836586081779770) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 909820594022334506) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105473) (lf 6567806593440074252326) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432583) (lf 3506491) (lf 134153572876356) (lf 84122371432583)) (node (lf 92919941079177) (lf 918821193858514974) (lf 92919941079177) (lf 92919941079177)) (node (lf 1450145) (lf 1117012562812010586) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1157560360539963508) (lf 14967070935) (lf 14967070935))) (node (node (lf 113809185431687) (lf 3408249) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810471) (lf 9150404810258172526636) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410282221707) (lf 1157522970298957838) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127393965) (lf 891790796242731022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 819734305474789392) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 981880384734838830) (lf 99517816152213) (lf 99517816152213)) (node (lf 131406606491791) (lf 1157532866709061658) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528306077753) (lf 15972810774) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 17044242358287) (lf 8043555121041219354652) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001528610987) (lf 9298140900131284402234) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 11946434610) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 8560172046994641551398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 8781713137456840015942) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 6641602578033813061672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 1157516372826439688) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 107761266884616) (lf 1827033) (lf 1827033))) (node (node (lf 7600842271574514024582) (lf 3539325) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971407) (lf 954857687458938924) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 88520618328084) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958062) (lf 108861181181966) (lf 1958062) (lf 1958062))) (node (node (lf 972878685320454280) (lf 1116971880881782800) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 65424633159703) (lf 1116991672091082804) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 909817295487451172) (lf 5436416017) (lf 5436416017)) (node (lf 69827243499579) (lf 8707664928194223816730) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104910) (lf 8043699236229295472668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107765) (lf 963880278936961096) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 909835987185123398) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 135251071254566) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1207006483456327693) (lf 3424597) (lf 134155988795496) (lf 1207006483456327693)) (node (lf 1417261) (lf 900812292907139112) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1157506477490077708) (lf 57729259987013) (lf 57729259987013)) (node (lf 860231) (lf 84671790792716) (lf 860231) (lf 860231))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1157559254585868308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 9932292116) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558603) (lf 756688308737998872) (lf 102814874558603) (lf 102814874558603)) (node (lf 8120639541) (lf 963870383332311094) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 1157533967026012198) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067180221) (lf 9076545771971115532324) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 160532187676709) (lf 6862963501421172195358) (lf 160532187676709) (lf 160532187676709)) (node (lf 4228341791) (lf 1135019264605814860) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331803290) (lf 1062960573539254346) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408159) (lf 129753781469226) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11208351879) (lf 3260715) (lf 134152364916786) (lf 11208351879)) (node (lf 100067236438150) (lf 7896044219945569435678) (lf 100067236438150) (lf 100067236438150)) (node (lf 1564861) (lf 1117009264277127252) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1157555961688080488) (lf 14832738461) (lf 14832738461))) (node (node (lf 43432789811215) (lf 3375473) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304812884133) (lf 6715425585324827770924) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 1157560353560641548) (lf 128106595131529) (lf 128106595131529)) (node (lf 16644907208) (lf 129751768203276) (lf 16644907208) (lf 16644907208))) (node (node (lf 117110136316053) (lf 7527046280379342618640) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 9150512897748741242926) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 141303216979990) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511223) (lf 1125991174495322134) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736230924) (lf 6346391615862070296604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67623924883483) (lf 8043708259921224646714) (lf 67623924883483) (lf 67623924883483)) (node (lf 135254427492550) (lf 1157552658992398378) (lf 135254427492550) (lf 135254427492550)) (node (lf 1056881) (lf 8707628905994274553894) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 111063962566726) (lf 110511187370119)) (node (lf 101716168335497) (lf 954849990877544478) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 138546921832560) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 76974940848136) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911371) (lf 3506553) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 837764096207568940) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860459298954) (lf 10805690382) (lf 119860459298954) (lf 119860459298954)) (node (lf 138554371571884) (lf 6567734522651896659982) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 47832447049751) (lf 7527172381168909221904) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 9298276001523035996206) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125297806) (lf 10805788698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445145505848) (lf 90170288537626) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 783712104586002460) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001260044443) (lf 9298276008120105762874) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885015) (lf 1157555958064201778) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 7453376409769309945894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11476787339) (lf 3490121) (lf 9224444002425929318470) (lf 11476787339)) (node (lf 163830319906859) (lf 783718701655769128) (lf 163830319906859) (lf 163830319906859)) (node (lf 5839118407) (lf 1157533965012746248) (lf 5839118407) (lf 5839118407)) (node (lf 1810649) (lf 9224263824355973709832) (lf 1810649) (lf 1810649))) (node (node (lf 44531361898509) (lf 3473791) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 981879285223211052) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 1157515274120101908) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 111060204470286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 32437673631771) (lf 6715317487938654404632) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968418983) (lf 900819988549009462) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027448465) (lf 1157552658589745188) (lf 14027448465) (lf 14027448465)) (node (lf 16980598971) (lf 8560181047596826542106) (lf 16980598971) (lf 16980598971))) (node (node (lf 270365) (lf 981870488190664732) (lf 270365) (lf 270365)) (node (lf 12685107381) (lf 109959619412040) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 13288611910) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 9076870032243798425638) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743115) (lf 3391835) (lf 135255768875116) (lf 95117487743115)) (node (lf 59926403915789) (lf 927833890671411240) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 738678858970333196) (lf 57729259970569) (lf 57729259970569)) (node (lf 909351) (lf 91268860657676) (lf 909351) (lf 909351))) (node (node (lf 7674638256168252850312) (lf 702640715162943504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879702701) (lf 7600896323561772761134) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 141297579147286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 9224119715764967358484) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073901723) (lf 7822194189957278826520) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 981884782781349942) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 1157552658723962918) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445872513900345131196) (lf 8781451909986754379812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11544101029) (lf 774706004842872862) (lf 11544101029) (lf 11544101029)) (node (lf 4228243487) (lf 1135019264740130892) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1157559258209747018) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 137450362978346) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1122313) (lf 3457325) (lf 9076843017243103920178) (lf 1122313)) (node (lf 57727112241161) (lf 7600959365160463040542) (lf 57727112241161) (lf 57727112241161)) (node (lf 2105535) (lf 1117010363386036310) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157555961956515948) (lf 8523604059) (lf 8523604059))) (node (node (lf 1216014782356914191) (lf 3482023) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8707709976289488486564) (lf 7600869300864496861228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 88520215674894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355079848104) (lf 137448349712396) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 954862087519273109) (lf 774698309201002512) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 93089501971846011145191444) (lf 954858786031042606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405532717255) (lf 738678859909857306) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 1071954575231434774) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230797) (lf 7600770212876601507868) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648939) (lf 927843786276061242) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401685) (lf 1157559256062263338) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 129755660517446) (lf 110512261177481)) (node (lf 128104984289445) (lf 9150566932148176764958) (lf 128104984289445) (lf 128104984289445)) (node (lf 178126521434181) (lf 141303082745889) (lf 178126521434181) (lf 178126521434181)) (node (lf 778329) (lf 84671522357256) (lf 778329) (lf 778329))) (node (node (lf 113810124955783) (lf 3277179) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524477583) (lf 9298059827641410191404) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 1157554856136638478) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 91268994875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 84628054252200188107210760) (lf 7600977371862391160848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9002857885867424759972) (lf 8043618184630142189620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 1157555956453589018) (lf 5436465229) (lf 5436465229)) (node (lf 136905641238745) (lf 91269800181786) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52231030431767) (lf 819740902544556060) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150619963546) (lf 918844282663174216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 1157533969039278148) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 9076689888258703278118) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624500363) (lf 3244363) (lf 134153975529546) (lf 13624500363)) (node (lf 96218878664843) (lf 819747498674798632) (lf 96218878664843) (lf 96218878664843)) (node (lf 118210990497927) (lf 17248092168) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 130851011411976) (lf 1777873) (lf 1777873))) (node (node (lf 82209907356971112272592904) (lf 5829855753602429288464) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959783715618958) (lf 7822230230848925761582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 1157518572655034388) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279995991999184944) (lf 130851414065166) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 50031738724379) (lf 702645113209454616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287311026) (lf 9298077847537477845046) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1744981) (lf 1157560355171254308) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 127553684439066) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 85770363600924) (lf 1319069) (lf 1319069)) (node (lf 12685058221) (lf 9298086866831360507980) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1071965573770756166) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 107763548586026) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552835723) (lf 3375457) (lf 137454926381166) (lf 112711552835723)) (node (lf 97318390292621) (lf 9150548923247225389096) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 1157518572118163468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 9076563773175485513740) (lf 1908841) (lf 1908841))) (node (node (lf 417813) (lf 7379409277394614468624) (lf 417813) (lf 417813)) (node (lf 11879686289) (lf 7600959373956556062766) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534087) (lf 93469293232150) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675405039931916340) (lf 108861583835156) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981886983818403978) (lf 7527091320773662916632) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416622761) (lf 1116992771602710582) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269653250196) (lf 1157559255793827878) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827243729007) (lf 9076689887159191650340) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30239724216359) (lf 7379481342685233922078) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325087) (lf 963883578411368526) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 17248878696) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9076870034442821681194) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 40134926082057) (lf 3326259) (lf 111063828348996) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 7896125284738862252062) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 2105533) (lf 1117012562409291866) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 1157559260625666158) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387275) (lf 3277173) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 810742498443296812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 181425459003467) (lf 1157515273717448718) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 666610811652964366) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080579607) (lf 6862999522521609830416) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740197) (lf 963865985285799982) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532717199) (lf 1157518573057687578) (lf 131405532717199) (lf 131405532717199)) (node (lf 136356019486902) (lf 1107994367903711254) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 8117414157133615939732) (lf 756690507761254428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393243) (lf 9298122885732774887482) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 1157533967831318578) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 9076599816266155704358) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294115631238) (lf 3227973) (lf 137452242026566) (lf 900812294115631238)) (node (lf 128105521160329) (lf 86869875228702) (lf 128105521160329) (lf 128105521160329)) (node (lf 116561924391109) (lf 1157503178686709768) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056861) (lf 93467615510536) (lf 1056861) (lf 1056861))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 918828890439909420) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1107974028549603342) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735119) (lf 8560090969007209201678) (lf 8523735119) (lf 8523735119))) (node (node (lf 119309428007061) (lf 927820696531877904) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680295) (lf 927840487741177908) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448841) (lf 1157518573728776228) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 7305676349792728727578) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 837755301054070812) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124085) (lf 9150512912042392404040) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 1157554859760517188) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244303) (lf 127554489745446) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42333143965709) (lf 3391821) (lf 9076843030437243453514) (lf 42333143965709)) (node (lf 102266259734699) (lf 9297996775047603634216) (lf 102266259734699) (lf 102266259734699)) (node (lf 117661167575174) (lf 1157555955245629448) (lf 117661167575174) (lf 117661167575174)) (node (lf 1712289) (lf 81373255860236) (lf 1712289) (lf 1712289))) (node (node (lf 79724190736521) (lf 7600743184681767469072) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719377) (lf 6863008546213539004462) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 17248190484) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023669) (lf 8781695092272004923406) (lf 2023669) (lf 2023669))) (node (node (lf 6107389979) (lf 8043492068447412797464) (lf 6107389979) (lf 6107389979)) (node (lf 3825655833) (lf 9150512902146787754038) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429617172) (lf 1157518573862993958) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 114852675792889672121417788) (lf 8781695098869074690074) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 981896876469731404) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253801626) (lf 1157562556476244038) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473693) (lf 9076689890457726533674) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552966797) (lf 3490145) (lf 9224444021117626990696) (lf 112711552966797)) (node (lf 130303739125925) (lf 92367433367592) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1157533965281181708) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 8781451896792614846476) (lf 8121032777) (lf 8121032777))) (node (node (lf 1220629) (lf 6346436645261274316816) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 900815591442022446) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 141300532297750) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443416757) (lf 135249863294996) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069845) (lf 7896125281440327368728) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 900822187572265018) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 1157522972178006058) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975227999) (lf 130852890460196) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100617059377319) (lf 810734802801426462) (lf 100617059377319) (lf 100617059377319)) (node (lf 516157) (lf 1135020364117442638) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 17248927854) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 108863597101106) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 9597689991) (lf 3162411) (lf 127555295051826) (lf 9597689991)) (node (lf 100067236446375) (lf 819742002056183838) (lf 100067236446375) (lf 100067236446375)) (node (lf 466993) (lf 981901275455766612) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 17249026170) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453732493) (lf 3309933) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577765) (lf 7600842279266732589100) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1157554856002420748) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 8781541968785162420236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 6641602564839673528336) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 918829989951537198) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929432590) (lf 127554154201110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 1071946878649925654) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 83571340345368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 9298077849736501100602) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568621101254) (lf 1157536166317735978) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056895) (lf 7305676356389798494246) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92918464454791) (lf 3522875) (lf 135253084520516) (lf 92918464454791)) (node (lf 128104447402149) (lf 8043708244528061857822) (lf 128104447402149) (lf 128104447402149)) (node (lf 2105521) (lf 1135026961321525338) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157562559563251828) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3424633) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770743823) (lf 819749698637578284) (lf 34637770743823) (lf 34637770743823)) (node (lf 120410416439435) (lf 1157533965415399438) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913375436) (lf 9529638926) (lf 16913375436) (lf 16913375436))) (node (node (lf 47832447000599) (lf 7527109330774125920272) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 1116988373153480750) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297862) (lf 1157533966220705818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445950943320) (lf 16375513110) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 34636696870935) (lf 774704906270769180) (lf 34636696870935) (lf 34636696870935)) (node (lf 138001528610971) (lf 981886981804605498) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 17248436274) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 8707745999584586399782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 3408201) (lf 9076861042636729712710) (lf 11476770955)) (node (lf 1400875) (lf 7379481348182792060968) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1157518571849728008) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 108860778528776) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 9298122878036193493036) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 141297176461332) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 8560181040999756775438) (lf 16040706222) (lf 16040706222))) (node (node (lf 7969822190145161560200) (lf 1134986279391297552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957927) (lf 1135006070600597556) (lf 101717107957927) (lf 101717107957927)) (node (lf 7583965201) (lf 1157536165915082788) (lf 7583965201) (lf 7583965201)) (node (lf 1702428837122097210) (lf 8781451904489196240922) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609742) (lf 918820094346887196) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4094009373) (lf 9150548940839411433544) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 1157536168196784198) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3457297) (lf 137450094542886) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1207006484530069517) (lf 3359063) (lf 135255500439656) (lf 1207006484530069517)) (node (lf 24741897609229) (lf 918826691416653864) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 141296639590412) (lf 40136939708425) (lf 40136939708425)) (node (lf 860199) (lf 90169349013516) (lf 860199) (lf 860199))) (node (node (lf 6493974569610265067656) (lf 6420169578360718196752) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288670225) (lf 819750797209681966) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1157560354097512468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 120407060603019) (lf 6420241640352802766872) (lf 120407060603019) (lf 120407060603019)) (node (lf 3825541145) (lf 9298122883533751631926) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 909818394999078950) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527037) (lf 93469494558756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 7527046288075924013086) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 112158642667596) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1157554860163170378) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 130853293113386) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 13355835527) (lf 3309867) (lf 135251876560946) (lf 13355835527)) (node (lf 1384489) (lf 8043618172535514284062) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 1135023662786642004) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1157559260223012968) (lf 1826911) (lf 1826911))) (node (node (lf 43433863553039) (lf 3408241) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739076749) (lf 6862999537914772619308) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 1157562552583929868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16644907176) (lf 130851279847436) (lf 16644907176) (lf 16644907176))) (node (node (lf 117110136348821) (lf 7600833256674315042832) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412501) (lf 9298086850338686091310) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967751) (lf 141303619682326) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147447) (lf 11408850966) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 6641539521041959993372) (lf 86322065875085) (lf 86322065875085)) (node (lf 94902964506261946789871642) (lf 927843785336537146) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1108007568621101254) (lf 1062942981353209898) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105597) (lf 8781415882289246978086) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261111943) (lf 3440961) (lf 8560199086184591867974) (lf 110512261111943)) (node (lf 128105521160359) (lf 8043744273325080887326) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 1135043453995942008) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 78074452492296) (lf 14966972575) (lf 14966972575))) (node (node (lf 113810124955787) (lf 3187075) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510375) (lf 9297996777246626889772) (lf 97318524510375) (lf 97318524510375)) (node (lf 119860593516682) (lf 17248141326) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554371571884) (lf 84671925010446) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1253401) (lf 7600959357463881646096) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 1116988373556199470) (lf 134702859460773) (lf 134702859460773)) (node (lf 8781650092566125265038) (lf 17248239642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955257345633878072) (lf 6272640667264605274138) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52231030431771) (lf 783712105525526556) (lf 52231030431771) (lf 52231030431771)) (node (lf 7010609527555859234970) (lf 1116994970625966138) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564384921) (lf 1157559256599134258) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 9224480031222948347974) (lf 13624270987)) (node (lf 163831125213227) (lf 9150368779262130241576) (lf 163831125213227) (lf 163831125213227)) (node (lf 1468220762757857351) (lf 909815644542287880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 111059801817096) (lf 1810641) (lf 1810641))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 94566456623148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 747686058761961492) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 8560199055398266290190) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50029859676187) (lf 7526974227183351070744) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322663) (lf 9150485880549023481910) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 1157554857613033508) (lf 14027432137) (lf 14027432137)) (node (lf 16846119099) (lf 8781541976481743814682) (lf 16846119099) (lf 16846119099))) (node (node (lf 270361) (lf 9150566931048665137180) (lf 270361) (lf 270361)) (node (lf 12685107373) (lf 1117002667207360584) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 17248600134) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 7305712387385840779306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112709673787531) (lf 3490139) (lf 137454792163436) (lf 112709673787531)) (node (lf 90671650296583557193433100) (lf 954855487496159272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485877828) (lf 1157515273583230988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974919) (lf 8560036924712169029644) (lf 974919) (lf 974919))) (node (node (lf 7674638256168252833928) (lf 6198817656675055681552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 837765195719196718) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 90170758299670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867061) (lf 93468420816916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 837756402579759242) (lf 7379481339386699038744) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12416639145) (lf 1116992771199991862) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573102740) (lf 1157554857747251238) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445872513900345000124) (lf 107763145932836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12080971941) (lf 9297933719155262193694) (lf 12080971941) (lf 12080971941)) (node (lf 8523341855) (lf 8043744299713359953998) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 8781695107665167712298) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 22541666230281) (lf 3506477) (lf 108864805060676) (lf 22541666230281)) (node (lf 31338833158153) (lf 8043681222930297585694) (lf 31338833158153) (lf 31338833158153)) (node (lf 1548473) (lf 117656200806486) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 1157559260491448428) (lf 6376087583) (lf 6376087583))) (node (node (lf 1216014783430656015) (lf 3506545) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8707655931444491223180) (lf 7822230229749414133804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 141296773808142) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8781695091172493295628) (lf 1941613) (lf 1941613))) (node (node (lf 116560313385109) (lf 7379481334988652527632) (lf 116560313385109) (lf 116560313385109)) (node (lf 93091568025198314593337380) (lf 9150539919346505515054) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 113813078204559) (lf 1157515274522755098) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 13153894422) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730843) (lf 7895918118056491204636) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648923) (lf 8043735281518988918842) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401673) (lf 1157560355573907498) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 8560090982201348735014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 130855172161606) (lf 110512261243017)) (node (lf 101716168319113) (lf 9298140884738121613342) (lf 101716168319113) (lf 101716168319113)) (node (lf 178126521466949) (lf 141303619682337) (lf 178126521466949) (lf 178126521466949)) (node (lf 778321) (lf 90169080578056) (lf 778321) (lf 778321))) (node (node (lf 113811198697607) (lf 3309947) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221927) (lf 7600977387255553949740) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1071945231530573838) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 93468018163726) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252200188107194376) (lf 918813496337596432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9002857885867424759956) (lf 9297996781644673400884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465225) (lf 1157559254988521498) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812229816) (lf 8560036932408750424090) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798358) (lf 7527109337371195686940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224218816401005428890) (lf 9298077857433082495048) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 13154656324) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 111061815083046) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7453250302387237781643) (lf 3260747) (lf 135253487173706) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 9150404808059149271080) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211393151111) (lf 1157552656710696968) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 135249057988616) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072140) (lf 6346364587667236257808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 9150395804158429397038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1157522970701611028) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991998988336) (lf 134149948997646) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3959676955) (lf 6420178589958019465240) (lf 3959676955) (lf 3959676955)) (node (lf 1107989974287311014) (lf 918834387998048310) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51132995510293) (lf 1125990077601628196) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 129752707727386) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319065) (lf 1116978477951549468) (lf 1319065) (lf 1319065)) (node (lf 12685058205) (lf 927853681880711244) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 1157555959406379078) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375389) (lf 108863060230186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95118293082253) (lf 3408225) (lf 135256305746036) (lf 95118293082253)) (node (lf 130304007577771) (lf 9298140890235679752232) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 1157522970164740108) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098345) (lf 97865930522636) (lf 8121098345) (lf 8121098345))) (node (node (lf 221207) (lf 7526983229984559317008) (lf 221207) (lf 221207)) (node (lf 11879653521) (lf 7822320302841473335342) (lf 11879653521) (lf 11879653521)) (node (lf 61028197556295) (lf 141298653020182) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407238955171892) (lf 127553281785876) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981886983952621706) (lf 819738703521300504) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416622745) (lf 1135007170112225334) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 1157560355305472038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827243728991) (lf 111061680865316) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3154452519) (lf 7600842271570151194654) (lf 3154452519) (lf 3154452519)) (node (lf 12819292335) (lf 9298140911126400680014) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 15839010924) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 7305793456577180106802) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1188989885655154697) (lf 3391797) (lf 127556503011396) (lf 1188989885655154697)) (node (lf 89464347826477860678565896) (lf 8043699237328807100446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1515697) (lf 1135026961187209306) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1108016361022341230) (lf 8523604047) (lf 8523604047))) (node (node (lf 113809185431691) (lf 3309941) (lf 113809185431691) (lf 113809185431691)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 181425459019851) (lf 747686058359308302) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 6567707501054132387854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 810727106220032016) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 9150548926545760272430) (lf 101716973740181) (lf 101716973740181)) (node (lf 131406606491847) (lf 801729254693158938) (lf 131406606491847) (lf 131406606491847)) (node (lf 2039929) (lf 13556596758) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 6641602571436743295004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911276715) (lf 963872583295090746) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 1157536166854606898) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 9224173768856100552742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652502150) (lf 3260741) (lf 8781695123058330501190) (lf 900812294652502150)) (node (lf 6789194545579406164104) (lf 1116979577463177246) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13691846853) (lf 1157506477221642248) (lf 13691846853) (lf 13691846853)) (node (lf 729169) (lf 7305712368694143107080) (lf 729169) (lf 729169))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 927836088755142700) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 1157560353694859278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 8781451897892126474254) (lf 8523735087) (lf 8523735087))) (node (node (lf 828750302635262088) (lf 954842294296150032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 30239992635415) (lf 954862085505450036) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 1157522971775352868) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979483) (lf 93468823470106) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 7527172387765978988572) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094124061) (lf 927851482857455688) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1157555959272161348) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 129753513033766) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217707533) (lf 3490125) (lf 9076870052035007725642) (lf 42334217707533)) (node (lf 95669055742090) (lf 837761898123837480) (lf 95669055742090) (lf 95669055742090)) (node (lf 117661570228358) (lf 1157559253780561928) (lf 117661570228358) (lf 117661570228358)) (node (lf 9445732885817342951584) (lf 801717702841516044) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316511015053) (lf 7822104113566684741648) (lf 97316511015053) (lf 97316511015053)) (node (lf 7583703087) (lf 7379517380278345973806) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 1157552657516003348) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 9076842997451894620174) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769739) (lf 6346436649659320827928) (lf 87421711769739) (lf 87421711769739)) (node (lf 8120639543) (lf 927841587252805686) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230484) (lf 1157522971909570598) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 114852675792886373586534460) (lf 9076843004048964386842) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447624741) (lf 8043537107742221467678) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 16980091037) (lf 9150566957436944203852) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051418) (lf 17248632906) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3490077) (lf 9224263843047671382058) (lf 3490077) (lf 3490077)))) (node (node (node (lf 774704907479523466) (lf 3514795) (lf 9224480053213180903534) (lf 774704907479523466)) (node (lf 103915460059277) (lf 1116985075021316136) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035271) (lf 1157536164304470028) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032745) (lf 9076599801972504543244) (lf 8121032745) (lf 8121032745))) (node (node (lf 1946361877) (lf 6420223621556246741008) (lf 1946361877) (lf 1946361877)) (node (lf 1378133375436881971) (lf 7600977388355065577518) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61029271330887) (lf 111061479538710) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104933028053) (lf 9224416953340374351892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237069837) (lf 918817895323631640) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 9298059835337991585850) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 882798996258062378) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 135250937036836) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 96218610196615) (lf 7527091324072197799966) (lf 96218610196615) (lf 96218610196615)) (node (lf 516145) (lf 113258154295374) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 16375881844) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 8560181060790966075442) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 11208302727) (lf 3195179) (lf 129754318340146) (lf 11208302727)) (node (lf 95668787273862) (lf 7527109338470707314718) (lf 95668787273862) (lf 95668787273862)) (node (lf 1056817) (lf 1117009263874408532) (lf 1056817) (lf 1056817)) (node (lf 14832803997) (lf 1157554862176436328) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 783720900679024684) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 1157555955514064908) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 111060070252556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339658901) (lf 6715389541134645952528) (lf 99516339658901) (lf 99516339658901)) (node (lf 102266796671155) (lf 7822347324439237607470) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 141302814277654) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523817079) (lf 765703198936973334) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736280084) (lf 1116976278928293912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 918836587021303866) (lf 67623924949035) (lf 67623924949035)) (node (lf 122060287959238) (lf 11409825834) (lf 122060287959238) (lf 122060287959238)) (node (lf 1056893) (lf 93469628776486) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499207) (lf 3350935) (lf 137452107808836) (lf 110510650499207)) (node (lf 97318121824393) (lf 9150512888952648220702) (lf 97318121824393) (lf 97318121824393)) (node (lf 2105505) (lf 1135043453861691504) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1126035157578367094) (lf 14967070879) (lf 14967070879))) (node (node (lf 113810124972175) (lf 3449251) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810447) (lf 7527109346167288709164) (lf 61026049810447) (lf 61026049810447)) (node (lf 119860593524939) (lf 909815644944941070) (lf 119860593524939) (lf 119860593524939)) (node (lf 16913375404) (lf 1044913185855029262) (lf 16913375404) (lf 16913375404))) (node (node (lf 3691241495) (lf 7896044212248988041232) (lf 3691241495) (lf 3691241495)) (node (lf 101716973625493) (lf 1135002771931398190) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191291231262545068174) (lf 909815645750247450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943288) (lf 16509747222) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915351) (lf 7527055294175667142684) (lf 52228882915351) (lf 52228882915351)) (node (lf 102816351084699) (lf 1135009369001164858) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 1157552659529269298) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 8781532975879558823974) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3424585) (lf 9003083073541012045894) (lf 13624254603)) (node (lf 32438747504683) (lf 7600842277067709333544) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302198343) (lf 1157522969896304648) (lf 5302198343) (lf 5302198343)) (node (lf 2105567) (lf 8781541966586139164680) (lf 2105567) (lf 2105567))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458746023) (lf 981879284283686956) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 725164212334313492) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040706222) (lf 8781541969884674048014) (lf 16040706222) (lf 16040706222))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 8043618185729653817398) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448525) (lf 11007172644) (lf 14027448525) (lf 14027448525)) (node (lf 1702429936633724986) (lf 107762474844186) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1318945) (lf 927827293601644572) (lf 1318945) (lf 1318945)) (node (lf 8389107757) (lf 981894677446475848) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185242) (lf 13288128545) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3490065) (lf 8781695105466144456742) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1207006484530167821) (lf 3424599) (lf 130857722298476) (lf 1207006484530167821)) (node (lf 59926403964965) (lf 927833889731887144) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 725164211797442572) (lf 57729259986953) (lf 57729259986953)) (node (lf 974959) (lf 6272640659568023879692) (lf 974959) (lf 974959))) (node (node (lf 7674566190327676371080) (lf 7379400270195359711248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 9150404811357684154414) (lf 7583703081) (lf 7583703081)) (node (lf 8707800064226900869260) (lf 1157562553120800788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 137455464251570) (lf 90169885884436) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 120409073885339) (lf 6641602569237720039448) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 963870384271835190) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 11141390374) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127525053) (lf 7305712384087305895972) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 98967590600869) (lf 7600833264370896437278) (lf 98967590600869) (lf 98967590600869)) (node (lf 4228309039) (lf 9298276018015710412876) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 1071967772794011722) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 134151828045866) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 13356032135) (lf 3326251) (lf 137450899849266) (lf 13356032135)) (node (lf 22542605918217) (lf 9297996769550045495326) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564849) (lf 9298140915524447191126) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157560359734657128) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 7379508371979579588652) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 725160913396727822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638003880) (lf 134149814779916) (lf 15638003880) (lf 15638003880))) (node (node (lf 98966516727957) (lf 774698308261478416) (lf 98966516727957) (lf 98966516727957)) (node (lf 64325524299813) (lf 927837189206294574) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858267791) (lf 141303753916438) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 11945787414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 103914386186389) (lf 6862900449926877265948) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 9150512904345811009594) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254830145734) (lf 1157554858015686698) (lf 135254830145734) (lf 135254830145734)) (node (lf 2105593) (lf 9076563787469136674854) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 8781560015069509140550) (lf 92919001391241)) (node (lf 128104447402121) (lf 963857190132301854) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459212463857270853) (lf 2105377) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1004422578034032798) (lf 81372987424776) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 113811198697611) (lf 3219847) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510351) (lf 837764097147093036) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 1157552657113350158) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9224065669270903930894) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 9150485859658302554128) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322458773) (lf 1135002772065714222) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092016033906830) (lf 1157552657918656538) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775554793) (lf 6567788572444494970906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696838159) (lf 6862999529118679597084) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029098) (lf 1135009369135480890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 1157560356110778418) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 8560181054193896308774) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11476885643) (lf 3162443) (lf 127556905664586) (lf 11476885643)) (node (lf 163831125229611) (lf 783718702595293224) (lf 163831125229611) (lf 163831125229611)) (node (lf 118211393167559) (lf 1157536164036034568) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 127552476479496) (lf 2105565) (lf 2105565))) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 1116987274044571692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629963) (lf 1157516373631746068) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722695761) (lf 127552879132686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959660571) (lf 7895909108658213191704) (lf 3959660571) (lf 3959660571)) (node (lf 855785096552530086) (lf 900819989488533558) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14027432081) (lf 1157555957124677668) (lf 14027432081) (lf 14027432081)) (node (lf 138555311210682) (lf 9224263834251578359834) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 12685107357) (lf 1135017065716875336) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 1157552660871446598) (lf 138003542139035) (lf 138003542139035)) (node (lf 3424537) (lf 97867943788586) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293049483) (lf 3539291) (lf 134156391448686) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 954855488435683368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135164195684672269221896) (lf 1157516373094875148) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974887) (lf 8707610877302113878028) (lf 974887) (lf 974887))) (node (node (lf 188437) (lf 6346391609265000529936) (lf 188437) (lf 188437)) (node (lf 11879702673) (lf 9150422825756193669166) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 141298250317846) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 97866467393556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981871590655615114) (lf 7600842268271616311320) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416639129) (lf 100064014762038) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716052) (lf 1071947981584711718) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445872513899808129212) (lf 108862657576996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12081004709) (lf 774706005782396958) (lf 12081004709) (lf 12081004709)) (node (lf 12819325111) (lf 9150548944137946316878) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1157562556744679498) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 9076843012845057409066) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 40133852274697) (lf 3359023) (lf 8560181070686570725444) (lf 40133852274697)) (node (lf 57727112224777) (lf 9150485867354883948574) (lf 57727112224777) (lf 57727112224777)) (node (lf 1548465) (lf 1117010363788755030) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1157560360003092588) (lf 6376054863) (lf 6376054863))) (node (node (lf 1216014783430770703) (lf 3539313) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8707709976289488486540) (lf 7896017206044386557996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033081294923) (lf 1157509776159227918) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 9076842996352382992396) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116560313417877) (lf 7527055287578597376016) (lf 116560313417877) (lf 116560313417877)) (node (lf 93091568025198314593337364) (lf 9298113871936450363438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131406606491851) (lf 1157516374034399258) (lf 131406606491851) (lf 131406606491851)) (node (lf 136905775308983) (lf 13288128534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386137229) (lf 8043492070646436053020) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399583387) (lf 954865384040333370) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901719) (lf 1157562554597195818) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 8707664934791293583398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756688309946753158) (lf 3178821) (lf 134153707094086) (lf 756688309946753158)) (node (lf 128105521160357) (lf 981871588641816606) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747322053) (lf 137449759055994) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 91268592222216) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 3342715) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 8043699245025388494892) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 1157555955648282638) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 7305712371992677990414) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094446217) (lf 918813497277120528) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424645268) (lf 900818889976905780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965263) (lf 1157562553523453978) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302006923448) (lf 8781397861293667696666) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550798350) (lf 8043618171436002656284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227823600260169882) (lf 918844283602698312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 17248583748) (lf 14564270233) (lf 14564270233)) (node (lf 3162383) (lf 8781559997477323096102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155085) (lf 3293515) (lf 137452510462026) (lf 1155085)) (node (lf 102816082649227) (lf 819747499614322728) (lf 102816082649227) (lf 102816082649227)) (node (lf 117661570236615) (lf 1157554855733985288) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 137448081276936) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072136) (lf 6420151563962208682000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288719405) (lf 9297969756748374245422) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 909815645347594260) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279995991730552880) (lf 135249460641806) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6107160603) (lf 7526983234382605828120) (lf 6107160603) (lf 6107160603)) (node (lf 1515577) (lf 7896134305132256542774) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 1157562554194542628) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419772) (lf 130852219371546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 1134992876461064220) (lf 1319057) (lf 1319057)) (node (lf 16980091061) (lf 954875279644983372) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1157559257941311558) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 8560181056392919564330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112710479126669) (lf 3440993) (lf 137455463252086) (lf 112710479126669)) (node (lf 103915460059301) (lf 981877086199955496) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502125765) (lf 882794047046451212) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 8560090967907697573900) (lf 7584161865) (lf 7584161865))) (node (node (lf 417815) (lf 7895918111459421437968) (lf 417815) (lf 417815)) (node (lf 1466419) (lf 900815590502498350) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 141299189956630) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 129752305074196) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 7527172404258653405242) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1157562554328760358) (lf 1761367) (lf 1761367)) (node (lf 69827243663455) (lf 127554355527716) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3691323431) (lf 6862999530218191224862) (lf 3691323431) (lf 3691323431)) (node (lf 12819292319) (lf 981897976920883278) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 17248911468) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 107764085456946) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1188989886728896521) (lf 3424565) (lf 129755526299716) (lf 1188989886728896521)) (node (lf 97318121824421) (lf 918821192918990878) (lf 97318121824421) (lf 97318121824421)) (node (lf 1515681) (lf 119855224062042) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157560360137310318) (lf 6375989279) (lf 6375989279))) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189349391) (lf 9297969755648862617644) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 693632409685639182) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 5838675991) (lf 7896026197850478526480) (lf 5838675991) (lf 5838675991)) (node (lf 103915996995749) (lf 963865986225324078) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439662223) (lf 1157522971104264218) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440393833) (lf 15570108438) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615890572) (lf 6862963500321660567580) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911276699) (lf 981886980865081402) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 11945787425) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 9076843028238220197958) (lf 900812294652559497)) (node (lf 8560118009301034123428) (lf 1134993975972691998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14228717765) (lf 1157509775756574728) (lf 14228717765) (lf 14228717765)) (node (lf 106390194915959185433296928) (lf 97865662087176) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7600842271574581174410) (lf 3473789) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105904783) (lf 9298086849239174463532) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 1125988427059118094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 9076599803072016171022) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972865490711117960) (lf 9298140877041540218896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 65424633258023) (lf 1116991671688364084) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436448785) (lf 1157532867380150308) (lf 5436448785) (lf 5436448785)) (node (lf 69827377979451) (lf 7305712378589747757082) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 855771900802187406) (lf 900805695837372444) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8389107771) (lf 954873079682203720) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978123) (lf 1157559257807093828) (lf 67626206978123) (lf 67626206978123)) (node (lf 3375377) (lf 130853024677926) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3359055) (lf 129757942218856) (lf 42334217805837)) (node (lf 102266125508746) (lf 7600959370658021179432) (lf 102266125508746) (lf 102266125508746)) (node (lf 1646665) (lf 1157560353292206088) (lf 1646665) (lf 1646665)) (node (lf 909417) (lf 9395421196) (lf 909417) (lf 909417))) (node (node (lf 114908697059469) (lf 7895891089861657165840) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703017) (lf 7600878309163263246382) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 1157554856539291668) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 9076870019049658892302) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 6420223625954293252120) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 954863184077553718) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 1157532867514368038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067245805) (lf 91270471270436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 160531650773029) (lf 6420241643651337650206) (lf 160531650773029) (lf 160531650773029)) (node (lf 4228341815) (lf 9298140910026889052236) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1044946175029739594) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 111062083518506) (lf 3522845) (lf 3522845)))) (node (node (node (lf 918820095555379338) (lf 3539297) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 130304812884139) (lf 1134999473530830888) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906183) (lf 10805673996) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 107761535320076) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 7600815242275805528080) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619602099) (lf 7896125293534955274286) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028197523471) (lf 141300800765974) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028021) (lf 10334978070) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51129237020685) (lf 927825094578389016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 900822188511789114) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 1157532867782803498) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186097745982) (lf 137449960325156) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100616656707719) (lf 7896026205547059920926) (lf 100616656707719) (lf 100616656707719)) (node (lf 499769) (lf 1117005965742243918) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 17248977012) (lf 16980353243) (lf 16980353243)) (node (lf 3457321) (lf 8781541989675883348018) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p40378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9420285970b3a16845b38b61169e10dc2b58b6b8db61622202c78d0d4a464434a878f16e62dd43c186550c9e191c8d280fb080a1ba437586ed16c22cc42b5810b021a10ac265843712ea26cc5a781cd0bf20f248d3879b0fae22e40c3875b028e176c5b591ad8b8637728d3cb6f0a821e3c5b98369039a1e0c32a86470f9a2114451813108da1cac2be87050b122d9a202d1a501f6464434a878f16e62dbc3c68b750f0619642138425234e26cc0e585f90792468c3ae840506ce0da445c88c114ae25d43cd87a1111a1f7436c818b0a82151402b8b4f124600d407651a7a34a03ec3c686a50d4e464434a878f16e62dbc3c191a70e5a228c45288ab0f361e743d088b9111e1f4c8d68975039a04d4009919b124646be17485450db146b63c68b750f0604240838b61166217c48d5c3c30eb9469e1b4836312ea041c59851a58f1a1a94353864f084e106c8d291a7235326cc03d819ea34f464434a878f16e62dbc3c68b750f06195421384210bf20f243ae91a3117210141b383690f36295c4ba888d028a1b6401a8541169d46963c78b730f1a2dd432a864f0dd21bac2b78b60a3470f242fc872d0eba228c8d0c8bb1171467e2d2919d828225d28cdc659084e109403c80ec918b1bac2ce85f10e5a157446288a2a333465421a51978f1e1a323f6c7910fda078a8cac8412327433c0f150dd8fea1fde438883e83bb352c6dc81dd0fee437421a51838d16383207ec78d16ea1e3c5b98b610dd62dbc3408b4f0d06295c01680352306448c08a80fca3231e3c5b9867516dd463e016800299cb339438f8cdca31b054c3a08d36a31717e40c551899b1e32141328d4ca30f1e3435340fd99c6106c3278427033e26cc8c280fd12e9461632a8427084205028c1d17b1a6a191c21384131a1a070450281a3197246060258002a2ff0e9c183517d852e45ee0278002a2f3106c2099085076145de6ed84f51c4145d61d4816ca2e7010c00147a7915a1e9a8b8c4250826003c00682caa2df0124001516d8622078a8b5c78d0d4945a617881e50479183e3c485970c1e18fa8b3c4090e5644d441651538a9a454a899d133031544fe323913ea2cb104c32381c2a2c7058c00151618dc60d3a8afc0430101456e31f915b0ef9457631f90fb22b70c4c439515183a618048a85159903a0c628abc06f03dd44de1fa81fb227a44da4aac08d011625528aac2eb052d454e21b848ea2a3189432e4c798b5e15ba509c5490c4a452c509865d093e16bc2204c7798ee31e4214514f8dc20d4a8a6c4370c0613928a5c5fb0bfa11028a4c49f0a4d25664ac808912dd450e4158408942715248a1865c93e7284c046808b13e5284e509808915e5451e0f28242a28b1c6c00184530b0d450e23b8526a2831144001513f8d8614b289ec6e306a944ee021807ca2731e8c43f513783f60d3a89ac79d114944ce31f87d7117621d2895c5e72255333e6678182a257183c89542f987be0be2898c1d30c1601ec0ce512b8b2618fc2adc55b10ea231645d886090f71e8443d863e90bb0f1c1ac481588a200421acc5f50d3a09bc260881510fa2172189c8c711890be61dd835905f210248958312a25f22ec40e512d8482003c248512b903a22ec4155129801e123a893c59d0abd4496344873898d70bc41e981e518da31ac214512385e20f4c0f282909aab35546ab8428a243075487f86550851447e26f8292a23b062c18c87d9114e207a88dc1e522330f4c199511787a60bc4214413d83aa04f288ac1d1037d444e2d7854d222310dc2494ccf8fba10243d08830999b333466784289af335ec6bc84289ab335646ad8428a21f0fbc1d6510d801e000a885c327044207b2883c10f220e045a884c379220f16cc87f51058646043a669ccd119a610a2881c499215742ac126510183aa16dc0a150ff83aa050a3dcc7b9115e214245ac871116943e61e490f88f77227c3dd50fd918e20823c0c7850c3a1e0287dc7850f0143e63c385f90812062c41590f791761f5a87ac78b0dae43ce2048891112620ba878c8bb111922c644f88b0a1df11e422b50ed808a09e403e50eb918e2192874c88b118e217a440c8ad1101439e402879111021a82872c32f03dd2fee3c68c010d6e2fea871c2a305523282404c659084e109403c80e88f2b1e5440450e18542093a869c78f21a51e663cc880ea1bf203c21890dd8f32210286dc49d21b342ac12750d7915e1ee286ac78f0d0a1a1c5b650d38d0a1a1c6094853913e214a868c6651c15433e3cc87f6a10b42143728da4a1831e3486050cd899a1102865c1e3219342e440250c58f1a43125acc6bf0d6e2d62863c05d1909431613d86a6a18711e434550c189961a9285fce1f09ea376285ec10319c542ee19e8d0ea17322b43f650b79a6603e46d550b5915a1eba40cc889103142ce01380eaa163036c0028041017942be3888b2ca15b1c3c5ff50a1a14210c2855c80d215321c442b50a7808242960068002a147126c21a90a1909e427e4568836a13b010484dc005000542660208002a12f12cc21a4843915e210a404c8090499425644f8808a12709a425b8ab6a12319bc3358e1ea11f1a6c34e8c1c8ff322bc3fc508d9a160a8c67a508b857a1b0a844c2a3049d421e6c582a31c15421607c8d2ca10703dc6815081884a10840fd823ea0ff196432a844f0919) (ReplayFast.packedGroup 6 0x2dbc07e8b4f0d0216842a084050f1a2dd43c186590c9e3854396869711522d543cf884922b211cc5b0842b09d9456627c897501fa2d3c00980172336248a27cc6d316de1e3c5b980fd169e1a042d084050f1a2dd43c18425083646a48d8918501f6042c0848b3113660f0c1b1872d09f2228c14d879b03b245628d8c6d30f1e2dcc3c68b750dda467459851a983ba1b4c5b7878f16e603f45a78681080a1e345ba8655084e108420d8aa50d32381c70a86ed1662042c19b8145234f08e40f541dd8f1e03f434581dca33b042c8c24b6180ae2dbc3c78b7301fa2d3c34085a10a821e0c1b4872d114a1e7427c81cd0f8626cc03a892305d2036227cc05716de1e3c5b980fd169e1a042d0878d16ea1e0c8d184f90d2e248c03c8b5483bb1ba4369855316de1e3c5b980fd169e1a042d084050f1a2dd432c864f1c0e1a6434b8aa516aa2d84276805700f201ec49189b309f20d9c1b18a57166207940ee4b6196de1e345ba84050f1e2dcc07e8b4f0d02381c34b8b550d322a9437486d30b42195421384210ad22d8402b807900f6248c4d984f906d246725b0cb6f0f1e2dcc07e8b4f0d0233743c68b75080a381c34c8aa50caa193c21384250842106c14d819f136646740ec8b6f0f1e2dcc07e8b4f0d0216843c1836901fe1cb459888a903ca1e7c52b87ff05ce006c10e46d381fa10fc5b080fd22fa1b4a5b3c02921fd1b4e3278659080a1e345ba8b6f01fa2d3c5b38b5509da015c27180470f1e2dcc34084250842381c34c8aa500f201ec49189b30da60d9c1b4836314ae25d459881e5048600a4001517d8f1e1a2a5b3c697085a36ea07ec40516de1e345ba80fd16aa1a5c6fb4b5da13203aa25fc1e5066d03f65b784bf14ae03f4009878d16ea19542108b5d0d322a948cd8923002a46f225fc4bf16bb10146fb4a05825e342225fc0fd002610143c78b7316de1e345ba86590caa193c2108699237e2a948cd8923097e138c2768493091e011c02b807b0ce626cc50284f90dda2cc48869168940b1e3c5b9859716ce114c00144f98f1a2dd41e485f916de151417481cf0f1e2dcc3c1842709f11b4e3c68b75079217e45b7854505d2073c3c78b730f06109c375859d09f31cb445188a50f361e743eb87c310ee062406a863f028e06ac0439165140912fe5b7878d16ea1a6455291bf01fa004c3c78b730f06195432784270842106c215843716c21bac2ce85f1097e19cc39688a30f3621842af80fb028a25d408091a8897f1e345ba843716c21e3c5b986eb16de03f40098699154a101432c8655084a108420d84910486090400781e504161c0c70686cb1c360af48dd829681fb10143c78b7316de1e345ba86590caa109421086d30ce61a0c52b80fd18ae124c12186990d2e2a945aa81e5086e2cc438186ed18b903f65b7878f16e61b4c3418a570ce610143c68b750f0646dc8dc8035005a00cc4ba8923039a16942a280fd16aa17d434b917d00ae03643e087c30f8a1f1c3cd879d0f3e1e8442d87cf10f2225426084bf026618fc36a842b09f22d7483f8b670e3615ec70b517d96de1e345ba8697080a193c21384250836321402d805d13662a948be819c81fb2dbc3c78b730da61a0c52b8033124600d44ba802d237246dc20286590c9e109c20d91a709da13a421b91b101fa2a9402c89b3238306748d9c051000503f65b7878f16e61a0c52b84050f1a109420d829b01fa079438151b18f1a2dd43c78b7316c21bac2028b6f084a106c6428c890d321c0c55281e50535469e5b785450f1e2dcc2d281cd00ae03643e087c30f8a1e6c3ce879f0fae1f3c4178879026606cc4d9919f80e2000a0d9c78d16ea1e0c3238427082617e41e4863f031210240d9814703822812369c4050f1e2dcc5b7878d16ea196432a864f084e108436986990d2e2a945aa91bf236646c4276805700f201ec49189b3039e0ba42fc83c923221f043cd87d70312062c07d919f234d46fe3c78b730caa10841b491b9237b43fc4ba51bb80e6000a8d9c78f16e62d842ce878d16ea1bac5b786d30d2e2d5434c8aa5080a1e0c212841b0e5a22943ce87c3236631548cd8c5d12460ba438191910536079434651b38f1e2dcc5b0859d0f1a2dd437587830e5a22a43cf87ff114a1e743e18b6f0da61a5c5aa8699154a101432c864f084a106c8db919109da0a6c24581d91c1a087438181e514ad464602b80791246073c8c846d3880a1e3c5b98b6f0f1a2dd43c18c571c0e120424591b70da6223c3ce88a5237246cc5b086eb0b3a1cb28d9c78f16e6101462b91b91c0e12042458b6f236e1b4c447879d0ffa37448d985a512ea00d452b8671043546e61b3836914ae00d44ba51b3880a315c703848109162dbc8db86d3111e1e7445287cf18661e3c5b9878d16ea1e0c32a864f0e5a1cac37486ed236615d45988133021625d2369c40516de1e0c32c864f0c8e1b64369853d0a6e15143578b5516ba248c27680db0a5946de17382e914ae00cc49151b58caa108487f51b38e0a101432a86471c0e12046e8858d0afa2d9a8d8c40516de1e345ba843716aa1a5c62b848b1c0d469e0a384050f1e2dcc5b7878d16ea1e0c32c86550c9e109c20d80fb0aea066c37489b30e5a468c0bc88a50d321a5c3ce8aa516aa1f0c27680791246469617491918a8a0362202c78f16e61e3432a864f0c8e)) (q (ReplayFast.packedGroup 6 0x214040869900863854197819a87072f942a282e9039e312402b81d90f1e2fa43c68beb0f061954213842116720f0c1b1831512fa051407d8319103a207c3cd879d0f8220ac3ec80d508120e0c8c589c48707021c3c7878d084e063408491650e06288c0d48d34862b1e3c5f483630f1a2fac1e18be505d2073c62481d90f06193c213841b0b4a44bc07d80ff138a066c02191c30f36207445c831507061024416879d114a46f21c1c2f70f1a2fac3c191631446057c0b08b8717c20e0c2f58758a2c7108420983e307d60fa45c38b0501fa458c0fe834ea3871e3c5f483630f06228c8dec72d0ce646e68968002a25f1e3c5f485a506c61e345f583c317ca151417481cf1892015c0ec87830c8e109c2098319103a1e6c3e087cd105603540988409010e06bc0e28a22989307648b5878f17d21e345f58be50caa193c21384250842106c62486730d021a0c5db8a65236224dc8dc81cf237a0a5c0f28b390786470c0cf89c5225e09040a2897d211603fc67086cb19bd44be1b18013006a25f42d280ff026a0c6489787cca3871e3c5f483630f1a2fac1e18be50d0629943408bb722d603ec18c881d0f361f348e18013006a25f48e2c5a50269470e33986590caa10942108493048211042b48e150d96422c70d512d8cb219542128421005a44b28dfc00f048146f68dc878f17d22f946248681176e1a0c53291b1126e45ac3c68beb0c9e109c20d8abb0d32321470a8059138a43940cf51b98f1e2fa45f28c490d022edc3418a65236224dc8b5878d17d6193c213841b0dda1bac59c8bd703ca2aec4d989c5021a067a8d8c659084e109401980ec989345ac3c78be90f1a2fac5f2864f084e106c6248b39237246f40f291b11576271434c819f1c2a04343758bd6a37b465c6f951b99be6312459c878f0c9e109c20d832f033e27148d8868ca36f05144be51b198922ce46f9916b0f1a2fac5f28659084e10940f28239157603b44d98936a3231e3c112868c989337cc8b5878f17d21e345f5842108261bb46248e150dbe36a436d868d1c2e08948acd1591ad931263c78be906c61e345f583c31be62f9432c8427084a10842098c490dbe1b6c3468239044a03b41a8893701fa073c17485450e1a36bc6ba866b067643d2624cdf30f1e2fa43c68beb0dda106c8b5842517ca1a6455d8c49052d45661a88d51867e03f2624cc890f1e196421384250d1a08e411280ed18ba35cc49b866b018e386c65c82c30d852f566d380f91a5d2dce0798cdc96df002c0014b61886243740ef4b558f1e2fa43c68beb0842106c37486ed0dd62ce45eb833701f6043408589c512fa072c2fc83c9031616941b48135169f1f5c45d87cc96632c140468bd495d31e7c4484aa58146000a52bc00b01d528ae39d878d17d6193c323841b08260ecc2ef8b870e822f824fdc42508360a6c0228292936705dc131869900b2021464249758f1e1a3401a868a880b1e3c7068d5104721a4a0eec1dd01fa04942024923989631242318c54923b1cb423986d3915213e64498848880b117c07e878f0caa191c36d86df0d16162460a8c170d02369c1a08e0e83bb03f409080fb0c8e109c209840509f207740e244f988be03ec3c7878d0842106c51f8a3b147a28ac34086eb0206317470689fb0d2608e419b41dd8826191c21381c1009203f407d84210836077419a8003000a002c62183430dc6317a0eec0fd01f6048409284f9080a104c323842703821b4c1ad878f03ba302c0818b4283bb117c07d87830caa191c340891d03ba1b64447879d108e229423984710e56156422187050b1a300a48ec78f23051b4e024878f0f1a30ac6148c090dd6426c62e44f98c8e109c20985410a8614d451d894117fa029c0e244058caa193c2b741dd8f1a0b7417182e705d207743768945014a2cba0eec42108360774052891d122612fc48041dd8842106c56c8a89097e293a0d9c4250842426c12040fd8f1e1e343c186550c9e2dd45b78b7301fa2d3c2a085a10d021b4c0ee84f912ea07341b48a57154a0b8c34c86d9111e1e743e78847036604d48c88472836706cc02b84f912ea03f45a78659084e1094009801701da248a0d9cb6f01fa2d3c2a0878f16e61a043c68b7514ae2a9434c878305c61b64448879f10f220bc447879d0f9e22343cd88110fae07742028e150dda2cc41e384f912ea0da40e686d30b42108420d826f03b20cdc07d810d026206cc4d94a5789f225d40ee86d316de1e3c5b980fd169e1a04202878d16ea196421384250842106c5b086ed166245645aa86971c0e46a419b8293053604340228ae9000601fc009801b01d6295c0059168a3531e3c0f2869295d310145b7878d16ea1a5c62b878f16e603f45a786811c0e17d427c897506d2077436985a10a821e0c212841300ae46a436c86d105ba0b9c17486af15d2295c491822f01b60b4a8d4c1cd0caa193c446888f0f361e7442d87cf098204d48c8c42b01f615d28acc78f16e613e44ba8369039a03f45a785a116de15048ac91a900ae01ec03c89b312460ba48c887c10f861f143cd879d0f3e1f5c3e7882f10f206cc09951a9a2b21e3c5b9878d16ea2d843768b3109f225d41b48b6f01fa2d3c34085a10a82101432c864f084a106c276829b085607640f2847314ae2134173821d0f46200a5b0c78f16e613e44ba836903ba) (q (ReplayFast.packedGroup 6 0x2f9252bc78d0f1e30b461586590caa109c2128a5701d629fc00680a101461a0c2478b2f0d8e300434986b91c152f963c68c2b0cb2109c212841b01da0a6c4a28ad100ba1a6c642433b884a108420d841317ca044408b832f064a44840008315084a106c011807f22d60cea5f2c001062a1bec8b5810f236a00a4011807f084a106c0f686df06752f5e21284210836104c003912096cf1a044918db9167311946e74b318f1e195432c848f0d262f344c38a7d0036248a582c78f0d2630a44c28a7b17961a1c532c01b18a924de6d790bb1ae90cee897829b062f1a5c34e8acc862b1e3c3c68be517d645ac18a833b1a9a1a6455d89fb062e24dc4be80030d1a196432a8425084245f40169129047927163c786590caa123c345497d8ad2110249bc9c5062e1ba44458057067619cc18a878f17d22f943c186590c8e10942108a65230a25f40e685a50e5a22943ce87c3111e458c52b893705d2151406c80d50dae004c04386af047a003c0fe852d1661299618a916b17ca1e345f58d4d0d322aec511c9fb0005271618a916b17ca1e345f58d4d0d322aec4fd878f17d20d9c5328b6700050c5e18a916b17ca1e345f58d4d0d322aec4fd878f17d2000c18b836716ce299218bcbe50f1a2fac6a686991576222c4e28075126e151417481cf217a063407d917905ee015c19d86730f1e2fa43c18647084e104c8c58bd70b3a1bac18b872d1a6a2ce445288ab020e1e743d0897d0f861f4c09880d50346070451149c5862a45ac5f2878d17d6353434c8abb13f642f400180fb1116015c19d878f17d21e0c32c8427084a271403f81cb0bf20f240c587d714ae1e6c532869310560b9c01380eb0142027c5828a2307d60d9c20450bd862a1e345f5878f17d21954327842108360cdc8c2856f167225f45eb86ed2179462e07d833b0ce61e3c5f4878d17d61e0c084810d12fa2ce42d2831694af196421384250842009452b823c862f1bb41e1831723071cb440e88bb11452d9e3c78be90caa10841b48b6712f945e63c78be90f1a2fac18a842108360ccc59c86ed1bfd458e8cb833a9a9b45ac6fb4c49891610f2619c43521ba07825c3c78f045e1a32445c33b0ce60c548b5878d17d62f943c1864f0c8e109c212841b08260a6c55d82e30d320f1c8c48c33048a312449b89b30a8a271436c819d111622540a3804f00061e943d088210f8e35340098005225e035c68481c505ee0e9c5118b87035e0e326a6c31522d62f943c68beb0836109414d8abb0d3246243278427189224dc4d989c5033a013c0018c851a9a108462b80c71966002c11e8d6d041e2992897cda90842104c0038d6d069e3424667c33d01f9312618a916b17ca1e345f5841b084a0a6c55d86992312196421380ed01d22d56025909a94571e8c3e4438386621b7c19b433b86761e3c5f48be5189229943418cdd062a45ac51589fb000646144be8d07070604bc0028c5487071e345f5841b22d6109418a8a2b05260cec1c1878f17d22f946248a650d0627ec0018ccf1a5e0e9c5c383bf230a25f42d282f719ba0d9c122829b00ae1e0c32384270826341c0e2812f14462d541f1872d071a43f44504ccf862a1e3c5f48be5189229943418d4b0c8e109c2098cce86770c543c78be917ca312453286831a9645ac51589fb0c8e109c20980030676333e0a391631ad6083c62a8005225d0cee19d831522d628ac4fd841b084a0a6c001878f17d22f946248a650d060a4c3238427082634bc0c683a700fe05b404f81c486770c548b58a2b13f6106c212829b000603ec3c78be917ca3124532868318620b9c1b380570f1a2fac3c18659084e45e40a3818d138a01fc1e48ccf0676001c52b433b9b4e10842098d6b06760d3c07e51798f1e2fa45f28c4914ca1a0c6d38d2f210a45e47088389170d458e3c78be917ca312453286831a5e191c2138413001644be68381c1195e068c51150f1802a31521c1c78f17d22f941c18c49862a45ac51589fb084a1084121823f176f001c0014b73834632ba515c31522d61e3c5f4878d17d62f943278427084a108420d8abb0d32381c3408683176e29948968243002600cc49b89b3138a28ac8c4917b033928ae5f289370a8a45ac3c68beb15761a6461983c705c60c543c1805701022d5406c8045008e010c3e08a2b0f3622e43ab438394ca1a0c5b98da6862b1e3c5f48be5062a29943418df30f1e1a3418acc4900ae07643c78be90f1a2fac5f28783062a2edc2d085410d020e0c55d81e5167210f437683c306c61cb4451879b103a0c6407d9183140b1e3c3c686550c9e15b4381438385c61a641e3826f0db243c440843159892015c0ec878d17d62f941c18013006624dc0e782e90a8a03643e0879b10220c5459c81e515761a641e3826e862b0e0c01a897d006624dc3c78be90f1a2fac3768314870731248b5878f17d21e345f58be50caa109c21083830dda1bac59c8bd703ca2aec34c8c5717c204345024be18cb2109c21280850106010407543839892015c0ec878f17d21e345f586590caa109c2128421070624dc075804117c2271404185f90792079459c8363223a03ec07f91b6a23b072c88e4be1884e31248b5878d17d62f9432a842100ea2aec34c8e1518ae07bc1978a05828a337c502897c870731248b5878d17d62f943278427083603141c181e51576) (ReplayFast.packedGroup 6 0x15c039806d03162b3c4a187db05c6151406c8d238f3e1f1261ac78f18521e0c32c86550c9e191c2478bcd0b36150460b84e500ae010489985270c3e2ffa60bc78f0caa19642478bcd00a227246918d2508ca30fa2e2c4250842106c20991210f1e2d0c51e800113aa19643238005182e2ffc293849f09a605bc2e24b438caa191c2138421082643fc00281c48b8b196432784e5092a1e3c5a18a3d186a2ffc24f8c23029a18540c387df0b8a36be3d1886e986b1094210841b0826448460bc78f1852008c002802b0052250c5e68a7d0d26022c3428cae9687191c2138413038127260a3878f084e128c0268c2322ca053451e48bd8f1e19643278427083646dc0838b430de222f4001807109ca01440ce48bd9bae36fc32c8655117a00ac24748bd8f1e2f34232846318ba3834014869287ff1e3c0e581cd13aa261c8db8107186a1bc45a14169a2d6154c3c78659084e109426f843f07fe05a40e681cf130e250c01880ec8f5f1f840db416987fe1e3c0b48593182e156e32a86470b0d13c646387e082d31e3c1ff8c2922d6132c21585f10f06196432384f102d2156c31f4169a2d6132c1ff8553087e1ebc3c786590c8e22f46118169147a187c5ff85250a4e012400180b50d8505a632a842102d205840018111005643fa45ec78f0cb2191c308861517fe28f429380b3015a000a3d7c78f0c9e191c3d785db18451ebe3c78647084e104c30a81c11479156e29b854508062ffc4a18527013a000a278c5f101f6156a201c78f1852196432385370a8a2ffc4a180a30a4d0ffe2a9843f22d6137c265842b095e17c407d87830cb21954323842108261bac2ce855f10c2218c3cd879d0f9a21d445188bd0eba0ffc20183c9078e1cb439486730e0a1244009813509e21b7c2c287af0e1e0d4c07e47af939246dc4c144f18f06375c6f58c8909e2126442787910f5e019a278c4f109e618fa6cec05300052ce609a8b4f031520fe3c68a3f0d2e28ea3cbc7970f1a1e3c38183250db61a9463e878d0f2e1e3c3528703065e0cec41f83148f2f45ac18a833b12fa1e5c59c8df7062e1bec5118d85844607b263ecd091b52108420983531c2e0d0407e4b398dbe0c543c68be501fa1b6c35290bd0caa191c2c48b39126d31d6021916497cb1084209834e93f7109420d829b13f601fa59cc78f1b5d2996035800291c3248c2358b388f2f0cec18a878f0842104c470868d0d16117c532916b0dbe31d43cb86db1b822f948c883511aa2357a5f2cdbb107f288c18bc78d062e42ec61547978dbe0cec18a878d0836104c36e8797065e37dc259883f0006010c022804713f60ec46c28def062e0e1c5d7483f884a106c14d831717c91e5e106833b0f1e1e3438185531bee0c543c684bb096631f4219883f0f2e1fd46ce81de98fb109420d915718da31f40f7800300a60a5a8abc003008e043c8ab8d4498eb1b7c19d83151b5231d46cc4d9d8d361a746154c75897612cc63a8d9d223b011c00150dda1ba10ca532d16b06760c545328df6a17b36a470b842108264562532c425236e1ba407d878f0f1a19642139179185630a44e985f5062e0f2485e8b4106c629940ec911d00ae016c8e1c0ed128145e621291b70dd203ec3c7878d0cb2109c34b869b185a275c56885f7217a2d141b183c1000627ec0ec911d00ae016c0768944a17b0cbc51148e186760c548b591b511c129963c68c2b14460c5a517c68714f523863278427084a108420d88e104860cbc0f78003021e01bc14b804f0339238632c865509261e3c3c68b0511c21a5c6168bcf131229fc3408a6491c3196432a84930f1e381c6dd8c5708d646f45e6433b862a196432a8425084225f419d90bd225e45e424991b722d623840078241160a1a5c7038dbb18ae35b4109846b14c523864be90bd22f20cec8db88e1225e000418a86590caa191c21384250842104c8b591c3048207f40ff800b227e03f42c381c50db612a45178e17238f37042598deca387196432a8493160a2cc434b8b671c0e46f63418a6291c3196432a849311c225e28dbc78f0f1a0424083870292f3196432a84930f1e26144c38b6712f123863c786590caa109c2128421001a003c075824121fe23845828963130e25e4341918b803231528bcc97d217a44bc18a878f0f1a196432a8647084e1084209917d091e114c36d86df001a003c3528355038a43fc07e8937145e261c3878982945f462c5178c15024245e28c5c78f0e1e049461491798d2e3422897c78d0cb219543238427084a1084209912f001a003c07581c521fe251451f898922c645f440a84531802306404581231929458e3c6878f185a30ac32c865509262f3c340801718a944be3c6878f185a30ac32c8655091e45f45b38bcea253163423050bd8012001c18a878f0f1a1954323842108261b6c36f86a50b0a0d5489780fd126e36be23086971852295e3878c1488c31e3c3c68c2d0e1e306219dc97d0dd20c543c7878d067630ac61689d70a7a072c2fb8a57001200146d78a7f06ce1a0c85e878d0c8e104c21381c5147e1e3c61687830cb219542468caf1b72373c6838bcf0362118431f872d226a21da85ecdaf232d42ee34d8ad09b5f295c5f480070f1e10942108d4d847e00b43454be9865e043c01481ec94af0cec4be842114ae0cbc8834a5780020c5452b807f22d6)))) (q (q (ReplayFast.packedGroup 6 0x2d9c5668b9714f60d9c16f840907d60fa41f18b2901fa2ea4165910f03e20bfc10c81db16812e5e01a802f179625041708b3c96cf1e3461585f90392015c39387d70f361f0402080450026109420d841300d601cc4a083150a7e036416d82e5165229ec165822322d60a4a59ec54303961f0432a842101b2004c00b8b3ba1fe261259bc78d0cb2193c5988073008e1a9c2714b318cb2193c213842508361394251804d00a2128460f80e9033a45945fe894113a628ec045814d192d29ae3c186590c9e1f5c45c87270eba015c34a84ec94c70da43948135147b22ac517c87d0fa526fe16e86d892ff25e417c8463210e35aa17ccd631b020a8c6ea41618f1e196432a82f9091e1a2c0b049799afe36f41518d5e82c3193c17c81610caa034c32c848f02d215ac5e044f3809a2dba17cc78f0cb219543238427084a108417c8491087a132c26f80ed09e630a45e68943126229f41208df312fe312c4bc8c5b1276260e29386c092f31e3c32c86470d5e25e42928bfe92ff119c6e649318d0a462a279c6590caa0be4248843d0996191c27985271262149249dc2c90d8524c63618923815e02d400144f38d82058417c86590caa124421f8425084e10f426f80ed1276132c3c684211246090c49e897f179624c40e782e909e626fc27a89831bad26fe3c68deb13071bb45178b3689e72f2c29b87831c3637546f486d50dda1c842798891166e1e7c0868879137e17e431f497f8d0225044bf846712f2316a4bfcdd718961bb400b8b41021626124bcc46709ea313a49ecdcf1bc213d4705493b977a2ff449d868118aa383400b86ed12fe042c59d49238cb2195424885c51b9e31546f08e0b09ea2ef4535801912750be63c7868b01a61e3c3c6865505f2302c8a986a490131e3425786a48e4f0f240c542f981a60584339878f0f1a1e0c32a84210d1a1a9435390c122a6466c604893d039e151417486d9111a223c448879b0f3a1e7c45c88a510f21c9c60182f91012301439d86e50e9a446c5cb8b3d07761bb43ab47278f06195432384210b0a1c143718719223603f459e835d0dda1c9a470c6ed23552026327864705f2176460242f98bd6183a0b0c0d30f1e1e0c32c86550c9e191c21384250f2e05842b484cb09be10fc6048c0b01da124436d86dd127a19cc2c285d9039e151417486d91806301444885eb0f3e21e430741618f1e196432a848f138a05a40b08bcc82d323844918db308ce36e20b0c9c50caa196424786df0f2e1ba407d8783084a108420d841317960584121824103b20cbc0f78b370dba43148cd836307860c641d78931103a2dfc0e782e90f360be441580fd081207ec1f08afa82c3195432c848f138a260a069c78f0f1a196432a855322d605a40b086eb01a6202424789790e0627148c38403130717146f949798caa19642478425084231746df8dd708ca2f2c4bc898314c6271412149838f1e083434186931c1925e63c6800313061a9c0f291a90b8a3832404c0d302c21674375816922d6154c32c865512f212344048e0d0cc6375a517c1e50d4d15766d68d730842104c2ae8d0c93071964327841b022e07bc03d8c35226120263c7878d084a108438186df065e461c36d8809047e108420983530006082c03982532245202632c864f0076202406d8003009a13924bcc01301f61e0c32a86470842104c3398b8712f21b7c36d897506a2161407e835d126e1cb438788ab13061e840e687d3026925e66eb8b870ce235ca069c1610dd605a42a9878f01a625e44e4c68b005a1a324bcc0070cb219542108413091a25e42e28e0d1a0e35ac36f855d1b4d25e600384250842104c014823f022a0cbc1918d0d1ae636b42aec34f199d034e8c38659084a109c06980eb02d219540b08553084243fc2ae45c58b8a1a0451745c5a37a2f2a2aec115138a195432c848f12f2100c5828b6712620ffc5314403884a10848a343ff8d0643c2069c16102d245ac2a980fb0f1e196432a8427084a108420d8413010e0014005848f2242044408a80d301da461c8b48b050d262d9c4988a630d06315400a897881a71094209841b0842448432a8659091e015c03b917d12f209045828b67126215140e7859d0dd60ffc06980d5002e0ba45e543ff8be21f043cd88610ab905860b4916b0be2154c3c78c2907fe17144c3859f1392044408a840302c2015c269807b00ee0634567894305c62cc43c787830cb2191c21391650a4e28f45ff861f011618fc06a8d2310f1058620180010f1e1e0c32c864f084e109420d84e5033a051c59890bb01d212b45ff894302c2059c51e8bad0c3e022c1f1863f036e13c443950bb8f1e30a43c186590c8e109c209849f184642ec4a182e90a5a1abc36a88910f3e21e431f8615038a28f2598c78d084200140058b3122d21a9a85dc659084e109485d44038f1e30a432c8427084a14dc2a2840317fe250c26990bb814603a24e4d16b1392154c32c864f09ca37be3278427083647040884c178f9e229c43b49c9a2d6467c45ec553022117161ff878f02d245ac2f880fb0cb2193c21388bd13aa0f242e28003139228f46f78c1709ca01cc036913b008245926f7c0fb0cb2193c32384270826004c6f781c1186b014427249c98f1e19643278427084a30d40098def09ca01444e484a1009a325c5ff80e90116250a6f7c78f1852) (ReplayFast.packedGroup 6 0x250403a878f185204244c283690b4a07343c68c2b0f06193c2138421083644b433985f5010e002c0688bfd0a720b6c59480b11476187c0dc83fd05c22b348b48b410dda03fc39689d31142066c3d281470f5d06e63c78c29021226141b485a5039a015c3c18421082603543e18c050f3a0fa40dc42db8f1e30a4084898506d216940e680570f06108420982db01aa1f0c602879d07ce06e645280fd0e561c141aa40d18bea002c043833b225a19cc084898512820f0c0af878f18520da42d281cd00ae1e3461587830caa02cc05a8a3b16520fac16d8c0501aa034431a853f025e0c540dc91530fc230243d286eb11421cb2602c78f18520da42d281cd0f1a30ac3c184210f861f143ce879f114a20bc39684090dda0f1c5a09169159917d6084898512820cec1e186550cb2123c0008647084a10842098b9709fa149c89f84cd03fa0b2c0408279047913f619d89410f1e30a408489850b4a073402b878d18561e0c5fe840116521b1c04682db196e329406a84fd09ea1f14654879f099a21e418a85f50c7d1006212841303fa1b0416943c380021e3c3238427084a1084209800d001e07141208a3b180a1a2c60a914102462ff40458c94867725040008109130a073402b8a7b002a0b9419d8b0507861e743e180d901a214e40438bfd22822e5a1e1c2e5002a1e3c61483690b4a07343c186590caa1f3c3fe88a502660e04248867304361cac0f88705189d0e060008647084e104c8a0800d17fa30ec0e2808b14750cee4a08a7b05ca04244c280150f1e30a41b485a5039a015c32a8647084e104c0028009007e071451d833b01b21f0c3ce87cf1b5a04ca19dc78f0cb21954323853f0a720c545fe8527099a1a34246415f928201d4000878f185204244c283690b4a07343c186590caa191c19d815f0a7e14e42a1831517fa2f2c8a083c314f6005409a8c3d0fa6001400387a10a4e331445584cd189e0e0424643c38002450432c86550c8e00b45cb848f016a13343618524867701d43c78c29021226141b485a5039a1e0c212842108260b6c17282e1165229ec56681fd067604d461e87d3000a00243d082cb198a22ac13c8c4f047e0e0638286730e55057e4a0807500021e3c6148109130a0da42d280570f1a30ac32a864f084a108485d8013002e00545e58a7b225a19cc1e1823d06762b34040807d02be1ba43758c09086e15d20afc41b0c9e109c0cd878d18560f1c0ec878f185204244c283690b4a073402b878319c61cb436f88a3114a421c66a879b0f3a28ec408882d02be09b4204838117510cee0098421084a005453d83c3047a076400b8bcb225a19cc3c78c2906d216943c68c2b0f060cec8b48b410dda460c18c43c38c8e109c209800b03fa32440e28b29011228ea19dc78d1856193c213842108360f241e183bf13a62d045d4819b22d2057c00581fd147632440448b2880eb1e3c6148109130a0da42d280570f1a30ac210841b01f60cec20083c907860f1c4e98b41159a0634086913100ea0c544a0853f2176004c00b8015179629ec89691690882003c4e2433b81f61e3c6148109130a0da42d280570f1a30ac3c18427067618e42fc85f10bea274c6048315031a043403d807716822b344a086ed05c238548b28a3b210e1cb433990bb002e00545e5912d14f542ee0e6813501b21f3c45387c2a10f073445288ab0f3a1e843e1882d0fa6035420481af0261385632a800d000a002c8a9917d199d0cee3c78c29021226141b485a50f060cec00680050016333c3398e150e561cb438286e9189e300a70ac0fb0f1e30a4084898506d216940e680570f1a30ac32a8647084e104c45188ab0f361e843eb87d30e4e04c44e9818d038228ec6d6c1230b0e3052675cc09021a2d02667c6590caa1094210824109222c12627c6550c8e1084209858d06aa30d660a812501f90cee08489850caa191c2138413038a28ec19d8c4f024630d460a4c4f81f61e3c6148109130a0da42d281cd00ae1e3461587830c9e191c67f813118061f34374879b0fae22e4393875913a61cec0c685df19d629ae2e18c1e8677191c2098427038a28ec07d878f185204244c283690b4a07343c68c2b0f060cec2668c4f182a048c64a813118061f343e786e90f361e74535882d13a6063403d807719d62b344a081a905c21022627c6470caa04244c28413084e071451d8c358b0e301632c8427084a1154004845317fa03ac5e58941002e022c61d433b8c8e104c21381c51476000408489850676300c0918c15095211542ad4c0381f61e3c6148109130a0da42d281cd00ae1e346158d0d02621bac37687cd18122d043cd8bff821a1f5c39389d2978334d465c81a31a192e5e32c8425084e03ac4a086550c8e14e42a1853f17fa2f2c18a8527099a123a5b3c78d18561e3c61486eb0dda30240858b408ff70a9c6b84109884a108420d84132242015c3c68c2b0f1e30a432a84270842050407d8109000600a40158b430046001453d86930b8a28ec4a083671862341c65782e5035e068c87c8d2f031a274a0edc5dd0e761d62084c427084219540a080fb0f1a30ac3c78c290c8e104c02081c51476076c4e98109236e01c40378c09062a1ab456686eb04331a7470a41db8392010c02080450026015c3c68c2b0f1e30a43c184250836104c2fc83c90e4e1f5c3cd87fb1056)) (q (ReplayFast.packedGroup 6 0xc5402d853f031212f40a39085092a32342ef8a6a84331964212842700d203b44a080750f3622e43c68c2b0bf21e3c61487830c9e1a34632805900b62b3444581e509da2d0434a88e080eb1e3461583c9039601a43c78c290f06196432a864f084e10943e688a300ea2d0410c89850b4a0da40998131002603ec08080ed1812250400a801714f62f2c1f381d903ca2b3402c835909260e342ba435985c210ac21b83150a7e0d621f3c783084a108420d833704860e3637486730e59086603a8b4111461e3c6148655084e1084209814116ce042c6868c09064a167410c835d1055086621384210caa05045b384130f1e30a43c187290e0a0d4c2fa80fc80eb1f343c68c2b0f1e30a43768075130a08642ce85a118122f2c0348655084e1094210841b082605048908d0d0f2e15a40158b31000508663c78c2906c61e3461586ed0f06228c39487050f9a01d44c2821923090b6e60a870f01f908663c68c2b0f1e30a4376830900d210842098d0d0e061e5c2b48b310bea000c07e86df17ae0d3a084c6590caa124c21b811680eb0d8c0e585a501fe04c2034c78d18561e3c6148057021226140e685a506d201a45a082db071a193c213841b00ea0f9c0cd407580ea08621f3c07522e50b6e3c68c2b0f1e30a40348b410dda0f9c51d8075021226141b485a500ae1e0c2108413024203f416d83530e0a1ca4451879b0fae20844e991730f5d20860e685f901fe1c9a3d7c0750c9e109c20d819b0433000c3c68c2b0f1e30a40348b410dda01bc0388acd0d5a0c543cb821885b704244c283e71476048c60a86550c8e1b8c2c4406985b61b7c03443e982962ea2034c07500d2000c1f38a3b0082010c5e0406980d21e34615878f1852195432786eb0ade3022035cce519c501a603582db00ea1e3c6148109130a0da42d281cd00ae1e3461580fb06460ff4001804107d204d43e687cf0f361e743eb87c30e4e274c037806900e22b344a0831505c214fc06c43e98cb2109c21284210026090c0758a7b002a2502035c06b0f1e30a4084898506d2108420d867323220fa419b80fb10421ebc60448218f1a30ac3c78c290f0623123ffc5db183d1ebe3c7806b0d162e1c3d7847907d21954327856a8f5f1964212842700ea01ac8c883e9000601040758941008e108420d833707fa03ec1f38a3b0f1e30a408489850b4a073402b878d18561e0c3238b970a4e2ff430f808b0c7e32e443a86eb0f362ffc60443e98dbe0b6e3c782db0d1a0b6c1f38a3b021226143c78c290842106c3d78335066607ac1f4897e8f5f01d403582db0412108420988208eab1f4431ac8930ffd17c60e68b3887d301ac03a820907ce28ec0848985051a0fa4091871918290ff63c68c2b0bf217c44e9810d18110fa63c68c2b1a1a300c3aa8d0885b710843d7911b159a01ac20d8333044646440ec863507ce28ec08489850f1a30ac1f48a57181217c460183fd05b5295e3c68c2b159a0f1c07d8075021226140e68057021a000c4e98be100da17e40c5843712821f5c5e582e111762cf24bfc42108260d4c07e81211a1a341c38f8d0e905703f4410c6db06a51ebe1f38a3b0212261421084130db60d4c07e81210be918d61f38a3b02122614210841b06620cd40ec81e5159a0ff407e81210db617d63c78c290caa191c687858914ad0ff63c68c2b078e0f9c51d806b00ea1e3c6148109130a0da40e680570f06106c20981fb16520fac16b840910561e6c408826d048a091c5d4917307590fa63c68c2b159a0f1c1f38a3b00d601d43c78c29021226141b481cd00ae1e0c32c865509262f2c0b4845907d207ec59483eb05ae1024415879b102209bc18b8315166e000a1f4c78d18560f1c1f38a3b00d601d43c78c29021226141b485a5039a1e0c07e820b02420fa41fe894105c2005c2048133105a13f645387ce87fb19642138425015203aa1f3c0750372000a1c6c9d30bf203fc3938b4f02610cee41684088373109c0208c7480d701d4001878d084e109420980450082010c0dc82cb22ca2ca451d8089128201b403583150d5a0c5c6c780d11ad90b6e09080fc83731e34615864f0c8e106c20980450082010c02390850766177c6608ba90e82307a068c4250826021c15082cb165101d60848985000203440dc800d001602840518b2917fa1b1c03a8cfb19e2342c84684f519fe097403c84a880eb034408489850372027c51d80a317fa187c0508b2907d60034002800b199e19cc04380750f1e30a41b485a5039a015c3c68c2b0f06193c21384210836104c62781210e0a03f4395834f1142228c3d2879b0fc21f5c0db81470336274c2fc814b0e4e2ea407f82ff168106e63c78c2906d216943c186590c8e109c2128421082603ac0048007004e00940e285c50d2628ec6838caf1ad6313c09081af03461c1407e8d2f0e560d3c45087a5104206e41658d8b05422ca20dcc2f70f1a30ac12283a717520efc1c640d18f1e0cec068802d0d1603440038425082600144a08013067600b45e58543084208fc0dc82cb1652002432c913f02be13f44bf41b983b204244c281cd00ae1e34615824504f22b341e382e104da036440888bb0f81057e32c913f0d8d034619d89410212261432c842508420f0c0688bcb0a86057c8be824102d207f489f84fc82bf00043c7800b0d1606ca068c33b02be) (q (ReplayFast.packedGroup 6 0x26143c78c290b4a0da43c1872d0cc21ca225ecd29096e31a218cc1cb0be909b60ed80d10f1a30ac1e485f9039601a43c78c290f06196432a864f084e1094210841b02822d9c08580fb1682061c3ec87dd0f3a1e8440f88c106321d740ec8695053609b21f4c0d10c9e191c213841307d2051c0e08a3b029a1ffa1f4c78f185216743c68c2b0dd603441e485f9039601a43c186590caa193c21384210f4a26140a080fb030e1f643ee879d0f42218c460855f0eba10ac27283150f2e12ec64440d18f1a30ac1e485f90f1e30a432a8427084203440a383e9002612f460487a5130a13040a047a58b3a072c1b481010beb04d45a7818689831e3c61484bd181216743c68c2b0dd60fa40688051028e0f242fc81cb02ee1e0c07d8187000604443eb802900561e6c53d85c511460d9c39644bd87d20344028814700ea1e3461583c90bf2072c03487830cb2195432784bd0ada15ac07d86e90f2e061c27687dd0d2a1e84460875c897b195432384270842104c0018005001207142c38a3b182a048c4c2814116ce12f21f4c4c118a603440a3878f18521094209841b084201d4890898506d2169432c842700d203b44a083e9183e175c028878d18560f242fc81cb0f061954323812f002a061c53d87d70f36228c8dc86730e5a1cac37486ed0e0a2d043738589060230d2260c4250826106c2109121130a1964213806901da25045e5801718a510b614886a687d316f4068805102ee191c2138413095a05bc0e280b30005058634a816081a3125403a80690f1a191c21384210826070451d80d1183e053430a8c6907d2261409080fd085a03fc5a084c11a6e1d3c17f914e89831e34615841b08261cec3a08ba905fe0ec2216c78f18520da42d2878d18560f242fc81cb00d21e0c32c8427084a061c3eb879b0f9a21d409a863f0026033c8e143e98826191c21381c1147618540a6878d18560f242fc81cb0caa108420d814101f62d9c0c38d350faa1e9443485c90e761d045d486df076103463c68c2b079217e40e58655084e10840ed83e9130a050407d8b67030e34d43ee87a1118203421f4c0750826191c21381c1023628ea10cc41b084a0a443c683150d5a0c5c8c441db81ea01d2068c3c90bf21e0c32786470dd2076a03ac78d18560f242fc81cb0f1e30a43c186550c9e108420d80750f361f5c45c80d104321a54470875d0eb62d0437486eb066e302407d818707d243042b543e9828e1cec32786470bbe46b460f421980d23194684806908361094068829b159a09ac67740d18f1a0864352878d18561e3c61483c900ea1e6c45c85f90f06086434a875d0dd630243ad873b0dd223845a080d10fae072c32a864f0836104c21b8575218a03ec19183af030e2ea41c58cf48433034403a879b10c21e3461585f900d21e3c61486590caa193c2138421043213b4215843718121bac2ce855f01f604040a0898484330864068831500d231941f3c0690cb2109c212841b00b6017c4a08acd01d2009c0d9d181052d034603a879b11721e3461583c90bf201a43c78c290f0619643278bcb01a23024375875d0d2a10fc2768315085a0c5c6df870303ca06ca170c6950cb2193c212841b009e014414b826d89d20c5c18a40d187ce03ec0d980d1168203fc8c2898483671e3c61485c50d26341a068c3e701f608640ec80750f3622e4408878d18560f242fc80690f0607941118239159a034400281b30dd21d7418b888b07d2000a0d9c6550c9e15d421e83e9036503463c68c2b079201a432c8427084a03a44a0805905c231bc1368c61048a03421f4c78d00d21964327804d0d4e13a21f3c21903b201d43cd881d0fae1e3461583c90bf2072c034878f1852196421384250836104c3938187028e0c645a08359128203a400283e7044608e466283230366012c04c83ad07d228ea1f3c78f007a1714349810b19b90e36026800286b3031402c835915990c66376836306310d660f2919d007d086603a879b0fae1e3461585f9039601a43c78c290cb2109c21280ed12820d6460485f50dd21bb45a0838d0e4e016456681e504322f2c582810b07cd08660348659084a109c07689410f1a30ac2fc81cb00ea1e6c3eb85f50dd21e3c61486ed16820e34393805b11160d646048655043244421c6c35918121964212842700d203b44a0885b0fae1e3461585f90caa193c21080fb071a05142ba8985085610dc18a805b0a7e1ebc26045f580ea1e6c1ac8c090cb21094213806901da250445c87d70f1a30ac1e485f90f061954210875d0d2a17d407d8145130a03fc5a0838d0432124c21b831500b61ebe18b8c3903ca005453d438d884e108432a80fb028a261407f8b410cb2109403480ed12822f2c582838d03ca016456645f58cb21094213806901da25043c68c2b0bf2072c327872700b6222c276843717960f9c25ec5691bfd0f9e32c8425084e01a407689410caa10840a28c3d002e26121acc659084a109c03480ed128222e443087d70f1a30ac1e485f903961e3c61487830c9e1bac2ce875d0d2a0d64393855f00b610ac276888a86b31954213842101f604041ac438d8cb21094213806901da25043c68c2b079217e40e586550842062c61c80fb002e0d660a2898484331964212842700d203b44a080750f36216c3eb878d18560f242fc81cb0c9e191c10c842b086e) (ReplayFast.packedGroup 6 0x1a436586b91a6238646f285c317ed0d6632c864f09ca1e5c08c81e514090466212841b023107ce068878d0cb21954212841b0826015414b829121821a9425086c105a207cc8c88459040e088c24941f381a2193c20d8427033a104c21286df075a01543c682970d4a128c3a784a10d820b441e18be501fa0d640f98d5b1ae20a9c64f43598836109414886df01a2104c1d6829700aa1e3435284a30e9e128436082d10c9e109c0ce83c3095e4304131878f06b21c0c50281ed0aa6043c22c8035025a117c1f343598cb2109421380e922460d6448043c3878626b21f3c979085e20dc41c87910f2620143d483e721c6008462d43e79aee345c6ad8381871609321acc4250826106c14b80d100aa1e3435284a10d820b4425182910dbe0eb43a7832f22460d641038be486b303f403482e90a8a073c327841b084e0674212842108260b44101835907020f0c1f38d1702f233321f3c78d03e6438c53b8a7f14ba0f7e3a08e2087871e345978b23231a2bc21dfc1531a6d0e066308c6f18e6323463482a107162bc2068c6590c9e109c212841b05c20144024804f01d201d40cf80d1062a45ac16d435980d21e3c3c689d513ae26ec4cd89c7135a0d741df83df0d061ae487a42db884a106c642829704db076c475805f1225076e02d805d134903462138051009e1964212804901d20b840a386550c8e03448a686db02c3162422d40d39ad6383c19f8da681a3193c32c84e909ca106c2138075033e1ba43c7878d0caa191c21084130e06461c21f912308f611e436e86df028a17641d780d101a630b4605894314fa261c2fc83c90b3e040400a83650631034e21384210caa0514034878d0f06076c2d2836901a625140b0890083b701a43c687831302258c4c4859d06ce058634191a281a701a43c683ff14ee29bc53f8a5d0e82040467340d180d21e3c4ea899b11d60ffc4a940758f1e1e3432c864f084a106c3cb84e909ca15a43819187065e0a42034c6590c9e109c212841b00d201d44e9819f033a03440b091b70f2e034c004800300922cc4074847b0071034e20d80690c9e109c03a89d3033e05843cb819d0f1a30ac32c81db00060b840288b3109d215a40698c0883b71e3c614841b00d2193c213807513a6067c07d81db02c246dc4c281cd01a2004c3c185a514c61c1432a86470842104c00383550b1a0b6a0b0c1db1bfd03460ed806901a209b464440d181a201a403a89d30836193c213819f0f1a30ac3c78659236e0d64381856909da2cc40b0838100050d6603a89d3083601a43278427033e46dc068819d0cb21094086832f06b20e040018def009e13a414891868703261432c8425084e01a40768941078629ec582801507010d6620d80690c9e109c03a89d3033e043460483fd0f1e30a48db898506d2169406881db01f61e3461587830cb219540b084ed0856157c21f886109221e6c33988a30e5909b632c8425084e01a4076894103b631740638cb90cb21094213806901da25040ed8c5d0c9e106c03a89d3033a01248da8985002a29ec068819f0842000c0058e150aba08f4191811481a31964212842700d203b44a081db0c9e106c03a89d3033e1954210879718ba034453d80151675076e20d80690c9e109c03a89d3033e1e34615878f18521bac3768cea8367012485240d18cb21094213806901da2504068878d18561e3c61481db16821bb432780690836109c03a89d3033e1e5c6ff40d1862a01a43c68acd0d5a0c5c863407580d21e34615878f1852196421384250842106c2098075036603b48908941130a034418a805b187204bc00a8c6314f61e5c64486ed1682076c0eec6ad062e32120edc4250836079408cd16b053503463c78c29084a104c20d8421036644844c283690b4a1964213806901da2504068878d18560f242fc81dd02321bac3768c091682076c8a68bcb160a005c61c831900b203ec25f8acc8233077432c806901a2193c27486950f1e30a421284130836108403a81b3224226141b485a5084e03b44a081770f1a30ac3c18c5d234632240978017002a19cc02c8ce3179629ec566914d080604620eec65900d2034432784e90d2a1e3c61484250826106c2108075036644844c283690b4a109c07689410f1a30ac1e485f903961e0c32a86470dd21d7445c879b10ea228c39487050b1230542bd8c8118a6033c31f41b381a201d43c68c2b079217e4034878f18521e0c32c86550c9e191c210841300260fa460481db04da26142d2836906320d6437481b3111645342748bcb0d2a07743ae88b90f36228c39487050b120d5460a80070afa116c6e641b383961e3461585f90792076c260818900d2196421384250836016c02f8941159a03a4002880903650d660e5878d185617e41e4801307d230240ed84c1031209b44c2878f185216941b4831901f61954327857506b20c541f3843c86b31e3461585f90792004c1f48c0903b609b44c2878f185216941b4831901f6195432780ff1682108420d83350aea0cdc0e584c10312034403a80690cb2109c212843709d22f2c1ac869503ba250417f80e917520014001803d0092012c04d81e51a362ca41238acc8983004c1f48c0904da26143c68c2b0bf20f240ed878f185216941b4831901f6195432784c10dd215ba1f3d16b07cd13063eb879b1146004c1f48c0904da))))) (q (q (q (ReplayFast.packedGroup 6 0x6140df826f0f1a196432a860f09222f3c0b4861f8ad210fa307c185037e09bc3c68ad10f2e03ec034878f0f0619543278647084a10844e2842b0ad230348c390e50dba1b6c3468585047a30646fb81db184a30bc6a4912b04ce1b346c48503a11637ea0edc5d90946000a0dfc6df0db6191c32a81bf0b0a1e34210841303b506fe3c684270c8e104c0df41858f1a109c32384130dbe061436d81bf0f1a19543238421082616140edc72706a628fc5ba8b4303b50fee5ba83e78e360462171c11916e906fe00687270f3906160c286df0f2e196432781bf0ad21394001878d084e193c323841b0826014c02684a300a20eb40e1819d175e1d3c1f389d6837f06143c7878d084e19643278647084a106c2098703065e0a440018053009e012c12a82530bb6067407481c301a22cbc4a28a3f0112325a0c2c79700e6000c3cb81bf0f1a01e44a2807b13ae015c07d82e3092a01a42a281cf0f1a1e3c61686550c8e2f5c5a18a3f07f6300424f8c250bda05340c287df106a21fc3078c1908aa161a1fdc0690a8a0ba40e7878d084a104c1fd808b0c3e052c06a8baf0f7e231c42f85030d5e1ae4597825105990b8e08786fb022106fe034878d0f2e01e44a2854505d201ec4eb807300ae03ec213864708261e4c0df814700060b8c3c8879b18020fec3cec1c5147d1e6e3c786590c8e149c228868a8f23109c32a8421000a00340a189c50ad204421fdc1cf0116187c06a87bf0f8a231c44987e10fb606dc1fd818285c71e343c78c2d00d2109c32c8647084a108420982e3097e001c002823f0a4e071453f8c01147e1a0c0458cae837f1e440df47938f1e1e3432c864f051a0cbc27185690e051e463c68793184a03ec2138647082619cc3c881c1147d1e4e32786470dba177a3c8c0690a8a0ba40e7878d0f06196432385ed029a061469487dd0fae21f445d88950f821b5c06a86af09f6021c2958c00837f000c3c6878f185a01a421386590c8e1094210841305c612fc0038005047e149c53f8c010d0632bc0df875d811628fa25fc0690f1a196432a84250842090c2488a7f078f24c45e742e38f1a1e3c6168069084e19542128421001e002411f814314fe0ffc4c4426f8f2e01d402b917300060114023807100da09bc171435984ce352a171c78d0836104c36f83ad175e1b7404e426f8dd201a43c78783084a108425f89d5134a23ac17183c70d32073c2a28359117222fc3cd879f0f82223440980d9235e09bc00986730d060764121899a897f1e5c07d86e900d21e3c3c186590c9e072c2fc83c9031612fc3ec86950d321e742718acf10c610ac2b4912715851c9e3c6878f185a19543238421082616241a98c1901fa1c3c0958d0e897f17e439384bf0eb907763c681dd06291d5e034878d0d3201644eb45f588f610f22f5c6590c9e461c27641198f1a118408c8c18897f23041fec87d0fb90f7e034878d0caa191c21384210826162463e814106a61a5c18bc0fd03b7118460c898902330494687407580ea000a068c0d113a226ec0ac899881a30ff4508814d174902ae6418d2f02f2337204ec317013a0e241c58d7a813b365c1c28db080eb1ba43278427084a106c20980d1033a0464026804b00ea027414b86df075a13042af84bf07be0f0c05581db13a226ec4cc8159062d076e20d84130dbe0eb4260855f07ce076a1efc41b08260eb43278427033a01a414e86c707be17d45c986b9190e17ac69945f58c9e106c213819d08260eb41ef829d0d8e01a418b815317ee1ae464385eb82f233821efc29d0d8e01a43c689d7138e27444dd86b907bd12fe20d804b08260eb402684c10abe021c3c680ad015e0f0c25f89d7133227444dd874102b234da2afc78d0e9d130632786470bb512fe20d8413075a1a543c684bf0e9e0f9a25fc1cb0f1a1e0c5d78ba5142217e41e4875d0c2a0fac0a688c3036e0fa63d187ea87cf0ff418bcd1b1a6e0e1c68f41db974a28440a68d2c813b0464068804d009601d4327841b084e067432c918709d20c5416d831707ce027404d89ad00d21b0470986b9138d0466327841b084e03440ce878d0cb2109420980e90232076c02982db0946128436082d1097e1a9c1f444bf8c9e106c213819d00d21e3425f89d70d32269225fc42722ca196421280e900d21e3425f8699128a2cbc6008059011a318225fc06915822a244f78acb0d72053469943e9884a104c1688659084e03a46c78c851966384c1538919135a016454442db8f1a0c54356831705b5076e32c8425084e03a4327841b033a461c27483150f2e0c5c1f38c8503b623aa1f3cd31190a05e466f43598f1a275c3c1864f0c8e1d743ab85eb0e76177c4e841f3a1e61b6208cc0d1084e459432c842501d2193c20d819d00d21e3c323842103e6014c12982550d8614ac1f383e9023213941ac823f098237cc2af84bf13aa1a0c4cd455f80d21e3c4a186831201130623d803a897f193c32385db084e45946f9842f07fa31a464b80c7187d10be034878f175a1a0c52e43fd82a6052c51b43e98cb2193c36f827b09d20c541f486db21790fa6327841b084e0674034878d0d2e12f441f89d702962eba1acc78f0d1a116423c835887cf07cc02986470cb2094c361852b04aa193c20d842701a20674212842108b2081c1ac847b08f2176c12186dd0dbe09ec1e18df3216e) (ReplayFast.packedGroup 6 0x109c32a86470842104c0a181c5131228fc0458c3b196e0054363840114fd0c5e0c280690a6e1e340dc894505d2073c3c78c2d0f06109c3238413002600b40e28a7f147e1a0c04586d701ae22540dfc87d0f8d06e62138659084a42ca0c2c0010f1a01a43c786550c8e109420986af0d722cbc1698bd70402003c4c48b75228a0c5a0bfc78d0f1e30b403487830dd206140dc8673037e46144c481cd06d2169439688a5114e1f0c447817f00ae0fac3cb894505d2151436b80d90d5e005c00a8bcf14fe1e7c60084010f391e7e32c864708a214b23cbc78f084e196421280eb004e009434943eb82fe015c3c6878f185a1ba40c281bf230a26241b481b90ce61e0c2d2872d114a229c44787c3039a01a404383df128a02840518b2f18020b7429b86b90dad0f7e174854501a905fe3c6878f185a1ba40c281bf230a26241b481b90ce61e0c2d2872d114a229c3e181cd00d2109c32a864f0842106c0cf89d707be2514174854507d605fc043800d0016035406b805900b6005c00a8ad117d62f3c53f916922a61c0a0bfc78d037e0f7c4a28185230a26243cb817e8f3b1ae459747978f2e031c648812f19291e5e631812f18c905fe3c681bf07be25141f580690a8a106c0c2864f084e067c4eb878f185a1ba48c2898906d206e433987830b4a1cb4455887d0fa622944538877039a191c2098c3b187230f4099817f0c7e1b3e0e281b1147d0fae03482e90f061e343c78c2d0dd206140df918513120da40dc86730b4a1cb445288a7111e151436b86af0f86073421386590c8e109420980130012001c00280d7038a14b41698a3f1802023c59743df884e196421280ed000a03a20dfc1b90ce60614374878d0f1e30b43c184270c9e106c0df83df0d9e067c4eb879713120da42d2872d114a229c3e1888f07d646c434643eb8396004c33980690f1a1e0c212841b128a00dc1748545235e08e41f580d88f2f06e44ba81be8d9f06e40df83df170e004c339878d0f1e30b40348783084a104c02b86cf131200c401a894514fe073c174854506ce03643e3800310fa01140208801112a0b2c10d86d721c62cba367c057037e004c0dc86730dd21e343c78c2d00d21e0c0e683690b4a1cb445288a70f861b3c8d289448d9f1e3c0df81b907be00cc34643ff82460b8a1f5c0590d2a0a6c56841bf837e19543238b6a837f1e342138421030a19540a289890dbe1b6c3c68421082606fa1efc78f0d1606e218bc58d023109be0368002837309bc20d81850c9e109c0dc819b033d09be3c6878f185a01a4367826f0f1a1e3c6168069005a0f7a137c78d030a46144c4878f185a01a421386590caa109418b8bcf225a124453f800d07fe03ac4a241b9830a1e343c78c2d00d2109c32c8425037246144c483eb062e09bc5e780ed225a1ca64a2872787fe29fa1f5c78d0f1e30b40dc89d700d200241f586cf979e15ee3408df287d7196432a857b091909be3c68185037246144c4800113ae109c32c8655084a09bc18b8bcf09221b3c00680eb00fd0c5e3c68185230a2624137842b0f1e30b41b486e900d21e0c340831719ba0aae0978d0684df1e3421386590caa10942499163179e25140b4800d01d506e63c68185084e196432a8425084209bc0dc8145092626245e7916302d225145ae8074837309bc3c689d703961ba43c78c2d00d21e0c32c86550842104c009872706d216946f986810d062f3c53f848d006601d44a2805705d2151406c87bf0f8e1f14463887d1126205c45587d10e5204cc3828003037228fc091812118322dd483f835503f630040f88b2f01160fac35c82aa8f271e340dc8043008228fc5b98d2e8f2312ec2768bea8e4f1e340c284270caa10843c8426f8f1a0614374878f185a01a43c184270caa1084215826f179e1c9c009831706d21e460a089888e4f01a43c6878f185a1a0421386590caa1094210814518aa262400b894516ba03b2137c78d04de2d144eb81850f1e30b403484270cb21954210857b028a12444c480750d9e2f842018a7f07fe29944a246cf830a1e34393457b8f1a1e3c616857b0bd70d9c1b48a7f006a26222bdc47b00260614374878d0f1e30b403487830caa191c2f589890b4a37cc3418a7f0066251417485450d9e1ca43828585183215ec5f58727886e30340808cda8af7072c2fb805b01b21f243e28835112621fc3e8863f0af604ca367c0690a8a0ba43c6878f185a16940e588a51156229c43e87c30fa6036409a805b02022fac21b8c0c8c1f161c60c45eb8f1a1e3c6168069006a0f7e53f86831be50b8e2c28c1884df1e344eb81850dd21e3c61680690f06109c32a842106120d8c5028703085609bc4c4814500260c5c5e7843722d60b8a18bc5410d02168448e42e3830a281421384210caa05143c6878f0e06275c21b8031006a2fac4a281ed00b627ec04281dc84df1e3c3c683090db61b7c0c28a050e0630b403480ff19ba1a045e7843717d645ac1ef41bf86a60b8a0cdd1730335061630785eb170e1b7c0c281bf04de1e3432a86470842104c36d89750b0a0d4418b45eb8f1a06fc0c287970d9e17ac8b986df04de1e3c61680690cb219542468bcf0d022f52367c60f030a06fc137879701f61e3403487830caa193c323842b0ad230348c3843f0dba1b6c24581db0b0a309460c8df7185e37cc367912a8c1f)) (q (ReplayFast.packedGroup 6 0x1a4327815d13ae0404606857508f21d5c39342198f1a109c2108655028a26240bf878f185a01a400b819b18ba1e7c61e41818f1a109c2108655028a26240ec817f00d2193c20d819f0f22275c08080ff181a2d142ba818100b2016c5688beb03ca10dc53f9197078d0606215878d0f1e30b40348421082630e40cd8015179e29fc21b8c6b03b900b63c68659084a109c01680eb128a1e3c2ab84bf0432060434542198aae1094209878d0cb2109c01680eb128a191c296818505a23004014800304a6013c0e186a7147e022c17141818f1a19642128427005a03ac4a28557097e1e3c3e0868d0ce60604034854505d230b43c186550c8e106c357815f21161b5c0fd829111222dd4568889306ba08644549153181a1674395870522511f063c68659084a109c01680eb128a12fc3c784210f7f08f434645578f1a19642128427005a03ac4a280290caa191c20987bf092246442ab815f05961b046ce85268f7f06043c68659084a109c01680eb128a1e3c6168069179e1a048be8caf18aa031c64147a38f1e19543d0c48f179e1a2c0b4479198c630f40638c90830300a43c684270c8e104c3c88181147d1e46014911d0f1a19642128427005a03ac4a286470a4e30040458ca9194a13d43608cb68ebb1334239c04700fd066e2d2854505d2073c340801701b211cc3e48835109906068b981c282bb109c327841b01f6066a016c0290f1a1e3c6168069084e196432a864f0836004c01686730d021a0c5e78a7f05ce123401a8033131225140e683690b4a15140ae80d921761f1c3e487c501f621f441a8893106221fc3e881330302066c3abc0fb02fe1e34210841b13ae040407f8c0d168a10dc19b81e5010906063c686470826109c0e28a3f01f61e0c327841b18c2067c0d781b113ae10240c0863e82bb1e34034878f185a00b43408bcf0d0629fc0198945006a262432c86550ce6123417380130052109c327841b00ae057411185570d5e18f407d819f13ae016407f8ad103ca2d1231ec05700d215143c6878f185a26242d28369039a05fc3c181350fa621f444a86d50be2275c3ab805b15a22fac0f28437168a045460686ef19c517c6213864f08360674170800282bb015c034878d0f1e30b40168681179e1a0c53f8033128a151401a89890b4a0da40e686590caa19cc24682e7002600a4213864f0c8e106c0dc81350f9e229c3e180d70bd617c400181111bde0674293815d0eba30022f8c0570f1a109c3278425083610dc5f5805b00ba275c568819d22f60a422f5c17f0f1a1e3c6168421083601ac671833719961b8c5a2830b19a906e60bf878d084e193c210841b01f6067c19b89d701fe2d12016c78d0f1e30b40dc85eb03720b9c016848b00ee1e342f88945039e004c31e887d0f8e035c06c87911122224c45487d30f1e30b43c187a314fe00d411c89890b4a04d439680fb07fd1e4602b80690f1a1e0c32c864f0dae1b643d086950f2236ca3d1c20d232d18f63c685f1128a06e4016848b00ee0b9c009878f185a01a43c18801112a1b5c357855703e208bc53f8367043517c6014878d084e196421280e904de17c45328ad08be31e345f5806904c61a6c3568df6878b04042f985f080ef004c0bf878d0f1e30b403484270cb2195432784250c7a18e42a2853d128a2fac0748033006201e403b805714fe262456889d706ce0f142f881010f451ebe66e833706222d12173c0690f1a0b9c1748a7f006625123d0c78d0cb2191c35784ff0a5a30023cfc17f0f1a1954327842b0ab21e822abc6590c8e1094209879e87ff05fc3c6878f185a1954327842108360cdc2ba8317968a1bbc60641b98f1a2f3c009817f084e191c20981c5147e06e44c4917d1c1a32bc68381b10aad06e63c686470826109c0e28a3f039201a45e78541002600a43c78783005a1a4c1178239005e251417480030372035c3e3887d112a0b8c34a91ae85c7326c014878d0006288c5688cb304d6099c6308045194106e63c686590c8e1094209808b01123004597852700a60b2a016c78d0c8e104c21381c5147e00a432c8caf1b9e341c0d18d2f0006014418b402982fe1e343c78c2d00d21e0c21386590caa191c209802d179e150434085a107fe004c00481c5147e06e47068caf1b9e341c0d885571312008c014894514fe0ba40458367180214b435786d71122224c45482e30e55155e0e4878d0f1e30b42d080690d0215040bf87830caa193c3238369024630642c687050e56229445488ab114e224c43e887710921f4c31f8473026a155c21587a381f61e862ba8c0c8f3f14b4169818485c71c142be82e287ff01a43c6878f185a00b45e78681084e196432a8425084203ac4a281431312005c8be8c5487d70b4c59743179bc2149c27b8c00837300b48be41858f1a30040348b2f0d720c5a016c78d0cb2191c0dc8945030a1144293802d07d644fa016c1850f3e1abc22880690f1a06e44a2854505d2073c3c78c2d0f06109c32a86470826004c016802b038a29fc4c48a3f0d060d9c2d286d71122224c45487d10e5604cc38283fe87d706e43c786590caa109421084130922123c34681fd047a0b2c1f587a10f4619c462180c718dd1e8e62580c718f51e8600082790f3b133404043eb994a19c464f43178f1a300459786c7011a32da0c2c78d18020c5c0c281b9128a) (q (ReplayFast.packedGroup 6 0x29fc014800d00ee109c32c86550c9e106c84c800301da0124025819d13ae041c0a2806b1312040407f8c0d025a2d12083c4210646441a055c029001a11ec03b878d084e196432784250836041c05583232132000c0768c83009225140ce89d7021209ba055c029001a000c6d380290f1a106c2098049009602aa083cc550f1a109c32a842119ba0514155898881570eb46978d8b070a2eba03bc0290f1a1e3c6168069084a108420d824314fe1a0c6a580032132012c64182911b160994568402d8f1e430a014ccad005a109c32a8421005201dc24081430155040e022800281571e3432c8425084e00b40148077090203ac4a28479015605fc32a864f0c8e108420d84131312314c2b58015020629fc199823d0dc607142c48a3f023202245ba81fb165d040e055802d005201dc2408479022a05fc3c684270caa193c210841b066e05141ff8575168a26240818ce280ef00a4055802d02fe1e343c78c2d00d2195432784250842106c03b833703022d143418a7f048611ec01a85eb0aea2624081c103181901de01480ab005a1e343c78c2d00d2109c32384250842104c03b868314fe090c0198035128a26240e28a3f0112022c5978c012102113c1fd407781f600a43c684270caa108403b8989020e050a03bc78d0f1e30b42d28076820f00a4055802d0f1a109c32c864f0c8e109420d841308f600c44a281c51a0e28fc0d1808b1a5e30048a08793009e0144170829109ca1ab47034077805a0574009847b00ee041a0aec0ab0f1a1e3c6168069084e1964212842101d6090c39441078f1a1e3c6168369186201a43c18c55026a0b9c3e9887d1156225439586670dad00a6055802d08861e343c78c2d00d22f3c2a086810b420574238884911261f448be8c31030203ec014898906d204d2014c78d00522d1405580690f1e30b45e7868102ba45f40c08c310a821684016844308e2211c45388770f06109c32384130216041c0e28d07181a275c51f81b10be618fa014c15d00d21e343c78c2d179e1a048be80ab186205fc7068d4b0a821684016844308e2212c43e883100521e0c21386590c8e10942098363061e000c0e28d070f2628fc0d780e908120ba44a2418182fe38346a5878d0842106c3d7415d8f1a2f3c21386590caa1094210801301d6251400b8143131104b621b840305b502ae096878d0cb21094213815d01d625140e780ab01f600b422186550c8e10842098143038a262451f8017002a2f3c53f8181089e30040c2808b192a048489b8b7483031e343c78c2d0b4a0da40bf842108263064091861b1a1a04c43e588c710ca15fc382871f08c2341c5ba919106a904b60ae878d0f1e30b421386550842050c4c485a506d201a43c68659084a109c0ae80eb128a151417481cf015603ec014878f185a104c096813521761f4c43e8895030219cc340868322c62f3c53f863d0d5e1b2c62b8219218a0b4210cc6af0f1a1964212842701d625143238185218214aa0c0c0690f1a1964212842702ba03ac4a2854505d200b4014878318aa1b648be847905c5057605580fb03b21e343c78c2d00d2004c0ae82e7030200cc0188a7f13121a0c1b38253039a16943aa813483030574016847b00ee0b9c00980ab01f600a40bf878d0f1e30b40348783084a104c4a281cf03021a0c53f8035044626241ae8d7306d2169409a90bb19721f4c171887d112a086436a435d8f1a05743c78c2d00d206043418a7f006a26241118945039e00b423d807705ce004c05580fb00521e0c21284130e461c8409a90bb0fa61f3c43e88a7112a1f0c06b82e30daa1abc1698b2f05520a9c6b690c51ab50b8e02b878d0cb2193c34a85f109da275c137c05b17d506063c68945039e0574016847b00ee0b9c00980ab01f607643c78c2d00d21e0c0c086af0dae224444b8893106a1f44401825314fe00d44c483692389094e1b3821c830300b40ae8481195e00a43c684270c8e109420981810446081c16881c51a0e28fc0d1917b1a5d06067058caf0f1a109420981811ad50576009802d088600a43c6878f185a01a43c1842508262f3c2a086810b4211c4425887d112a45f4657815d128a00ec17482230dae35ac10cc6af03030aa41f5415d884e196421280e922fa01a43c6878f185a2f3c340802900061e4c68340ab83b200b4014817f0f1a1e3c6168069084e196421280ab128a03ac074815d179e1a04202818104de10f20aec17f0f1a1e3c616806908f61204019818114fe1a0c70640ab805a05fc3c6878f185a01a421386550c9e106c0ae8219033e275c055847b090215d40c08c0d1c1a338c64481050d0601645a28a7f03ca2b42055c78d0836193c213815d0432067c4eb801300d21514062802d088600a43c78c2d0f062f3c01d86810b4208e405584711096000c43e82e1112a46ba10cc01300d2151417481cf005a110c3c6878f185a015c06c87c90f8a20d4449887f109a1f4410c8bcf0d0216842384219802600b40bf878d0f1e30b40348783084e19543278647082611ec2408575181a167466d8181197238346df86830aaa29fc31f803513120da436781328303336c3cf8db682bb06040ae8cda80d705fc671878d0f1e30b432a864f0842106c03586e3066a2d14377856f181905763c6805704322f3c21384210caa05144c480c5005a00a40bf878f185a) (ReplayFast.packedGroup 6 0x37a42be84f70f9515f62be8dd48c1f1e3c36790d30c1d1f8627b8de88fbb1b3c5e2868314c11f5e8d68d2c8fa71e3c0348c230d0629da3c9c793198115762ae855b0f1a03f42ae873f16d11f3e3c68069183a1cfc5cf47cd84a21a9a3e5c78d17e22fcc39e8bec8b831e342e0855b173a1cf45cd47c98ee61d1a3e3c5c3093917063c685c117311e7e3c7879e8f231e446d847c59c3e15f62be8d0a8f5f37343d78e008f872d5c3858bee8f831e3c609870b16c51ebe2be8d028bd717ac678893706823572367ca7121a62f0a2e2c78f00d21714367868517991e8e3408afa8eaf1e3c3ab47a18d061a1457c479f964a292c3438af68f27104c2108351196e327c65e8ca30ee635423c8c33d1a211d5e58e8a490d062c6a3aac363171a1adc5c94729901e1d1c41388b68e4f1e3c5758af115de2bb456d870b0d6a387a391c34319f51c863c7872121aa2d2c3418b4c8bd717ac49b47218f1e294c52a868114a11c3e3c68b0f161a1cfc39e90da8db333ec07b8d9a8daf299c534868114bd1b3e3c785c514f91afe68580f71b5518f66ed86550c8e1634688857d06822d5a155c78f055618f4385870915c518f63c782ab01fa1c3c58f461b84c61a9a069c42108260d4406980fc8c1f1a0453945f19ad217ae19f8da48b83303c39f8c108abb1e3407e8b470e7a2d222adc7430e8200a22abc4bf17ee1cfc5fa45559c2613d46e844c18ee611b225fc78d17162e4c39e8b90897b1e3418a8b850e7a2e02236c02916461d045784461829a2aa21ffca870d6a2a121fdc6b516410fae63782691ad90f9e5608659092a193c2748ab5157a2a1435b8402848f1cf45564125892a193c20d8427033a049432c84e90f1a191c20983b30bbe0ffc12383eb07ce24944da8b8313662e121f3c49507ce170c1df43eb8f1a0faa123c3ff0cb2125432784e90f1a091c2308b030e7e0fea1ffc4950c9e191c2ef878d07fe0f9c1df85c3078d0ffe24a864f0c8e177c32c84e907fe0fea230c49507ce0e2c1df4405990e09a47094403990e12dc70943ff954e1d0c55b43fb892a193c32385df0cb213a46468d371c32424c1348aa702b227921f5cb9f136e2e8c4d9892887cf12f469843c795521cfc56443bf991a12dc70c435d86ba0d8e35f86b900d10d761e186b515da26ac3a183be866f245c499808f11e90c5e5ef8bdb0d322ada186c3150f1a2f4435a8ab50d322f4a173c4df0d490b8e5798bbd0d6e2ee2170c1cb02020d9409a42db85e603a2155cae7215e2c72137c5472291094e2a685fd0cb908663c586d683bb07540e241b98aa203a20d8c78d06ee1bfc39a419f83a6067a0d7c25122a90616214831b052106061e4875a82ff190432284e882bb16a431485490cb9050e0e583bd02a6061a096c1b50b8e36bc3f541198d461102084c599024604c2083c1cf00b617dc0c540ab86d2169431f8c17026101ae2d68140805300a40358005230202aa035c0290156012c001806b225d02ae03580290f1e1e3432c86550156001400687a0815702ac84c80288157193c32c806b020e1394014804d213602aa083c029015600143c684270c9e109420d8beb22d60a5c56881dd00be275c8b7819c81571e342138659084a106c07689450156041c3528296820f1e345f58ad100ba0772055c659084a109c076806b00521e3432a864f0836104c27284ed009a02ac0068515017a1b0416684590926464421640ab8f1a19643d1806b8052021c3c680690f1e1e0c21386590caa193c2128421083601ac339802d01560104024804b009a06744eb81cb021203b44a282e90a8a049434a91af112a21f43e380d707be016c5f58119020e05144c4801702022f3c8a98c0c82331e3432780290156012420d8427008206744eb8659084a1e3c035804b009a0424076894500d2072c04387830ce6049434a91af112a21f43e383df00b22b4402d8beb005a195408c868d22a6448c08b41258cb2193c212841b052e13a416d4119a2fa01aa084c48b0d15041e01480ab0082318c0bf8ce30f1a193c024841b084e06744eb804b00d600b43c78c2d0cb21954212842101da051461e89451312005400b805b00b229fc5e78beb15a2454c8918316815700a40bf878d084e1954210841b0006001400581431312042408383350aba02ac5a2830d19ee04bc6234107884200a40058413020d042621080290016104c07d80ab020f44f43c68427084200a432a800502862624035802d0f1e2dd42ad83e681571e3421384210052195400281431312002c035802d0ce61e3c616864708260d3c5ba80ab024a183a055c5a506d207343c1813119ee33c43e9833f10fa22ac395406b9be602ac035878d0f1e30b403486590caa1a043418bcf14fe463c24840ab80d600a4043878d0f1e30b403484270cb21954327841b00820124025819d13ae072c6f986810d062f3c53f84910066004c1738035128a26242a283690b4a035c3e288930fa204d408080ff037230345a2843703ca0b6a035c42b00521e343c78c2d00d21e0c213864f0c8e106c221800d00d62f3c2a086810b4211b46188847114e21dc84c8003190601240268d2f033a37844eb817d0c7e17042ed8c2480ef0aec130406b805200343c6841b082601ac0018049009601341d68baf013a13042af406b88f61084212878d0f1e30b403480ab0d06)))) (q (q (ReplayFast.packedGroup 6 0x275a523c43100ca28fe3da884094770f8485c909f1102078c0ef84310d3e0eec1af82d90a8243d2513c7990495288e1b48828942f11d422c4a0b88f21162501c20f03bd27fe153824a93f719b43338fb093df027c0e248238fd2208a4ebc47908b5275621f843d0b4e180c32e49d3896610c44ac883a93a3425412549c78542092a4e2c49909de116422f86d8937f124c3228588936b0e6c4da49bb8a9e03aa4dac3a5085126ce19581ee935b0ad44d5c21f040d269626e844093370fdc0e24999896e26260638064917722ec22c4987842e077a4c2c20d03bd260613384b712b21fc40f1497f80ca25e63d9880c92eb0b241034963896624944ac84ef1076116422f843092b3425442989558496126414e883292a70f6c3b849458b4e16224a1c20b04120a7410689389283117c27784589273092c49bd0c903bd24063fa880d120124c61ba8428925f12cc493d0a10931249613389218966247648b8498923320ec43f86a0922f213c42c90b912271e64480c1df049623ae106829d040d23861e68296918f21ec46648bb89de1262457c043031a05ca456c47b001200e2453c4b70931227e0c6811691372ba443b4125848a04920edc5fd03b50d762de835c825b0724096418587a6061244cc1cb226502ae0e680aa91130db489b43c58b3e0f123d2c5f30f4921f64aa8958903f109c40f42e18b3e0b823e0c7c100d104260e6810883031e1c0c042f9884e0be2438c78b137d21b61b99116906b1e3c892472d8f121cb2395c7890e551c963c487248313072c0c441878396061a0c1c1cb0305062e0e5818a8efb1e143be477f8f0a1dfa06cc1cf01b103560e780d48da31e2c3684135839a04d2098c1cd026104ce0e681328eb31e1c3ac475b8f0e1d6a36ac78b0da9209641a88248fbf20d43ef482790fa21b23f4c87d0fd1206e413881a8f6b209c3da47ad904e1eb23d9c8710f65219e4538866908f229c423486b917621aa434c8c710d1220e444889a90ff227c44147b1913e1ec23d4c8af0f5121e645688988c7f21fc31f487790f218fa43ac8770c7d21ce43a863e906321cc31f440990621022417c82f081106d60e481b4836f07240db40d7839e035a0eec62b03b909be312826e85b7075c16d41b983ae06e2035c1d500d506be1e681ae87bf073c1ef41438bda050a462c78b235d22e62d79152911f0dcc8b4488b86e6446a431c36317f503b60eb80ec81cf075c07340e583ae0392075c1d701d503a60eb80e8833b074c0ce41c583a207120e0c1d1038105160ea8144827f075409f414183aa05023b8c78d0ee11ce63c787388e6f1e3c39b47358f1e1cd20e1c1d103851dbe3c6876e8edb1e343b6476b8f1a1daa3b4c78d0ed12186022888a90bf0f64898484b80a612b241bc4271b0120b610d8409105a1ff645387fc906713bc3624829881218fc89c88328f5f10241c790fd105114be2048835106514a6290800d08b90b5629786450a510b3e167840f05a91b6625984308c7b2e1c4e245c18c8e19642968e1f196e1e843e145858f860d8c155457d85fe043a213c4270dca1b64334884a884f373444784268aaf42648d84427906e19643238421082622e4296885f084e0d4c2ab8e211b6238a466084ff0c79155e41b86bf0f5e155a213c86110be46443238659106e22e429684270c9e109420d84130afa014c25484ad0bba0e9c12f8585053601ec0e2816c8b0b1e3c32c865509961a2c5c3848e8afb20dc2be85c11c0915f632786470bb219542c28e1f0afa32da42fc83710be1afc4318e0490bf22e441b8413084a0b4c32386590a5a193c4628053095a217c13048c59c0a170442548b980962dbc45c4863882610841a885eb10c603f245cc669106e22de3388d70916b1b8c36c486190c220dc459cdd5114b197c6e7489780960aec00580c280ef012c03b4893809e22461d3826090c32184447c6e3102f420c6d247c3902e1e3c3e148618cd22182446c74710af22d442b488b8502097a430c83710c2382a432ca0b1712022c4934861906e198470f45578caa191c2c288370cb22184296855710c71dcc70045578aae2fca430c42108260d4c3e5c2bb0016082a2e0c6550c8e161441b86590a4a1ebc32786470e7617643e585c109ea0e9c6f687d70ee6304242fc3a70bb9216e15d800b060a082a426c0f51a6d212e41b8dfa8aaf13fc65644bf897e156c3c68556909312bc24c483f8b0a1ebc2e04837a11620dc371878f0caa191c2108413069e20aa41bd08b106e358c3368d74906f19c43378dd89057161c38d47bd90e21ef2404c8090b891e463c88d76904327fc045891e903f36046c584631afd207651380891271205e3c78817215a03f240bc7090e222d6a409ca030116248236bca17011624ba342c6d70d0a1a1c3418bb88d0b1e3c5fc868517752026404860e90231bac58c480f911222ca404c7110e41200e3c78d6b1aea203c4048802901f1e3c5238b0b0d062c22404c78f0e121ad4592480380d22cb43418a4e8fd7002400147c38f862fca3cfc78f0f3d1b5e3c786d68fc3106c209908507651e863f587e11ba91e7e3cf87a1149a1a0452247fb8f1a2c2434c8b0c8fbb1f7415082a91b211f763fd8d5a8c1f1e3c30787dc8fff099c12647eb89f613fc6e247238e46358a367c91f011227fa2bec6470cb2021c2968e211baa) (q (ReplayFast.packedGroup 6 0x1b742158b690d4e0b9c21284210836104c3c9829100a6000c004800f06aa17ac5ac80fc940b108420d833114092d6632c8655084a10845f2823d232e124c3908b588f271e3435284d30db61b7c36e842b16d20b9c36190c5170619cc5c485eb0f252e2632c8655001e2d5c2498459170b12840014b8397061e4c007919100ea2d6670887731c1d1e4e5f280fd0f261ac4572479381fa1f745ac85150f252e0e19c8b310bd51c9e3aa872696eb003c11e4b698d8637ea5a4c6550c8e1622452c647082602f4060804903810b9e3618b491baa22dc21388a50f1a109420d919105ce10b25a4c8a51692196436186470a4a109c212841b16d22dd48c8829107fe19a441b8d4104ca31ea5bac6690cd6358a5b9c4fb09ea32925b7c6711ab12dae15382a3193d1c3e41b82f90e1e376a5b4c66b05ce19a46b142e7914a1e34173863c96cf002c84c4b6384c6092a5aec6631ba92d6e57488ca96af088c5a34b4f8dc60eba5a6c61b04952a2627286a487ff2b041ff8a8895830d8c55e86b715812d2e02384d309512d265a288a58d8622925a3c007040d2bde3cf83630d090b8e171836315ee1ad457d48a5914a37543318e0a914b19a44524b45a182109c3c7878d0cb21954212841b0d161a9c352868d091e134c11c8290968722dc6ea4b418ce2373a59ecc5b1c16084c6b84b3b967631541088c429677083c10b8d6a96730c5439e849a966f0f6414b4b31801e082a597c03506f20512594c5af0b4e115a592c66707752c7617780ec95a313d424c4acd9a0e341421440c383760b140614a618f6a2162419c0f51e2514160c7817088d3070406143bb877620cc234866120c2141453049d587a60bac2144505844a2b346fd8df9048a19b481a89d50a0a40824eacacf044a08241fa89d503d60bac1684a77844607aa234c66f106611a45688a769617396c2ac8e8e95a30eec585822514ca3e84259850514e209a4372824f1f260e145688f3296170eec58e8a5323222b3c10482c70dba2c2a58eca651f422b342824a7788d220cc3368661206240742598a71049609a47448003008620b2424c269049514162598a71049511a62348833077619b4282822514ee2992282c1eb04c6092c40690a9109237246e68b1d1f5911a61dd846904c609a40f5850503dd2c8e6408c7f085129ce6968d2b085114161b983bb0cc229cc6f88df3135a2c7c372842916464012234c3bb1066092c40688050f6642a4440866d0cc229cc8188df11be626b43728469200a393c58e8221163e10a459184b71586126c24c869f0a72031c06686110a0a43a410c4b239d120a240f7832b01e63bd258fc2c70d852c764d681eb03da081c10483d3058e0dac2144b1b88f60902585c6e503da07ac1b583d3066a10a4582c1d50ca2074c32b856b02212be62d9814095e703dc7914aef86462b8e11c81ec95b703e473a4ad1a2e639aa4eaca0b13ae11e4287851f13a92b3e112820690670a741dd866d0cc220cc5678207044a40c2567c83314c929fe2a782da9067198414e83bb106629fc103822520c229f47674a7f8cde3efc7598a7d8a421b12419c661053a0eec53e829d14fe19bc1dd883314e52b2e2ac909690670a747df8fa109661b947c98acb10661262566c26303d52b2e4278acb1cd6000c07c80431e652b2e85a826900ca031c5568e36958709a40324aad84722a1e240868e94ff0eec3308a7714fb081c11286c320c129ee134898894ef1c145398a0b13ae11e43148945087d29ce330866f1f75289e51388588777199c1dd4a6f801e003475949d3891610fa4e2c50d142d258e1fa82d092b3198481e495583f6250a48ec3d70ee122ee1b887348bcf143423e8458877729bc1dd8f7b0bce3db43368f6f117609a4732800f22e63cac48bc0f51e0522ee3368f6f001e12cc4ac883b138a21643cc824b053a1b0a424c479109211622f3cd471a9219b43308f6f12aa3dda1ddc2670776179c81084b30cda40d40078a71124a092c277829d08b2081c30ac45f041a2d822f3c3bb0cc24184133866d206a003c48e4469800e17d423d84af11750eee2f38a730c2a19b433981f10776003c23443bb84ce372c6e390150966274c4ac87f11076078c0ef843507761bc4873446984ce245c4b1826708d2201485c81e306161b947fb446988d239fc78a80f522e63d1a539c5e70c2a19b4539800f0dba40da539c26714e64054259895913a61fc422f81df041a1a3a539c2670dba258c81146158cda179c33082672062407400789628bcf19b437285e70c2a28ee7fd898181ee3c5a30ac267001e198430a891d88f21164277891d095e10f230ad005001e18522f3c6dd206e37fc6fe85e712ab003c524847908b2143428e89d48f2b1e543f8482d9ea603d478f461586162604744917301f23d4a2f3c6dd0cc2418a234c269096e2552096c61502590eee2cd835f0966099c126824b07760f8451d82d9109e20b424c849b08d218442f3882894e320344a0c7f7215210c44a0849894df19bc78486e514d703dc7c94a6986f61cd2533c23b0e692996336866f1f59298e33686611f5d21262778849087929863378fbe94bb037403e493180860634457816f0222045c1cd83a503a224c252bc353040929562d5858894a70ad4114820694a305bc0e981930cb929363de880c949711e421e4a49801e) (ReplayFast.packedGroup 6 0x34c14e879321be092a53ad09f10091e4e5b08d3a8abf01d43c686590c9e461c352828109c90d76707835d0cde422c6b5442f80ea1e3432c864f0f2629d44308a890f2629d403a8add15d6157c339842f218a109c03a80d30cb2191c2128421047e090c84582bb03fa11ec5704a7594ea1e4a575c64f0c8e1b842ec47938f262b9e03a8ddc8f272b9c3c686a70d4a12bc13180750f2613bc32f86c11bf52b9e56e8ae70dc21e3435386a504c612bc57583871b112bae069829d1b2e092c40690a90932197c27786c11c412b9e56e86e31b492b9632786470bb110be2178e0495c314ac22c4adf8756218256ecad50ce601d4069829d0f1a0d7433086c122d637b435384ef14b712bc1318a27944e1262217ca5b085d1f4e069842508260b3416585210d8110be217855b0fa529d6069878d0f99296e3c7878d14ea156c39e8ba717561a0c52d4a758f1a1f3c56c868314ea1cfc52c4ad98f1e1e34610873f17412b5e212841305a20b34005820895ab19cc1ae86610cca36548458d7495a712bc4934a4f8ab61e345bf873d16f922d633086631bb120fe70584631ba920462128413059a0b2c28d86c080eb01d45a28df30cc2198c45a8dd88f47109c41b86631b1501d686080751b6d1c7e8ca843080eb1e443c7807508be1a2c6f986ef8cbe37ea03ac78d00ea1a9a1aec35d1c1e199c70540758f1a1a94269826301a61e4439390c10cb2195432384250836104c03a82d1059a0a4428a919108b21174249822304121c642c440758f1a1a94069879100ea431438f82bb0dde1ca6394865f0cd635aa394d0d11ae11c7e257842508261c7c1698d4f0e5210c433088411c16433c4c291968f23144c3604729a116387c6a786e3086236ac420830b23251c7e32f8df30ddf12bc8cb820d0862210486781df1a9101d637780751bfd1bc6394824e8d7f203c405407581a6109420986f10d8201d421382d109e60b3203ac6f10d821e3435284d301a61c9c03a871f0ee61b0436f86be8e4f1094209800d001e0b4a38fc6db1c011bc63c686a509a61b6c36f873b01a6109420986f1084e144c28a82d3001e01d41fd86be8de3034c21284130de2144c28a82d08de31e34352849f0e76106c20986df075e1b6c32a8647107d1bbe37786dd1c091bbe71286ef0dc2388a377c6671c361b04289866d1bad1bb625784308abf034c3c687cd0abd1af6004845a897f0a04022825c894724dc126446d806603aa1e1d1a110e50d76330865f1c3d034e5b480d305cf1af4359806881a71e3435386a505ce1e3c069800f1662081c1ae802d09be11b40348029165a01d41e18e0d09461e8a236c46d16d212fc36e86db07f512fe17380d3001e2cc425f84a38f1a1a941ae84cb1bd6137c64482e7005a034c00782070d4e098c2578425084211ec8d88c5d048643146c9824b101a1ecc85480650932031c27788a5197111b61ae82e701a6003c1038b310f1a1a9c352878f0dd21bb437187191116116c21b846d16562b5c3778b1688db11b42518b148ddb2da4375c6671c0111b6375846c86bb0d746db446d8de22b521e1c6e90dda2b64180888a81a70d743c786550c9e0f0c0148b2d01a61b6c40882e7005a37cc016878f165a01a421284210e3d034e3c783c3165a01a41ae82e7084a10840698dc1005a1c7c70740d38e4e1e3c1e18b2d00d20d743c686a505ce10942108791099600b423680d30e3f1a0c3408a4f16362bea236c64f0c8e1b7c2ec8dff0f1e2cb401486ed0e3e2b64708830308d91e463c78b2d0052195432787910dbe20466df856b10211e466af842108260d446a88d9887870f0c393c6e116d219ac3338d748af7013c1d5826087872da41e1866b1aed0f0e5b483c30dc61dcc3358d7487871084209834f06ba2da43c686a505ce1e3c327864707861c6c2bd87910d622c9c39e87271642366426585d894db127c2ec47279a060cf46b4457b8f1e2b9c57286b515be113c345857b15b90f0e32a86471c021624155435d85ce0d740078009001a1c9c2158b690f1a1a9c35286c30f1e196432a864f0c8e15ac5708aeb07862c4c58a8b1715a62c64295849f08a22c443458af50e7a1a0470843c38cb219542128421078609ec11e9197092629b46b582a9195d29b63c785c50d6e301c5368687177d2bae327842b0caa1c9c2b582e706ba108400490ff001e00340008b690f1a1a9c352865908362bac08a8111111e217c8cb84931be61e7c1e1827b11220cca570c64f08561954393856b05ce0d74210800921fe003c0068b690f1a1a9c32c86470836104c37086e506a616242f580fd15c22bac08a8333111643148cb83c309260aac3cf8e0e95c32d7c35b8ae095d737fc2ac8cda940b28145754ad396322c4c35a8b06940b2814578435d86ba205a25fc45b0e322d22251c6ed15a50fee70087731c090d76576835d0f1a2e1435243c3884a108420d841321c62dac6ac435d8c9e1b943c686a515da134c5b4841b0826000c0288053094606741d9835d097e38121aec36306ba0fec1e14aed88561e3435386a50cb2193c8dd84e4940b1ad457647939bba440c6c4472788562da43c686a70d4a0b9c36186590c9e191c20d84130dba1b7c36d879309ca1764140828d00e60ebc50288af013a000c32c86470842104c006800f0a560d5439347938f1a1a9426986db0dbe))) (q (ReplayFast.packedGroup 6 0x2c9c075824106aa00b43cd84e30d8e020439182ab13b11efe1228463084a104c16583e700ea1964323852702be1c8c3df8dd1194a1e843fd47bf8ce235a2202c40508c60f9c3c787c1085e1efc4e483588f83091421284130596002457287bf0eae1c8c3638455102a183a3abc79f08a61d5a391c24516d622ca202c24508c6109420982cb07ce00046ee80750f1e1964327842103d61c8c00480eb04821a2c016879b08a6138c3638081162a10141f582a315fd1c8e0f5824508c6109420982cb02be1c8c11c87288e470044231c3e70caa191c005800d08c6161c59388fb0cda10842098b2706aa1f0403a878d1ba21c8c34c8b648f7f1e3c21284210f7e0d62231c4210826002c2bb8b2706aa003432c864708c62574520852505f21f1415185851ae9290623186c293b301d470b82691915257615588fb9aea19c46ec44638016104c122842501690f9e122842508260f9c0058463016b0b3405a86c088c70f9c006800b0cb2191c361852507fe2d0a201c6711ba90f9e23181eb048a00046ee80750cb2193c212842107ce003c8b8800901d60904016879b09c61b1c1ff8081196e1f742018a8288c709143c7846311f60f9c64d800f22e200245728d3918821a341508d4b0426290247dc78f084a1084005800d000a10bc11e868d1a95118e3c784250842118c005800d000a10bc11e868d168235aa231c2450f1e196432a8647084a108420983e7001e45c40048ae521fe0714075868d167625744ec88fb1482022408d8c9487cf091432c86470a4e1b0432c86470a4e10bc0008ddd00ea10942098b1105a232dc7098e0b0f421e5c1f3846301012cb6133894296571cf45e34b278f1e108420991610e35273e5d1814b139d2c86327841b0206067258dc04f02e92c663c6831517be1cfc25e43178f1a0c5a58bc881109d2c5621284210836104c58a84b718ee12cc58ac0751b7612d46424b13808a0202588c6590c8e1094209852b05a20ffa583c1df15f7126485487f495ef44d443a4af588b21c9c57b4af19a8a13d46a04aed801e0822575c7f708652b9e021818d01052b96212842100122dd2570c66d1c1d0d6603a83591c0d2b7670b82671aa52b5e184889e95ab21fc34f42478e7601d43c684250836104c2558051008e014c1d98297078e156c1234aa380d21a5c0144a89800a45ba526c24f149a025a508c73d142129e6029825e940b091403a87d3071634c41338d14930b014c13047558eaa281240ec697154d1bbe02384cd095119ee32f8659084a104c16886470a5619ec17387fa8cf71964327807509c612bc212841305a2191c295842108360ffc149867b144e362c016919116de20da33dc7dd054e46446c54463895e1e3c6c88cb7144e12643ee884f217222042318e0b23221a344c28d4e88c71964327807509c612bc323852b0d3e118c65b878f0cb2191c21284130d0a11ec0758675038a2072186c0750cb2193c212841b052e13a41f387fb061a321c1538c72861b12dc134830d1b2110be33184630d82118c32c86470a4e24ec21744638cc6118a2f5c78d0d361a745e443518f1a2ecc34c8bb482c31964323816106a21b04293893b0cc610be3328d6286a3197c0b08b5c847f003c22d4161885e381422f86550c8e1bbc36186e1047e45c40b0423f8dde1b84372881f0cf6117c210841321160d442f5823e924709e40f5423f8ce601d43c7878d0cb2193c212842116e22db439086990d2e08fc5518b5104f213a2342c6730cfe1a12459c7dd196d207e03a8df68fa701d421284210836104c70c8d5504ce365a3c9d1890f2634ec1348c6c8f27099c1358c728cff10942108459001246fa30dc00d08b110be21786770f1e1e3433d8c268b1b06d42afc3e90c7d119e39d8ae4885f19dc034873b0e7a1e3c32786470cf6176460d442d870e093a03acae70abe37cc216842f0f1e2b5433d86770cfe29e403a90c51b1101d621680750abe1e3c21284210836104c11f908b0dc61b6c69d8d931af20ccc1858b3e885b10b430d846681a7436424c407581a610b439384670cb201d432389230a55119e217845f01a61b043938458885b157c3e98a890d8210b445944638cbe3752216c7d315121b042af842f08be01d4216893d088a13d423184671b7a316c21e84df01a610942138a890d8210bc22f878d0caa191c20d86a70522088c56b860f0e321632216c0d3053a1e343c987d31512109c2af842f08be1e34212841b103e362c21e84df08ce3114342822308592a2603a8a5b8cb2191c292893b0a4d1f4e21380d3084a104c3e94923815e000a2afc42f08be45f2217c0d30f1a109420d84130abe10bc01684270d4e1a9426f829123221f4e16682cb12461b02356c31103c110be2178df28c3745ac27784af0932034c14e878d10b21e645a6455f885e034c21284130abe186c6c58a5b22e21f4c27786c105a2426403a8de11b72034c14e878d0cb2193c64184e5096a1ab45388b6294b710bc30d87d300ea13bc360893c8fa710bc2af861b1b1601d46f080d3053a1e343c9c6a714b61a9230dc78f0f1a196432a868d0d16083430d863d091e08e48b586a7095e098c3c98b611a7219c46a047938c7a36cc3388d5e8c3745ac257878f0d1a034c2af87d303f646448b8878d0f2635fc69f861b12851e4e3c7868d0fa64644106878d0c36) (q (ReplayFast.packedGroup 6 0x57e27786c081fb03f4092c0ad1bba196432385270d820494109842703e2109420982cb00ea1e34391867116122c346e88699080904966ee8b730f4232da07ed085016b0124057c081000502b621386590c8e1094210841b082602d42928527015a24ec0b08d58815b02b40af878f01fa1a3410686590c8e02d429384ef0102377403a8d772322355c84c83bf160d02b632c8647016a149c292873b12761e3c07e868b0d1a196432380b50a4e109c0408ddd00ea1094210841b082635642ab909900060a5c05680af009204920b0cddd00ea35b435780810dc20eec6ba415f81fa196432380b50a4e109c0408075084a108420d841302be356484c83ea82bf109c03a919121321e4a07ec0b5085e296c6b540b5885e02d46b5816103fe03f403a842f1c0e109c6c58ddd0cb2195432784250836138c2468db909660c5455a8a2717a22ec414b829d0d6e20fc0b490b102bd03f60ff816100ea10bc70384271b1602046ee878d0cb2193c212841b01fa0a4c55f8abd0d2e2ad451384e9053a2b0484c815f1c1507fe2178dcf1bba24f427b86c7059232ba07ec161084e020403a84250836104c0ff8a7716ae0a5c84c80fc83ff10bc6e784271b1602046ee80750cb219543278491087a12bc2749099195e0b8c27b829d144d058603a842f1c0e109c6c58081084a104c131835904d2320c53b909905c603f636082d0816b109c0408ddd00ea1094210841b082602d46ac80fd07d642646b180751ada109c21284130596327c0af84f70fba1fea07ec0b51ac601d46b684130842106c21284271ab2377407e82cb193e057c27b87dd0f8103f605a8ddd00ea35b407e84b718de020484c40fd816a358c2098421083610942138d5901fa0a7436386691ae103f66ee8a2709ea0aa205ac6c1084e106c212807523220a4c3c7868d0102377405a80fd0aaa0584578826712aa0ffa0b0c0fd0f4201d46ee85550f1e1a2c22f8b87232202d4346820d0102316c6a78cb704ce077c4a187ef03f61ea400f80c5114903f63c79191016a3774213841b084a01d4149868d041a1e3407e8e131a9e099c55e8abf03be1a5c57d40fd9bba02d403a80fd0cd2374207ec63d085646443c7868d041a109c07e87f10cd2350413381de81fb106c212807505261e3484a88530932127425b84b10b7a03f41bf855b0e9e1f4c560824a81fb093c12682d710c6099c42e40b5884e20dc3348d908103377403a878f084a108420d8413000202d407e8161084e10bc41b8d8f1ab2362c005868d23221e6c3cb8ca103fa0a4c27b815f061a364433d808082c303f43c7800f03fe2c9c22a84530d1635ac0b086c105f107fe07e800f001a327c32c8425001203ac3238413038a1e3c21083551aea07fc22a84530d1619fc6b581610d0a1714390870b0dad07fe07e800f1aea10842098355001a327c6ee878f03fe1a3417384510f8613ec154c6c11ae107fe07e800f1aea10842098355001a327c0048ddd084a09043cd87c3080213ec3638d7081fb377403a878f0cb2193c0f881ff0d1a1a2c1ae800d005a114422987970802138c59386c701fa32f470b8e1f238e0aa427d8afc81fb108420981f1164e0d543638647038a1f0c15585851a1632dc1a180fd0d9d0d7605a82138ce220da0ffc0b503fe109c2178d8a83ff19642128009001a03ac0ff845108a6199410940fd81fa1e3c27d88130e121b0470f42138842104c0f88b2706aa191c0e2878f084a106c6578acd1c1e1f0c1a180fd10421c2440941ff9be607c40ff8b2708aa109421080090482084a17cc685084a10840048241001a191c20981c50e4e2bd43cf8b3d196e023c4ed42138d822bd46fd41ff8caa191c2c48425084207c40048241001a191c20981c5016a07fc1ae8d8a83ff108420981f106aa058430788090e42343c62f812b0426276a05ac4250842104c12283e7016a45c4004800d03fe1c8c363879b08aa20541208b2706aa0b9c1508caf101232f2173cd6b101235d20ffc0b5001209148b883e703fe098c6ee84250842092c40687f705ce0be46b582410eae1e7c2bb8451164e1b1c4018d7085f301d46b6878f0d1600b422f86d91abd0b9e12280b522e20f9c3c786c305ce1a2c2298b2721210b9e12280b522e21b0c1f38728816b0f9c12284250826118c05a83e703fe098c36187bf1bba170432c86470a4a1f0417c867105ce35c23e0c78d080a2c323dfcddd09de1b1c3df8d630cd637523dfc4f5116d170603a8dd100ea19c46b6446387ce377412286590c8e109420982cb0a4e057c3918b4316e62c243588b0e880b289c34b8b0887cf091420d842500ea07fc14982631bba196432a800f000e002c8c8842f1b9e12446578e0709ee0b8c14e8a27095e12cc21e8db885c710bc6e78ddd195e13dc03a8e070cb2195424886470a4e057c70582e30cf610f40b441ff80ea196432383e708c61014007842f0a4e07fc0f5919103fa32bc703815f0f42382c15387fa83ff1014007842f08c60f9c3c786550c8e0d6434681ff03fa161c0af86590c8e149c3c7871b0f8a16142e0440588c60f9c122878f084a108420982cb080a15dc3df87c10d1a0d642178b2706aa1f1415588090e46114436347c580ea2b723e0c78f084a10846a6823c8f7f10142bb824508c6109420982cb07ce000403a86590c9e10840f587bf0012) (ReplayFast.packedGroup 6 0x8404e80af0d8620448c886c10f22196432a81eb14ee07f42488b8508790b5e32a86590042027405786c3102246443c8848d0d8201d43c6864f0836104c25084ed059a05a45be83af0606000c0fe81ec859b001c53b822300f200ea0b0c021013a02bc361881123221b043c88e050cb219540b0843d048e12442528bb682c3008405786c10a361e4404e8e0500ea1e34212841b082609bc2668297078e05840f742578b7a091a057c2cd1c0a01d404e841b082636246fb8dfb04ae1b6c3718dff075e36941c380ae859b381403a8029059a1b6c6ff87531bed0b363758dfa813b0084029842508260b34213809d05ae0b4c32788170c8e22442ee884b22821e3c345872885af008402990a5084d0b360108053221a109a12bc3fb1bf509564e78a3484271964212846c82cb05344dc41638fee2272057c75300521e343588ba6813b1e44010408183f607f44a14021813a00846888081015d03f631083ed22b5027604e80ae815b270c50e814b17010276056816302ca03f4040c09d0dc2377440f80811c022c946c4409d813a02043c686590caa193c323804f00961b842ed85890e9e117412b86c30a5503f603a86590c9e13a440f80211bba1e3432382131a6e177c1df80fd009633040d18991143a287c51081530d32281c12a89e481fb008464680751bba0efc32786470bbe34dc32c84e9103e109420d8413052e365c1d980fd04d20aac0ac8aa682cb0084021804502ca2132155c98b13d2054c4f141658f1a193c323841b08261b941d685db0e9d058e3278647055602bc0b181650bb5058e040878d0836104c3a7816316421b941d642ab8c9e106c155819d059a01bc05742cd8c9e0aac20d819d004234dc056881f0f1a0b3416b80af008201c466081a313da1a6c51042d7859a193c155841b033a008469b80ad103e1a5c34c80af008201c466081a313c90b3632782ab083606740108d37015a207c3c680af008201c466081a31472287c34e89ea855702b40578213903e00846ee80750cb2193c212841b009e010c0248d97052e13a407483bf191a330413489e5121607fe0458089144d04961d5825e816b03bc0c340ad8c8e104c0e080b5038900b61ef8d230fb5008603a8df7013a02b40168ddd024a07fc01086590c9e01d404e80ad005a138c39d86470556176410942ab83fe008432c864f00ea0274056802d09c60aa43bc87770d5e1e3c3458ddd0f1a1e0c21284130b7e170c39e8be317ce1adc36686b516062f4c16980b7089e021c5108bd9039206dc2cb855e84270aa4357842508262f6c10986b7059a2c02154caa3062907fe05691910cb2193c03a809d005a138c39d8647084a106c0ff82a90526176407ec78d01fa2adc5648697158d0aa60ff80ad004219643278075013a00b42718ddd08ce0494109c315062e2c645ed82510d6e2c020ffc0210cb2193c03a809d015a00b42718ddd0f1a049418a873d0d622f8a07ec2630f1a423c18b4021813a02b43c7868b0d1a12042128421004208f42818ddd103e07fc25980210cb2193c03a809d015a00b4271878d084a106c14980fd157236241338d4883ff02b404e802d1b6d03f60568021084a02746ee881f096619643278075005a138c18a873d0e76191c20d82930bb20c5a010c81f015a464407e802103fe084c3a9866f1ae5084e32c864f00ea0274056802d09c6377425983150f1e1e343838be683ff02b404e802d0cde357a010c0ad013a00b46db8ddd015a19cc04e802d0f1e1a2c346820d08be1964327807509c6207c010809d015a1e3c345848118a5008625986d9107220ec3d488530042007c59c878f0f1a2f8c5f383690b4a1514174872b043206be57488a881fb02b48c8881f0db603f470f866f1ae103f604e80ad23221b7c5f286db0cb2193c03a802d09c61cec6ee878d0c8e176407e81251c020c542f8873d16a503f604e80ad23221b7c5f286db0cb2193c03a802d09c6377407e8b190aba12cc8e38d5f067e366207ec6df0cb2193c03a809d015a00b4271878f0d16120439d8ddd084a106c20983af07621b0c161825101d60c5c8af8b14815b03f40568d890102040a07ec64f0e76191c2ec80ad00ea07fc07e8d8f1c0e06bc32f8e12835f01d484586651ad903f603a86590c9e13a40568ddd01fa320c25b8317062a2c645ed81af0d621b0c70540fd80ea196432784e91bba1e3c32f866501fa31cc643908b18dd03f625b80fc83ff01d432c864f09d237743c7878d084a108420d84131be637dc59184b7062a1cf45f3867517c502b639d80750836104c1228df3015a16f42ad86611c021b8c1d7821303fe37da109c0ad0fae02048b941ff9bba01d432c864f084a108420d841309d22c8c25b84bc82c30c0c1d7412580ea37dc2598db6815b1cec32786470bb202b207ecbdd0cea2f6a056cdf30f1e02b40348675184502b66f982450e76106c2098661015a2d3c70040ad8f9e19d456c409d815a07c4213842508260274166815f02c1027632780fd0c8e049405a85df015a109c3f0865903e237740ff86af0a4a1d5404e86e3042619c438742138d5e0d8c8bb84c1217d07fe056816109de1b1c2014161815a01d40ff81610ce237420ffc0ad01fa19c46ed41619bba02b407e8125016a084c32786470bbe109c3f0878d0ce234941c585c317461f3c34c86972205)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec35e4405874e013c19183071122097c0f682eb07ea09dc202465d8aa6045a15fc3a714f10abe15f82af00e9129624f84a50cb9109e1f781ef084e07b23fdc477087d1f861a1862509551f7623c868e8faf089434747d384d6077a3e7c66b1ba51f160eb81d1001a145405d47c38ea6156418886f48f83083c5b047bfa156126a3dbc187036a13c43ea47b58c420fb40db47ad84c6078a3d3c3e108111e8e1b782088d3b152c34e47a186e60dac104479f851a07ba060c32303d902fe05f800101811e7603a839506a518060b68601033d0a66240800908b100f601b803d0aa20b6a14ac295082e0a623cdc4b5148d1e5e1b581ec8f2700f401b85a90aa202022c7c2e90a8a08622c5c58f0c86162a3c7c5af0b4e116a3c6c6010bb91e0e145828500e91de6141828900e91d5e265843d08821a94354847708ea181437c828b01021db42888749094d1d560268515095119ee227867b087a180c21f4729801e157c22e85a909251c9e00589748233046438147238a3612a2383c2250e0e039c2a8868e8e43089438381eb05061a3c2a880ea8e1f189429647078446001c56781ed14ee1bae10483f506d6008236cc49308b51b2e13886ca8daf097c130827704e21b3e15c80748d9b08941bb81ec8d9709dc1128251040a0fbc0f6836b00e91a7e13c825d04be0b342bb469d85de02a4074469b84f209ec27646978b6a16c421f468587ea0fbc4c2467f80a61974273467b82ba18a421f85a70101197622084ab087a16bc31285fb0a92020232cc4e71096116422e84638c46118a32ac6cb0d3d183e25a84308aef09e449185770c1e07ba327c04f04bd0f0e1e187588c7b000412f825d03d607bc2e283cb0c79183e1e5860e8c8f0eac0b9463d87e2183e17680748be3182c0cf45eb8c0e067a2e2c1ef06e607aa2e0c7b5110d16fe11a81ec8b0b11ac218457784f2248c1b981ee8abf003c22c455d818e007a2adc2230a49155e00582c904151556301808085cf0cac173452583d60f4c0f64503844a07aa275c00f08b9139e02984a889c313ac32684e689831eb442044bd8f4e1eda258c465086110be02582bb001610bc03b44a184c20f3412e448d840e000412e446d857a0972233c22f168d118e2d4818488ab0af42bd4429801e10a21ccc39904bd10a6103842904c1114e1408b1288a3132423b8080889b014c0078985085f081c214c25d07de109e1b68412884b0fdc31581c4884318b40e243b7857a10841db841b87e607121dbc2bd08420edc13083f70835108631686c88837013c0e1441385e20f3403a440586da01d2201c55908651006112869087f7075c0ea800707f50ffe0e881d3074e05b21fdc223006d0f9e0eb81d107cd0fae0e981d522090f9e15d80b8878f15ac872856c877f1a9c35483d7077718243b643b7857a0984000820a876b18a40404363896612621aec3f30c4e05ac0e043598e2e22ea1a8c37b10690d0e26584a8862f0f6c351876e862b0c5402d805f12110c564d0805d11cd0c362dc814085f31b743b842e7832e043a171c269158625e412542d789be10f2166c04504ba0fc412f42a9810601fc17980ea84af045c088837521fd094e27086a8849308b41a38208804300844ea4247804224c2109c02114a107f601089b4830b0084129415d804205720b4c021030905860108a12815f00848a8409d804221b2040c0210cb901d6010842880d30ed420583b6805309d412e4021804200a43708e010cce19b46fd87911b9900a604e8d8900d2027420d842500ea008405786c3102205848c882930d82146c3c7868b0d1a084c3c8863d005228143c980510f3901a603486e302c2008404e80af0d8620448c88791010235043368d52810302bc3618021013a20443c7816101021a32034c021013a02bc36188110f1e058434681fb03fa46440148e05070e01a45968d3c82c300a47028387004202bc3c881611b4e198c6cd4161804202bc3c886e3116a2b846e740699c0a00a4010809d015e1e4403a8d8f1ba20e1c6d486e30cda385a014c0751bee008404e80af0d8620443c88e050f1a1094210841b082600a43d188370ce6464433682e71b2a1b6c3718d9306660ebc6bc875306162cd2014c0af0d860a74702802100d20924402880b1102203c0b080290d421d14257825682c30c5404e8425083601d40348247052e008402382f9015e1b0c40887911c0a196432a84130ea60c341d782cd05521cf40b0848d05ae2edc0b442d796f61a5c5bb42cd8042027405786c310221b0428d87911c0a196432a826f099a12341668169149e2de2034c31505f2008404e80af0d862044360851b0f22381432c865504c60b8c53b848d02d217ac1a8826f05ae1a645958068862b0be401080af0f22027403a842508360a4c123826706b2198c6a0424785f202bc361829d00421b0428d8791013a381420d8413049220144058881101e091c257826f0d421d4c18683af155e1cf4554430d804202bc3c88314848f00840578791013a381420d84130552091c2de87450ea60c341d783158dbe1b8c45a8e0c861b207455542f9815e1b0c14e878f0d1a083417c8267126e092217cc78f0d16117c010809d015e1b0c408868d03f6464414e86c109de1e446a0866d049e354c403871b108615dc22642e78042027405786c31022362c8c88d3a85c7) (ReplayFast.packedGroup 6 0x197c76f48fb83aa074c08748e785de03aa462cc93118703bc64748c1918203dc07c8e9e91833a8407a8eaa873301141cc48bf81ee03cc74d48b78bfe1da245ac2bd094122ce147828700e9229607b8eb8913b3ae444dc0f71d49224615e820690870e2c844483f88ca10ca41bc5fb0c0612aa284c0470a12131c25445738012120422d45718ae6192c2b8482f9d7603dc753481d870e1ff23ffc38704991ff613390cb0ffd0e6613e83988fc3134404047c58bba02aa3dbc46309591e76594856a8f2f43fc88085ad08ad1dee43f883a8eb709cc158825c837f07340df46998f161a620bcc1cd02f11d661f7879c8427010c1094741839a2272390c535106d1c1e38381d70e4115de1f8857688a311d4228442988522cc239fc54703e51cbe1b687968e5b132c3f0444d889a2cc2056c5a501591bfe00588428c7b09ec31e46d586de0502217c42f0aad1b3e311894487cf012c1f345e3874e2c6a2f0c66f13f514be3378a6287ff0fdc41f43ed809620721b0c04d0f890d6e02783fe86a316d41a843598b560d62092c04f02490c361be830c862f182418b433b8b6e2cba137c2090416088410f86ce84ab014c25541f38a9210f20e3c5e30c8217820d8c5a10d021caa0c0c5ff0ed905f617582ca82f70f443a5876c82cb0a340f541519d8a3b6c27a8ecc81fb0bb41fa81fb05950356004826e815b0da439540ab82ca02ac0ad80ab02ca05440b280ab03a2074c0ab898e8157074c05589b702ca074447340ab82ca1cb405680d5126202aa06ac1650e5a1e2c1f640ad83ae07440b2872d029623e417483ec815707440b2872d02960ef445281c703a6106432880ab0c6618dc2cf85a50b4628a419d8a15126e034429789090e76224437e876c815707440b2872d02962294055869503a602b41ad836906c2280419d89f901a2035412a88b31122060446080fd0c3228b438b877b07d903f60eb81d102ca1cb40a588f9038e1cbc43d40d58cae106432881b10dfe1b843b640ad83ae07440b2872d029623e41de88a501561a5432b81c703a6196c417840915d228bc47d8a150e7e035407e88290bee05ec2f980ad026a28a4009843707da124c33981f281fb0594396814b03a22854055869501fa1b541f640fd810e07440b2872d029619240e9865b0d5e1404512852d089e28b430c80d081ab071c39683bd0e7e14bc461882f1a46075c0e88165029623e4055869503a605f406a863100b2016c15580ad0d46095407e875a8e7f075c0e881650e5a052c47c872f8a8a0fb20bec82f1052348c0be80d48e5b05940e88149141907ce174854503e51a662a2889b11890fb60e881d31396052c518433b82ca0cec5d0425582ca07440e982548787052c4d8433b83a2074c45a42f9808e12aa10ec51b095906fe2d28a22835b011c26984aa83571b7c3b641a982421eda0b2c1d103a605c40b241a78e5e1a32055c1d103a605c40558164834b13ec1538a2682f30da42d2916682cb104420c841f084629ca07ec0fd1422283207ec7410e7e28da055c0fd02b602aa07ec0ab03a2074c07e8151131d053e455872c81fb055c055c14f173e07540a7897701fa2e8419d81d3136e075c49481d1141a071c20c86510156273c17c876e81570ba42d28369079202ac0d681ab034e10240df8a2f116d02ae1e485f90a8a0ba42d28369105218fc0d481a514560f7c0bc80aa81fb0cec0a781d512ee074c4db81d71252074450681650cae107c0e384190ca222fc10e836506c229645998b9f01a2151431083c30ee21cd41a889cf0e0a2de42fc85a301f90f0e0ea897703a626dc0e88a0d038e1ba438086ff172a273c2f9859f07850cee0a781d1141a05940e984190ca21e1c61b82f9139d08760a783ed117e24ec0ea897703a626dc0eb892903a228340b28657083e071c20c8651084610248a1833b037e28bc8d087fd127a296400a82e1172a1d643b88739139e19cc2fc8181043a2e7c0ec85450d3203645548057053524f60a783ed117e24ec0eb892902ca24f42a28b9e87db074450681d307da034245fc1d3029e26dc0e88a0d083219441e083c9166622fc4e7493d83aa25dc0e989b703ae24a40e88a0d0cae071c2049143145e468447d8b7906a21d645ca85f30b3e040441481a7026123ee51781bf0b4623ea3acc6e90dfa273c2fc87589277075c49482e9173d24de32b81d106ca0d844ee89f90e020d42484c657083e074446788c30efa1c1439a86e90dfa2422498c1d103a60f9406848bf8dfe1dc23bdc1d103a6052c06881d711f215141de8657083e071c0d88737117622cc51a874f0ce61ba47138759117e2304574887b0ef6163a484c759146923ee00b8543026a05e406c414f829e07440e988e782aa265a45bc3df02f204c245ac9cd029628ca459c14b0bf228d2452c1d103a607544ad814b12a122763c483690b4a2bdc395416583a2074c068865108321cec3b7889102ca074450681d3029226da448c1d103a61d0c39f825482cb07440e9873d02ca283a440c2eb053521b613281de90c719ac338866520791b6640b86d890bb188c2c3484d86ea042c2d9814490870aec103483f8c56070241bc5950c2e18fa41ac2f301d920862d9856a903f132c255481d8586098240bc45b0a92117240ac3db10270bac14848118956151c2564809851a200e26f86a88d7b)) (q (ReplayFast.packedGroup 6 0x23cc32b81d30ca2075447d8111065e15aa479cd0101de3362039c915011e23ca01bc07312de12bc20c84230526134c01b496f8856196c328849509c613941408073092a1f041d6864903a2074c32885db0bb21d340b643ad8cae19240e884190cb61044055821307591f0632b864903a2106432d865108221b942ec80ab04260eca10bd0c9138d00de131864903a2196c20881d51a86360c10b8cfd006e001c00480051aca370c0be8ca70a4e1b141508de709fe25bc08d89f4806f075c0ea8036842f350c3e0910d189a10ac32b865b091e370c2328b61041a085c5c447c1989a350c20f8423047a35943e0845f08d62e263478dde970f2e144d287fb01012e162b0856501012e0e1788240871b00141c64b818c0615ba5bfc221063607b25bec6290b112dee5ba820b07f201d25bbc1ed082607ba45dc5b511752dd610482ed04152dce15a86c496e308940f64b6f85ea03b25b6c5a70c0a02021c1c40d08160e0a5b5c54709ca138430486a690d740ac81d85c31e91125e24b85e910e621ac2e44b5b8d6a08645ad877e87b30f6414849d987ea27625b4c3f507de09825b2c2ef04b92d8e89e834e96bf09c4118c23103d52cde1788b3696bb181c2b74b598046000a4adc36b12b526ae00582b313552d5e08781150c0e067242dc2b504520812158c2c1056101de42d807696a7014c1ce82b904c12d4602986d6969f3f1479985c31f692d36029825c940f013c503816c8b17162c2c485a908b12d2613b825e891b087c2464a118172284405e4b4587b2096a246c271055a12325a1c51d0d812d0603f854b01460aa259fc6a90d4a0f6c302876c967b17ec2d3862301012cee3318f88967312d424d4b35875e0fcc0b74555887e10f42d3855496673e0c07b8f06965f133421e4b2d85420a9c7df4aff865e07b2566c18d136126d602189b48d33014456641cf839e1a62555c00715552bee3388afe945b198c516451f801a147a4f6c66313d925c602289708eb701143ad4a3780a228da4fbc05113ed10be0278afa87cf10bc00583e696570dcc11e49c387f20b4a4dac9c30ba626d2593c18d02d92c961ba8332938726d42e689c29647175c4574b2180164602158c2b100e9298e00783e70096298a58dc3cd07592c6623582170ab92c5613d90e49627144c22e4b1189021a4252ac2990ae61204117862914aa1a424b1c299045e2d1c49d85130a2a258a49dc22f12751a7e022869e961f43fc325819c8eab013428a800d0ea928c60068a3094470134511475f8ebe1aaa586c75f0d4d1d463a882630d552c261128208960f07b40f782210ef12c0e1a682c504152c062f08fb315ff19ac337904895fb40bc3358faa95f709fc1cb825e95ef098c4a14af5851a4392578c2f501d51bc63b986f095cb3df43308f7688ff11fc3484ae19572442c03a4add8502094a09fc0fb002604bc09f4ad9851a094a56ac5ff0d492b3628385110102133c2e684aa959343ac2bf47c58822194420c83b10f892b1e26785cd04a92b061df81ee957b19848304aa3954619ac337905c95472a8c7db4341868219ac3378ff286833e343338f8e867b0cf41a08fc28eab11643aa845c903b0c2c40e497592ea066441b8112957309dc4d94aab87f62aaa3dbc2bd08511d561b085150f6e1d520c9c19305512ade13c81ee955f170c24d4aab8ab62d5c1118a77041207b417583f50f4201d2554c52105311bae567822503da1bac0f547298a9a1ca2553c7a100412a8e3338fb88d3f1a7c13c899694e7148416486c494c70aec21446ed88be1bb2369c72b0da611c252dca5112012966133824a94a312cc4a0433192ea1e841984a4f943a078a28fc5830a3e1172523c9410fe929062eb81ac947f103c1494a398b06147422e4a378bae12aa49bc2ad057224da51acf4b0cbe3d32519ca330cca197c79b4a339eb619ac79a45d19d8a197c76345cb936a17442e589c2936b12b44da84aa94470d845114a318a2a0d8432c4463895a118c2544a2d8cbe19947d8449f87123f72231c49f0abe118c2754a2988fe28962c0845a94471d5428a855f0f6e13aa510c643038928763d987f4942b09a41264a13947e019a508c62d0381281e1ec825e940b3e2c1358e669403099c7de49fb8cd2198c83049f98ad6044a4fbc5d7095927b633886691f8d0316062803a9203099c480423584160db410341e7846a0c9c0f349eb8cc63e52121c20704160db4121461588d6085c5b040378072185401b49e98ac2122421d440388ca100a4f1c55920d1277633886631ec1272e4e5803693b72b5441d49d985de01d24eac3f90381273e1a2820a939b0af410549cb827a05042db803a9393063408849c3808e1f840408507095126ee3268603055126d628887e0936301f44dd8082935f0f4c14949a186ee1ce24cbc1d303ae01f23e1c2b50409058e0b187c2931f12a431285dc931b08b4102497587a60f2c53c47458ea61d1243fc1e30d4221fc3f84971832e09f403e495d89c60aa24adc3ef00e91f8626387e092ab0fbc4aa43c392b60f0c4c6815313f10f0e0ac83c292b726bc599814d13ed25561f88b3092a303dc75b43b5895a20441da494587e2082a49bc075068e24da2bac6410c8615d249ec64d0ca615d249dc007041124de1158208827f04fc4b8493187f20712484c9090cce198476d49099dba) (q (ReplayFast.packedGroup 6 0x17c6fa84cb11b10d6e09382f70f890c5609381ff9a020d6c5c941ab824e24340d581270092000c0068dc8835725cc6e4803703ae075445689f9024e34040eb81d103a6075489d8d87195631fc62880c7172a269c13288d5023623ba05cc4f50f8d02ae132826b1b1900de01b81d103a6049c0288b9522ea25bc474405d82f61a9a01bc6510cb601742728db5132e074c02281d7006e44ec1d6405d9b6a02ac02e8a37024d01760eb81d316c2017405c8c67010a0fec4fc40b980ba24344fc81d703a6291202ec1ab121a23cc5b08d011a4e12d407b8d1d07d61a6c13180b900b906ae68089f9035607fc05cc11b017107fe4fc88f3015612d425d8de30ebe2c120d5c05d035502e60e981d5129a075c0ea896900b2236202ec1d703a2074c02e899100b223d202ec1d703a2074c02f805d11c502ae5b080ab08e602ac0ff80b9172a0c541ad8c6707f701144cb431583ae074c3e08c70815702ac093cb611a5502ae5ca80b9062a0d6c6c181ff096a02ac2de80b9062a2e541ad8057117902ae1ad8d01083e074c20c84230822075405580ef024e15f4669431581722e5418a835b1b0d0cde0268722862b02e4324865116c234642ee825484db255c469805b128d07fe5ca80b91afa0d6c5c641ab83ae07440e989e51316016c47740b99b6a09144fe8b95172202e44fc85df03fe06ac653916f0cae196c00680051b86123c3dd8c4c835709142ef89f9096a0c5419b81ab04d90cde0eb81d109de0cdc49580bf0b7a0a7486c8b38866f09946808c9907d6230a18acd0103a207544b4811b13c909b60eb81d312662ad402c89c0835709142ef89f91a0213bc47e910304d206ac4de80ef024e0bfc47d81ef199106ae20c8651035632c20ffc0b9172a09144fc8b9113fa192432d808704da0a7415083370a4e07fc12289f90cae196c6b2800f040e08342898d4307f62b3c6268ddf092611ac18a451384ca1e54436426d9a0209144fc805704da03bc27781ff19ae0fac6a18ba913a107fe0e881d3096a07fa136cd0103a607541278a4d100e046c86b809504da0174558426d83a607544a4805b12d102e65c88057048a27f45ca8d01084610440ea80b904da093c40390d70a2613bc3e78a4d012a0d2c08d80c701de1aac02889a718a209945db82cb12c9144e25484a700a22e5a136c29d01722e445ca826d00ae0d2c19b8caa84db2e4402b8b950cae196c13685130f9e0a841a58d671b921aac0288bb7091e1eec62846ab848a106420883b3172e02aa0d5c1ab0d551f3e05c8caa8f77119418a434b848a10642118b9a84db13bc14e80b9172227f45ca86490cb614b43dd82a7054632fc64e8b31069632ec3b988c500ae09140eb81d30832108c1488c9904da099455d47bb853a09142118cb5054235bc598800f040e0d2c1068e1d0f7631644b186611c111eee32b8649018e1eec00f845f0b1208fa3ddcd0103ae074c0ea87ab0f764254049824d1506046c02f88d081732e4402b824513fa2e5432b81d703a2106432d8423009a0d845d5829d017e02e428d800b000a123c3e782a318b2374c232831517372e6c14847cf8f9e35825d5c24f100a42e468080ef11e6269c13281e317530c2447d4b978c9219442ee4b91848a075c0e9847313f229160428c7e88e711cc63f41ff950629145418d0103a6075408d81ff156301644a64a839a02075c0e881d511ea046c46c48bd83a607546be8c711b0612d424d884f213e22f45cb49d18832108c0ec82650522078c19b87f1053a27424fec37f11d125ce0778d0091d302ac32481d103a619442ee88e90bb1049e68081d103aa049c4fe811b12e5049e68081d103aa049c08e895688e7075c0e98472932f075c0e98996948b264402c89e48f8b07440e980510f8a05ba50cc8590931265e03f8037132d27d63a9887e937b07440e9804902d9269e6a383eb19b1257e10781e0925707440e98ba891fb099488148e5948a23f400b895e866f075c0e881d311ca0cdc4958a8300b2269a495c089011a28623e2c5d70f890c560eb81d3062a26f449580591561264e265843c921b013c4fa47cf888619a43e78d6e920711e421f47c58f8a07440e9841908222e441d788e980a205b23e2c6490f8923960eb81d111d22434472805f11de023c48148e583ae07440e988e5011e238a486c1d103a60174045805b131523a6474805b132523a60eb81d3121a017c4744ba9809205ba5d3c22504092e9625787be972f2e5c67949a98036006446b499383a2074c4d4808913252e7640387f903f1177e32484190ca210442ef49f993f22e545cdc3eb11e52e5e0778cd0972b34045c9c0f71b41177e1d985df015523161f588c49723192420c865108220ebc2ec80aa8753192432885db075217624fcc9f90846106414881d703a61f0603f8043075b192432887c10bb60eb25c6cd2101ea33e24fcc03708461064148829309be36d24fac64903a2074c328816f02da0eac2ec469b8d3627d44fc8d1293eb074c0ea89f4806f098c25781d303aa00dc47989f591f60444184855323311a6e4fa8cc301ea331a01bc42b0cb6194401b869b1a8d2e26029800303e2004245ec8bd08692d8607a8d0093f303d467647cf8ce21f3a4b7c8f30cae074c32881d50dbe0c0c4fc40378832108c01b896f052127d607780f119d100de01b896f8856) (ReplayFast.packedGroup 6 0x150454d402f87b60f5c05a802f15260f4454683e307ba26740a584170bca18dc2f985f70bda2a545488a990c4a18f40408a970b6616bc4b38a8f02460da40da87e509fa04cc0098017120a03b4075806d154902d61ed83d107ae2a341f183dd133a052c3228653016a17dc2f68a91153206142a78547151e241454d8a930d02022c0db87e715d2060e2c786b5154102d629883db07a20f5c54683dd133a052c3c481cb082a0ee405a87e309e243dc41881870b2e169407d812b83062a5a05ac5310c9a2a341f1814b0f12072c0db80b521ee21cc2d08597151e2a5c0ae85511526022c48240b5951a0f8c0a581b5077202d2080ca8d02961e240e583b9152a1674439863f21ee0fa40c380fb019203fa017c3db07a20f5c54683e307ba26740a5878903960ee420b802f152e04ac08087d521ee0c4c2788869036e021c045890501d6004c29b8a950b3a1e9443989670a6a00c4547453787b60f441eb8a8d07c60f744ce814b0c7a2a6455084f98e861dfc27d85c882570f5c1ed802f152e0f744ce85f30256169c54a410187ae0f6c0178a9707a22a341ee899d029610541dc818701f6040403580fe82030f5c1ed802f152e1e2420a863d15322a8408085a5030701ac4b3410187b60f441eb8a8d0e860f8c1ee899d02960ee420b810111121dfa017c3db07a20f5c54683e307ba26740a58789039610541dc84170b2e00bc2788183106214dc54d4183882e0ee420a83d707b60f744ce83d1151a052c1f1802f0fca219c2cb85f3152a04ac2d985af12ce2a3c0918445105215fa095c3db07ae0f744ce85ed153217940958080805f165c3c481cb036e06d4043808b024624144b380e901d600bc02b80130062290c54786870a6a1114238884509f243dc43b81830be603ec57c8a948203072c46488cd21ee1fa443d8189036e14e402b8087020104ae1ed83d107ae2a341f183dd133a052c1dc84170c462a5c5508709118a1e0446488cd21ee1fa40db81b5010e022c0958123120a2a2c4b380e90daa015c07d8182918b0f6c1eb88898d6a2a6a1b3c6fd0e690c360a5815313c22a6431381c281932a341f1814b082a0ee420b81b5036e021c0a0813d061a01ac32985910b6e2a7454b8a8f02562a2c0648905005e03a4521805706ce1a1c0c487d9226a1cac414c709154103263c48a8d07c6052c0e483b90112150c540887321ee0624064882906ce222452141058a7621cc87b818900ae016c080c0e9120903fe07f896702022a5207fc10501fe25aa461c37d0b7243fa45ec02b220122ce301854d010102ae2a780aa8e2316e41be87348daf1c443be41cd839a169443d45458a8a1b5a099c12302650d4634483510db61cda0c0c749030122b67598b2d1f0d20d61e583f100e91f860f781ed060e251418a47cf801e081c57681ed03d61f161fa80368f83013c24947bb8686207c0b089928f6f175c1d5874e8c93123403a83a10c911e9e00084a902c212aa3cac54b16dd1e4e2da854901011e0e2c1845c8ef3196421f450d8a1a02023afc4df08811d6686e81e28eaf03cc0c3472384ca39ba299c40907fa061a24bc6110a66125a383c707014e02a44ef470793ce029454246eb85ba1e9a36bc2e901ad1b2e1ba813c8d570e9c4c28021057d0f3e0b783cf075d08ae1cb8a06844f089c11580748d37151c34cc483087919fe13289888cf710541b98b56806f00dc553465b806e2762158c0370561155601b85548cb300dc5c24657806e2db2328c037170d0ed601b83b48c9300dc5a8463d806e2cf22efc03712b5172e01b8b768afb00dc5bd4577806e26d2293c037160d13d601b8ae0894b00dc3754493806e1eda239c0370d31118e01b846288a300dc49b444d806e172a214c0370fc1109e01b88b284df00dc1374405806e1012211c0370ef1107e01b8758883300dc36b4413806e1e0a208c0370c790fee01b8792855f00dc15743eb806e12921d6c037084d0ea601b867a86c300dc383435b806e1b2a1a5c0370ead0c5601b841284db00dc2bb421d806e19fa0ffc03708a107f601b865883af00dc22641d5806e10a2010c0370041074e01b81fc830b00dc0c2415d806e05720b4c03702d1058601b8160813b00dc04e4081806e020203ac03700e906ae01b81d1141643bc00081aa83a311d4261843c83572cf4256412989961102093c04d043902ae03c883480bf03a416d8b64806f074c0eb8037024e017c3ae804300fa07fc4fc405f972a3404077812701560124027800118fe017c257803703ae074c0ea88f3134e361c655810f02220994184843700723144090c1e3023728744c440ab98fe017c2578127006e34040e881d303aa03bc0b7816d172a0e9c8ba88f30752269c701810f099602ac18483251bea21fc3a98dfc80bf31fc02f86570c92075c0e881d30b0e046c09081291436265402d88f68243075c0e881d303aa09b208dc1d703aa046c09088df03a607544a7805b12f5046e08d8d0080bf110c02f4129823e3402090c1291a01017e6e48315024e06ac028803703a6075c3ae8d0103aa22b41b08cab0696314402f80c7025e1f140938d0103ae07440e98419084607548ba88e91b0e33644d3810f07d6099417f8291120e0484477434b806e074c0eb875d18fd017e1b08cab018e0d6c6d081d303aa075c46880370eba361c1a588d504d2)))) (q (q (ReplayFast.packedGroup 6 0x18fc3ef81a8820b0f6c1eb8031151e2a6c2a0808b01ae0f744ce83d1151a0ee420b8673020a1a543b3808115421a2c2d88591039616ac2dc8a9701fe186443d863f1132073c44a87df00ae24143688871030e03a435a814b0e0d04161ed83d700622a3c54d85410116035c1ee899d03960f4454683b90816041454e8aa107ca032404085910e6616ac2dc85b10ed22a5c07f873b0c3221ec31f88cd0fbe1dfc0c386b50d6e052c0c580ce8193035c1ed83d700622a3c1ee899d07a22a341dc84170c1218142ff8a91152a2a642cd80c8820b19cc1ed83d71542032e1ed83d700622a3c2d0808b01ae0f744ce83d1151a0ee420b80cb010218242ff8a9101922a62065c3db07ae033454a83d1151a0f940188a8f0b422a6c2a080d707ba26740e583b9082e102c32580d9152e16b44b380ff020a18743108a9313c2032c545870b02f202b417482dd1146241454090f70152033c0c3410586d2072c43a81bf113213f41748057026a241400980ec81b31864384887b119a22ac3be87250e761ba43b440cd87b60f5c0188a8f1536150404586050cae020454b85b30c321c243a08966819710941ff80a7028e241400b87a4819314ec0e581530e86125c3098105152618fc04387df07d20b840c489e100b6029c482408b87ae0f6c1e88a8d07ba267419d860d00622a3c0e583b90116241406489e107c6032c46780cd0266035e1eb83db0f0a2a82066c6430c1a0f6c1e883d7151a10542cd85a10b2a2a5454e8a9706ce188c3828a9915421d0c3be40cb8772105c3ef83e903120b8402b808701d1032619d81cb0c4e18b43158a9915422a4c54b87430f0a0f9439088250fbe1d5c1c7408b87ae0f6c1e88a8d07ba267419d860d00622a3c0e584150a86032c06489670b46022c4f086270c5a18ac54c8aa115262a5c3a1878507ca111443a887b108e233423886610ef9022e30683e3019a022c549862915422a5c3c281230b1903360db87e709e2348c418840701ad03261dc83dd07b60f5c4ce83d1151a0cec0188a8f019a061c07d84150196150c30681cb0212278406480d902b90426321860d0c4e18ac36a8a9915422a5c54587430f0a0f942ca88c70dad03662a1860d0396022c0648a9309e218a45508a970f0a165441840cd8a862a344ce833b0c1a072c3ea87df030a0c4c43482e513c2022c549862915422a5c3c285950c7d032e3218013002e43fc4b3403187ba0f6c1eb899d07a22a3420a83b901b200c448280cd01020cec0848187031203ec02b805b1522032c009814501fe10dc2ba876509d9032e1eb83db15420ee41eb83db07a22a341ee899d039603640188905019a020419d8109030e0624065814f0c4e27843da815d83721f9a0a7c3b907ae0f6c1e88a8d07ba26740e580d9006224140668081067604240c381890196183454c87430b8e0f6c1eb886f1456053a065c0810c1a032c0ae89e10c4e2a6455083e50e86171c437882501e60e3a0aec0810c1a0f8c0458a9302ba189454b8aa115321e143a185c710de21a441383e9106223340da85790ef90426546899d01020cec30687d5062621a40c282e513c2022c549862502110b9630686270c5a2a645508a9307ca13e20c2c7d510d213c4546899d0676183417089e10c4e042654c8aa10e86171a066c3d707b600c448283dd133a0f4454683b90816190c2c885b50b5216dc0c28a9d152e259c1b48109010e033409a87d10373348c0a7c5451535042606781870fb213f408481c513c1033e0a3830c819b0f5c1ed85b712ce16d454e83690f1216a454b83dd133a06142c8864303960f4454683b90816021c0a780cd019e06e40d4c1a9030d06e63ec83fd21ee13f4204887302120f8430b818b93c22a0405b8a92829f06140c587db1a460f7c54d403187ba0f6c1eb899d03960f4454683b9082e102c0188967029e190c2c885b50b52061454e8a970f120da40dc801301da03ac02b818b0fb20ff427e810913c2029454086eb153506e61b483190353051c0a581c113c1053e1eb83db0062259c06c83dd133a0f441dc8417010206a40dc80ed010e004c0198a4306ca0b9407d814f01fd0b96546899d06760c640c385990faa2a5c27882e48677052c0a989e10c4e2a620a7c3db07ae105c0d480ed0066290c018896706ca0364040860d07b60f5c2b68c79086e1ba437e8a91153a2a6c3c486830b4a14f40e6814e8353036404083d707b600c44b380570352004c013803301b6290c1b2917307b60f5c1dc83dd133a0f1454a83d1151a102c18681890faa0c4c2788869067644544f0433b8c1a0f6c1e883d7151a0f8c0da81b702462a5c3148537152506a606c80810c1a0f5c1ed803112ce0f744ce83d1151a10541dc8417081603ac02090990016027c006808316c6278445c8a8b02960f8c07f81a885cb1834546862b0c4627841e182e187c606da018c4150062440206cc3dd07b60f5c4ce83d1151a10541dc84170c96182430285ff15222a640a985390fb21f6c27e8d2301b20b84018811702890b864ce8a9512ce0b8407680eb0082020a170c01300660b8452140d9933a2a4419d8085120a016c29f80d90226396a06cd101002600d406c82e514850cee07d80ff028a0cec00980311486241402d853f05ca036229cc189030e016c07d80ff120a00c40a241858b5e16dc07f41338c7e) (q (ReplayFast.packedGroup 6 0x18b405b893088df130c32c445d820a12a2228c51d0a19113630180808153152c05444098c0e15aa203c2a1173a43820cbc197220d0ffe10481ed040e073c0f543e9911608121f2c00b16050f1688583c487bf0fbc1fb816c87a320d41fc816c878b149c195807487870d1c10243b9808229721d4c23303d50e3e07a8f0c86cf03c407a8ee2807708bc01d433b863a1aaa18cc3f106290c4e023844c861b0f2c2ef42e98c4a151c04040b58b6a1cd204dc6290aa901b62b989d30bea0a642d386030c521a6c040403b968e001c2458c490076153c5db809b00da02d2172c4df18910b86205841705950b7625d82690d410b464eb8a0b08f2090631481a8847b12ec25840a98152239a10cc2ed047a1034165420184ca092a0f9c4fb096a12620e7c2010f89073617a80e483870de412041bfa2162ae432441b18b8a0ac412e4133831203cc07b86650cc2198c32f8ee302663c247938f171e461f0451c8f0d22e61b8472f8f29070e06fc1a3871908b6117440b8b1308be13bc78e81b71e2a1af423b865921fe06c20dfd1731cbe1f047868b3115da2dd414e82c7041a093c40290b910da3c0c555910b00ea0cac0c791068373031c25b82e2836f12d449341b1902e02040c88110835f03dc77f41a9887a10fc2a386588317157c11f85470751062607b80f91dfd061e0b7841b02e50616021818d115e429c20d816e830709943ff41798cca40fa084c04f04be09741d083970211057620b841d0665051625d8144829f0e1c289414584d61c7a0a1c0510bae191a099c6630cca3c5c0078f08825703dc78e411381be01fa084c2ad00e9041e2d68110820b06345a0410181e603fe07b8ee281b30c1c04e825e81af154401380ea819f001c22840cd86f208f2065c5f907920622064c6530b5608fc29640b585de03a204cc3b100d20fc412e408b8d4a2054354406b87de0c5202dc37b00e900c603483b107e212fa017c487087d00b61ed83d707ba10544ce802f0ca600c405a83db07ae00bc016890500622a542a78a9b0f16152c20583b9082a0f4454683dd133a01ac2f986450a6219340e5805b0c7e1f7c0c38143028e052c0678a9913c2026425485da80b70f6c1eb802f005a24142a5805a805b00c401783d707b60f741e88a8d082a0ee420580c9019600b4547854900b500b620583b907ba0f5c1ed83d1151a00bc01880c9133a2a542f98531005a033c0c387db15d22a6c174867715421ac410c402d88160ee420a83dd07ae0f6c1e88a8d005e00c406480cb133a021c016805b81162a4a016c54715222a6c02d802d020d032e4ce806b152a17cc322853103962a6c3c58108819310544ce8653016b03ec0a080fe80d72a5432986330b3616742cf8593151e2a744b38a970a9a15242a88a911526241454d8aa107ca1ad405a810701f601aa05ac7d50fb60c4c57490fb0b1e1c14339873680630f6c1eb80311535022e30e8aa0806300bc329853107ba0f6c1eb899d03960f4454684150f1600c454c85ed0116153c2a68547120a2a3c5498611016a2a5c3908595088a1f7c43a8143108e03ec064846f08e210ac340893d0dfa2a72064c013002e05144b340b587b60f5c0188a99005e022c2a38a930c221534547854f120a0f744ce85ed0f1614c40e580b5153a1684340887b112a060a05ac02f0ca61054389836681170f6c1eb8a9115420f6c1e883d7151a0f744ce8031153200bc329864d082a0f943a1861301162a7437e83670e0a1df446490f7028603ec2b7408b8c260f6c1e883d7151a1d0c1f283dd133a17b43c5802f0a62072c20a83b9081602d44f0808b01f60324466887b039a165c09540c98efa1dfc384870b0d6a1adc54b8a8b15262a0405b84248117184c3a183e502a6050c06687d50efa43f4382870b071e2a2c17b835280631e2c01786530c9a0f741ed83d7133a0f44546808b153a00c439d87630ec22a841f280c9152217dc0658a970ad615bc07d80d70c3a07cc54940d787b60f441eb8a8d07ca00bc1ee899d077203343be87050d9d03362fb85310396232446690f710f6041c2d089050aa22a3a064c5310a9e15342a38905151e2a4c17486810c3a2d6a018c02f0c8a193406486f900621da2064c6f90191032e2cb878b005e14c432683dd07b60f5c4ce81cb07a22a341f287090c3203648ae86810d6a2a3c2a48a9281930f6c017864d0d521da2045c02f0c9a0f6c37e87490ed21aa4322864d006313142ec402f87ae0f6c1ee899d07a22a3420a80310bca18c431c85f30bda2a5454c8aa107ca00bc54e85b10dfa02041b387390c4a1c143398a9315361ad487d88cb15d21b4434a86e1116d00be1ed83d107ae2a841ee899d006217b454c85f3152a18f431d86310bca0ee420b840b005e278431380810b5e16cc4b38a9b06d22a3c54b8709151a0f9434081b102f2228417482dd0626241454090fb014a1abc168864f038500c61ed83d715420f6c1eb8a9b011600c454780c90102032c2d88a9d0d020332065c08b019202042c8810507b60f5c0188a8f1536150406b83dd133a0f4454683b9081604cc54e868101961a543b181010c322a5c2d6896701fe044c77e87750eee02b40d786d082031a540e58417081621ec08081cf112a241436888710d5e1ad45408a930e0e1a7443082d0826716440e585ab0b722a5c07f86190213) (ReplayFast.packedGroup 6 0x94a418ca350cc619a47ad425384a63d64413c6611ea5094e1298f5907cf19b47a442538f9a3cac3bf8f511eb23d1c1298f5510523cf4413800f09260af444883e7008a119c1068ead1cc60fb47194829801e296a129cf5904a6422c41342539e7a06bc7ac86df04a61f440fd86c3104f199c7ab4253801e250c13182651cc605ee12983bf0d4e05ec183474b845e2c4213fca53057a1d2c58f823504b609fc03a4825911a1272411c24d102f1afc3a248158cd23cda408cb3f08811ffe85c895e8fd3003405e477f8fce1dfa3d6c3090f5a0efa3f3c6e3035d1f9613382a114b2432450147e386fe0c1a3efc43f0d161a3c2b08a6889631f7486184b114d1026e004809a8fb71a3c533868a8fb312d44a047cd8dca06ba3a5c74b0f9a1b0a0c5c18b08791f56197861f2202184208cc32f21ca15a408c47d3845e2a1a3e8c68f11761a322d5c32f0c3e00d4308445b88f6002422d85ab0b0615523e2c415220d139630484e489130c9c2df40ed891203b2226c54708991ed63058071033908a603a822906a905460a887b520b213dc81e47b589fe13ec81643cf879e05d23d7c40f082e0eba3d3c3cb075d1e961c382a11d5d1e3e13382651cf11dbe2e18f40897b12f404a4519882e0b4a285c50b0a310956273816104a90f5e2a788e6862f0c5c3b783d703dd127e3c78fcd093e3cea3c7c7a50f1e0e2c80047a59e7e0e1c7a747a387a60a5a3cbc6e320711e3e1c483851fb91e2e207829a8f13412c8218753208d1e1e3c38e8b04ca3de23c3c2690ec239923c2c2f111c118f676980c71ca512165a9807488d3135c21e44458b061112076c485010102ee05d80ed163a103c234450d89921432253c05108e612a2227ce4d018e3b2a094c1290996074431e84a7089e264a3c0c27b03dd1ad608b86b502211dfe799866f1eb11df63718777835e1dd607c876781ea3c3a0d7c1af1e811aae0f585250d551d8e07b8e5e8dab12ec36a473789761cda3b0c26b04ce39c23abcfeb0ea63f9a3a4c66f1fd11d0e79080f7200d1d0679380ef1df51cde4ed84308e4b29ac78447218cde4032385c0ef1de91c2638486650cc23f0a384cfbb0cde4192267c9190861053650789b9029a2e8a262c4cf098a0202383c66f20491bf61b38ee48df303bc79346eb81f23f3a36bca130861118677b89e3203d052e155814b08c11b5686f88488da303d479346cf81ee3c22365cf0d01ee3f3a35bc5931e1d1ad61ba87968d631e9c21e46aba2aa1b12351c21f044201d2196c21f0442149c19680748d3b099486789128d3711e41f04687a01e1a0e07b8f288d0303d4794435986b20dc405a845a8ce7099425a80190401197625986a08033203440287b30fee42e403284310032077a32bc78b0f0e1e246134649887e2e0421e405b85e2016a323c0f51cbd18fe13384a28c7704342f544099cba03d47304115822a043c3c784088c73425c25989188c6f280c864824a8c6723ac1004631896a291c436462184fa011412f407980f229fa1edc3db0d4622022f9c54f01cd16a62d4858687db12ec135811b0fa50cde20785f2824f014c09383370a360fb4161835d04ba187605580be8c37011413c846c844f089c5a34619820a45ca30bc043164d01f603e807f04c62e92309c0f51e55090600784590482116a308c569022918367b4860781ee3c0a302c34500e917fe22f84ef08ad17de40884ab099e020228cc519010104f62f2813c805b00b43b545f5899a0cda2f9c2f5142117b623b8a248bcb0de43d145df8cbe40122edc84d0d960c9c880843e802b23944d48915002a25b22e4c04104c20e6415745c7801e026e35e847b0b56026c22c45ab8e7e285a2d3c043031a06140b786450c5a0aa422b90ef22250f4620783d0819316d40644105808604122d2c00d230114f60008b4085d314f417445a3855a1b0a2cfc393168913d61c98b4880d70db403543e18a42186a174c5fd05d10ede2d788b287530f9c1db435f891a13d2014c2ad005100ce2a8803315e10c3e03a842307510b6613387f5101a077c0f1824d04960d7c16c830b061e0f843d7459d8a6218f22cdc55101cd0b3e1358a02859b0b3c17782cd05a5035600280d48b2b03d4788458194b243240f041078c521b22074c5a7020d00e607480388a6b18a436044458b020202074c0810b5a03a21fdceef0ab23fda074c0e901ce0bd41fd4369881628fa056c36901590e4630b8444867f3c9c19f8f0e836b06d44118390888b16542228535159220c22ccca5f11fe005c4b0459787e200822c9c0f51e81163e43e88db11a6023c46b458d81ea3d5a2bfcee301e23bfa098c0f51eb102b605685a5147a04c211cc48b13a62b8c11c810b007d15e60c7839502d90d1e1a6834700e90d0e26583430e5a1526220843d0a921962136c86104da12fa1d1c3a300e915d645384b7018e213c85a8ac28adf001402080db142115b600782068a8b08e4245868e8a87063489d44b188f21a2c2d8890283ff14442838659035207fc22040bd88f212c205dc0bb13aa02f22a0d0b5213e019c21a81770cb914fe13589988a7b190c3258a6c8a73145c36045379e3a03dc80145318c8a194c2c3450d8986020227ecb7504161e8441a44f9831a043a278c40d082a0c741d744ed8b0208fa258c45b08b2125e34d809a88e3116c5be8458816f))) (q (ReplayFast.packedGroup 6 0x13962d2875b0b56098c1408f21096627d2260c1d5094703dc44641d591a2075442286ce85f7139435441d58d9e07540a980f714c63a920eac6cf0c52054c24a891903aa23a2151c4b50981054e0a9860683eb135c32c4153892a0bdc06982a30b76054c0fa86cf1166083c07b82fb080f099472f42fb82b603dc25183871e5107d607b8f09214e056c46888b31d4a3ca423c820f05420e1c16b84071e420bec2c041538b760a8c31487750d9e083c0ad80f70f72397c132811b10da07d433985130fea000400687b32152054a3dcd027029e39fa3bac2a30b7618a407b8f090cde056c8538ea51e520a842168875100a0c2c3ff4629892a0bdc06988b285470a8c468877f02010a8e2dd800f12d20a8c07b88e90c66397a151c00f22e509661cb825883ab1f0402781d5053a0a8c07b8f2309f6397c06381f30f720252151c00f0205084607b8f20819f0a8c801809b0422033c1518aad0b8f199480242118eea0a8c12980cf001245cc7fb8f691cea12d43148fcf04ca08448028299128213bc40688d5138e2aa475c40cf819e0a8c2e38f92834b099425a81a4909b39ec3a5c65f1ced033e1518f931fee2aac15187751e8200240678717a2e639d22b9c65f2011033e1518f690012033c3198fce819f12d41518f690eea3d0400487c1201225044428573201a1c5c0679005109a401a2b9c2a308b3199c80442a38256034e069806d11a100e623d80090d7a00e422c4117865e045a069c57301a62ab433288cc81a71d2c47485731352056c3b184b50cca26d47bf8f77070e0a6427780d305420a8c7588aa91ef526d600481f5896a29c410081f50c610846108863093531dd4004917304a51d2e0c485bb0c53013c3f545738e961b3a240c0090ae6120414c80398c5211c43298038934f0994126499d8cbe198474c474b933a234438bc57312761c5c3a5499d955629545728a5511d22aac3ba825300122674319800922e604cc744499d93321f044b749999fd2265e3308fe0819f013c21780cf03a926567af8f650f823dea4c8ce890cc23a4201cc5ad0c9600e212dc1e504b5262e7de866520bd0cfe335866520c10cf619e833f1e1125ee389868a928b25147b086611ec525be4b786670cbe41924b9c0f51e1125be55e907092d3125448c47e18fc225a47e4496d8716144a4b5c267070125a633387e11f8d259e7c486611f1d23c604583bb0d4d143e006850e8a33197c720409980a62d3453c83f10a320262046c9f114120234478437b86f6255a4b2c5e521fd139627286a692c703e47a849618cce198482c450780a61faa23ec50708fa157a43dca75086520ce419887a816b02d4346446988ea11a24aec2f513610e165b9807482a70dfc25a8b3900ce16f40bb815302e60e14754495b83da2e0c0f74117822e255e0f68b3703dd253e19381ec929b0a1c06b49458cde19947c046018ea619722f1c3a7009e10142f184f50c01089e03a82b5044d21264a28f388fc3197c3308fca8b2b16547a147df858e1a8a3d2c8a7096e21240468ac28f0f0e2c5d146798cee19e400f45ff90b2210424c85ff08611b4e35486a505161db21c2c3850f4919ee5bf87e08b43168436943fb88560fea114c36d045118ee30f87de84ab095421e414b82ee052a304c2450f0d0cde2658b3e85db0bb419b45ab80862b321e8c40d07a114ce1bc867a862f182418b40c98c8603220bcc67102f10f8e2d58afe86f70f5431d435186f60d420e5c1cb0a6506d61f181b4929303d43e08252928f2abc2578a4a928b03d4785493d9d4203bc74e4633896a18c45388632926f19144ae450f8a1e285a499c329117924ae07b8f18923303e4129491584ca0e1425149138dc24032486c0f504a5241e337866520b524163708ff891ff03cc77943fb87f6402a47ec66b1ffd23ee30b809f0a8523de0f8867115f923d677c88f381de3c8a477d0a70c6239d2475ce2f01de38c2474c0f71e29239e02485d5037a05ba472c55315ad238e08088e19dde237e0778f0e91b703cc80148d99cb603bc72f48d79de203bc78a48d5a01239d415184b504ca289a2e4c00d05a10e8e1cc83a30b91234e16b84df09060aa2468c0f702663c7a0adc15b0cde1b84467c0f71e4d233607b8f1e919719bc82a411b896a046c0ef48c98c0205d2463c2d709be009c03f48c5875615ec45786170baa24c245dc89f09f2137c4104721896a29c20adc6e50e4103f607e87d082af01b4245861f206d0556150815b21ae025c0aa815721b5056e403885121c2056c24e458581f2400a02dc68f00b61a2a260cb190982161245bc487165d22ce07b8e30915719c43359034914719ac72948a18cde40e244cc6e11d210b3e135811b059d1c863708720912b03dc78b8791111b19ac79148898ce23fea43ec66b201116ee07b8f0c828710c421a845f0aa616ea03dca37028601ec092487b9e7e1e447a248779ece1ede07b8f0087b728dc2bd812507b61eda0d5c1ab120521d679286db1e4d21ce166825c90e319bc335866520f106ae0ff81aa82f319bc0bc486f899a1bbc17c8161087921a604586c290cf002488e484d84d61952423c0f51e45209e07c8ffa8fcf03d478b452b8abe11c431486530a551dfe00782d084a71f9c12943e78e2e250a129cf5907ce3d64129877f104e211600780bc906b0c8418342538fce) (q (ReplayFast.packedGroup 6 0x39d406385df20121f041d48891038e094c3b781cd11f2068c7874501a00a1e442b94439801e44721b3c1fd024a403a13fcb19018e12f20fec89b13b607f413f879115e509fe00788d10fa60d9c21c8a2901ee38c488e81891cbe09fc25784bb094e3c8221cc667119d0d9e46880f311d21e4400782d108721bf2156c00f08f21cc423841fd898204ac1b385ba83af003c0fe851103ae0ab415c805308fa28a41248965010225d403a4125824a18320a9c4af0d61049609281531ff504962c98495024a003c0a985010f2a18cc73a86bf9e1e45cc486459382a6400c78786bf0b251f2602887ea8f6f08bc3e8893a892740c4330903887db010c16b84df11a6121c220818d16b9054e0a989808547227c2d984f884ff099400c89fe82a70494122815302561afc0c44125824a3fec09287b71f9e3ae43e480cf001e0a8c7fb85891c7e1f2c8048493112209fc022820d200e0fb473a47cb8dc2199c80642a38f92033c0078ff70b1240148018e3f0546040c73a47c992be1ada3dbc1250a011afe00791b28a03211448984a18cc240121b3c00f1b3906d61b38f40824b04947b287b709421622092c125036a1404007856f223a39c2280c125036a3f521dec5d713ee05bc3168186836b260400781030982128474341258b7603e407b8f170a0e1b7425084c1001e015c39d87cd1c9a3b2c829857b024a0eac3e080c706160a7415c82ad04c600dc82881e301ca1fbc3fa891b21ae1ecc04a809100c214041de81b48a0f141c0674459896a150205cc0b90dca02e437086bf0eaa29cc50384c108b240323a8d00b07f63bbc188916d0ea21bd23cad01b09823fda3a3c96120ba199c32f905a8e4f40143318ffa8d7f02e437286be8dff1b8c79346eb8fce3d22350c2670d411afe35f8ffb0dd61be6336900c8d7f260405c86e10d7d1bc679080ef1ded1bae37080b88d7f03dc50446bb81ee3c9235cc69d096a286232ac655162e2b42340c6630cda404a323c6f912b241222c2c6630cd23fb2164c66913c1070633186692021065e26f897c8173002c37887ff0172429c53981c10592161402581968b0b094c2c286e3147a1b8c0e386470d021aec74686b91d211aee2e1838b0c66269c406880b2152203c3e3874712de1aec16890208d031b8c5034647a0e6199c83b458584a6161426087668adf3f3c2608fde871f415c260900e85931ffc0e08253038e02e45398f7f0b123dec7ba86e300ee3df435c8f648383288c05cc7ff001602e40258103032f1f2c37f909b16d2070205cc7ff09e6094c1c787ff09e6094c2b7800b0de202e435f82c90aae1c9c10689cf0692065c340896d0c8d1afe35f8fd50cd23f9235fc681001602e484c838b0dc60aec81a8e8110d61afc81c40b9801602e484c8727041a1e54375896d15b51e567f58e93122a403a05cc00b21321e54375882715b60e2c4d3880d215203e480480b920051e5607c900e8adf1ffc279887485db276481a42bb8dc6277a0cbc0410ade0bb403a8321032d070602582bb001628443ca8b6f0382225a35fc9a70d7e1f2251ecfe9146b199c7f24a2b8cce4142512d0250cce408250ec66d1fd1286e3368e90942f19b48124a13801645ca4fec6331ce9276e260812a8b1316247b449d58cd24022479c6691e45236e3ba8f6e904b06f42ec4773875e0f2c3e246f98cd22752378c9fd14e6236c3788ef90dc6276a378c9fd14e623cc37c88da8d73170c1c58773104a1bc435c8c1e8df31b8c33386f891b7236c507c5151dc5236e46d89fd0982237a46dc8db0eaa27f64fe89e493c7278c3318f1e93fb27f437188e293fb27f4504c66d1e4d281e828866720a927f607789f98cda3bea4f8c5fd0bb1211e4238f5693cf3c8c07b900893cb3c5c0778ef293c7198c38549e18cda198c83c49df8cd2277a05ac0b50d1d277e336907093b7199c77d49d98cce40e2061c00b0185275e4688ffa93ab199c32f903e93a3234447047b99cea1a747e747318f721cc4243868a8c0b198c802451581de03dc77740bb801e075c5a982bf03fa0ab401b80b722fe08ac302404d801a1454026838d223a02ea39fc0072239070632281c08b1313047ba452d8dde1cfc296443980a2003c0e884791492282c861851101921624040850d0db6173421c8b5d030d270625d86d6937b02842a149b98fee08f23c5c4d70d310ec63c583b0859b0a0426984bf059a114a4dac89311020afa4d4c64b0c861762250c95f0311105e029840b082e0b4c25049698e621c6a4afc07b07b51ee63dc86e6922f139c42585d30a1920963b985c3104922364468f5e91ab01445db488d8cde142a43ac91704a520961c588248fff002c8b747b9890e1cce399868a8eeb1dd43348f6b01ee3c123bac6e30c1d1cb619091068c533dec3338f7c8c1f19b47be45ff873e0c1a272c4e51dcd177626686190ddd0cee44982bf0582220419d841506aa45fa2c0c4cb103e1cb42ee88370881144e4ee8f6e8a171b8c7be44e581de3c0a26ec04d0a1613142544193808613740c944c181a6181a05ec0010179034e46880d308f203dc07984c11dc610f448185610c06075622886c081a7075424a82f701a6054c46884c101ee38c407c825311d219bc79380f301ee1b6c0ad849505ee034c7928f291dc60c2c4af87f5219e1fdc2728e5f096a183c2ff845f12f5) (ReplayFast.packedGroup 6 0x184125886d03c620fc2f783c1054a0a7c0c0401f803e0074106811f023a1a3438a8713123d0b6601482d92009075e373846508aa28dc52084af086220ec3d8866d0dc2075a16cc42f057a0f72049c12500c600b416c809287bb09841d083e685b338fc80383a91fed024e17a80630eee00b409281631c7e0b648018ff708ca0f748059007201e3f3c049875304ce3bbc11e8e75223a068c25784ce87bb3fdc232805108da0af445a826304c2198c1d0900b200e403c80280930cda3bbc80683e70eb604a473a817713810b6680184550e76018c0a38a37095e0f7423284310fee367c6d1900b200e0b647e743dd8cda2412035c04f00d5049609282f58db6018c01686f883af3f4433f8e7c824b018c0168777024a059c0eb86692012422c331900507da3c3c0778eef042a0f0c14883d905e90f0e15a86c2842b1aa435383bf07760f743e241d79c7e018c27b87770886401c0eb8e7500863c3c3349009042a03bc777818d025204fc4d842f587a61f1210ac043057a22d43ad82610e4e0e8403a86e7045a0f0a0c0c215039504960168777024a400c02887ba824b00b4803816302ce00b43bb80630302402c801900f00a21d4c17a8fcf0cc640140928e7507f612bc78784ab095214542e9854885eb1ddc0288063088611b445a82f482a7054c1fdc2670d4217044c443e7868e0ec64c6807485eb024414dc5a3053506060168e3e82cf00b403186e10df1058e016814593aa018a096c6db20ed048607b88f2805b03dc01680630db6282204ac2f50a85024e0b18402805b226c3bb8063012603dc01684f71e2a025471884650752249c257804301e603dc7718f21031a2b9c154828f0d4a19140c08186812b13dc7188465036e397a016c0f7005a3c72049c063005a1ddc0a3812101ee1aec78e809311a219b41f68f271e421b841d8409389ee0c2c3348095028a04b404987f5080e078a049c7bd2152126424e84af0bd2024c4088e8a8127031c0c18092825b20742ba8e92812b0c2c04a87f50cda078c1328898812b059c39d84f7048a1ef48548499093a12bc2f48093012a1b8409688691d1904b6063866d1ca9025674580c71ca1024e04a8093054a04b20b3c26703c61fd43f887b3215242543d28e5e824303dc78680f7211623cc031402d91361ddc09086bb005a03dc07981671e5220747718f2107b745cc108c4d30345059e1858f290306397a0a2ce2b0306395a016c6bb06160484016877700c603dc0798f15028a3c347188465061623cc02882bd04ba059c1318ee30e3e12bc0d1414581ee3c3407b80511c6211940a286691e460af412e88b504c61c7c79084af158e1db43524145828a397a090c02d0eee018c2eb86bb061608440908a410dc203dc0798f210ffa0dfc45789f882430c2c51b84af01ee1b847188a1b04ca0482108c3e707b6290410886e10cda3fc21edc3db0dc228721f3c69507ce08442dd43e786160f6c37083e704d6078c3fa8fd3137238ea1f3c66d1ce5084651b84d10bae0e641d587710e9d00b644d802d00c61ddc459805104221eec35d830b0cc60ec4836905f0306049474543b1903a1a0a108c0510bae28dc40f84af099a1824108830b03c61fd43d986e11312286a108c6e10cda41d2016c0630eee22cc028844307621eec0168eb51daa3b4476c809106161d4c72c826b07ce21fa016c77700a21eec10880630eee22cc1d880510f761aec18583fb0eae198c7f08125052a39c43b080c7005a244454f815d01c90fee1858443012203dc72f826b03c61fd43d9898907cf12bc12a43b1946e13341ed8eb500a2175c40f8a37099a12bc7f18e711fce1d844c4830b149d0b761c58822847b08f43bd82dc875313dc232892e803312ec00c436787620982198c3fb107d0c4633486631db50be650a897914f50ab62f382fa8493219c06742438bda0202031c0630c1907f629f84b70ea61ecc44286a0839b2724592889e80c7018c0e68ffa83e715a430f889f126627220c1c18304ca432a0ebc8a714c214fa0e6c063130101ae15e8891139a11b403582608347011c22e4193930a22bc30b85d31261059e15e846d139a22440358984829316ac09fc293135e1f12094c41d02ba441a092c5dd116e19248668483032631e2048c047099a1bbc5db911d01220be429e862502ce14b415e89848123011c26686ef176e447417c853d0c4a1e32031c1fd1d7207f400780910d7e024403181fd001e04944fe9002824b07f4048813f001e1e5416888e0812304fc03181fd001e04943e98e3f223a1e4480482a7001e39d40948265018e092c7fb8807101a006433390d70f6612bc25d900d012201848038a290292129c7a04129801e2924156812921861e3c1f3413f83fa003c09f84390d7d04fe03181fd0a02033c8028e751c7e04260638265001e261c3f787f10f52425433c824b053a15b412181cd05e2243a031c06303fa3ae2031c1fd1f9e04fc0d181fd001e1afc06781fd1c7e003c73a88450f2a018c80487c10ece094a031d003096a031c27d81f30cce2144427900d21ae42d412480931312018c0a482630212094a09fc1a303fa003c09287910fa63f3c71f900906ce3fdc333900d1452075c36d8f0f1dde0cc480583fb0ae20c4409f436788f229244bd82ac83470d9c0fe800f0a0215bc08180cf03fa38fc801800f024a))))) (q (q (q (ReplayFast.packedGroup 6 0x41cc8378601020609ac74641e18032007c8158a2b03c203d412986df1fbe003c0f9894304ca45cc74341f38e0a0514330904e83c32524815413180322432090d1731d1903f60a28af70d5102463fa880d03c202441274019803e006407e82ed0f22048207ec01f04521bfc00f822901fa1b8c07a88d51eb103f600f8019026207cc11486e5048a089c36f823d0dc605141e180ef1df603f410a80f51eb208440c040fd9286447407e423d8dc60422113c01f0dc6007c00c803b026207cc11486e5048a090436f90771caa41ac83a846501de099c3a98efb01ea08f47ac8e9100a20634284822705520d14257910706121c7a120c6e3066108a633681f380321e4400f879700321e4478b80190f2207cc07a88d51e9107ce00c8791003e04c4372903b0cc240c436f80ef1de608a40f980f51e920f6c0ebc85b048a08540eb829083e700643c88e45026200ec00f86df206e03bc779824520661d4c07a81f31e92089c74042298f22198481886df0e0a09140a241f389760fea098c01f003204c411481f30dc63fa20f9c05316a60af4371846d03e626141028109045a0c52114c01f003219b409841f3857a0c144c241318f223f5403586ea824319b476140198032007c17680190cce3b4a00cc01902421bfc00f4121803203263338f228033007c15d801881771b8c83840198076007c09080bb0f2e003c371907101ea3d64028801920d6118c23980c9001e1b8c15380f51eb2014423184ef01de3bec46a911d1caa3a4413f826520ca07cc4a14019854e099c52c88d5223a395400c8e9081771e5c3718fe9017604c2090c1210e0a199c81a800f0dbe03d47ab80ef1df244747468265128625bc1ac81f388fa0d24028830508c614444cd857902da05d4114847f015d048633390351fca02ec2c6409186121f8a035c2bd112500ee01d806b003e1b8c50b403b80d6024400f86e30076042633683308123007c371801f00d607cc37281090122282207ec2651d21024604880fd003e1b7c33680f504a60f0c01680ef1df608541ec8291031e048207ec01f0dbe03f2084c06b053601ac504806b03e6007c37281090dbe007c1718253012228743368e5520d641dc82a90750cc607f483280ef1d22090477d410980d6007c0f980910dca1b7c50e866d1caa41ac83b90750ea603d44378f591d22014408443318cc64192048c443003e0af437280911126094c37182e285ff058c79342f58dbe41d2176c6e31dad0b8e07a8a0885b31b8c14dc66d1dad07ce03581678576007a0a9c1f322e504260a9800281fb132c19b844080d701ac07e8ec28123014c04840fd80d63b0400f86e3108a3b5c062c6611d9d01ae00f808b018a042480a86e32076007c249803b00d600040b38f1701fa1b7c1e180f51e920fb40778ef3042a0f6414883cd07a6063c18340fd803e3c5c07a8f4901fa1b7c81b40fd803e00040b38fd520663c5c01d8e450ea603bc77980fd205607f47408241831a089c1a48345220e0bfc30b88af045f189c0e24227803e216c2d5829303af0f341e98306831f0d14180910681fb21bc0a98e8080d73c5c0358fd50dbe1b0c07a8f4922e63a0413280fd128501ae03580f51e9106061ec8291082a1cb20b3c2bd116a09841ce830510b60ec208fcf1b0cc23c62048c01f057a11b445a88930122160414d4109803e1b8c00f80c50212211408f8791001e3c5407a82530dbe059c8b98e7e82cf3f4c1328943028b03f43614109818a047c084901d0cc24092084c9990f22003c0a290651e4e03d4129917300723a440848e54828b05140b1c6611e3d05163c8800f003e03d41299173007219847448265128603bc1a483451dea0c04120910708ee06440c78451070904861ca8834823f422c062c01f0dc6031417640378cce40d2014c00f074e013c217889304be00a415c803700ea0d148bf40c5818a047c08e8a24823f003c00f8a0b08f21b8c23880c90d150476371801e818b007c371896e81171b9400fc01f0c19018e33686632051007e00f8eb91136007e08f80c500c6047400f8007024205140358ff71f9e022c80184f70d721c5a045cff7000e01ac39f87b91082198c802822f08ce1a3c376808a828b047c35b4121828a047e031801f023a031408f80f702423c7427b8f1511a208bc49d84670d1e1a341fa845f06e2089c0b1876515a61a92090c12100c5058e117893b0f6e049638a868c818b049408e801f000e018c0b180c51fee401c7e7900304ce13dc49040c5800e3fdc8038fcf0e7e39d425d8605045e119c14e86d505c6117c0624163824a007c00380630cc619a48029009045e2242092c063023a007c08f8125000e04ac27b80f71e2a3c344928f20824b047c00f800700c604840358918823f007c46a8188823b047400f80630076181208ec01f0076234206bc7610c123f8a049c4df05ae010c0cb818d22e604a406b807e805b137c408401f805a3ae4031801f09ee024c0168777023a059c71f8465124e06dc257866d1cea4034354828f1e1e1b6c59f80ef039a3bba08ec125005a3fda00fc2f5005a04940b18e3f1fee400c031802d01261ddc00f8b4b09a618641988841107a433c4418750803f018c3bb802d012601440eb866305b211940a38da31cea40147e780c7078609940728f0f01de007c3d587a90f6242543f788391312) (ReplayFast.packedGroup 6 0x10141918ab70022441c5ab80030f6a440421e421d8182074633786711fb505d60fc84b081fb021c01b80c103a203f40ba829b11562ae40c7821d0362258a14dc0c101fa0a463388fd4847319c47ec41758dc605d43358239043a400a11cc6711ffd05d637186711f9903f60e8818f0182240c07e85610aca08e455c81750cd6414213fc10d136108e607e8fde83a308e434a81f9010e08b40c780c1092a19c433581d11faa40dc722903515721d4c34f876b1d0212dc06381b1038e21ac49f85f317bd06c6158804f03620984135c27104830e8403a41d181821b8c34a86710cd607440c789030ac215941208ab902ea2bca120c9030aca158405e8a4b092a021c7f280f908a23cf487784450b06135c2ec8187021a255a0e8cffb031e240c2b085651f9e0744804421d831e2ae4158821d00ba145c36442398dc61a1a116cc49234e01e411c41d1957205d615884510d9103060ba81d10182241c438879102f103060e880c1045a08420fcc5690c3e2bfc4be832f0d120c5c38140c183a205d41508245010e1a5419180c103de0834131866f0496201c3fc81f906720c1c3c2886f20a907460ba86e303a2090413586650ce224aa135c6650ce23ff2120c665209e08de3c8833e83a31b8c0e88211911219c44c041d18dc605d429b80fd920615940e881ff01f905d63388175042208d633288cd200905d61088175114208b623c861f0dcd05d610882a103e208b40ba82338cd6279a116c211147505d624a8245010e2ab423c8903149602f42b0856508a2115c222858309ae176434782330d8e0b2c49883f102ea062420481b91c7d084615081f10dc60c8c0f781ed04c60834125866b100e203433787f9215207e419c8307045a1c24191818f04220c641cf823509de1b2483842358f8e3d62116c66f20ed01360e8804c84530bdc19e42278002231a10cc019043108460c785ca83fb0c442e840c38bea21ba024c049018507ce164864681a7076406941e190e21f820ebc32f0c2106de05c8f5e831f08dc4a7416786c2006205cc0b90031058e35e85a6829316d41a84045808a21ca08ec18d0086004c24a8695023a16f40c281318c8224da08ec4b3031a45cc0098495214604742a9837f0d6a22bc28e89f10a7900de00c8f5f006e3dbc0988f750f2219ac7bd4131806e3dbc24a85890032223204cc79112fa15a43fd86df0032014c20b81ff0686133448b809911020d9a090d17305ae137c0c6804300fe25345734093831a04a40498148823b205c87040fd888a43ba070c4db0aca110206bc6070dbe3da2064c2a1085902de1cb862081170954237843e806f181c01b86e31ed101ae28b868d0d1e16d43c984c515aa17da02ec4c3099200be32c802f010100ee00c833a806f006400f402990c20a0456e805c803f19c43368f628033007c00c86e3006d006600c8eb100323c0c035811d003207c47b780290d5e00ec4ca8612807700643098019023a00a40358f6f0f223dd4122801f1eda003c8b98e65096a29c45728a550bce38d407380c7007618242708295121500ee529824501c20bec104803b22460c1a035c019023a183a01bc0191efa00dc00c866d1edd00ee1bf8395073e093c03a829d131900de00c884515c900a6314801980523a94014801f05b2007c37180291d86022c00c8ecb003e3b5c3338ed301ae04c2014c01f0dc600a401b8f268053007c371801f003200dc04580c9007600a402d84f7088603d4129806b1fd202dc835810901c224ec72a8465124e06dc2578e910d521a9414786df0eda1904326898281c301ac36f81448193059c01440b789ee0ea449280071ca902460708542806f19b4014c01f006e1e5c01b80190076007c01486ff0dc6016c0078949012100a600f86e3006e3c9c01b80190076007c01486e300b6003c048cfe901ea18cc12991731d2100a600f803b003200dc02d86e3001e007c83884fb01ea094c014906b0966249c22f852b047d016e3719054806f00dc78b801f0dbe016c00c80371e3a02dc00f803b0e0a058c78688291e42003c04840b7801e006400f87c1057a273412982350692198407885a31e3e3b8c03a87d30b3e063a02dc0c9006f007c36f8121003e00ec00c808b03c200dc81d81f31faa03d47a480fd000e19848188e4500021c1481b80ef1de607f48198145042a075c0c6805b02da1b0405b86c280b70a3c181839f113e016c45c8b3e83fb099c259875303fa18e443f88e51d0103f636f8fd520761c1481b82112066089c74086612062051449d80fd1286082c1eb826301de150c77942279faa1c1413289430cc2051481842118e0a240413384b30cc242a44a180ef0c0240c424d83451de6221c52985bd083e22bc34e8e8083e701ac486412183c2022c00c801f024203d412980d78dbe035c3e0800f007607cc8b982108123051407e86c315da12bc14e820d12820242108c00f007618cc00c8705085608442f3814515ee0bea108c705132107ce0078633105245cc74540d780321f0400f800f0e0a00ec21580d71fc61b7c8b98e710fb21fd43308fe10bce051417d8b3115da1eb41168319060d035e3e0800f0d2a294444291730dbe035c3ab865c8243003c0f0808b003200ec0f9863301ea094c333812083e7006401d801f01ea094c51a800f005207cc333906683e7294444286df0cce)) (q (ReplayFast.packedGroup 6 0x1a47a0876f0f0d06be02d8099046608ec29b81af0f3e0a340ad83be835f0e1c064815b01f206bc0dc85bd0e8612cc3a288570935095656c876d0d4d08ee0ad8686846704ac36542118b7a06e60c68043166a22ba064c32b051207ba04cc66f003e0264043c6e32049016e04386e3019206e402d82110cde3a42108c32303de098c37184b50466084211ac38b0b861efa119c541100a0e044e3866f0ce23d6476b81b32071016e02d8086842312d4191815b0cd6150440289c7049619bc338829d209a3b8453e907c8373021c095c6e30e91032604386e3003e1c1a043c67102b6021c04c8fcf2006403c73a8ffb096a032400681b314e23d041c5824f10860a7453e90088193033c71f9003096a056c75c82a1018e06e4803821504c625fc4e340878ec6026433885bb0256032404389808193056c07b84b513023a9479480cf05420324718880d018e06e43d980650e86098c10a4099803e02647fb41d7961e441a0d5c7c9019d067603a81d302eb06ec30b4149a0361e4481040d9884607aa060cab916be122403a4099803e23a2049c5610ff5021e006916f0311017e3af84df051a1e7c086808280bb063447380411512013632c803a8083010426b8112809703840a482e1005d007e0ad801e807727242ed889e803f07c4043801f00762c540eb403b803e0764026808703e200ec025898a8077021c00f803b00971e0413d83be8077007c0f88087009607640268742803f024c043803b01b2021c0498053068600ec4be84af0ad2433400f809900ba19c402f405d93a605d201dc093010e00ec0608755115500ee02e833f010e024c029805d0686064c11a86e30075064e332882c80bb024c04381ab00ba2e2202fce4520663b0c1678e8080bb021c049805d0c8619044378053068607c424581930dc6017c20b89b5033a1a2c388873506ee043a0c9c0930356084206cc75501820bea057c73901171c6c373402b8c4a27a432c80af087600ac088405d80ba095201dc3a7032600ea02fc053071a122c62486e30186022c261851700be1b24160823304760d54158839301b108ce3488711007d024e049823301260752148c6e31ca90756335866f0175024e04981d50a6d016e337805a812719c40494237874213e409b80748127024c00f81d5046e1994818423781a6171a0eac093043903f64958ffc81af17b451c89c50101024e04985690db6240c33888a0813703dc3719002812719c404d80931475026e04d80d68127240c2b0856503a9021e043809301fa19c416840878126021c265844112fa2cfa093c67111f9021e11b80870522171c332904f01a6049a17dc6db15f50a461488237010e14dc43e80d311550a46049814901c200bc0f8829105c3148c3604291852215a40cb89d30d860b8410c868d0dee204c3534291805a1b0c170881311e1090e287851f001a090a11bc237043909c6853909d092108de11b82710cd63f92138c093046e0524070802f0c861b8c0ea81d0846f19c4138848b046d09c604986df010e00b406b814901c200bc32185c903aa09c410788a284e319ac76982171d1908de371863a842f099410b886c8127024c0ec804d04e1055e33880d78cde1e5a049c0d7012605d206bc0930522035c0498087046e19c48198ffb207620740ab423781ae024c043866f0ce240cc11b86db207108de11b820f0c7e3fec1c3903a846f392471e881d1c95035e338866f0f2e024e06b8093046d035e06b8093010e199482780d3200900e6371803881af0874049c1ab08f2187c03685c9010e035c17d80930ade1d0c129806d04ce0e3c1c0880d100a42a485c89471406393217dc4790c3e292c0bf81a921de430c38984b085a30bec16889d685f70b44171c6e302f10b463388a3b0a8a063c40480e10dc60c8c0f791070516104c0ce839f060e0fd43618afa85373f5c32f8fd88293135434c41198c3e2bfc0a4811884e31d0c07e86e30cde19c482240fd81fa08d410ec1f103031b8c38440fd920615842b280d703aa08ca06bc4790c3e026e37184b0803f007c01b85a5010f00dc0f8808701361d54289409b810e026c01b800d22de21d2043c0d70c1a01347bc80370b92236c070802d0dc618ec241848b090e08540c08081056e148c362404d810e03f402641d787c607e40e140fd81fa075c10e86650ce21694818421d83ae199476741d781fa075c2e481f1009608420ebc0fd03e22274025cab9064607bc138840503da2adc2998075073a0c1c1fa826100960004168829a81fb03f40ba80fd0422063c34a832315de441c4ab818d0ce21baa0bac665024f19c481840fd8d2a07c407e81d7046903f634a87e902ea3a9437188a481832d54093409b8cca19c47b8404d809a007e04d81f10cde007c7b9409b8dc61832026c0370b9207c44a280370a3e1b8c2c4800d22de0132043c21d01fa05e410e80fd010e00dc06081f10cca19bc04d8fef05c6070c37342e3880a0c8c0f68ab70a66026c4ad41d781360b8a0e1d0e515fe075c17881c285c70c8c0f781ed12b60bc41b68379081a105414b830709f20eca16cc2d9087a11042b280ec85b3132426180ed0ef10b5e34b873885931e447f2421d81fa087215dc6bb20150876371823481fb021c01b869503e207e407e817505761a540ba821c857b255c88342bb8dce0a6e55c822d031e) (q (ReplayFast.packedGroup 6 0xe16179889f086e06340218385227601f4178869112cd0e168b9841d09f20634011910687031254372830306a245ca1b8c18d04ad0dbe8cc8fa513ea3ea21b6c4e305e50dae04182f305250d5624a835486cf192c32183618bb2061a1acc1c5213a095a179c18d00860bca1aac01f04250bce03f82f315cd084e0c680430dca1b7c8b9835106060e7c44f84f90b6615ac320864d0bf6180c10989ef00fd0d460c68043115e185c31385d90c9617ec2fe89c900fe008c12b434f831a010c37283a705f6185c31385d90bf617f44e4889f15ce0dd4190827300ea0f44449434582e6284c00c433d80862d642a142b1809e097412f839705610a9602181cd031a227c20583cb02d909c60c6812109be10f40208270853f063402183df069e0dbc1b584f88397031c14f82a50396018219bc2db21fd0cb63c886671f7d099e50282670e4507e636e81f884ff1d4c5d1422f84fe07ba0b9c043031a0c8c0f684f903de0de4211839f07be0c1a0b6c173045e05b2176c2ed1f5613ec7d842ed89fe13dc7db4299801e17944b2910109d90a163c880ce82d32dfc32d820681c31b644df8470818b038406286691da503860b48019018a003c25289090dc603820b4c1691d461b8c4a841699d9203143338ec6818b0314761801902d208943318ece82d30bb400c816505320a14104820508220ad40f581ed02d20cda142c01905da14940f5872f050a01d2176c01902ca0a6420582c7040a081c1a483f707de000446488c08533006458f8107a216104c14c81ea81c3234475c40c58032003c196818b0f9e271423b8221018a038414c845101020b1c08384ea818b006419f8337018a0bb2196c019001e26b419e83450f3e0cb4598830106a21b9c1a683c5066d0d4600c83450f3e0cf41968b3106022bd419b43458d86006419f8aab068a1aa43c88b6b0e52157a11dc22104750d1616380190826442c5bf8336867f003c252432d82ca0a343cf82c7065a0efa19ec6e511390cee0c6889f09f216cc2b586410b9a061a19bc8bf127900f65bf8223000e361453b832300790cc606481b8863704b41a485fe863302e400784a511a10a2e0f681ef05161a8a182c93104c10bd61ca831f060d0b6e1ba837903d90b36246805309ea2dfc24242a184c60c1213ac2751386232211dc7a103d10506112823a807b272c01e814105b50a6635184131365095655580b884771a3436680b483031b940c0421d93a6122c34585b10fb5085e35383bb0d5108564a9891d03dd070e1f181c28403064c77441d592e63cca0c9c0ef1e1106067c980f91e6505ee255870f095105564c784aa808b28b44f68fae80632184140804512e2150c01840db8bc23f2c3348b00815312fc2698b4b08a60b3406d80a8801b19ac004900906360554107831900121e4406786650cde056c802800d1d720a843f28637200e098c11d821511c100363c89003001a1a6c4778ff682ab0c6400481458f22033c71f400983aa0c6418d818100120804337815b048a08743718ed7054218dc131826705ea41ac374814502f5002610087910cde016c0c986e31caa3b5c82a8009053245cc277815504a5064e33281931c9d08063c88217040219bc3718ed720aa3a4415086728403085c3c8866f0dc63b5c82a8e551d220a8425a800914e2080210bc255041e19bc3718ed7042e3a4212ac66f03e20954371902500da1c2212ac3371c85060618c875503020c6418d8255214e083c006866f0dc641543188e9084ab0c6c0c08319214e09543359021003e23d212ac20f0a4214a400686650662095414e86e3020e162a0c0c31903e20cec0c08aa903a90cee3378290867313345254337803e23aa198ce7f0d363a2218dc05b1ed219bc02d850a863319c40ab8ffa856f146c15b86c4862b1f44183425584ca24e202dc05b0202095402d88e0847319ac11c43118dfa03bc2bf419f833e24c4449419f8c82189c0cf82fa860b0e9c32741418ca6050217dc3a7009e05ca171c5310b521552170cb63060d0b4634b89a0832700248b98192859303bc79242c18cde03bc37f42bb8dc63a4213dc31b0b7d09ae3858f1e84ab016c33786ff01de08ce3718efa8463255c1ea81d68423452c2ec41d78bd617c422041b180ea108c118405b80b606c40eb821103622bbc1714211836206bc02d41b180b62ae4332866b03624024802818f05621b0a0d8c18900b62ae425181b1031e23420ebc1af006b00241918405156e1b8c55c81ed16ae04e401a8470835f0c8c55b840515720474096c1d716ad0476193853303d902ee130826b04b9016e08e805b0cde19c433587970f2202ea08ec05b0ce219ac08e8ffb0f22402208ec671112902661648fd480b7016c36f805b0cde08ec00f815b00b619bc0d786cb21ca026414680c904c61b6c096905520d60e1c07c84b31eb208443df409980b60264337811d046608ee36d900c84674394131832f02b6007c0d7812d070e093407b880508b2397a0d7c6db2049047636d8fe88133016c33786db20a9016e02d815b003e07c404c8233035e0c8c37181ef0f3e098c33588cb0cde19c4384907720e241ac81c8aef0966429c72a82351dae3d6408e9074835f0aec29b823b0466016c064809902b606bc338866b1ff6402413d828d04a909ee0678e3f02b6007c3b590070ea6429c75c811d038e) (ReplayFast.packedGroup 6 0x2e414f80a5014e0ccc1c084f8814f0244018807b0ad200ac8b98351072e01ac0c68043083a26c411b83770115029603d80310122007c05c802b00d60a7c8b988c506a20e841cb827304a201d43648fbf014a13e411b910906fa004438d87dd03c102961bb871b0cce3f0a048c03122e6272444f8375117a10fa03dc03100560634021909d016202440b7807b1352159412b4091805600c48b980b106a20e5c0a9818d008201ac0de809f0cb243b40e6407b80f600c4058802b1642007c0c690a7008605bc2ec86250d923efc3348fac80f700ac8b980b106a209444de403180560634021807b139213e401888c50af60e6456f83ab055e22bc30b83290b9e02942b5807f0ca6138a018c07b09f22724015806b031a010c04880311642079c1cb83a1016e192c30185fb0ace2b9c179816f111601d41bb80a6816f00ac03d89c90062079c1d0839709f2063402180b70a862b9c10983b909c601d425f8329014a15ac4d4816e816f00ac03d89c90062079c1d0839709f206340218273050201d4194856b0ca626a4271814302dd00c6048807b139200ac0c68043137600c4140813106c100c603d84f90086063404889c9137600ac1b3856b065e02e4194806b15ce084c158803109c5024603d84f9139200ac0c68043213a45cc05b83510742032c1b3856b065201d41398090819719042fd818680f700ac03d909d22e60cf409b88c5016e09041a8407b8056063402180e3050201ec4628131030e17644d489bb04ad01ee071827d04e600ac081807b027605aa03dc103214e032c03d80e304e60334461806b053e00ac0c6804304ae079c12880a702de21742fd85d90c8a189438d86c9028e0782053c02b031a095c0f38251214e010c0de813503ee1b1422680a700fd07de431804483cf22bc30b85fb1049040e85380cb00f6038c13980cd11860634021857b07560e8c161861706ea227c0ad8135008902c62bd83ab0c2e02c4081416b935201d41d088ae826b429c09a807f11721a4a0a3c8c31352123c348414380fe04d604f810281c700ac0c6854315ce084c04e84e3097e0f5c0508102819700ac0c6827904da2b9c109833d09c60276325860304ad01ee0c6804301722c842468279067a26c2015c18d008609c401588af02de212c1f98420805709c402185d3005605ac182402b8c2e0e8411585cd04e201ec88e80cb169a09e4139801900ea00ac00881a30bba15dc174813b1392158c3ce402b8c2e0e8411580cb169a09cc03a835704e209e400c803700f612fc131837f0ba616f488e806b031a010c0098507046e04dc184809d065227242a9803f09ce01fc071802b026a3f040f187f111623ef43a28fc4826b050c8cc81e30eb214ec3f988830ce219bc33285a10de640da01fc079076e00fa065c61707420dfc11585d304e201ac0c6804300ae051c07d82510a862b9c17784af099a10a41eb807501d2004c2838bb7027208dc1ab832903ce0a7c4e4830906ee00dc2a980cb026a050e3389014826b050c61988410ce207dc40d82fd1ff5032e2c88fc11f42050c8cc8c33107a0b7c44186f50de619f410d88010c6a28bc1fe88a9026a032c395870d129509c603d911d031a010c1c681a304e20ba4170861705e20284128913a85e318745a642e181620d744c2427182de02cc425413f9f463e9c7d286551f3d04a6094813e848309cc12042138a86153c57341dd8032186c035818d00860a24051840d07be0b1c1f4910682f742541268b3282e70f4410241639f0a19b47c740a3875e05b2035c18d00d60e9c17d834f0c2e189c4c2911d016224c2035c163068a010c0b981dd0426010c1a28173031a2d2c269911d00fe068c051854b10ce00940bd86e300d61c220eec01f06863ed20b9c34502e60774205841506420e54170417384260bdc0b9800d068a1b8c0e88791068105ce0b9861704e2010c0c6816f0b9a1b941aa8617073e010c0c6816f0af20c7403a82f3077203741748597017d0bae44f882109f105ce88e818d008605cc44f84f90b661b7c19d856b013e134403f4173a23a1b941a2818d00860c74190832505d627240b9854315ce027c268856b0b6216bc17880750b560e7c1e88867004a22bc174838485e344740b98543013e0bac4e4832515ce13441b5856a82e70bac4e48553068a0c947e0832106121b940b9826305260c0c17982f10b9a189c257856b076e16c4349836f0a26429c01b42eb868a05cc190831d223a1b940c68043117a0e041498303081e0bcc17582f106ba0ba40b690a7071a230c1c24381831a010c2a1833d013e26c487f836b881e28821aac89f09f216cc36f856a86074474021818d02de0c0c05984ac860722bc1ca81dd04e3010c36f8303067507760b1834502e60634021801f1f6a13341b54163831a05cc0b18495069e084c1c086e522e60d441ca81dd09f20e7c03a8379026e1b7c3718711113e0d541a2827105262b9c2d58437214e028405183858d221b140224271870213e424a86e522e60d441ca8163073e01d41bc86df0dc61c44109889f0b661a3413841dd808644ec88f807e82c710741c0818d02c62a248834163892a0e04372917306a20dfc44f82f30426135c32c834506aa1b7c27c86e30e220d3c257841d081e06340218eb3070a16f40b781dd0c5a441c0b1833d1f0e098c36082ed2205)))) (q (q (ReplayFast.packedGroup 6 0x4840a9812904921b141769103166500fe0c68043004e01ac01580110172098c0b6837f079a0ebc0ad8041095e3ed401d85bd030e190c320803f09c60a1c36e856b048d010601f8027002202e4035818d008605b41e6802b075e056c759803704c601fc17982a9146e0a4c03a824922e6008c7da8227139213e40658309065215ac32181870b7a078c3fa90a9093a13dc7d6403f804e01ac0c6804302da0f3401583af0c8a1d340c3403b8f7e2cca018c02b00d617640dc4027831a00c4015909d00d6185c3b9837f002202e4013830904c601740ad81e302f61fc2018d09d031a010c018809d00bd00c60de801101724274013888f0612429c131806b031a010c018803b007e0d6404085530082037c2b5807f06521c0425784d90a8e22e401086930d8a01340ad9199027e3ed2026c77510ed00fe018803b002202e4035909d004e223c1e98309031a010c329803f084e1b741bb81cd0aa615842d7804d00bf009403f405d802201ac306404da14e098c008806b095e1a4c37080b90c1a056c8cc804980c63e7a022c0b903ed00fe008802b00d6063409489af02a60db201dc03b223900c60de8011017201ac01383d3213a429c015818d008606e42ec911d013e02cc03f8b4b085204a44d785630652272445e85b90d160adc0fb4027a13a0044015806b031a227c15180270ace441c20e841505261b741d7861703ce06f426e4027a13a0044015806b031a04a41478027013a22ea013c89f005601ac0c6804300fe037c01391730cb2027c47383af0c2d009e021818d00fe227c151856b0bf605bc012c09f22e500460c68043002200940b781bb004e108c19382db09f1009e01288af031a0044021816f037600ac84e806b0ee60e6c02e8ae70772439404e8075064e0baa012c0310022427402d802b00d6063402185bd004a190c2ea86270c4a185c1bf803f15ce439425780c9075e01247da8fc100fa017c24d802710a900fe01286270c2e0dfc31285d50b7a004484e805b005601ac0c68263051a0a241d7840d0092441c1978fc11f0e09344058027901e009a012c011213a0634012864b0bf6095a012c04515ce004401f80dd004a00c42ec808105460c9c0e9817508450116008803f01ba00c484e85fd0156176406485c5033900fe0128031002242740c68043227601fc14685fd009a138a012c011213a0634021864d0ca6010406f807f0a8e095c012856b09f2442457f403180220634021803f0ba600c42638112806300c401fc011223a00ac035818d008605bc198803b816627da018c011223a42742e6808103460044279805b0546175c035818d01d20a7c88e90a705d2009405086c9008a25a406d40278d9e0292012c18d227600440218327084606ec1e880be802300ac035818d008600c40128027227601fc1468289037217f401d84e3002244742e98be908520bac09c81e5007e272201dc5fd0c8a131c2ec401180860634013807f006244ec146802b00d6009414481b90bfa138c01d911d0022028c20683df220e07940b9403b80860634013807f005601ac012913b051206e42e9842905d22ca435a4027804a00c4015806b031a010c013854f00f2439419885fd05d60cac041803b049201ea041c027004a01ac01583310bfa01e42a780311352138c1e3816513920cf4578407d813a0f1c12b403b804e01e4872854f004a00c4015806b031a010c19d832b0076235403dc0a3081e03aa01dc02700f2447403e8010804f0bcc01380eb0c8a194c03d4027805601ac0128ae7051206e4018818d008609248b98bb717d2008c14f89c9019615ac2d8859d011500960c68043007645cc041807f004a009a041c043031a020c32085fd030d020e2578083050600ec8b9818d17d2016c0218bb71d6601ac124803100560bac193842303a60f444578617164616f406a81a11f6a126c363885105da435c4568096804f00ec021806b176e0a7c8b9818d17d2016c12480310046009c4e480cb0ad616c4074871b1f5a198c33686911f91020e01d91730a8601f601281ea807700c40c68043007601f432586530552061c2eb84e3051a05944ae854280fb00ec03dc031031a010c12b81870bf615ac1978aff09f20de4883403b8062063402186410c8617540b7862d04ae27dc2b58af5026100c606480310076013432185d5115e0e9419b84f9064e108c03a809501b10136021818d009a135c03f8551087900ee064848903620e9445785cf0baa03b421f81f5087900c6064802b00d606e401885dd0ba60b62018c02b00d603240dc804322e606341a889a904220ebc311840d07be00c41168be9015d00c601d806b019200ac8b98351075e103c2d5818d008606e4108864501d60fc41ef840d0c460dfc2de805b0ad200c488681dd174e441c168871b03e500c67da807d166500ae0c68043005600c403d80910aca029c30b816f07560e842ec8645016200c4048856900d6029c30b83ab008606340b785bd06fe154c03d8121003e00ac05c80371f6a3f0404184af0936213c42a8879101e029418586f51f7a1d4c7e240a59f2e1d147ce408380860634053816f005600c404885650c2e0eac2ec86250c46029404140a780f645cc015818d118a0d441d0841b0c8a029c058d0ed1246030457840a780f600ac0189173118a0d4420d862d0c560e5c048856900d6) (q (ReplayFast.packedGroup 6 0x1a045cef900ef19ac003404f861a0eb201ac3490cf5001e0038101000e238400380af0d3e0c4401a8077015e013c27a808a800f02bc34f8006813b029c08a4007806a001c1af80ae800f02dc0008035015e001c205840d0572033404e812c819b02dc00080350572097405781e5016e000401a82b904c20fbc10240b78006013c057803507fe047455c835f155609bc09682b907de096a057c0b90069025611280b481171014057403f816e070a01ac03500773c2401d8a6a806b00d47d6808b1f6a025401f80418dc61b7c2588708807f00d40458fad1f6a0254100808b007e075201acfad0116064c7748041006a033a065c8151e6103065328fc2808306bc7c980f900823cca045c08b01823f0c065832d1f59032e04580c10cda3f0a060c08b01231b8c392402b8cce00aa045c0b9012202e4166808b037e2742026c2210099022e04580b8817f14bc03c8fb2817739ac0088ee8813b027405d40a7814e43fa05bc11903f10276027809c80f319c403c405d881a0172004c2f7001102ce86684cd106e0552058cf0b109203bc0088eea815f067c2f140ab87c61f52053d1010b5a08fa052c1e50412073c10340a1883a105414b85c480b326dc5bc8b9f125225dc5d080590335027e316862b09d5027613b8258812f0864361409589823e4a048c0530a060894346835b0d9a1062045c2cd0eed01ce4f980731259020e206841d05961b0a03fc21f03d501f63708fc280f7087471c4079888614bc3318fc880d710f421f84d50cb1017e4ce8e950cce3a5a02ec40b07ee15f2026c6cd0d1901263368f9a808b052c155899f02b2268a020cf0903263ba42028a6a807f3e847da8011009e10141d38e6b036e1b7c01d8fad0fd638dc15086e3096a18547dd803f14de031c08d879b041a117c347403f8fb21fd40f181df0612083418a403b888600c6532802b8dc63f0a013c00d1f2100961918337021d008e57d80da802301ac01580270a86084c0128023002213e401d833d0c2e1ebc0758031081a01f2018c011004e13e419e818d007601ac01580250ee6185a008c023004a009c1098ae70a8600ac035803f0bfa0204313861709e21e9c2078011067a01f40754011804a01ac015803f004e084c0118ae70bfa02043138617002213c41e583330df62722011c025004e2b9c3258643054600fc4d484cd0062008c30b80451392158c02081c4808b008c30b8025004e2b9c32182a3007e01340ed4023806200940138ae70c860a8c01f81db0a860044015806b09e20f2c3d38333081e158c2d58023139100c6012802715ce190c151803f03b60044015806b006223ec4e484f10796158c199403f804a00ac03588af079606e2018c5b70546042c008806b004e429c321802515ce150c17481db11f602841e581cd0d921ccc0224025802202e4013821315ce00942fe85d501020a8c01f909d031a0ee459585d700ba00c42de84af00be154c1db85b101721b84348815b1f6a428c024405f802201ac013821315ce00942fe85d501021b7401f82a3039a0f2c47d917280bb00fc01285d5004e084c008806b22e6196447d81530736073201fc027042600942ea801100d600fc32c8153054900fe0138ae7095e004405c80250bae056c7da85bd0936213c84f806b0dba0a942a984351f4100c6013821315ce00942fe85d501020a8c2eb8543002201ac853824901d605745868030804b009c1098ae70a860044035818d008605bc01d8025214e09240c280eb013a190c0ae8b0d062600c60a984e2804b010c0c6816f007622bc1d2839b004e00940189173007e2724026c375070100fe00880b90056009c573803b042601ac32c8569086e18b40ae833305960dcc1bb86c70d2607da01dc02704262b9c2a1889f09f20a8c301833d010206f4075841d21fd00c6457839b002201ac01280310dba0732018c8af074a0e6c021818d02de009c1098ae7002201ac30180310666158c586808109c618b44fb4031804e2b9c3018329144215aa012c043031a05bc01380250a85009e015806b004e102c01888af074a06e2018c03f002200ac013840b081e0a4c13180b900d616f401886410c4e189430b837f07e2013425784df00821b1c01d807900be017203cc079031a01ac01580110062013401386410816103c14984df0082190c12486fb04ad01e6035802b002202e4131803f0b7a00c4313861706fe0134257802707e2189401d86c70c86103427c8079049243fa03cc8f700bf1efc11c403b80763ed2026c0270062189c30b837f0c46190c32280110056010c0c683df081a01ac03f804d00f201ec27c807d00be0aa203ed09d21fd01ee131830922321c0438d80b900fa01ec0e8407d81722ccc12688050fda183203dc00d049a202c114881905f901e6021818d00f100c60c680430062192c2fd85fd00f3272403f837100bf008c8b9405d81721b6c3628aa2809b429c12482a8806300fc008802b004e102c207829300620e9430b81bb02421b74020c40d08160044035833305d500fe008802b004e102c2078293081a01ac0c68043223a06b42698b4b0b9a174c03f81050a96008c04089c909f2158c88c4027805601ac0c68043004e05b41e683af077a01042578027002202e4035818d008605b41e6802b075e056c759837f02fa098c7da803b0b7a05bc0c3862d007e) (ReplayFast.packedGroup 6 0xd401182e30e35005600b80b92216000c00f8007069a041c00a802186560af200ac0170172008c01a82e322160054880834d020e266c001859b05ae1b8c382801f000e03ec1a386a300fe07b401080a5000201241bd8441095e1534305885f09d21b841d783cf07d61aac0fe858f008a009407e865f20863f647238fff20960e1c17c40458cd2198c2c281c1008a0e1c83d4049802e02e41a686a303da1b8c1a3807f014a000400f80070dc20162022c663011a21942258123015a2e3a00ac0170172442c16b80350006007c003843f00d6159410a837b0cae01141a6899b220e0cac1a3807f0042029400086e1002e02e4885801f000e000c21f803500d60dec883832b0d4615840118587066e10f428685f303521b8c38282110ee6028c0248663105e00547274049893e21ac5068ba316f22e645c589b712ee07242fc81230721011600b80b9006a10fc2b0910b05ae008c4154035806a005c05c910b0046190c32284910c3e0b5c21e800301ce1b8c00f8007220e0cac02486e1008a1c6c05c8347069a01fc052800100b3028c3bb40458046190c32284910c3e005c05c89930dc614e421e86e1062e442c883833705ae190400f8007085618ac42e80b90dc20ed438c800100a213f40528831008a03444fd849f029a016439e87890cbe4102024c0b922160b5c32186e3000605fc08386e1069a1c6c42e862b01722b04052800102de1dda01ac0170172442c01186430c8a124430f82d7087a12bc21f86e30006007c003817706f6043408386e1018a07bc1a682630e3614d44fd829b004a019c3d9880d13fe09347ff838720950096741865f1d09008e00b80b92216000c00f8007001e44343e7821f0092009401a80550046160c3c1809f0c4a02ac16b871b009e14141a34023831611d40498022806b062c23a80b901261f3c1f2851f04861a8c32c819904ad008e0118080804b005c00f80070006003c049802511a212848064025817200d419180d50049012600b818b08ea024c3c881ff09d601242c1896e809319642868440804f009c370804880d3007c003808f1f0500fe00f86c3007d012e0038162807f3e643348026805f27ac01340238cb2064412b4017803e005c3848fbb003e1b8c0998f92802f007c048801f007e0302001c01f0022000c05f801712e6008a016cfbb0cc63eb2011c25314663cd43c886631e61005e00180bf0022007c00b802304a60ce40654023800602fc00f8972802f000c05f801f002e004407d86e1018602c436d8b4f005a094c7e0800700363ef416e8007003628040db4017800602fc00f80170b92030200bc02f095e008c00b8803000602fc00f80c31f6a00441298007006e012c0588f87155e21643cc896b1f79012e00f8011000602fc0c0402f800602fc00f8a4b0181005e0118003017e007c0038263002e1b7401782e5050e012c36182cb0432103405a402f805e098c00b86e50dba000c05f801f00221904003836912a62c6c3a786230c4a43bc0604023800602fc0114017802e1d7c26f8197167d005e00180bf002e008e011803f88f2187c2584017803e000c05f80b10022030c1298b4f002e240c0604017800602fc00f800701f615a47e0801b05ba3ef2001c0110192000c0c7830f005e005c5b38b710efe059c197803f028208941a68ba7058e0fe434682d50dc2071c389862e807f4334086875c802f000c01786411012004400f803f1f82085403480b100de1b8c00b406f803e00fc001802f0c86063c39a80c10a8a00bc321818f01920c3c20780110b92240c05e8479149608bc34890ff111e217c087402f8f1600bc32c89a480d3004400f8180800701bc370806f0dc6007c001803f1f822024064801101621dac00bc017008e02ca00bc00700d2071c5a7801700e63cb47c5838904fd01ce1c38ba30ea63ef2038c00700e5005e5a781c7000e005c7c1406f800602bc0f084691686194200bc00700d2005c5d187531f2d000e064910b006602a40018b1f03e5000e064910b015202ac16b80330022007c00386e3000600045b386e100d22c7c4fd80b310d6127c0e382d517162e845cf867502a1000e371910b01560b5c0198b6715560324008801f000e10ac88e800300de176c052807103d601fc08886a3068e158402e86e109fa082c0e382c710621c6c022853115e212444fd81c710d6127c02c403396ce1f3c0c5803301264434007910b155601bc052807104ae444c0424071821a01c4220406f83de01bc8834035864600d206ac10712ad0336776808f82563e1c05c86e306463fa45b8899680e72cec7c2401b9dda007c7c34017870e0e2c79740158b1e01cc00a801b002e166404788ec8033155c00c86a30f8601d205fcb670031025e20986a303d5020e0418097016902de05c81410d0102be0bc80be81531a8c06c40a1814207ac0f685250f4645542078a56814f0acc1628074811721ec1254077885e085a029c00700a628c405781f100ee049a029c0af00a6238203bc6e30045014e188800703e2105c03b80a900a60afc1d38275112501de00381f1014e28c420b80b7014e28c4003805b03e201dc15f8893019a26d203bc077011603c47ab40cd819a09cc34282d2814f029c4f240cd800e07c420b80b700b60afc44989b522fe09cc1c182d2816f001c3359009015f03cc04540a78ce2))) (q (ReplayFast.packedGroup 6 0x232c3fb80070dbe00043378efb20ea2b2c2ac906b086a00a425a82ba806f001c01ac05b0063000427240278d961b8c7f48997004e3d9402d8f870dc63fa4252800f0cda0072017c31b051500b63e78221043e003c4aa804f09fa172a015c00f013e01740e240278d961b8c0ec80b90e92009600082008047000c00e4005800a00f2010cb7f0a4e0c7c054401d80022792002c0b904f6001411180130ab6272c05381690405006e19f80b8802b1f5c05c401181e6000407f40098006000447f86cf0cd60004004879111e9002602d89da8007000c338803a8007000c05c80090dc61b6c11280010a4a07b40268334801319b400087408007278c000c01b000208f400080090c0a006a000c0010012000c01280b8801303e4001c00911a2000a004c0010012000c4c0866901722dc4195818f002a004457940158002002400189810cda02e411280f7024a3c9a008c0b900322e9a001c003002200547fb80010172000c371832316e2018a00ac009000202e40018ff50dc60c8c80c8b710cc2405a008c0090022005451d401b802a002451d40158012000405c86e306462dc42494011800202e400886e306462dc40844011800202e43028b71065e02dc00081f1000e3f3c00886e11cea000405c860516e20cbc8058001002a19b4331801b0ffe3ae471f8001002a19b4331801b017218142818263031e12940108b71065e0c2407d84651b4600742a9811102ee064436b84af09761b4c803401d818e10cc41c883b107a1ea43d890951106157400e898900c2092c37a836509720f240e5401b9e8202e4371832316e23d72008c0010172004400d8b710646009c0118f40804f00440c480010172006c012cb7106461d9a011c0110311008605c88bd1186100200dc0010172008400885270002006c05c4021800200440048b1f0efa07ca00dc3230eed00661638018802b095400040098002002400981ab0eed004e05c83231b09002600080b9001e129446880090cbe19840018001002a4024009900c801300040078003002a02e425280092009004e00780b9135a0a6400b840b05ce004a00bc00f017226b41a38b310fbe2bb200ac00f01722dfc36f83230139004e05c8107001e07c4003802103e2001c05c8415052e08ea004c31900030054009805b000200340048017019e006c011815b0982393482b820f029d008e004805b0b11006e00b80130002003402d801501f2094c00884c11d0d005e0098001001a00543c884a2800300542218001002619ac04c800101f60334009805b000215bc00a401380023e1c39280150046004c0db801701f625cc79980bb00363acc0d28fbf0022000400a86e30dbe1c242408082803725cc79981b30029004e07d8013002a006c011cfb50f2200ac7df401b8646005c25a86e303de098c2a08fc3109e199c24c815f1f7d005e001801500023e847e9805b0cd60034260814880030054001800700b619ac33780010292409424a86e30f29000600a80010022001c337866b002e006c3c888468037415404d8f1c802f0044003866f00b6125426082530ece1b8c3684001802a001c337805b00361e440008e911d0e13043718e748003005400d85a50f22001c00b815b0cde016c00180230e12415476b8481098212d472a900d059e083c36f906b0236098c156821700020e4c12f40238f22008c78e87910135008e2d28791002e001c0ad805b098212d437180cf1d7238fc167820f0db63c3c803811b01ea098c03b82528037001c337866b20e21b8c4f34017800e016c2d28036802b005c33880151475005e392801582ae00c2009c0bb03a9000e009801f002a0954001806d1f59000e00a82550006078422d81f68007005412a801f00263eb400a800308f60a141f080388027005412a801f0886005c00f81b7003e001c001801504aa004c133801b0916187c4e98565052a19b4012802700fa3f04185800704ce3f1401181831cdd009e221800700963e2c3708022804b110c00a8255003e001c012804b0dc63e0a012c01f000e000c00a82550026099c00d89d30aca122c30f8295088600940118fbc804b1b9401340239f823f143b487531566111c2248abf092e2b1200dc443002a095400f802c8027198c00a8255003e008c00d801313ba01e437186db1f2a0c2c7e040138036008c336801504aa004c001801f0916187c7e0807b036e0c2c03480250dc639a2012c01f002a095433680130916187c03d86e11f8a3f0462484cb1f6a12bc00d802308860c2c132823504a62a2475984f7144e0a74371803e8037008c336801504aa004c001801f000e03ec0128c49091612bc265861f1f6a3f0403d86e11f8a00bc129801b1cd606dc1328234805f09540128c4909963ed44e98553095e122c5448eb309ee126442788790de61c7434540258cc6110c4ee807900e239b437086e3005e060c7e240238886005412a801f002f15140164015802e02e400a8b710efe0c8c0118107163e28ec33489e68047005c00a80b900062dc41958503003e001c8aa8ba7044a04940224015804600540f980170172442c001801f000e009415a82c70069011605c801f000e07b419180a0804b005401186c303e50056001801701720094885801f000e00544d583e5006b041c010c02100e9009600f80070ad2046408b4015802a005c05c910b05ae) (q (ReplayFast.packedGroup 5 0x62c22f800f094a13ec42680c7097a1572017c0b90046006c00784a515561462013c0b9001e12948b980330621007e01180b9001e129401991730369006e01180b90f9e07ec3619008803300ac0b84015800e02e43e7820d0316117c00784a5221a2aac221879100a2011c1a58019002a16541348e7b000e09a43a5401981721e4400784a51d76197c75e4015800e20cc4ff88070f5214642ae874a8027002405c910b06460d2400980210579002e011801f001e00c42528031003e00e40058019002a000400d802f11b1006e018801f0072002c00c80150002006c4688eee8037003c18880f30e2d005600a80010de2009c000801b1dea283c3718040804f00045558027018a031c02b80370dd215642b880f30036237c00786e3027a038432980e711ba04bc17f4037806e1b7c164403781e6237a013ce2f004e393c0798e3f0cc20a42013c02701e638fa00ac007001e000455586950076117c00a823f0abe1094277803d006e015c13484bb007e393c32f8e530f2226b472684e101ca289c33b89350112287a01fc46b04d500f6716846b1d9d00de000800f155600ec22f8015006e38ac2358e8880772aac000803b001e0c448b988d88077001c36a803b04d212ec14e84310d6620ec3d8885300ca18f43c886c509de0d8c227403b800e09a439b4037a2e60c42017c34900410066018801f003200bc01b4019800200dc11286e30442008c598831112de0bd400c403795da008a017c2250079002e003801f006200e401d855700162c245b3802f0002008c598829d014e2744371831f060e0dfc3aa824f0e8e1c8401b403b80760c0401e803b005e002c56780a7063e0004471403b807e009c01f822503d200bc0058acf058a104c5b3829d00020d4c0038263034e00ec5858045011500ee01d804588be005201fc001007a1b8c135803f01de01063308efa807f198c4b78a73023d00f600089d0806f000c01b805e8077001c12586d5101a1184575402f96fe000402689d08027041c205910b00260c8c3cf802e8073000446b403794e60072014cb7f05160c7c04b40278dbe1b8c5bf8094803f00c4000805b1dd2016c0c94009848a001e0148037004e001c01c801f00123fda01cc10111c200de0138007006e00a43378086806f009c011800703e20102014c0270052001c000866f04660b0400340298052009c0048e3f006e001c28381268013009c00381f1001100de00381f10012000c0a2801c8053009c001801d00521e4400080528053001c01b800303e200a400080091dde03bc00e8f1d01a63c3a014c6e30dbe001c01b820f00521fd4000866f1df61ab483a4029800e) (ReplayFast.packedGroup 3 0x44000800d000d000601280b903b200d40db800b00b600940008003221a008a001c00300860c42001c0030ffe0c42001c0050172000c00e800f0056238c33d86e5063e075c00b4005800a00243ff8776800b02e40048b670ffe001400983108013002405c8023155600541a480210052004c01582310dca005e00b8310802b02e4011800f094a234400a401781724434016805102e20844311862509d5005600480b900461f3c0fd818b001e1294886802d002a006c75d865f0cc23af475f86c5003e035c00b816100aa065400c401b804600548018007005e008c00d8027054e1abc05c87cf041a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40378 : (runProg 6 (evenMask 217) (s40378,get4 s40378 0) p40378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h120 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s40378 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3514,Z7704,(R u65 Z24 65)⟩,⟨Z979,Z5253,Z979,Z979⟩,⟨(R u32 Z1633 32),(R Z5837 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R (R Z6648 u41 41) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3810,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1131,Z5418,Z1131,Z1131⟩,⟨Z1854,(R (R Z6076 u41 41) u105 105),Z1854,Z1854⟩,⟨Z2645,(R (R Z7002 u41 41) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z472,(R Z4798 u127 127),Z472,Z472⟩,⟨(R u121 Z1284 121),Z5554,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z1997,(R (R (R Z6266 u41 41) u75 75) u105 105),Z1997,Z1997⟩,⟨Z2988,(R Z7311 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z690,(R Z5041 u127 127),Z690,Z690⟩,⟨Z1477,Z5720,Z1477,Z1477⟩,⟨Z2223,Z6460,Z2223,Z2223⟩,⟨Z3236,Z7555,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3589,(R (R Z7750 u41 41) u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,Z5283,Z1017,Z1017⟩,⟨(R u96 Z1654 96),Z5866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6700,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,⟨Z1160,(R Z5442 u127 127),Z1160,Z1160⟩,⟨Z1901,Z6124,Z1901,Z1901⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7057 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z4846,Z518,Z518⟩,⟨Z1339,(R Z5577 u120 120),Z1339,Z1339⟩,⟨Z2022,Z6310,Z2022,Z2022⟩,⟨Z3066,(R (R (R Z7378 u41 41) u75 75) u105 105),Z3066,Z3066⟩⟩,⟨⟨Z724,Z5092,Z724,Z724⟩,⟨Z1506,Z5744,Z1506,Z1506⟩,⟨(R u48 Z2259 48),(R (R Z6506 u41 41) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R (R Z7590 u41 41) u105 105),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3641,Z7786,(R u65 Z221 65)⟩,⟨Z1040,Z5313,Z1040,Z1040⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5976,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),Z6833,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z351,Z3878,Z351,Z351⟩,⟨Z1189,(R Z5487 u127 127),Z1189,Z1189⟩,⟨Z1950,Z6168,Z1950,Z1950⟩,⟨(R (R (R (R Z2834 u115 115) u117 117) u120 120) u127 127),(R (R Z7130 u41 41) u105 105),(R (R (R (R Z2834 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2834 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z614 u75 75),(R (R Z4900 u120 120) u127 127),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1376,(R (R Z5649 u120 120) u127 127),Z1376,Z1376⟩,⟨(R u48 Z2047 48),Z6368,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,(R (R Z7437 u41 41) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R Z773 u75 75),Z5157,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1531 32),(R Z5773 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,Z6564,Z2310,Z2310⟩,⟨Z3393,(R (R Z7615 u41 41) u105 105),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3708,(R (R Z7819 u41 41) u105 105),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5376,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1820,Z6032,Z1820,Z1820⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6935,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z391,(R Z4750 u127 127),Z391,Z391⟩,⟨(R u32 Z1215 32),Z5525,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z6220,Z1970,Z1970⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7172,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z648,Z4944,Z648,Z648⟩,⟨(R u32 Z1425 32),(R Z5692 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z6414,Z2177,Z2177⟩,⟨Z3191,Z7495,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5209,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1574 32),(R Z5810 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2346 u105 105),Z6608,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3460,(R (R Z7667 u41 41) u105 105),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3521,(R (R Z7714 u41 41) u105 105),(R u65 Z118 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5260,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u32 Z1642 32),(R (R Z5849 u120 120) u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6658,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,⟨Z1138,(R Z5430 u127 127),Z1138,Z1138⟩,⟨Z1859,Z6092,Z1859,Z1859⟩,⟨Z2674,(R (R Z7016 u41 41) u105 105),Z2674,Z2674⟩⟩,⟨⟨Z498,Z4803,Z498,Z498⟩,⟨Z1307,(R Z5562 u120 120),Z1307,Z1307⟩,⟨Z2006,(R Z6276 u75 75),Z2006,Z2006⟩,⟨Z3005,(R (R (R Z7325 u41 41) u75 75) u105 105),Z3005,Z3005⟩⟩,⟨⟨Z695,(R Z5056 u127 127),Z695,Z695⟩,⟨Z1485,Z5726,Z1485,Z1485⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z6468 u41 41) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7572,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3614,Z7757,Z175⟩,⟨Z1022,Z5293,Z1022,Z1022⟩,⟨(R u96 Z1658 96),(R (R Z5870 u120 120) u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6712,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z336,Z3862,Z336,Z336⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨(R (R Z1920 u97 97) u117 117),Z6140,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2783 u114 114) u117 117) u120 120),Z7070,(R (R (R Z2783 u114 114) u117 117) u120 120),(R (R (R Z2783 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u9 Z525 9),Z4854,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1349,(R (R Z5583 u120 120) u127 127),Z1349,Z1349⟩,⟨Z2026,Z6320,Z2026,Z2026⟩,⟨Z3075,(R (R (R Z7382 u41 41) u75 75) u105 105),Z3075,Z3075⟩⟩,⟨⟨Z738,Z5107,Z738,Z738⟩,⟨Z1511,(R (R Z5749 u120 120) u127 127),Z1511,Z1511⟩,⟨(R u112 Z2273 112),Z6516,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,Z7596,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3656,Z7792,(R u65 Z231 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5334,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u51 Z1773 51),Z5992,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2476 112),Z6853,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z356,Z3882,Z356,Z356⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z1955,Z6178,Z1955,Z1955⟩,⟨(R (R (R Z2839 u115 115) u117 117) u127 127),Z7143,(R (R (R Z2839 u115 115) u117 117) u127 127),(R (R (R Z2839 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u9 Z619 9),Z4906,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1397,Z5661,Z1397,Z1397⟩,⟨(R u112 Z2061 112),(R (R Z6376 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3137 121),(R (R Z7454 u41 41) u105 105),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5182 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1535 32),(R Z5784 u120 120),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R (R Z6574 u41 41) u105 105),Z2319,Z2319⟩,⟨Z3399,Z7621,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z275,Z3733,(R (R Z7824 u41 41) u105 105),Z275⟩,⟨Z1105,Z5394,Z1105,Z1105⟩,⟨Z1831,Z6044,Z1831,Z1831⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6960,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z403,Z4760,Z403,Z403⟩,⟨(R u32 Z1221 32),(R Z5531 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1974,(R Z6234 u75 75),Z1974,Z1974⟩,⟨Z2946,(R (R Z7220 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨Z659,Z4957,Z659,Z659⟩,⟨(R u32 Z1432 32),Z5700,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,(R (R Z6424 u41 41) u105 105),Z2182,Z2182⟩,⟨Z3205,(R (R Z7515 u41 41) u105 105),Z3205,Z3205⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5217,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1578 32),(R Z5815 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6616,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,(R (R Z7671 u41 41) u105 105),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3528,Z7719,(R Z139 u75 75)⟩,⟨Z993,(R Z5267 u127 127),Z993,Z993⟩,⟨(R u96 Z1646 96),(R Z5856 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6672,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3829,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1142,Z5434,Z1142,Z1142⟩,⟨Z1869,Z6104,Z1869,Z1869⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7020 u41 41) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4811,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1327,Z5567,Z1327,Z1327⟩,⟨Z2014,(R Z6292 u75 75),Z2014,Z2014⟩,⟨Z3018,(R Z7348 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z704,Z5064,Z704,Z704⟩,⟨Z1490,Z5730,Z1490,Z1490⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨Z3318,Z7579,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3618,(R (R Z7776 u41 41) u105 105),Z185⟩,⟨Z1027,(R Z5303 u120 120),Z1027,Z1027⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5930,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R (R Z6772 u41 41) u75 75) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z343,Z3869,Z343,Z343⟩,⟨Z1178,Z5464,Z1178,Z1178⟩,⟨Z1927,Z6150,Z1927,Z1927⟩,⟨(R u51 Z2792 51),(R (R Z7088 u41 41) u105 105),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z588,(R Z4867 u127 127),Z588,Z588⟩,⟨Z1354,(R Z5597 u127 127),Z1354,Z1354⟩,⟨Z2030,Z6332,Z2030,Z2030⟩,⟨Z3086,Z7414,Z3086,Z3086⟩⟩,⟨⟨Z742,Z5122,Z742,Z742⟩,⟨Z1515,Z5753,Z1515,Z1515⟩,⟨(R u112 Z2280 112),Z6532,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,Z7601,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3663,(R (R Z7799 u41 41) u105 105),(R u65 Z238 65)⟩,⟨Z1070,Z5353,Z1070,Z1070⟩,⟨Z1798,(R (R Z6002 u41 41) u105 105),Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R (R Z6864 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z374,Z4733,Z374,Z374⟩,⟨Z1198,(R Z5508 u127 127),Z1198,Z1198⟩,⟨Z1959,Z6186,Z1959,Z1959⟩,⟨Z2861,(R (R Z7153 u41 41) u105 105),Z2861,Z2861⟩⟩,⟨⟨(R u9 Z625 9),Z4916,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1408,Z5677,Z1408,Z1408⟩,⟨(R u112 Z2074 112),Z6392,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3158,(R (R Z7461 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5186 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1549 96),(R Z5792 u120 120),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z6584,Z2335,Z2335⟩,⟨Z3436,Z7641,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z282,Z3756,(R (R Z7828 u41 41) u105 105),Z282⟩,⟨Z1122,(R Z5404 u120 120),Z1122,Z1122⟩,⟨Z1843,Z6054,Z1843,Z1843⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6975 u41 41) u105 105),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4773,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1238 96),(R Z5541 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1978,(R Z6244 u75 75),Z1978,Z1978⟩,⟨Z2965,(R (R Z7250 u41 41) u105 105),Z2965,Z2965⟩⟩,⟨⟨(R Z667 u73 73),Z4984,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1446 96),Z5705,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2186 u105 105),Z6436,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3210,Z7533,Z3210,Z3210⟩⟩,⟨⟨Z936,Z5224,Z936,Z936⟩,⟨(R u96 Z1600 96),Z5826,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z6630 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,Z7680,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3559,Z7739,Z160⟩,⟨Z1010,Z5277,Z1010,Z1010⟩,⟨(R u96 Z1650 96),(R Z5862 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6688,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z328,Z3842,Z328,Z328⟩,⟨Z1146,Z5438,Z1146,Z1146⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6114,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,Z7032,Z2749,Z2749⟩⟩,⟨⟨(R Z511 u66 66),(R Z4825 u127 127),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1333,(R Z5571 u127 127),Z1333,Z1333⟩,⟨Z2018,Z6302,Z2018,Z2018⟩,⟨(R u121 Z3041 121),(R Z7364 u75 75),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z716,(R Z5072 u127 127),Z716,Z716⟩,⟨Z1501,Z5738,Z1501,Z1501⟩,⟨(R u48 Z2249 48),Z6496,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3633,(R (R Z7780 u41 41) u105 105),(R Z189 u66 66)⟩,⟨Z1031,(R Z5308 u120 120),Z1031,Z1031⟩,⟨(R (R Z1759 u97 97) u114 114),Z5956,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),Z6816,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨Z1185,Z5479,Z1185,Z1185⟩,⟨Z1942,Z6160,Z1942,Z1942⟩,⟨Z2797,(R (R Z7121 u41 41) u105 105),Z2797,Z2797⟩⟩,⟨⟨Z606,Z4880,Z606,Z606⟩,⟨Z1360,(R Z5624 u127 127),Z1360,Z1360⟩,⟨(R u48 Z2039 48),Z6352,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3104,Z7422,Z3104,Z3104⟩⟩,⟨⟨Z749,Z5146,Z749,Z749⟩,⟨Z1519,(R Z5764 u120 120),Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z6548,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,Z7610,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z261,Z3670,Z7804,Z261⟩,⟨(R Z1089 u81 81),Z5368,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6014,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6894 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z379,Z4742,Z379,Z379⟩,⟨(R u32 Z1206 32),(R Z5520 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1966,(R (R Z6206 u41 41) u105 105),Z1966,Z1966⟩,⟨Z2866,(R (R Z7157 u41 41) u105 105),Z2866,Z2866⟩⟩,⟨⟨Z634,Z4929,Z634,Z634⟩,⟨(R u32 Z1414 32),(R Z5683 u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z6402,Z2156,Z2156⟩,⟨Z3181,(R (R Z7472 u41 41) u105 105),Z3181,Z3181⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨(R u96 Z1559 96),Z5805,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2342 u105 105),Z6596,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3454,Z7656,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z289,Z3761,Z7838,Z289⟩,⟨Z1127,(R Z5412 u120 120),Z1127,Z1127⟩,⟨Z1847,Z6064,Z1847,Z1847⟩,⟨(R u51 Z2635 51),Z6987,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4779,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1255,Z5548,Z1255,Z1255⟩,⟨Z1991,(R Z6254 u75 75),Z1991,Z1991⟩,⟨(R u121 Z2978 121),(R (R Z7274 u41 41) u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z676,(R Z5020 u127 127),Z676,Z676⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2199,Z6450,Z2199,Z2199⟩,⟨Z3226,(R (R Z7547 u41 41) u105 105),Z3226,Z3226⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5242,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1606 96),(R Z5832 u120 120),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R (R Z6638 u41 41) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,Z7695,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3515,(R (R Z7705 u41 41) u105 105),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R Z983 u81 81),Z5255,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u32 Z1634 32),(R Z5842 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),(R (R Z6650 u41 41) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3813,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1133,Z5422,Z1133,Z1133⟩,⟨Z1856,Z6080,Z1856,Z1856⟩,⟨Z2646,Z7003,Z2646,Z2646⟩⟩,⟨⟨Z475,Z4799,Z475,Z475⟩,⟨(R u121 Z1287 121),Z5557,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2001,(R (R (R Z6268 u41 41) u75 75) u105 105),Z2001,Z2001⟩,⟨(R Z2998 u114 114),(R (R (R Z7313 u41 41) u75 75) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z692,(R Z5046 u127 127),Z692,Z692⟩,⟨Z1479,(R Z5721 u120 120),Z1479,Z1479⟩,⟨Z2232,Z6462,Z2232,Z2232⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z172,Z3595,(R (R Z7751 u41 41) u105 105),Z172⟩,⟨Z1018,(R Z5284 u127 127),Z1018,Z1018⟩,⟨(R u96 Z1655 96),(R Z5867 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6704,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z333,Z3859,Z333,Z333⟩,⟨Z1161,Z5451,Z1161,Z1161⟩,⟨Z1906,Z6128,Z1906,Z1906⟩,⟨Z2780,(R Z7059 u75 75),Z2780,Z2780⟩⟩,⟨⟨Z519,(R Z4848 u127 127),Z519,Z519⟩,⟨Z1341,(R Z5580 u127 127),Z1341,Z1341⟩,⟨Z2023,Z6312,Z2023,Z2023⟩,⟨Z3067,(R (R (R Z7379 u41 41) u75 75) u105 105),Z3067,Z3067⟩⟩,⟨⟨Z735,Z5097,Z735,Z735⟩,⟨Z1507,Z5745,Z1507,Z1507⟩,⟨(R u48 Z2260 48),(R (R Z6507 u41 41) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,Z7591,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,Z7787,(R u65 Z225 65)⟩,⟨Z1041,Z5314,Z1041,Z1041⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R (R Z6841 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z352,Z3879,Z352,Z352⟩,⟨Z1190,(R Z5493 u127 127),Z1190,Z1190⟩,⟨Z1951,(R Z6170 u75 75),Z1951,Z1951⟩,⟨(R (R (R (R Z2835 u115 115) u117 117) u120 120) u127 127),(R (R Z7138 u41 41) u105 105),(R (R (R (R Z2835 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2835 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z616 u75 75),(R Z4902 u127 127),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1380,(R Z5651 u127 127),Z1380,Z1380⟩,⟨(R u48 Z2048 48),Z6370,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3121,Z7439,Z3121,Z3121⟩⟩,⟨⟨Z774,Z5160,Z774,Z774⟩,⟨(R u32 Z1532 32),(R Z5775 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6570,Z2315,Z2315⟩,⟨Z3394,(R (R Z7616 u41 41) u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3710,(R (R Z7820 u41 41) u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1095,(R Z5381 u127 127),Z1095,Z1095⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z6939 u41 41) u105 105),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨(R u32 Z1216 32),Z5526,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z6224,Z1971,Z1971⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R (R Z7181 u41 41) u75 75) u105 105),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z652,(R Z4951 u127 127),Z652,Z652⟩,⟨(R u32 Z1426 32),(R Z5694 u120 120),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,Z6416,Z2178,Z2178⟩,⟨Z3193,Z7499,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5211,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1575 32),(R Z5812 u120 120),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2347 u105 105),Z6610,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3462,(R (R Z7668 u41 41) u105 105),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3522,(R (R Z7715 u41 41) u105 105),(R u65 Z126 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5262,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1643 96),(R Z5851 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6660,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z309,Z3826,Z309,Z309⟩,⟨Z1139,Z5431,Z1139,Z1139⟩,⟨Z1860,Z6096,Z1860,Z1860⟩,⟨(R (R (R Z2675 u114 114) u115 115) u120 120),(R (R Z7017 u41 41) u105 105),(R (R (R Z2675 u114 114) u115 115) u120 120),(R (R (R Z2675 u114 114) u115 115) u120 120)⟩⟩,⟨⟨Z501,Z4804,Z501,Z501⟩,⟨Z1316,Z5563,Z1316,Z1316⟩,⟨Z2007,(R Z6280 u75 75),Z2007,Z2007⟩,⟨Z3006,(R Z7331 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z697,Z5058,Z697,Z697⟩,⟨Z1486,Z5727,Z1486,Z1486⟩,⟨(R (R Z2239 u75 75) u105 105),Z6472,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7573,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z176,Z3615,(R (R Z7769 u41 41) u105 105),Z176⟩,⟨Z1023,(R Z5297 u127 127),Z1023,Z1023⟩,⟨Z1712,(R (R Z5871 u120 120) u127 127),Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R (R Z6724 u41 41) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z340,Z3863,Z340,Z340⟩,⟨Z1173,(R Z5460 u120 120),Z1173,Z1173⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6142 u41 41) u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7071,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z531,Z4859,Z531,Z531⟩,⟨Z1350,Z5584,Z1350,Z1350⟩,⟨Z2027,(R (R Z6322 u41 41) u105 105),Z2027,Z2027⟩,⟨Z3077,(R (R Z7404 u41 41) u105 105),Z3077,Z3077⟩⟩,⟨⟨Z739,(R Z5111 u120 120),Z739,Z739⟩,⟨Z1512,Z5750,Z1512,Z1512⟩,⟨(R u112 Z2274 112),Z6520,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3353,Z7597,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3658,Z7793,(R u65 Z232 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5336 u120 120),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u51 Z1782 51),Z5996,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2477 112),Z6855,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z357,Z3884,Z357,Z357⟩,⟨Z1195,(R Z5502 u127 127),Z1195,Z1195⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨Z2841,(R (R Z7145 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨Z621,Z4909,Z621,Z621⟩,⟨Z1401,(R Z5668 u120 120),Z1401,Z1401⟩,⟨(R u112 Z2065 112),Z6380,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3138 121),Z7455,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5183 u120 120),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1546 96),(R (R Z5785 u120 120) u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R (R Z6575 u41 41) u105 105),Z2329,Z2329⟩,⟨Z3432,Z7628,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z276,Z3735,(R (R Z7825 u41 41) u105 105),Z276⟩,⟨Z1114,(R Z5396 u127 127),Z1114,Z1114⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6964 u41 41) u105 105),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z404,(R Z4767 u127 127),Z404,Z404⟩,⟨(R u96 Z1229 96),Z5534,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1975,(R Z6236 u75 75),Z1975,Z1975⟩,⟨Z2958,Z7226,Z2958,Z2958⟩⟩,⟨⟨Z660,Z4959,Z660,Z660⟩,⟨(R u96 Z1440 96),(R Z5701 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u105 105),Z6428,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3206,Z7518,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5218 u120 120),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1580 32),(R Z5816 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6620,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,(R (R Z7672 u41 41) u105 105),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3531,Z7721,Z141⟩,⟨Z999,Z5269,Z999,Z999⟩,⟨(R u96 Z1647 96),(R Z5857 u120 120),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6676,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3830,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1143,Z5435,Z1143,Z1143⟩,⟨Z1870,(R Z6106 u75 75),Z1870,Z1870⟩,⟨(R (R Z2680 u114 114) u120 120),(R (R Z7021 u41 41) u105 105),(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩⟩,⟨⟨(R Z508 u73 73),(R Z4812 u127 127),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1328,(R Z5568 u120 120),Z1328,Z1328⟩,⟨Z2015,Z6294,Z2015,Z2015⟩,⟨(R u121 Z3028 121),(R Z7349 u75 75),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z706,Z5065,Z706,Z706⟩,⟨Z1497,(R Z5731 u127 127),Z1497,Z1497⟩,⟨(R u48 Z2243 48),Z6484,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3320,(R (R Z7581 u41 41) u105 105),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z186,Z3619,(R (R Z7777 u41 41) u105 105),Z186⟩,⟨Z1028,Z5304,Z1028,Z1028⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5934,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z6786 u41 41) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z344,Z3870,Z344,Z344⟩,⟨Z1180,Z5471,Z1180,Z1180⟩,⟨Z1930,Z6152,Z1930,Z1930⟩,⟨(R u51 Z2794 51),(R (R Z7100 u41 41) u105 105),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z590,Z4868,Z590,Z590⟩,⟨Z1355,Z5603,Z1355,Z1355⟩,⟨(R u48 Z2032 48),Z6336,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3092,(R (R Z7416 u41 41) u105 105),Z3092,Z3092⟩⟩,⟨⟨Z743,(R Z5137 u127 127),Z743,Z743⟩,⟨Z1516,(R Z5757 u120 120),Z1516,Z1516⟩,⟨(R u112 Z2281 112),Z6536,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3378,Z7603,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3665,(R (R Z7800 u41 41) u105 105),(R u65 Z239 65)⟩,⟨Z1071,(R Z5359 u120 120),Z1071,Z1071⟩,⟨Z1800,(R (R Z6004 u41 41) u105 105),Z1800,Z1800⟩,⟨(R u112 Z2481 112),(R (R Z6865 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z375,Z4734,Z375,Z375⟩,⟨Z1199,Z5514,Z1199,Z1199⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,⟨Z2862,(R (R Z7154 u41 41) u105 105),Z2862,Z2862⟩⟩,⟨⟨Z628,(R Z4920 u127 127),Z628,Z628⟩,⟨(R Z1409 u75 75),Z5678,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2136,Z6396,Z2136,Z2136⟩,⟨Z3163,(R (R Z7468 u41 41) u105 105),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5189 u120 120) u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1556 96),Z5794,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z6586,Z2336,Z2336⟩,⟨Z3437,(R (R Z7645 u41 41) u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z283,Z3758,(R (R Z7829 u41 41) u105 105),Z283⟩,⟨Z1124,Z5405,Z1124,Z1124⟩,⟨Z1844,Z6056,Z1844,Z1844⟩,⟨Z2628,Z6980,Z2628,Z2628⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4774,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1241 96),Z5543,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1988,(R Z6246 u75 75),Z1988,Z1988⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7258 u41 41) u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z669 u73 73),Z4993,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1450 96),(R Z5706 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2187 u105 105),Z6440,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3222,Z7537,Z3222,Z3222⟩⟩,⟨⟨Z941,Z5225,Z941,Z941⟩,⟨(R u96 Z1601 96),(R Z5827 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R Z6632 u41 41) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,Z7683,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3561,(R (R Z7741 u41 41) u105 105),Z161⟩,⟨Z1014,Z5279,Z1014,Z1014⟩,⟨(R u96 Z1651 96),(R Z5863 u120 120),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6692,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z329,Z3847,Z329,Z329⟩,⟨Z1147,(R Z5439 u120 120),Z1147,Z1147⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6116,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R Z7037 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R u9 Z513 9),Z4827,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1335,(R Z5573 u120 120),Z1335,Z1335⟩,⟨Z2019,Z6304,Z2019,Z2019⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7368 u75 75),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z720,(R Z5087 u127 127),Z720,Z720⟩,⟨Z1502,Z5741,Z1502,Z1502⟩,⟨(R u48 Z2253 48),Z6500,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,Z7586,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3635,(R (R Z7781 u41 41) u105 105),(R Z190 u66 66)⟩,⟨Z1035,(R (R Z5309 u120 120) u127 127),Z1035,Z1035⟩,⟨(R (R Z1760 u66 66) u97 97),Z5960,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2463 48),(R (R Z6822 u41 41) u105 105),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,⟨Z1186,(R Z5480 u127 127),Z1186,Z1186⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨(R u51 Z2804 51),Z7122,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z607,(R Z4882 u127 127),Z607,Z607⟩,⟨Z1371,(R Z5631 u127 127),Z1371,Z1371⟩,⟨(R u48 Z2041 48),Z6356,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3105,Z7425,Z3105,Z3105⟩⟩,⟨⟨Z764,(R Z5147 u127 127),Z764,Z764⟩,⟨(R u32 Z1520 32),Z5765,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,Z6552,Z2292,Z2292⟩,⟨Z3385,(R (R Z7612 u41 41) u105 105),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z262,Z3672,Z7806,Z262⟩,⟨(R (R Z1090 u81 81) u117 117),Z5371,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6016,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z6910 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z380,Z4743,Z380,Z380⟩,⟨(R u32 Z1209 32),Z5521,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,(R (R Z6208 u41 41) u105 105),Z1967,Z1967⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7159,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4932,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1419 32),Z5684,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u41 41),Z6404,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3182,Z7475,Z3182,Z3182⟩⟩,⟨⟨Z894,Z5198,Z894,Z894⟩,⟨(R u96 Z1560 96),(R Z5807 u120 120),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2343 u105 105),Z6600,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3455,Z7658,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z293,Z3762,Z7839,Z293⟩,⟨Z1128,(R (R Z5414 u120 120) u127 127),Z1128,Z1128⟩,⟨Z1848,Z6068,Z1848,Z1848⟩,⟨(R u51 Z2636 51),Z6988,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z459,Z4784,Z459,Z459⟩,⟨(R u9 Z1257 9),(R Z5550 u127 127),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z1993,(R Z6260 u75 75),Z1993,Z1993⟩,⟨(R u121 Z2982 121),(R (R Z7276 u41 41) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z678,Z5023,Z678,Z678⟩,⟨(R u96 Z1457 96),(R Z5713 u120 120),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,Z6452,Z2208,Z2208⟩,⟨Z3228,(R (R Z7548 u41 41) u105 105),Z3228,Z3228⟩⟩,⟨⟨Z967,(R Z5246 u127 127),Z967,Z967⟩,⟨(R u32 Z1627 32),(R Z5833 u120 120),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),(R (R Z6640 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3509,(R (R Z7698 u41 41) u105 105),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3517,(R (R Z7712 u41 41) u105 105),(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u115 115),(R Z5257 u127 127),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1636 32),(R Z5846 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z6652 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3816,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1134,Z5423,Z1134,Z1134⟩,⟨Z1857,Z6084,Z1857,Z1857⟩,⟨Z2647,Z7005,Z2647,Z2647⟩⟩,⟨⟨Z478,Z4800,Z478,Z478⟩,⟨(R u121 Z1293 121),(R Z5558 u127 127),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2002,(R Z6270 u75 75),Z2002,Z2002⟩,⟨Z2999,(R Z7316 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z693,(R (R Z5053 u120 120) u127 127),Z693,Z693⟩,⟨Z1483,Z5723,Z1483,Z1483⟩,⟨(R Z2236 u105 105),Z6464,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7569,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3596,(R (R Z7752 u41 41) u105 105),Z173⟩,⟨Z1019,Z5287,Z1019,Z1019⟩,⟨(R u96 Z1656 96),(R Z5868 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6708,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1162,(R Z5453 u127 127),Z1162,Z1162⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R (R (R Z2781 u114 114) u117 117) u120 120),(R (R (R Z7061 u41 41) u75 75) u105 105),(R (R (R Z2781 u114 114) u117 117) u120 120),(R (R (R Z2781 u114 114) u117 117) u120 120)⟩⟩,⟨⟨Z522,Z4850,Z522,Z522⟩,⟨Z1343,(R Z5581 u120 120),Z1343,Z1343⟩,⟨Z2024,Z6316,Z2024,Z2024⟩,⟨Z3073,(R (R (R Z7380 u41 41) u75 75) u105 105),Z3073,Z3073⟩⟩,⟨⟨Z736,(R Z5101 u127 127),Z736,Z736⟩,⟨Z1508,(R Z5746 u127 127),Z1508,Z1508⟩,⟨(R u48 Z2261 48),(R (R Z6508 u41 41) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,Z7592,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3653,Z7789,(R u65 Z226 65)⟩,⟨Z1042,Z5330,Z1042,Z1042⟩,⟨Z1770,Z5984,Z1770,Z1770⟩,⟨(R u112 Z2474 112),(R (R Z6849 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨Z1953,(R Z6172 u75 75),Z1953,Z1953⟩,⟨(R (R (R Z2836 u115 115) u117 117) u120 120),Z7139,(R (R (R Z2836 u115 115) u117 117) u120 120),(R (R (R Z2836 u115 115) u117 117) u120 120)⟩⟩,⟨⟨Z617,(R Z4903 u127 127),Z617,Z617⟩,⟨Z1388,(R Z5652 u127 127),Z1388,Z1388⟩,⟨(R u48 Z2050 48),Z6372,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7440,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),(R Z5164 u127 127),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1533 32),Z5776,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2317 u41 41),Z6572,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3395,(R (R Z7617 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3716,(R (R Z7821 u41 41) u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨Z1101,(R Z5389 u127 127),Z1101,Z1101⟩,⟨Z1822,(R Z6040 u75 75),Z1822,Z1822⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z6952 u41 41) u105 105),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z400,Z4754,Z400,Z400⟩,⟨(R u32 Z1218 32),(R Z5528 u120 120),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6228,Z1972,Z1972⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7195 u41 41) u105 105),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨(R u32 Z1430 32),Z5696,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2180,Z6418,Z2180,Z2180⟩,⟨Z3202,(R (R Z7505 u41 41) u105 105),Z3202,Z3202⟩⟩,⟨⟨Z920,Z5213,Z920,Z920⟩,⟨(R u32 Z1576 32),(R (R Z5813 u120 120) u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z6612,Z2348,Z2348⟩,⟨Z3463,(R (R Z7669 u41 41) u105 105),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7716 u41 41) u105 105),(R u65 Z127 65)⟩,⟨Z989,Z5263,Z989,Z989⟩,⟨(R u96 Z1644 96),(R Z5852 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩⟩,⟨⟨Z310,Z3827,Z310,Z310⟩,⟨Z1140,Z5432,Z1140,Z1140⟩,⟨Z1865,Z6100,Z1865,Z1865⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R Z7018 u41 41) u105 105),(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩⟩,⟨⟨Z504,Z4805,Z504,Z504⟩,⟨Z1317,Z5564,Z1317,Z1317⟩,⟨Z2009,(R Z6284 u75 75),Z2009,Z2009⟩,⟨(R u51 Z3008 51),(R (R (R Z7336 u41 41) u75 75) u105 105),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z702,Z5060,Z702,Z702⟩,⟨Z1487,(R Z5728 u120 120),Z1487,Z1487⟩,⟨(R Z2240 u75 75),Z6474,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7574,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3616,Z7770,Z177⟩,⟨Z1024,Z5298,Z1024,Z1024⟩,⟨Z1723,(R Z5872 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z6741 u41 41) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z341,Z3866,Z341,Z341⟩,⟨Z1175,Z5462,Z1175,Z1175⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6144 u41 41) u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2786 u114 114) u120 120),(R (R Z7075 u41 41) u105 105),(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩⟩,⟨⟨Z565,Z4860,Z565,Z565⟩,⟨Z1351,(R Z5585 u127 127),Z1351,Z1351⟩,⟨Z2028,(R (R Z6324 u41 41) u105 105),Z2028,Z2028⟩,⟨Z3078,Z7411,Z3078,Z3078⟩⟩,⟨⟨Z740,(R Z5114 u127 127),Z740,Z740⟩,⟨Z1513,(R Z5751 u127 127),Z1513,Z1513⟩,⟨(R u112 Z2275 112),Z6524,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,(R (R Z7598 u41 41) u105 105),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,Z7796,(R u65 Z233 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5337,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5998,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2478 112),(R (R Z6856 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨Z1196,(R (R Z5505 u120 120) u127 127),Z1196,Z1196⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨Z2843,Z7146,Z2843,Z2843⟩⟩,⟨⟨Z622,Z4912,Z622,Z622⟩,⟨Z1404,Z5669,Z1404,Z1404⟩,⟨(R u112 Z2067 112),Z6384,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3150 121),Z7457,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5184,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1547 96),(R Z5787 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,(R (R Z6576 u41 41) u105 105),Z2330,Z2330⟩,⟨Z3433,Z7634,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z277,Z3739,(R (R Z7826 u41 41) u105 105),Z277⟩,⟨Z1116,(R Z5399 u120 120),Z1116,Z1116⟩,⟨Z1839,Z6048,Z1839,Z1839⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6965,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z405,Z4768,Z405,Z405⟩,⟨(R u96 Z1232 96),(R Z5538 u120 120),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1976,(R Z6238 u75 75),Z1976,Z1976⟩,⟨Z2959,(R (R Z7231 u41 41) u105 105),Z2959,Z2959⟩⟩,⟨⟨(R Z665 u73 73),Z4969,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1444 96),(R Z5702 u120 120),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2184 u105 105),Z6432,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3207,(R (R Z7524 u41 41) u105 105),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5220,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1582 32),Z5823,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,Z7674,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3533,(R (R Z7734 u41 41) u105 105),Z158⟩,⟨Z1003,Z5272,Z1003,Z1003⟩,⟨(R u96 Z1648 96),(R (R Z5859 u120 120) u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6680,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3831,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1144,Z5436,Z1144,Z1144⟩,⟨Z1871,(R Z6108 u75 75),Z1871,Z1871⟩,⟨Z2734,Z7023,Z2734,Z2734⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4816,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1329,Z5569,Z1329,Z1329⟩,⟨Z2016,Z6296,Z2016,Z2016⟩,⟨(R u121 Z3029 121),(R (R (R Z7355 u41 41) u75 75) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z707,Z5067,Z707,Z707⟩,⟨Z1498,Z5733,Z1498,Z1498⟩,⟨(R u48 Z2247 48),Z6488,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,Z7582,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z187,Z3620,(R (R Z7778 u41 41) u105 105),Z187⟩,⟨Z1029,Z5305,Z1029,Z1029⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5942,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z6799 u41 41) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z345,Z3871,Z345,Z345⟩,⟨Z1181,Z5473,Z1181,Z1181⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨Z2795,(R (R Z7111 u41 41) u105 105),Z2795,Z2795⟩⟩,⟨⟨Z591,(R Z4872 u120 120),Z591,Z591⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨(R u48 Z2035 48),Z6340,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3101,Z7417,Z3101,Z3101⟩⟩,⟨⟨Z747,Z5139,Z747,Z747⟩,⟨Z1517,Z5759,Z1517,Z1517⟩,⟨(R u112 Z2285 112),(R (R Z6542 u41 41) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,(R (R Z7605 u41 41) u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z244,Z3666,(R (R Z7801 u41 41) u105 105),Z244⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨Z1809,Z6008,Z1809,Z1809⟩,⟨(R u112 Z2482 112),(R (R Z6867 u41 41) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z377,Z4736,Z377,Z377⟩,⟨Z1200,Z5518,Z1200,Z1200⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨Z2864,(R (R Z7155 u41 41) u105 105),Z2864,Z2864⟩⟩,⟨⟨(R u9 Z630 9),Z4923,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R Z1411 u75 75),(R Z5679 u127 127),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2154,Z6398,Z2154,Z2154⟩,⟨Z3175,(R (R Z7469 u41 41) u105 105),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5191 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1557 96),(R Z5795 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,Z6588,Z2337,Z2337⟩,⟨Z3451,(R (R Z7653 u41 41) u105 105),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z287,Z3759,(R (R Z7830 u41 41) u105 105),Z287⟩,⟨Z1125,Z5410,Z1125,Z1125⟩,⟨Z1845,Z6060,Z1845,Z1845⟩,⟨(R u51 Z2633 51),(R (R Z6985 u41 41) u105 105),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4775,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1244 96),Z5544,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1989,(R Z6248 u75 75),Z1989,Z1989⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7272 u41 41) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z670 u73 73),(R Z5001 u127 127),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1451 96),(R Z5707 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,Z6444,Z2188,Z2188⟩,⟨Z3223,(R (R Z7539 u41 41) u105 105),Z3223,Z3223⟩⟩,⟨⟨(R u51 Z943 51),Z5227,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1603 96),Z5830,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z6634 u41 41) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3564,(R (R Z7748 u41 41) u105 105),(R (R Z163 u2 2) u3 3)⟩,⟨Z1015,Z5280,Z1015,Z1015⟩,⟨(R u96 Z1652 96),(R Z5864 u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6694,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z330,Z3848,Z330,Z330⟩,⟨Z1148,Z5440,Z1148,Z1148⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6118,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,Z7042,Z2754,Z2754⟩⟩,⟨⟨(R u9 Z515 9),(R Z4837 u127 127),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1336,Z5574,Z1336,Z1336⟩,⟨Z2020,Z6306,Z2020,Z2020⟩,⟨Z3052,(R (R (R Z7370 u41 41) u75 75) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z721,Z5089,Z721,Z721⟩,⟨Z1503,(R Z5742 u127 127),Z1503,Z1503⟩,⟨(R u48 Z2254 48),Z6504,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,Z7587,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3637,Z7783,(R Z191 u66 66)⟩,⟨Z1036,(R Z5311 u127 127),Z1036,Z1036⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5964,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2465 48),Z6830,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z349,Z3876,Z349,Z349⟩,⟨Z1187,(R Z5484 u120 120),Z1187,Z1187⟩,⟨Z1946,Z6164,Z1946,Z1946⟩,⟨(R u51 Z2805 51),Z7124,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z612 u75 75),(R Z4888 u127 127),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1374,(R Z5637 u127 127),Z1374,Z1374⟩,⟨(R u48 Z2044 48),Z6360,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3108,(R (R Z7427 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨Z765,Z5148,Z765,Z765⟩,⟨(R u32 Z1522 32),(R Z5767 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6556,Z2295,Z2295⟩,⟨Z3388,(R (R Z7613 u41 41) u105 105),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z263,Z3677,Z7813,Z263⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z5372 u127 127),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6020,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6921 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z382,Z4744,Z382,Z382⟩,⟨(R u32 Z1210 32),Z5522,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7161,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z646,Z4937,Z646,Z646⟩,⟨(R u32 Z1420 32),(R Z5686 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2159 u41 41),Z6408,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3184,Z7477,Z3184,Z3184⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5203,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1561 96),Z5808,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u105 105),(R (R Z6604 u41 41) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3456,Z7659,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3763,Z7851,(R Z294 u66 66)⟩,⟨Z1129,(R Z5416 u127 127),Z1129,Z1129⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨(R u51 Z2637 51),Z6990,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u9 Z460 9),Z4785,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5551,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z1994,(R Z6262 u75 75),Z1994,Z1994⟩,⟨Z2984,Z7282,Z2984,Z2984⟩⟩,⟨⟨Z680,(R Z5028 u127 127),Z680,Z680⟩,⟨(R u96 Z1458 96),Z5715,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨Z3234,(R (R Z7550 u41 41) u105 105),Z3234,Z3234⟩⟩,⟨⟨Z968,Z5249,Z968,Z968⟩,⟨(R u32 Z1629 32),(R (R Z5834 u120 120) u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R (R Z6642 u41 41) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3510,Z7699,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3519,(R (R Z7713 u41 41) u105 105),(R u65 Z117 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5259,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u32 Z1640 32),(R Z5847 u120 120),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2387 112),Z6656,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1137,(R Z5427 u120 120),Z1137,Z1137⟩,⟨Z1858,Z6088,Z1858,Z1858⟩,⟨Z2648,(R (R Z7009 u41 41) u105 105),Z2648,Z2648⟩⟩,⟨⟨Z497,Z4801,Z497,Z497⟩,⟨(R (R Z1301 u73 73) u81 81),Z5559,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2004,(R Z6272 u75 75),Z2004,Z2004⟩,⟨(R u51 Z3004 51),(R Z7320 u75 75),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z694,(R Z5055 u127 127),Z694,Z694⟩,⟨Z1484,(R Z5724 u127 127),Z1484,Z1484⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6466 u41 41) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7571 u41 41) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3613,(R (R Z7753 u41 41) u105 105),Z174⟩,⟨Z1021,Z5289,Z1021,Z1021⟩,⟨(R u96 Z1657 96),(R Z5869 u120 120),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6710,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z335,Z3861,Z335,Z335⟩,⟨Z1164,Z5455,Z1164,Z1164⟩,⟨(R (R Z1918 u97 97) u117 117),Z6138,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2782 u114 114) u117 117) u120 120),(R Z7062 u75 75),(R (R (R Z2782 u114 114) u117 117) u120 120),(R (R (R Z2782 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u9 Z524 9),Z4853,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1347,(R Z5582 u120 120),Z1347,Z1347⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨Z3074,(R (R (R Z7381 u41 41) u75 75) u105 105),Z3074,Z3074⟩⟩,⟨⟨Z737,Z5106,Z737,Z737⟩,⟨Z1509,(R Z5748 u120 120),Z1509,Z1509⟩,⟨(R u112 Z2269 112),Z6512,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,Z7593,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3654,Z7791,(R u65 Z227 65)⟩,⟨Z1044,Z5332,Z1044,Z1044⟩,⟨(R u51 Z1771 51),Z5988,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2475 112),Z6852,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1192,(R Z5499 u120 120),Z1192,Z1192⟩,⟨Z1954,Z6174,Z1954,Z1954⟩,⟨(R (R (R Z2838 u115 115) u120 120) u127 127),Z7141,(R (R (R Z2838 u115 115) u120 120) u127 127),(R (R (R Z2838 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨Z1395,Z5658,Z1395,Z1395⟩,⟨(R u112 Z2058 112),(R (R Z6374 u41 41) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7446 u41 41) u105 105),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z777,(R Z5171 u127 127),Z777,Z777⟩,⟨(R u32 Z1534 32),(R Z5779 u120 120),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2318 u41 41),(R (R Z6573 u41 41) u105 105),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3397,Z7619,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3719,(R (R Z7823 u41 41) u105 105),(R (R Z272 u2 2) u5 5)⟩,⟨Z1102,(R Z5393 u120 120),Z1102,Z1102⟩,⟨Z1828,Z6042,Z1828,Z1828⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6959,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z401,Z4758,Z401,Z401⟩,⟨(R u32 Z1219 32),Z5529,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1973,Z6232,Z1973,Z1973⟩,⟨(R u121 (R Z2942 u105 105) 121),(R (R Z7208 u41 41) u105 105),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨Z654,Z4953,Z654,Z654⟩,⟨(R u32 Z1431 32),(R Z5697 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2181,(R (R Z6422 u41 41) u105 105),Z2181,Z2181⟩,⟨Z3204,Z7513,Z3204,Z3204⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5214,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1577 32),Z5814,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6614,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R (R Z7670 u41 41) u105 105),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3525,(R (R Z7717 u41 41) u105 105),(R u65 Z130 65)⟩,⟨Z992,Z5266,Z992,Z992⟩,⟨(R u96 Z1645 96),Z5855,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6668,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z320,Z3828,Z320,Z320⟩,⟨Z1141,Z5433,Z1141,Z1141⟩,⟨Z1866,Z6102,Z1866,Z1866⟩,⟨(R (R (R Z2677 u114 114) u115 115) u120 120),(R (R Z7019 u41 41) u105 105),(R (R (R Z2677 u114 114) u115 115) u120 120),(R (R (R Z2677 u114 114) u115 115) u120 120)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z4809 u120 120),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1325,(R Z5565 u127 127),Z1325,Z1325⟩,⟨Z2010,(R Z6288 u75 75),Z2010,Z2010⟩,⟨Z3009,(R (R (R Z7346 u41 41) u75 75) u105 105),Z3009,Z3009⟩⟩,⟨⟨Z703,Z5062,Z703,Z703⟩,⟨Z1489,Z5729,Z1489,Z1489⟩,⟨(R (R Z2241 u75 75) u105 105),Z6476,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7576,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3617,Z7772,Z184⟩,⟨Z1025,(R Z5302 u127 127),Z1025,Z1025⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z5926 u41 41) u105 105),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2453 u127 127),(R (R Z6757 u41 41) u105 105),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z342,Z3868,Z342,Z342⟩,⟨Z1177,(R Z5463 u127 127),Z1177,Z1177⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z2787,Z7081,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4865,Z567,Z567⟩,⟨Z1353,(R Z5586 u127 127),Z1353,Z1353⟩,⟨Z2029,Z6328,Z2029,Z2029⟩,⟨Z3080,Z7412,Z3080,Z3080⟩⟩,⟨⟨Z741,Z5116,Z741,Z741⟩,⟨Z1514,(R Z5752 u127 127),Z1514,Z1514⟩,⟨(R u112 Z2279 112),Z6528,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3661,(R (R Z7797 u41 41) u105 105),(R u65 Z237 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z5339 u127 127),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1796,Z6000,Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R (R Z6863 u41 41) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,⟨Z1197,(R Z5507 u127 127),Z1197,Z1197⟩,⟨Z1958,Z6184,Z1958,Z1958⟩,⟨Z2852,(R (R Z7152 u41 41) u105 105),Z2852,Z2852⟩⟩,⟨⟨(R u9 Z624 9),Z4915,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R Z1407 u75 75),(R Z5671 u127 127),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2071 112),Z6388,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3155 u117 117) u127 127),Z7460,(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5185,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1548 96),(R Z5788 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,Z6580,Z2331,Z2331⟩,⟨Z3434,(R (R Z7636 u41 41) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z281,Z3741,(R (R Z7827 u41 41) u105 105),Z281⟩,⟨Z1121,(R Z5402 u127 127),Z1121,Z1121⟩,⟨Z1840,Z6052,Z1840,Z1840⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6966,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4769,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1235 96),Z5539,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,(R Z6240 u75 75),Z1977,Z1977⟩,⟨Z2962,(R (R Z7241 u41 41) u105 105),Z2962,Z2962⟩⟩,⟨⟨(R Z666 u73 73),Z4971,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1445 96),(R (R Z5704 u120 120) u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u105 105),Z6434,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3208,(R (R Z7532 u41 41) u105 105),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5221 u127 127),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1599 96),Z5825,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6628,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3489,Z7676,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3536,Z7735,Z159⟩,⟨Z1005,Z5274,Z1005,Z1005⟩,⟨(R u96 Z1649 96),(R Z5861 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6684,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3832,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1145,Z5437,Z1145,Z1145⟩,⟨Z1873,Z6112,Z1873,Z1873⟩,⟨Z2748,Z7025,Z2748,Z2748⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4817,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1330,Z5570,Z1330,Z1330⟩,⟨Z2017,Z6300,Z2017,Z2017⟩,⟨Z3035,(R (R (R Z7363 u41 41) u75 75) u105 105),Z3035,Z3035⟩⟩,⟨⟨Z714,Z5068,Z714,Z714⟩,⟨Z1500,(R Z5737 u127 127),Z1500,Z1500⟩,⟨(R u48 Z2248 48),Z6492,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,Z7583,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3632,(R (R Z7779 u41 41) u105 105),(R Z188 u66 66)⟩,⟨Z1030,(R Z5306 u127 127),Z1030,Z1030⟩,⟨Z1749,Z5951,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z6811 u41 41) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z3872,Z346,Z346⟩,⟨Z1184,Z5476,Z1184,Z1184⟩,⟨Z1934,Z6156,Z1934,Z1934⟩,⟨Z2796,Z7119,Z2796,Z2796⟩⟩,⟨⟨Z605,(R Z4875 u127 127),Z605,Z605⟩,⟨Z1359,(R Z5616 u127 127),Z1359,Z1359⟩,⟨(R u48 Z2038 48),Z6348,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3103,Z7419,Z3103,Z3103⟩⟩,⟨⟨Z748,Z5143,Z748,Z748⟩,⟨Z1518,(R Z5760 u127 127),Z1518,Z1518⟩,⟨(R u112 Z2286 112),(R (R Z6544 u41 41) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z247,Z3668,(R (R Z7802 u41 41) u105 105),Z247⟩,⟨Z1082,(R Z5362 u127 127),Z1082,Z1082⟩,⟨(R (R Z1812 u97 97) u115 115),Z6012,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z6868 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z378,Z4737,Z378,Z378⟩,⟨(R u32 Z1203 32),Z5519,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨Z2865,(R (R Z7156 u41 41) u105 105),Z2865,Z2865⟩⟩,⟨⟨(R u9 Z631 9),Z4928,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1413,Z5681,Z1413,Z1413⟩,⟨Z2155,Z6400,Z2155,Z2155⟩,⟨Z3180,(R (R Z7470 u41 41) u105 105),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5192 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1558 96),(R Z5801 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6592,Z2341,Z2341⟩,⟨Z3452,Z7654,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z288,Z3760,(R (R Z7832 u41 41) u105 105),Z288⟩,⟨Z1126,(R Z5411 u127 127),Z1126,Z1126⟩,⟨Z1846,Z6062,Z1846,Z1846⟩,⟨(R u51 Z2634 51),Z6986,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4778,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1254,(R Z5547 u120 120),Z1254,Z1254⟩,⟨Z1990,(R Z6252 u75 75),Z1990,Z1990⟩,⟨(R u121 Z2973 121),(R (R Z7273 u41 41) u105 105),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u96 Z1452 96),Z5708,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨Z3225,(R (R Z7546 u41 41) u105 105),Z3225,Z3225⟩⟩,⟨⟨(R u51 Z945 51),Z5236,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1604 96),(R Z5831 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z6636 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R (R Z7690 u41 41) u105 105),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3566,(R (R Z7749 u41 41) u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨Z1016,(R Z5281 u120 120),Z1016,Z1016⟩,⟨(R u96 Z1653 96),(R (R Z5865 u120 120) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6696,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨Z1151,Z5441,Z1151,Z1151⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7053 u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z516 9),Z4843,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1338,(R Z5576 u127 127),Z1338,Z1338⟩,⟨Z2021,Z6308,Z2021,Z2021⟩,⟨Z3054,(R (R (R Z7377 u41 41) u75 75) u105 105),Z3054,Z3054⟩⟩,⟨⟨Z723,Z5091,Z723,Z723⟩,⟨Z1504,(R Z5743 u120 120),Z1504,Z1504⟩,⟨(R u48 Z2255 48),(R (R Z6505 u41 41) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,Z7588,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3639,Z7785,(R Z193 u66 66)⟩,⟨Z1037,(R Z5312 u127 127),Z1037,Z1037⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5972,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R (R Z6832 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z350,Z3877,Z350,Z350⟩,⟨Z1188,Z5486,Z1188,Z1188⟩,⟨Z1948,Z6166,Z1948,Z1948⟩,⟨Z2807,Z7126,Z2807,Z2807⟩⟩,⟨⟨(R Z613 u75 75),Z4896,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1375,(R Z5647 u120 120),Z1375,Z1375⟩,⟨(R u48 Z2045 48),Z6364,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3109,Z7435,Z3109,Z3109⟩⟩,⟨⟨(R Z771 u75 75),(R Z5156 u127 127),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1523 32),(R Z5770 u120 120),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2303,Z6560,Z2303,Z2303⟩,⟨Z3392,(R (R Z7614 u41 41) u105 105),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3680,(R (R Z7818 u41 41) u105 105),Z267⟩,⟨(R (R Z1093 u81 81) u117 117),Z5374,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2576 49) 51),(R (R (R Z6925 u41 41) u75 75) u105 105),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z383,Z4745,Z383,Z383⟩,⟨(R u32 Z1212 32),Z5524,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1969,Z6216,Z1969,Z1969⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7168,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z647,Z4938,Z647,Z647⟩,⟨(R u32 Z1424 32),(R Z5689 u120 120),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z6412,Z2162,Z2162⟩,⟨Z3189,(R (R Z7494 u41 41) u105 105),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5208,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1573 32),Z5809,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z6606,Z2345,Z2345⟩,⟨Z3458,(R (R Z7660 u41 41) u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3764,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1130,(R Z5417 u127 127),Z1130,Z1130⟩,⟨Z1852,(R (R Z6074 u41 41) u105 105),Z1852,Z1852⟩,⟨(R u51 Z2638 51),(R (R Z6994 u41 41) u105 105),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z471,Z4791,Z471,Z471⟩,⟨Z1281,Z5553,Z1281,Z1281⟩,⟨Z1996,(R Z6264 u75 75),Z1996,Z1996⟩,⟨Z2985,(R (R (R Z7300 u41 41) u75 75) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z689,(R Z5035 u127 127),Z689,Z689⟩,⟨Z1466,(R Z5716 u127 127),Z1466,Z1466⟩,⟨Z2214,Z6456,Z2214,Z2214⟩,⟨Z3235,(R (R Z7551 u41 41) u105 105),Z3235,Z3235⟩⟩,⟨⟨Z970,Z5252,Z970,Z970⟩,⟨(R u32 Z1632 32),(R Z5836 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R (R Z6644 u41 41) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3512,Z7701,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40378 ok40378)
