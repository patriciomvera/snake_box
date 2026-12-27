import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s42784 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 136905641238745) (lf 1062964968028782614) (lf 1106053)) (node (lf 1026919682631049348) (lf 6346391609265000529936) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 8043618184630142189620) (lf 125907840344261) (lf 125907840344261)) (node (lf 138003407855771) (lf 1157560355305472038) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 42334217707533) (lf 3383707) (lf 9076897047244492931098) (lf 42334217707533)) (node (lf 33538124849165) (lf 7526983236581629083676) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 8855365009061525962828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 1062924286098063368) (lf 1810593) (lf 1810593))) (node (node (lf 97316510998665) (lf 3522881) (lf 8707908153360427843666) (lf 97316510998665)) (node (lf 12685058213) (lf 7896107270340352737310) (lf 12685058213) (lf 12685058213)) (node (lf 114912858300615) (lf 1157516372826439688) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941739) (lf 8707601870102859120652) (lf 1941739) (lf 1941739))) (node (node (lf 981871590655615114) (lf 3285391) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107741) (lf 9298275998224501112872) (lf 8389107741) (lf 8389107741)) (node (lf 16443449557) (lf 141298384551958) (lf 16443449557) (lf 16443449557)) (node (lf 64329148440629) (lf 8707610878401625505806) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221798021) (lf 9372081034554964132026) (lf 7453223280784909303834) (lf 13221798021)) (node (lf 1035923583082487942) (lf 9150404794865009737744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 8855337975369133785142) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241755165) (lf 1044943976006484038) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3440913) (lf 1126015366570065956) (lf 112711552868493)) (node (lf 130304007577741) (lf 7600896313666168111132) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455051) (lf 8043744299713359953998) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906709733) (lf 1125990075923202056) (lf 15906709733) (lf 15906709733))) (node (node (lf 12147990661) (lf 3457353) (lf 12147990661) (lf 12147990661)) (node (lf 11437512784544570728470) (lf 9150566932148176764958) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5436448841) (lf 141304022499336) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873101) (lf 9002902897670079692812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 8117414157133615939724) (lf 3277175) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 7896134299634698403884) (lf 4228309039) (lf 4228309039)) (node (lf 65426780905495) (lf 141303753916438) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 92918464454791) (lf 139104664527069) (lf 7305793443383040573466) (lf 92918464454791)) (node (lf 97318121824393) (lf 9371873810140984098832) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 9372062982216054931510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087583) (lf 1157559258746617938) (lf 6376087583) (lf 6376087583))) (node (node (lf 1216014782356914191) (lf 3490079) (lf 1126008771647684676) (lf 1216014782356914191)) (node (lf 3288719405) (lf 9372026939125384740892) (lf 3288719405) (lf 3288719405)) (node (lf 59929625468997) (lf 9372062998708729348180) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 1126029658342391816) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (node (lf 12416639157) (lf 9297942731852075089960) (lf 12416639157) (lf 12416639157)) (node (lf 1728595) (lf 1044923633632083980) (lf 1728595) (lf 1728595)) (node (lf 8523751531) (lf 9076897039547911536652) (lf 8523751531) (lf 8523751531))) (node (node (lf 999903581619609754) (lf 3473789) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516153) (lf 9371783754641110941742) (lf 516153) (lf 516153)) (node (lf 5973385289) (lf 1062938033081122842) (lf 5973385289) (lf 5973385289)) (node (lf 65428660084791) (lf 137449288450070) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 7379454317793297612932) (lf 1056893) (lf 8560199061995336056858) (lf 7379454317793297612932)) (node (lf 11745468555) (lf 7527046284777389129752) (lf 11745468555) (lf 11745468555)) (node (lf 119310502125765) (lf 9371864833728054919240) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587295) (lf 6124949611188743929864) (lf 17114587295) (lf 17114587295))) (node (node (lf 6420178585566483398790) (lf 3506473) (lf 9076861042636729712710) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 7527055295275178770462) (lf 16174686377) (lf 16174686377)) (node (lf 121509793800333) (lf 88520082333708) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 1062926485121318924) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6107144219) (lf 3260771) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 9371846801737359360040) (lf 1564859) (lf 1564859)) (node (lf 1744981) (lf 1157533965415399438) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 6125012664882062114830) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 160531650773029) (lf 1144046259834699888) (lf 160531650773029) (lf 160531650773029)) (node (lf 1450145) (lf 9150512897748741242926) (lf 1450145) (lf 1450145)) (node (lf 1794139) (lf 1157552658589745188) (lf 1794139) (lf 1794139)) (node (lf 1144050661371592886) (lf 945863679390810134) (lf 1144050661371592886) (lf 1144050661371592886))))) (node (node (node (node (lf 1597575) (lf 9445854496202495295672) (lf 1062977062656868374) (lf 1597575)) (node (lf 161631833489447) (lf 8855148803294062952464) (lf 161631833489447) (lf 161631833489447)) (node (lf 125907571875973) (lf 9371864822732938641460) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224371956933029675162) (lf 1157533969039278148) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1207006484530069517) (lf 3178765) (lf 7748380198661611896868) (lf 1207006484530069517)) (node (lf 11068532865974057410572) (lf 9371657643955939688476) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262142083443753096) (lf 9371900864724097204300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105553) (lf 6051225685288554807304) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 3227973) (lf 9076861049233799479378) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 7600977379558972555294) (lf 16443154597) (lf 16443154597)) (node (lf 113813078204559) (lf 1157533965012746248) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 7748380185467472363532) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3441009) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 9150404810258172526636) (lf 16980091067) (lf 16980091067)) (node (lf 9003002018649834406084) (lf 111061479538710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 7748515294555805351950) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208351879) (lf 68727329366109) (lf 9002749782979330211866) (lf 11208351879)) (node (lf 26940786663461) (lf 8043618164838932889616) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 9371864823832450269238) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353243) (lf 1157560357452955718) (lf 16980353243) (lf 16980353243))) (node (node (lf 6346382602072256233604) (lf 3375385) (lf 7305793449980110340134) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 7600977378459460927516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416439435) (lf 9371909873022863589454) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443613413) (lf 7748524298456525225992) (lf 16443613413) (lf 16443613413))) (node (node (lf 98966516727940) (lf 3195211) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819292327) (lf 9372026940224896368670) (lf 12819292327) (lf 12819292327)) (node (lf 5436416017) (lf 725164211797442572) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091565) (lf 8707773006888699510796) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 52228882915351) (lf 3408249) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 9150666019036560490540) (lf 8523341855) (lf 8523341855)) (node (lf 135804250415315) (lf 747686059164614682) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982748852) (lf 1126034056791621646) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 110512261111943) (lf 9445872510601273245884) (lf 8707745992987516633114) (lf 110512261111943)) (node (lf 128104447402121) (lf 9372062961325334003728) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 9371864826031473524794) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 1157559260223012968) (lf 8523604047) (lf 8523604047))) (node (node (lf 113809185431691) (lf 3227941) (lf 1126015368717549636) (lf 113809185431691)) (node (lf 7583703085) (lf 7379454321087469649950) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 9372026971011221946454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 7748272099076415275020) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10330573015638421454856) (lf 3539291) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416622761) (lf 7379517376979811090472) (lf 12416622761) (lf 12416622761)) (node (lf 6107603027) (lf 1157559254048997388) (lf 6107603027) (lf 6107603027)) (node (lf 7583948847) (lf 738668406630432782) (lf 7583948847) (lf 7583948847))) (node (node (lf 270367) (lf 3383707) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 9150485876150976970798) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 1107974029354909722) (lf 5973286937) (lf 5973286937)) (node (lf 13798705064518622036022) (lf 945846087204503574) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 10403029131) (lf 2105597) (lf 1126010967852400666) (lf 10403029131)) (node (lf 15772000395) (lf 8043618169236979400728) (lf 15772000395) (lf 15772000395)) (node (lf 114912455614601) (lf 9371873840927309676616) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 7748263089678137262088) (lf 761937) (lf 761937))) (node (node (lf 7600842271574581174406) (lf 3506477) (lf 8560235117180634153034) (lf 7600842271574581174406)) (node (lf 1491124) (lf 9371729702649489375262) (lf 1491124) (lf 1491124)) (node (lf 8707854109071898132620) (lf 141303082745889) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 6051225687487578062860) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 50031738740763) (lf 3211625) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 7896134297435675148328) (lf 16845889723) (lf 16845889723)) (node (lf 12544308438262711230546) (lf 1157552657113350158) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011597390000) (lf 7748326143371455447054) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 9371900848231422787630) (lf 1614019) (lf 1614019)) (node (lf 104575551798932480008470554) (lf 137449960644644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393833) (lf 945864778902454294) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1122437) (lf 139105067163835) (lf 1099008059235991574) (lf 1122437)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 9150666023434607001652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241869909) (lf 1044942876494856260) (lf 6241869909) (lf 6241869909))) (node (node (lf 112709673787531) (lf 3326221) (lf 7453376408669798318116) (lf 112709673787531)) (node (lf 15906250925) (lf 7527046286976412385308) (lf 15906250925) (lf 15906250925)) (node (lf 58829979623499) (lf 9150566957436944203852) (lf 58829979623499) (lf 58829979623499)) (node (lf 23757471850) (lf 7453178234893030866952) (lf 23757471850) (lf 23757471850))) (node (node (lf 679959) (lf 3162439) (lf 1126029664784842856) (lf 679959)) (node (lf 16443187381) (lf 9371864810638310735902) (lf 16443187381) (lf 16443187381)) (node (lf 8191291231262545068174) (lf 1044923633363648520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 7305793435686459179020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478164982626875817996) (lf 3539313) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 7896107278036934131756) (lf 12684992669) (lf 12684992669)) (node (lf 65426915254295) (lf 127554154201110) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781667380) (lf 7748542316153569624078) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1122313) (lf 14020102025498824769596) (lf 7305658335394219212826) (lf 1122313)) (node (lf 57727112241161) (lf 9150485859658302554128) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 9371873831031705026614) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832803997) (lf 1157552661139882058) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980775231620) (lf 3490073) (lf 1126008769634418726) (lf 7527046286980775231620)) (node (lf 3154436111) (lf 7896134290838605381660) (lf 3154436111) (lf 3154436111)) (node (lf 8634058123378647646346) (lf 9298276019115222040654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547813) (lf 9076707886164538376200) (lf 16443547813) (lf 16443547813))) (node (node (lf 116560313417860) (lf 3391821) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825655861) (lf 8855211866882985787432) (lf 3825655861) (lf 3825655861)) (node (lf 16174948559) (lf 1157516373094875148) (lf 16174948559) (lf 16174948559)) (node (lf 130307497500845) (lf 8707809035685718540300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 34636696838159) (lf 3506553) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 135804653068487) (lf 891801247240732698) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 882790193923571734) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 110512261111941) (lf 14093889002893308837950) (lf 7453376403172240179226) (lf 110512261111941)) (node (lf 128104984289417) (lf 8043483061248158040088) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 9298140900131284402234) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070927) (lf 1157560360003092588) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3162407) (lf 7748542346939895201862) (lf 96217938927759)) (node (lf 11879702701) (lf 9150341752166807830558) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849541) (lf 9372026973210245202010) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098088) (lf 693631310174011404) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 12416393353) (lf 3440993) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 7718232147) (lf 141296773808142) (lf 7718232147) (lf 7718232147)) (node (lf 1648379043382935598) (lf 909805195020648462) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 1319071) (lf 878288799225069596) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 8855355985369596788782) (lf 2105535) (lf 2105535)) (node (lf 16711885015) (lf 747687708901818404) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 882796790993436694) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1171595) (lf 3219847) (lf 9076743924857162055706) (lf 1171595)) (node (lf 102266259734666) (lf 9371864807339775852568) (lf 102266259734666) (lf 102266259734666)) (node (lf 128107132035269) (lf 9150548940839411433544) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827037) (lf 1125976881783472136) (lf 1827037) (lf 1827037))) (node (node (lf 44531361882121) (lf 3522871) (lf 8707908148962381332554) (lf 44531361882121)) (node (lf 64325255864357) (lf 8043600158137004769310) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465227) (lf 630578723279699976) (lf 5436465227) (lf 5436465227)) (node (lf 9150666052579047833768) (lf 7453178237092054122508) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845856923) (lf 8855392010868080934952) (lf 16845856923) (lf 16845856923)) (node (lf 121510330785989) (lf 137448483201038) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679251) (lf 1125984578767634446) (lf 7852679251) (lf 7852679251))) (node (node (lf 125906229469349) (lf 6346382602065745772560) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 121510733439131) (lf 891803996489564198) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 137452241600534) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 11074117765) (lf 138004481663163) (lf 137455463219222) (lf 11074117765)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 9372080995515052818484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241820749) (lf 1157560357318737988) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743109) (lf 3293455) (lf 7748542328248197529636) (lf 95117487743109)) (node (lf 15906349229) (lf 8855220867485170778140) (lf 15906349229) (lf 15906349229)) (node (lf 1486246157188956235) (lf 9298276018015710412876) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925351) (lf 9002704737087451774984) (lf 1925351) (lf 1925351))) (node (node (lf 14295474329) (lf 3293511) (lf 1126035163148370036) (lf 14295474329)) (node (lf 1499191) (lf 9371873817837565493278) (lf 1499191) (lf 1499191)) (node (lf 999912930287337614) (lf 1157559253780561928) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788193594314408012) (lf 9002893890470824935436) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10537361549) (lf 3342709) (lf 10537361549) (lf 10537361549)) (node (lf 4228341815) (lf 7822338316140471222316) (lf 4228341815) (lf 4228341815)) (node (lf 47834326425623) (lf 134151224066070) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205973) (lf 8707809036785230168078) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 40134926082057) (lf 139105067245789) (lf 8707610884998695272474) (lf 40134926082057)) (node (lf 97318121824421) (lf 9298077826646756917264) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044231) (lf 9371909859828724056118) (lf 127008023044231) (lf 127008023044231)) (node (lf 1826911) (lf 141304023040074) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3473693) (lf 1126015366704283686) (lf 43432789811215)) (node (lf 12819226791) (lf 8855419025868775440412) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710789) (lf 9371927890719907987540) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 9002956938666584981512) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838675991) (lf 3391829) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 7822203205952626606120) (lf 8120639541) (lf 8120639541)) (node (lf 14027432081) (lf 1157536164304470028) (lf 14027432081) (lf 14027432081)) (node (lf 8855504637150434525356) (lf 8707908114877520871436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86441664369572614550798350) (lf 3375485) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9150404811357684154414) (lf 12819226783) (lf 12819226783)) (node (lf 1108007568621101254) (lf 945844442769276954) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827109511223) (lf 1044919782924828694) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 110512261243017) (lf 1153061709118423230) (lf 9002902905366661087258) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 6715371531134182948888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 9372080998813587701818) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114587351) (lf 137455463571574) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911367) (lf 3309863) (lf 9002956972751445442630) (lf 96217938911367)) (node (lf 11879686313) (lf 8043555122140730982430) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849485) (lf 9298276037806919712880) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 891789696731103244) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080612379) (lf 3539297) (lf 2080612379) (lf 2080612379)) (node (lf 1548475) (lf 7600959370658021179432) (lf 1548475) (lf 1548475)) (node (lf 981902380739748034) (lf 1157516373229092878) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 7584194641) (lf 1098956382188781582) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351717) (lf 981891933633462330) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 7822347324439237607470) (lf 2105533) (lf 2105533)) (node (lf 14564368537) (lf 891802896977936420) (lf 14564368537) (lf 14564368537)) (node (lf 140204310192311) (lf 1098969576328445974) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1663115) (lf 3449251) (lf 9076843004048964386842) (lf 1663115)) (node (lf 128655344124042) (lf 9372062965723380514840) (lf 128655344124042) (lf 128655344124042)) (node (lf 128106595131529) (lf 9372026963314640552008) (lf 128106595131529) (lf 128106595131529)) (node (lf 1826977) (lf 693629111150755848) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849055752) (lf 3408193) (lf 9076861044835752968266) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 7600896314765679738910) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5302214671) (lf 88519813021704) (lf 5302214671) (lf 5302214671)) (node (lf 7315742795) (lf 9002704739286475030540) (lf 7315742795) (lf 7315742795))) (node (node (lf 120407194820747) (lf 3342701) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074909) (lf 9150566937645734903848) (lf 4094074909) (lf 4094074909)) (node (lf 14295916741) (lf 141297579147286) (lf 14295916741) (lf 14295916741)) (node (lf 66528306159701) (lf 7305658328797149446158) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 810742502202318980) (lf 7600761199080276983824) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178125984563269) (lf 9298276001523035996206) (lf 178125984563269) (lf 178125984563269)) (node (lf 122610245066907) (lf 1044926383820439590) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775554793) (lf 1098989367538040854) (lf 136905775554793) (lf 136905775554793)))))) (node (node (node (node (node (lf 1138821) (lf 136905641238713) (lf 1098993765584617494) (lf 1138821)) (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8855337974269622157364) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003407790235) (lf 137450094862374) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 42334217805837) (lf 3178761) (lf 1126034057596928026) (lf 42334217805837)) (node (lf 59927477723173) (lf 7600770212876601507868) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 9150512914241415659596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1777873) (lf 1098953083653898248) (lf 1777873) (lf 1777873))) (node (node (lf 114908697043081) (lf 3547567) (lf 9003056058540317540434) (lf 114908697043081)) (node (lf 1548469) (lf 8043681222930297585694) (lf 1548469) (lf 1548469)) (node (lf 114912858300559) (lf 882794046778015752) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 9002749775282748817420) (lf 16846250187) (lf 16846250187))) (node (node (lf 981886983952629915) (lf 3309935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 9372062974519473537064) (lf 12685107381) (lf 12685107381)) (node (lf 134705007206597) (lf 107762944606230) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 9002758783581515202574) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9597689991) (lf 1135045110511911098) (lf 7748371185964799000602) (lf 9597689991)) (node (lf 1035927981128999046) (lf 9371765723749927010320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 9150485880549023481910) (lf 179225630408775) (lf 179225630408775)) (node (lf 8389369885) (lf 1157552660871446598) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479093893) (lf 3457297) (lf 1126029660221440036) (lf 112710479093893)) (node (lf 103915460010125) (lf 8043618171436002656284) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 8855401038958056620110) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443580645) (lf 7748380183268449107976) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295474309) (lf 3490121) (lf 14295474309) (lf 14295474309)) (node (lf 12416639143) (lf 9298140884738121613342) (lf 12416639143) (lf 12416639143)) (node (lf 7583965261) (lf 1157503178955145228) (lf 7583965261) (lf 7583965261)) (node (lf 132507057873069) (lf 9076689873965052117004) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302559) (lf 3309943) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298086849239174463532) (lf 4228309023) (lf 4228309023)) (node (lf 103367511432038939215151126) (lf 16778534934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 1126027459721756686) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 110510650499207) (lf 9445872513900345131196) (lf 7453367395972985421850) (lf 110510650499207)) (node (lf 128104984289447) (lf 9371900831738748370960) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 9372080996614564446262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376054863) (lf 1157560358258262098) (lf 6376054863) (lf 6376054863))) (node (node (lf 1216014783430656015) (lf 3522847) (lf 9002920942854914785348) (lf 1216014783430656015)) (node (lf 7583703087) (lf 9372062967922403770396) (lf 7583703087) (lf 7583703087)) (node (lf 51132458639373) (lf 9372081013107238862932) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108013067185733798) (lf 1126034056388968456) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5838921751) (lf 3490135) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 9371729708147047514152) (lf 12416639145) (lf 12416639145)) (node (lf 50033618231379) (lf 1157552656979132428) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584178255) (lf 1126034056657403916) (lf 7584178255) (lf 7584178255))) (node (node (lf 8191210140627843104910) (lf 3506557) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 7527172397661583638574) (lf 499761) (lf 499761)) (node (lf 8120901717) (lf 1157554856941944858) (lf 8120901717) (lf 8120901717)) (node (lf 69826975031351) (lf 882795691481792534) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7379454317793767399558) (lf 1056889) (lf 8707773014585280905242) (lf 7379454317793767399558)) (node (lf 15772016813) (lf 7379517368183718068248) (lf 15772016813) (lf 15772016813)) (node (lf 128106595147973) (lf 8855365006862502707272) (lf 128106595147973) (lf 128106595147973)) (node (lf 778333) (lf 7231754255613330292744) (lf 778333) (lf 778333))) (node (node (lf 7600770206283894702214) (lf 3522857) (lf 1126029662503141446) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 7600842271570151194654) (lf 16174686353) (lf 16174686353)) (node (lf 130305886822541) (lf 141296773898254) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 1098955282677153804) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 8855355982071061905448) (lf 12819325083) (lf 12819325083)) (node (lf 64327135158341) (lf 1157536164438687758) (lf 64327135158341) (lf 64327135158341)) (node (lf 132506789224625) (lf 7231817309306648477710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 160532187643941) (lf 1144050657881211000) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105521) (lf 9298086850338686091310) (lf 2105521) (lf 2105521)) (node (lf 51133398278219) (lf 1157554857613033508) (lf 51133398278219) (lf 51133398278219)) (node (lf 1117028512710705334) (lf 1044942872669356054) (lf 1117028512710705334) (lf 1117028512710705334))))) (node (node (node (node (lf 1597579) (lf 140204713140459) (lf 1099005860212703254) (lf 1597579)) (node (lf 161631833538599) (lf 7379454313390888255504) (lf 161631833538599) (lf 161631833538599)) (node (lf 125908377247941) (lf 9371873829932193398836) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224371956933029609626) (lf 1157536168062566468) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1207006484530167821) (lf 3195149) (lf 7305793448880598712356) (lf 1207006484530167821)) (node (lf 90673421238059478307602444) (lf 7379454319987958022172) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 8855401037858544992332) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 6125012661583527231496) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850312) (lf 3260741) (lf 1126029663308447826) (lf 7674638256168252850312)) (node (lf 2007221) (lf 8043699237328807100446) (lf 2007221) (lf 2007221)) (node (lf 122609439694991) (lf 1157536164036034568) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792478797) (lf 9002758782482003574796) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 33537051025421) (lf 3457393) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 1761367) (lf 115459526115350) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681428) (lf 1126007668512161806) (lf 13724936103172250681428) (lf 13724936103172250681428)))) (node (node (node (lf 13355835527) (lf 68727329366077) (lf 9076536759274302636058) (lf 13355835527)) (node (lf 31338833174565) (lf 7600959357463881646096) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486189767) (lf 7896134305132256542774) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832853149) (lf 137452242346054) (lf 14832853149) (lf 14832853149))) (node (node (lf 7526974222789667537028) (lf 3408153) (lf 1126007670122774566) (lf 7526974222789667537028)) (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456770) (lf 9150666037728258162766) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906676933) (lf 1126008767621152776) (lf 15906676933) (lf 15906676933))) (node (node (lf 116558702772356) (lf 3244363) (lf 116558702772356) (lf 116558702772356)) (node (lf 16577454263) (lf 9372062969021915398174) (lf 16577454263) (lf 16577454263)) (node (lf 7583965201) (lf 1157509776025010188) (lf 7583965201) (lf 7583965201)) (node (lf 132507057627309) (lf 9002920912068589207564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 34636696870927) (lf 3424633) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 9298239971626505338924) (lf 12819325111) (lf 12819325111)) (node (lf 122609976631495) (lf 1157516374034399258) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135043461982617780) (lf 1126035156303265806) (lf 1135043461982617780) (lf 1135043461982617780)))) (node (node (node (lf 84122371432581) (lf 2089087) (lf 9002893898167406329882) (lf 84122371432581)) (node (lf 97318121808009) (lf 9372080975723843518480) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 8043735281518988918842) (lf 57729259987013) (lf 57729259987013)) (node (lf 6375989279) (lf 1157560359734657128) (lf 6375989279) (lf 6375989279))) (node (node (lf 87420906365063) (lf 3260709) (lf 1126029662368923716) (lf 87420906365063)) (node (lf 3288670225) (lf 7895963155152276619294) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 9372062999808240975958) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 8559928838321111941132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330573028833030774806) (lf 3318163) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 7600878305864728363048) (lf 12416622745) (lf 12416622745)) (node (lf 7718215763) (lf 137449759145996) (lf 7718215763) (lf 7718215763)) (node (lf 8523472943) (lf 747675606019391502) (lf 8523472943) (lf 8523472943))) (node (node (lf 270365) (lf 3506559) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 9298059828740921819182) (lf 1564857) (lf 1564857)) (node (lf 8120901657) (lf 1157560354500165658) (lf 8120901657) (lf 8120901657)) (node (lf 13798732086116386258998) (lf 1062939679260966934) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1155211) (lf 2105593) (lf 8560235090792355086362) (lf 1155211)) (node (lf 12550791307) (lf 7896107267041817853976) (lf 12550791307) (lf 12550791307)) (node (lf 128107668906183) (lf 8855392028460266979400) (lf 128107668906183) (lf 128107668906183)) (node (lf 729169) (lf 8707493781512778776584) (lf 729169) (lf 729169))) (node (node (lf 7600842271574514024582) (lf 3391797) (lf 8707809069770579001418) (lf 7600842271574514024582)) (node (lf 1523892) (lf 8043591150937750011934) (lf 1523892) (lf 1523892)) (node (lf 8707854109071898083468) (lf 141303619682337) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 6125012663782550487052) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6107389979) (lf 3260777) (lf 6107389979) (lf 6107389979)) (node (lf 1532059) (lf 8855364989270316662824) (lf 1532059) (lf 1532059)) (node (lf 12544308438262711230532) (lf 1157554856136638478) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153054011328954544) (lf 8559982882616152113166) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 95119098552453) (lf 7526956208386795044880) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 8855401021365870575662) (lf 1630403) (lf 1630403)) (node (lf 12765570287955625000986) (lf 141304022728740) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 66528440393817) (lf 1044943972181000214) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 11074084997) (lf 139105067032763) (lf 1108015258624950294) (lf 11074084997)) (node (lf 100616656707719) (lf 9371702673355143708688) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 9298239976024551850036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241869901) (lf 1157552660737228868) (lf 6241869901) (lf 6241869901))) (node (node (lf 95118293049483) (lf 3162383) (lf 7748524313849688014884) (lf 95118293049483)) (node (lf 12684992677) (lf 7600833263271384809500) (lf 12684992677) (lf 12684992677)) (node (lf 12175328519692063703115) (lf 9150666036628746534988) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1892581) (lf 7748326140072920563720) (lf 1892581) (lf 1892581))) (node (node (lf 679963) (lf 3211591) (lf 1126034062831419496) (lf 679963)) (node (lf 12685058213) (lf 8043708244528061857822) (lf 12685058213) (lf 12685058213)) (node (lf 936862535504150670) (lf 1157552656710696968) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727060930605) (lf 7748515293456293724172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10478164998020239958042) (lf 3178869) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 9150485875051465343020) (lf 16980091053) (lf 16980091053)) (node (lf 52232641470535) (lf 141302814277654) (lf 52232641470535) (lf 52232641470535)) (node (lf 13724936103172250435636) (lf 9076707889463073259534) (lf 13724936103172250435636) (lf 13724936103172250435636)))) (node (node (node (lf 22541666230281) (lf 14020102025498287898684) (lf 7453232287984164061210) (lf 22541666230281)) (node (lf 57727112224777) (lf 9371846788543219826704) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 9371900852629469298742) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980353229) (lf 1157554860163170378) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980976582788) (lf 3375389) (lf 7748542329347709157414) (lf 7527046286980976582788)) (node (lf 11879702695) (lf 8043708243428550230044) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 9372062995410194464846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369543845) (lf 1126010966644441096) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087519273092) (lf 3457357) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825655833) (lf 9371720700947792756776) (lf 3825655833) (lf 3825655833)) (node (lf 14027448465) (lf 882794047046451212) (lf 14027448465) (lf 14027448465)) (node (lf 139104127393965) (lf 9002956940865608237068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 52228882882575) (lf 3539321) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 7600869301964008489006) (lf 12819292335) (lf 12819292335)) (node (lf 9076798002144061571270) (lf 1157533966220705818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 891797393312530454) (lf 2023543) (lf 2023543)))) (node (node (node (lf 92919001391241) (lf 140204578889919) (lf 7748524308352129875994) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 6198817661073102192664) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 9371927876426256826426) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587355) (lf 141304023318636) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198713999) (lf 3211559) (lf 1126010970805190726) (lf 113811198713999)) (node (lf 11879702697) (lf 6862963501421172195358) (lf 11879702697) (lf 11879702697)) (node (lf 130305886871749) (lf 9298276025712291807322) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551554600) (lf 738667307118805004) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14563877001) (lf 3473761) (lf 14563877001) (lf 14563877001)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 7718264915) (lf 725164211931660302) (lf 7718264915) (lf 7718264915)) (node (lf 1648386739964330030) (lf 945833992576483342) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 1319069) (lf 918841536971112478) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 9150503890549486485550) (lf 1548473) (lf 1548473)) (node (lf 14564384921) (lf 1157516374705487908) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 891803990382395414) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 1126015365898977306) (lf 13624270987)) (node (lf 128655344124076) (lf 9371873814539030609944) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912455598217) (lf 9371909869724328706120) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 7231763262812585050120) (lf 1827033) (lf 1827033))) (node (node (lf 82209907356971112272592904) (lf 3359035) (lf 9003056054142271029322) (lf 82209907356971112272592904)) (node (lf 64325524299813) (lf 9150404802561591132190) (lf 64325524299813) (lf 64325524299813)) (node (lf 5302214727) (lf 1157502079175065608) (lf 5302214727) (lf 5302214727)) (node (lf 9150666052578913616040) (lf 7748326142271943819276) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 102814874558603) (lf 3195245) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 8855401018067335692328) (lf 4094124061) (lf 4094124061)) (node (lf 134705007206611) (lf 137448483987470) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896979) (lf 7453223274187839537166) (lf 7986896979) (lf 7986896979))) (node (node (lf 125905424130181) (lf 6641530507245635469328) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 9371927869829187059758) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510733373595) (lf 1157533967026012198) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950812216) (lf 945866977925742614) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 13221601413) (lf 1144052860663447770) (lf 6125057707475405668378) (lf 13221601413)) (node (lf 127005875364007) (lf 9371729694952907980816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 8389369941) (lf 141304022990916) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787525) (lf 3326223) (lf 8560199067492894195748) (lf 112709673787525)) (node (lf 15906218125) (lf 9371729701549977747484) (lf 15906218125) (lf 15906218125)) (node (lf 1486246157188972619) (lf 9372062994310682837068) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1892547) (lf 1125984578364981256) (lf 1892547) (lf 1892547))) (node (node (lf 12147957893) (lf 3342663) (lf 12147957893) (lf 12147957893)) (node (lf 31339772698647) (lf 8043735266125826129950) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 1107974028146950152) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 9076680866765797359628) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14832345243) (lf 3162487) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 9150503889449974857772) (lf 4228341807) (lf 4228341807)) (node (lf 65426781003799) (lf 141303619682326) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205941) (lf 9002956941965119864846) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1188989886728896521) (lf 139105067245757) (lf 9002758790178584969242) (lf 1188989886728896521)) (node (lf 101716168335525) (lf 9371864802941729341456) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489772093634) (lf 9150666024534118629430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376087639) (lf 1044950573076250706) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3490077) (lf 1126027461332369446) (lf 43433863553039)) (node (lf 11745419407) (lf 9150566931048665137180) (lf 11745419407) (lf 11745419407)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 9076743914961557405704) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 3424597) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 7895990182247599030312) (lf 3825541145) (lf 3825541145)) (node (lf 16174948553) (lf 945832893064945676) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368015970476) (lf 9003074034455920082956) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122606218076303) (lf 3391869) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 5973401685) (lf 1157540563290570778) (lf 5973401685) (lf 5973401685)) (node (lf 66528440148023) (lf 1062934181702746134) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 6198790635083801870468) (lf 1153061708849987774) (lf 9076689881661633511450) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 7379454317788934766616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 8855355999663247949896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967038111) (lf 141304023400566) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124955783) (lf 3326247) (lf 9076743949046417866822) (lf 113810124955783)) (node (lf 11879686289) (lf 8855211861385427648542) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871693) (lf 9372063014101892137072) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899593) (lf 909804095509020684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 32437673631771) (lf 3162467) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 7896107275837910876200) (lf 12685107355) (lf 12685107355)) (node (lf 117661972979906) (lf 882794047180668942) (lf 117661972979906) (lf 117661972979906)) (node (lf 111225898279994892218925104) (lf 1107963581577740302) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 7896134300734210031662) (lf 1515697) (lf 1515697)) (node (lf 16711885001) (lf 1157536165915082788) (lf 16711885001) (lf 16711885001)) (node (lf 135805189939383) (lf 1107976775717404694) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1126027460527063066) (lf 1155085)) (node (lf 1417261) (lf 9372080980121890029592) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 9298276015816687157320) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810649) (lf 909801896485765128) (lf 1810649) (lf 1810649))) (node (node (lf 79724190736521) (lf 3440961) (lf 1126029662771576906) (lf 79724190736521)) (node (lf 12416622757) (lf 8043618172535514284062) (lf 12416622757) (lf 12416622757)) (node (lf 6375989319) (lf 141296371154952) (lf 6375989319) (lf 6375989319)) (node (lf 876619) (lf 9076491715581447454732) (lf 876619) (lf 876619))) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 9150666016837537234984) (lf 8389107765) (lf 8389107765)) (node (lf 16443416787) (lf 90170758299670) (lf 16443416787) (lf 16443416787)) (node (lf 66528306159669) (lf 7453232281387094294542) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1026919682631073957) (lf 7895909104260166680592) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521434181) (lf 9372062977818008420398) (lf 178126521434181) (lf 178126521434181)) (node (lf 122610245001371) (lf 1157552658723962918) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 1107996566926999574) (lf 136905775456473) (lf 136905775456473)))))) (node (node (node (node (node (lf 1597573) (lf 9445854497302812229816) (lf 1108000964973576214) (lf 1597573)) (node (lf 1324087980348211239) (lf 7526983229984559317008) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377215173) (lf 9371846808334429126708) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956933029675210) (lf 141304022745126) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1206988891270283277) (lf 3211529) (lf 1126035157108572186) (lf 1206988891270283277)) (node (lf 59926403915789) (lf 8043492070646436053020) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 9298086866831360507980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105561) (lf 1107960283042856968) (lf 2105561) (lf 2105561))) (node (node (lf 114910844559497) (lf 3178821) (lf 9076843034835289964626) (lf 114910844559497)) (node (lf 16443220149) (lf 9150485867354883948574) (lf 16443220149) (lf 16443220149)) (node (lf 114912858267791) (lf 1157532865501102088) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056427) (lf 7231871351402665394188) (lf 2056427) (lf 2056427))) (node (node (lf 981886983818403978) (lf 3375473) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 9372080988917983051816) (lf 12685107373) (lf 12685107373)) (node (lf 14832804037) (lf 108862456250390) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867061) (lf 9076545759876487626766) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11208302727) (lf 1144052309766652090) (lf 8560027925209495666714) (lf 11208302727)) (node (lf 1035927981531652230) (lf 7527109330774125920272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 9371846809433940754486) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832853205) (lf 1157554859894734918) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552835717) (lf 3490065) (lf 1126034058268016676) (lf 112711552835717)) (node (lf 130304812884133) (lf 9371783744745506291740) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410282221707) (lf 9150548944137946316878) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241477) (lf 1125991175434846216) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295670941) (lf 3539273) (lf 14295670941) (lf 14295670941)) (node (lf 16577405111) (lf 9371927861033094037534) (lf 16577405111) (lf 16577405111)) (node (lf 5436448785) (lf 88520081457164) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091621) (lf 1126008767889588236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17044242358287) (lf 3342711) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9371873825534146887724) (lf 4228243487) (lf 4228243487)) (node (lf 103367511432038939215052822) (lf 17249026070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134705544077493) (lf 9076861011850404134926) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 92919001325703) (lf 9445872513900345000124) (lf 7748515301152875118618) (lf 92919001325703)) (node (lf 101716168335497) (lf 9372026932528314974224) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 141304023105618) (lf 8523604055) (lf 8523604055))) (node (node (lf 1216014783430770703) (lf 3178789) (lf 1126010970670972996) (lf 1216014783430770703)) (node (lf 3288703017) (lf 9372080982320913285148) (lf 3288703017) (lf 3288703017)) (node (lf 59928551661581) (lf 9150666042126304673878) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1126035155900612616) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3539287) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 8855247895680004816936) (lf 12416639129) (lf 12416639129)) (node (lf 63227757764691) (lf 1157554856002420748) (lf 63227757764691) (lf 63227757764691)) (node (lf 8523751503) (lf 1126035156169048076) (lf 8523751503) (lf 8523751503))) (node (node (lf 999903581619609742) (lf 3539325) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 466993) (lf 7600959373956556062766) (lf 466993) (lf 466993)) (node (lf 5973385241) (lf 1098966830100152346) (lf 5973385241) (lf 5973385241)) (node (lf 13798732086666477846614) (lf 891802890870751254) (lf 13798732086666477846614) (lf 13798732086666477846614)))) (node (node (node (lf 7379454317793767399556) (lf 1056881) (lf 9002920919765170602010) (lf 7379454317793767399556)) (node (lf 12550774923) (lf 9371765728147973521432) (lf 12550774923) (lf 12550774923)) (node (lf 110514274869385) (lf 9150512912042392404040) (lf 110514274869385) (lf 110514274869385)) (node (lf 778329) (lf 7305541231908302716936) (lf 778329) (lf 778329))) (node (node (lf 7600842263877932630150) (lf 3391789) (lf 9076897071433748742214) (lf 7600842263877932630150)) (node (lf 12550856885) (lf 8043564129339985739806) (lf 12550856885) (lf 12550856885)) (node (lf 8707854109071898132676) (lf 10805583894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 1107962482066112524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3959676955) (lf 3342691) (lf 3959676955) (lf 3959676955)) (node (lf 16845889723) (lf 9298077839840896450600) (lf 16845889723) (lf 16845889723)) (node (lf 64327403610181) (lf 1157540562485264398) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011597586640) (lf 7305604285601620901902) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 160532187676709) (lf 1144052856904466556) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105505) (lf 9371873826633658515502) (lf 2105505) (lf 2105505)) (node (lf 52232909905947) (lf 1157559255659610148) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050110474928310) (lf 137452107366422) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 106661890015364) (lf 140204713140443) (lf 1108013059601661974) (lf 106661890015364)) (node (lf 100617059377319) (lf 7895963147455695224848) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 8855392017465150701620) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224362949183415074970) (lf 945863684692525124) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 86321394720907) (lf 3244301) (lf 7748515306650433257508) (lf 86321394720907)) (node (lf 11879686309) (lf 8043537106642709839900) (lf 11879686309) (lf 11879686309)) (node (lf 50033081294923) (lf 9298122895628379537484) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 7231817306008113594376) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252833928) (lf 3293509) (lf 1126034061355024466) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 8855355976573503766558) (lf 12416622757) (lf 12416622757)) (node (lf 122609439662223) (lf 945844441561317384) (lf 122609439662223) (lf 122609439662223)) (node (lf 68726792478765) (lf 9076545758776975998988) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51129237069837) (lf 3482023) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 8043618180232095678508) (lf 12685058205) (lf 12685058205)) (node (lf 48934106587159) (lf 115457378631702) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681396) (lf 7748524301755060109326) (lf 13724936103172250681396) (lf 13724936103172250681396)))) (node (node (node (lf 13356032135) (lf 68727329235005) (lf 1125990077131161626) (lf 13356032135)) (node (lf 22542605918217) (lf 7896107262643771342864) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 8855364996966898057270) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832804045) (lf 141304023007302) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3424537) (lf 7748524314949199642662) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 8855355975473992138780) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 9298239990318203011150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676901) (lf 8707773004689676255240) (lf 15906676901) (lf 15906676901))) (node (node (lf 116560313417880) (lf 3293515) (lf 116560313417880) (lf 116560313417880)) (node (lf 16577388711) (lf 9372080983420424912926) (lf 16577388711) (lf 16577388711)) (node (lf 14027448525) (lf 738678858970333196) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590605) (lf 1126010966912876556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52228882915343) (lf 3449251) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9372026947921477763116) (lf 12819325103) (lf 12819325103)) (node (lf 135804653068499) (lf 882794047985975322) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117027413064843444) (lf 738675003700232214) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 92918464454789) (lf 8523800671) (lf 9076680874462378754074) (lf 92918464454789)) (node (lf 101716168319113) (lf 7526974227183351070744) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 141304023285864) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3309861) (lf 1126034060415500356) (lf 96216999387271)) (node (lf 7583703081) (lf 8043537107742221467678) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 9372081014206750490710) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 8707502790911056789516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84628054252200188107210760) (lf 3375457) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 63228026216531) (lf 141304022532108) (lf 63228026216531) (lf 63228026216531)) (node (lf 1648386740367212622) (lf 882783596853772302) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 270361) (lf 3539327) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9371846805035894243374) (lf 1564849) (lf 1564849)) (node (lf 14564384981) (lf 137449759260698) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672215) (lf 1107975676205760534) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13624254603) (lf 2105585) (lf 8707809043382299934746) (lf 13624254603)) (node (lf 15772115119) (lf 9371846792941266337816) (lf 15772115119) (lf 15772115119)) (node (lf 119310502125705) (lf 9371900862525073948744) (lf 119310502125705) (lf 119310502125705)) (node (lf 663585) (lf 9002641686692668473352) (lf 663585) (lf 663585))) (node (node (lf 9346855575561) (lf 3424565) (lf 9076743951245441122378) (lf 9346855575561)) (node (lf 1523894) (lf 7379517371482252951582) (lf 1523894) (lf 1523894)) (node (lf 1695823) (lf 17249026081) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 7231817308207136849932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87421711769739) (lf 3309929) (lf 87421711769739) (lf 87421711769739)) (node (lf 2056379) (lf 9150512894450206359592) (lf 2056379) (lf 2056379)) (node (lf 119311307530437) (lf 1157559254183215118) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818463007429755056) (lf 8707556835206096961550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 125905692598437) (lf 7895891089861657165840) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 9150548926545760272430) (lf 1663171) (lf 1663171)) (node (lf 121510733439179) (lf 882796797234806822) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393785) (lf 1062958370958917654) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 13221568645) (lf 140204578791643) (lf 137454792048662) (lf 13221568645)) (node (lf 127005875314855) (lf 7379481334988652527632) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9372026952319524274228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369947) (lf 1157554859760517188) (lf 8389369947) (lf 8389369947))) (node (node (lf 112710479093899) (lf 3211535) (lf 9002902910864219226148) (lf 112710479093899)) (node (lf 11611185293) (lf 7527055294175667142684) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360290627659) (lf 9298239989218691383372) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925349) (lf 8559982879317617229832) (lf 1925349) (lf 1925349))) (node (node (lf 10537345157) (lf 3227975) (lf 1126034063099854956) (lf 10537345157)) (node (lf 134702859460773) (lf 8855364983772758523934) (lf 134702859460773) (lf 134702859460773)) (node (lf 999913480378728590) (lf 1157554855733985288) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129722466349) (lf 8560172032700990390284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 85837127663781805736280076) (lf 3277173) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9371846803936382615596) (lf 16980091037) (lf 16980091037)) (node (lf 52232641470487) (lf 129753177489430) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028053) (lf 1126010967047094286) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 40133852274697) (lf 114852675792886373586534460) (lf 7748380193164053757978) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 7600977371862391160848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393151111) (lf 8855401025763917086774) (lf 118211393151111) (lf 118211393151111)) (node (lf 14832738461) (lf 1157559258209747018) (lf 14832738461) (lf 14832738461))) (node (node (lf 1171471) (lf 3391773) (lf 9076707902657212792870) (lf 1171471)) (node (lf 11879702671) (lf 9371873816738053865500) (lf 11879702671) (lf 11879702671)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 8560235080896750436360) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080579607) (lf 3277139) (lf 2080579607) (lf 2080579607)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 14027432137) (lf 1157532865769537548) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368016167116) (lf 9076743917160580661260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52231030431767) (lf 3187075) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292319) (lf 7600878309163263246382) (lf 12819292319) (lf 12819292319)) (node (lf 999917878962176198) (lf 909815645750247450) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827109511283) (lf 909811792090447894) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 110511187435657) (lf 1153061709118619870) (lf 8560181047596826542106) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 7379409281792660979736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 9372026955618059157562) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070879) (lf 1157560360539963508) (lf 14967070879) (lf 14967070879))) (node (node (lf 113810124955787) (lf 3227943) (lf 8560235114981610897478) (lf 113810124955787)) (node (lf 11879702673) (lf 7527046288075924013086) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 9372063002007264231514) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361843598065704) (lf 747674506507763724) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 972878685320454280) (lf 3490145) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1414164371881811994) (lf 8043618178033072422952) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 12470512453668972429395) (lf 1157509776159227918) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1974385) (lf 1044913185855029262) (lf 1974385) (lf 1974385))) (node (node (lf 1319065) (lf 981891931754414110) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9298077843139431333934) (lf 1548465) (lf 1548465)) (node (lf 14564368585) (lf 882795697723179044) (lf 14564368585) (lf 14564368585)) (node (lf 140204310323415) (lf 909818389160312854) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1269899) (lf 3350935) (lf 8707908122574102265882) (lf 1269899)) (node (lf 128654538801290) (lf 9371900836136794882072) (lf 128654538801290) (lf 128654538801290)) (node (lf 128107668906181) (lf 8855419050058031251528) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827025) (lf 8559928836122088685576) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072140) (lf 3506491) (lf 1126027463748288586) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 9371765731446508404766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 43435743043599) (lf 725157614459142152) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 8559982881516640485388) (lf 1925227) (lf 1925227))) (node (node (lf 120407060603019) (lf 3244397) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107771) (lf 9150548923247225389096) (lf 8389107771) (lf 8389107771)) (node (lf 14832804051) (lf 141304022548494) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 7748371179367729233934) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 6715317483540607893520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 9150666020136072118318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 122610245066955) (lf 1157536166049300518) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643749955258445145505848) (lf 1044946171204288534) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1351813) (lf 1144052860663447738) (lf 7231862351899992031258) (lf 1351813)) (node (lf 819750800968704134) (lf 7527082309176361648144) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 9371783759039157452854) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820701) (lf 1157536168196784198) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3375377) (lf 9002920925262728740900) (lf 95118293082253)) (node (lf 97318390243469) (lf 9371765730346996776988) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 9372081008709192351820) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 7453223270889304653832) (lf 1925315) (lf 1925315))) (node (node (lf 14295441541) (lf 3408201) (lf 14295441541) (lf 14295441541)) (node (lf 34638307581975) (lf 8043744273325080887326) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465229) (lf 1157560353292206088) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749316948012) (lf 7748524300655548481548) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 121506572230797) (lf 3211639) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 9298077842039919706156) (lf 4228341791) (lf 4228341791)) (node (lf 52232641372183) (lf 135247849332758) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641074869) (lf 9076743918260092289038) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1188989886728962057) (lf 139105067180253) (lf 9076545766473557393434) (lf 1188989886728962057)) (node (lf 92919941079177) (lf 8855364976076177129488) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 9372026953419035902006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376087631) (lf 1157552661676752978) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863667727) (lf 3522845) (lf 1126029660355657766) (lf 43433863667727)) (node (lf 12819226767) (lf 9298140883638609985564) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710733) (lf 9298239993616737894484) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 1126015364691017736) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 14027399313) (lf 945832896219463692) (lf 14027399313) (lf 14027399313)) (node (lf 9298226494919463764140) (lf 9076861010750892507148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 855771900802187406) (lf 3416479) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 8120901719) (lf 1044923634571608090) (lf 8120901719) (lf 8120901719)) (node (lf 69826975260759) (lf 1098962979258581014) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7379382255801213173892) (lf 2105473) (lf 1126008768829112346) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 7895963151853741735960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 9150503904843137646664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587343) (lf 630578716099051528) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198697607) (lf 3424553) (lf 1126015368851767366) (lf 113811198697607)) (node (lf 16174686381) (lf 9297933719155262193694) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323589) (lf 9372081028500401651824) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 945832893064855564) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 50029859676187) (lf 3195235) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845873339) (lf 8043681228427855724584) (lf 16845873339) (lf 16845873339)) (node (lf 119860996235458) (lf 1157532865903755278) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856721) (lf 137448483110926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1315079681447624741) (lf 1144026468625399884) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 8043708253324154880046) (lf 1515681) (lf 1515681)) (node (lf 14564270233) (lf 945846092506480676) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371723990) (lf 137450093854742) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 9003074042152501477402) (lf 24740957921293)) (node (lf 26941055082509) (lf 6346391615862070296604) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 9372062992111659581512) (lf 128107668906121) (lf 128107668906121)) (node (lf 1810641) (lf 945830694041600008) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059465) (lf 3473729) (lf 1126034060818153546) (lf 114908697059465)) (node (lf 1515701) (lf 9371783745845017919518) (lf 1515701) (lf 1515701)) (node (lf 5302181903) (lf 725164211529007112) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 1125984578633416716) (lf 16846266603) (lf 16846266603))) (node (node (lf 120409073868939) (lf 3211631) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094009373) (lf 9298239969427482083368) (lf 4094009373) (lf 4094009373)) (node (lf 134704738771141) (lf 141298250317846) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 7748380186566983991310) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1026915284316102788) (lf 9371648630159615164432) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521466949) (lf 9372080992216517935150) (lf 178126521466949) (lf 178126521466949)) (node (lf 138003407855819) (lf 1157554857747251238) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 137452510068758) (lf 136905775456441) (lf 136905775456441)))))) (node (node (node (node (node (lf 1138823) (lf 9445854497302006923448) (lf 137453047005206) (lf 1138823)) (node (lf 161631296618535) (lf 8043492064049366286352) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111478853765) (lf 8855355988668131672116) (lf 117111478853765) (lf 117111478853765)) (node (lf 8191345281055680184474) (lf 891820489163980868) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 1207006483456327693) (lf 3293449) (lf 7305658340891777351716) (lf 1207006483456327693)) (node (lf 59927477723149) (lf 8855148809891132719132) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769480) (lf 8855392030659290234956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777825) (lf 137448080457736) (lf 1777825) (lf 1777825))) (node (node (lf 7674566190327676371080) (lf 3195205) (lf 1126027464285159506) (lf 7674566190327676371080)) (node (lf 1482917) (lf 9371846796239801221150) (lf 1482917) (lf 1482917)) (node (lf 122609439695047) (lf 891801246032773128) (lf 122609439695047) (lf 122609439695047)) (node (lf 1925323) (lf 7305658327697637818380) (lf 1925323) (lf 1925323))) (node (node (lf 981886983952621706) (lf 3408241) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 7527082324569524437036) (lf 12685107357) (lf 12685107357)) (node (lf 16443416773) (lf 141300532297750) (lf 16443416773) (lf 16443416773)) (node (lf 66528305913909) (lf 1125991175837499406) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13355786375) (lf 2072701) (lf 8707601877799440515098) (lf 13355786375)) (node (lf 1384489) (lf 7600896307069098344464) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 9150503894947532996662) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832853197) (lf 1157559257941311558) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552966797) (lf 3522833) (lf 1126035157779660836) (lf 112711552966797)) (node (lf 130303739076749) (lf 9371846795140289593372) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241445) (lf 1126007668109508616) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295670917) (lf 3162443) (lf 14295670917) (lf 14295670917)) (node (lf 135802102669479) (lf 9298239963929923944478) (lf 135802102669479) (lf 135802102669479)) (node (lf 7583965257) (lf 141296639590412) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 8560199054298754662412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 34636696870935) (lf 3375481) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 8855392013067104190508) (lf 8523341871) (lf 8523341871)) (node (lf 119311441748167) (lf 738678859909857306) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748884) (lf 1126029658745045006) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 110511187370119) (lf 9445872513899808129212) (lf 8560172040397571784730) (lf 110511187370119)) (node (lf 128105521160359) (lf 9298275985030361579536) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 8043699252721969889338) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 1157554862176436328) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387275) (lf 3195173) (lf 9076743947946906239044) (lf 96216999387275)) (node (lf 3288702993) (lf 6715371534432717832222) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 9298239994716249522262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 6124958620587021942796) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 9371756729744811786280) (lf 16711622839) (lf 16711622839)) (node (lf 5839167571) (lf 1098955282677243916) (lf 5839167571) (lf 5839167571)) (node (lf 8523751471) (lf 693632409685639182) (lf 8523751471) (lf 8523751471))) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 8855337970971087274030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120901705) (lf 1157559254988521498) (lf 8120901705) (lf 8120901705)) (node (lf 13798732086666477846582) (lf 909817289648668694) (lf 13798732086666477846582) (lf 13798732086666477846582)))) (node (node (node (lf 9597722763) (lf 2105599) (lf 9076707896060143026202) (lf 9597722763)) (node (lf 15772115117) (lf 7527109335172172431384) (lf 15772115117) (lf 15772115117)) (node (lf 128107132035271) (lf 9298086864632337252424) (lf 128107132035271) (lf 128107132035271)) (node (lf 761945) (lf 7453115184498247565320) (lf 761945) (lf 761945))) (node (node (lf 7600842271574581174410) (lf 3457325) (lf 1126034060549718086) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 8855220868584682405918) (lf 12483739828) (lf 12483739828)) (node (lf 8117504253868195217548) (lf 141302814277665) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 137448348893196) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6107160603) (lf 3178857) (lf 6107160603) (lf 6107160603)) (node (lf 12819325083) (lf 9371864816135868874792) (lf 12819325083) (lf 12819325083)) (node (lf 12544200349672429731908) (lf 1044923633766301710) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153054011597586608) (lf 7453178238191565750286) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1315079681447624741) (lf 5756068777307456864272) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 8855392014166615818286) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 50033349713947) (lf 1157560355171254308) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 909835981346619414) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 9463472261) (lf 139105067163867) (lf 137454523580438) (lf 9463472261)) (node (lf 96218610196615) (lf 8043537100045640073232) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224371956382669815962) (lf 1157540566109143108) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 95117487743115) (lf 3293453) (lf 1126007669988556836) (lf 95117487743115)) (node (lf 11879686285) (lf 9371702679952213475356) (lf 11879686285) (lf 11879686285)) (node (lf 58829174317131) (lf 8855419052257054507084) (lf 58829174317131) (lf 58829174317131)) (node (lf 942187) (lf 7305604282303086018568) (lf 942187) (lf 942187))) (node (node (lf 221207) (lf 3342661) (lf 1126035160866668626) (lf 221207)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480378728646) (lf 1157540562082611208) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 59930564993069) (lf 1125991175703281676) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10478020867438799962124) (lf 3506545) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 7600959372857044434988) (lf 16980091061) (lf 16980091061)) (node (lf 48934106488855) (lf 141301337702422) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724918087124272185396) (lf 1126008768023805966) (lf 13724918087124272185396) (lf 13724918087124272185396)))) (node (node (node (lf 891803995215036551) (lf 14020102025498824900700) (lf 7231871359099246788634) (lf 891803995215036551)) (node (lf 57727112241189) (lf 8043681215233716191248) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 9150512902146787754038) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353237) (lf 1157540566511796298) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046286980976582794) (lf 3473689) (lf 8707755006783841157158) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 9372026966613175435342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547845) (lf 9002920909869565952008) (lf 16443547845) (lf 16443547845))) (node (node (lf 116560313385092) (lf 3342667) (lf 116560313385092) (lf 116560313385092)) (node (lf 1107989974287311014) (lf 7379472340983537303592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448521) (lf 1157515273583230988) (lf 14027448521) (lf 14027448521)) (node (lf 139104127590573) (lf 8560235083095773691916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52231030431771) (lf 3473785) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 135804116164807) (lf 1157532866709061658) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041811574325428) (lf 747682203089190934) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 110510650499205) (lf 8523800639) (lf 1126007669317468186) (lf 110510650499205)) (node (lf 128104447385737) (lf 7600761203478323494936) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 9150566947541339553850) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070935) (lf 1157559260491448428) (lf 14967070935) (lf 14967070935))) (node (node (lf 113809185431687) (lf 3326245) (lf 1126035159927144516) (lf 113809185431687)) (node (lf 7583703057) (lf 8855193846986918133790) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082829) (lf 9150666044325327929434) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098120) (lf 1125977981563551756) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 10330573028833030774792) (lf 3408225) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 8855256902879259574312) (lf 12416524441) (lf 12416524441)) (node (lf 6107619411) (lf 88520215674894) (lf 6107619411) (lf 6107619411)) (node (lf 1648386740367212590) (lf 891790796242731022) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 270353) (lf 918841536031588368) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 7600977388355065577518) (lf 1564833) (lf 1564833)) (node (lf 14564384969) (lf 141304022646810) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672183) (lf 137449959620630) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10403045515) (lf 3187075) (lf 9002956948562189631514) (lf 10403045515)) (node (lf 15772016779) (lf 8043699234030272217112) (lf 15772016779) (lf 15772016779)) (node (lf 128106595147913) (lf 8855401035659521736776) (lf 128106595147913) (lf 128106595147913)) (node (lf 106390194915959185433296928) (lf 9076428662987640897544) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 44531361898509) (lf 3506485) (lf 1126015369120202826) (lf 44531361898509)) (node (lf 1482805) (lf 7896026205547059920926) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 630578716837249032) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150634525732254580904) (lf 7305604284502109274124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 102815008792731) (lf 3342697) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 9371873823335123632168) (lf 16845856923) (lf 16845856923)) (node (lf 14564368595) (lf 1157560353694859278) (lf 14564368595) (lf 14564368595)) (node (lf 7986913395) (lf 9076491716680959082510) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517145063557) (lf 5829873768000938803216) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 138003542139091) (lf 1157532867514368038) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077785) (lf 1107994367903711254) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1155205) (lf 140204578660539) (lf 137455328985110) (lf 1155205)) (node (lf 127004935774343) (lf 7527055287578597376016) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 9372062981116543303732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241869853) (lf 1157559257807093828) (lf 6241869853) (lf 6241869853))) (node (node (lf 112711552835723) (lf 3244303) (lf 1126008769500200996) (lf 112711552835723)) (node (lf 15906218149) (lf 7600842270470639566876) (lf 15906218149) (lf 15906218149)) (node (lf 1486246156383649867) (lf 9372026965513663807564) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1876163) (lf 8707556831907562078216) (lf 1876163) (lf 1876163))) (node (node (lf 12147990681) (lf 3260743) (lf 1126035162611499116) (lf 12147990681)) (node (lf 16443154597) (lf 9150512888952648220702) (lf 16443154597) (lf 16443154597)) (node (lf 999913480378695822) (lf 1098966828892192776) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68726792233005) (lf 8707745985290935238668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10478164998020239958028) (lf 3309941) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564735) (lf 7600977387255553949740) (lf 1564735) (lf 1564735)) (node (lf 65426781003847) (lf 141303082745878) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 8560235084195285319694) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 40134926016521) (lf 139105067245805) (lf 8560036932408750424090) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 8043699229632225706000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127007486173319) (lf 9150548930943806783542) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980353181) (lf 1157560357721391178) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603766799) (lf 3440925) (lf 1126010968657707046) (lf 25840603766799)) (node (lf 97318524477583) (lf 9371900838335818137628) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 9371909876321398472788) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577798375) (lf 8707809033486695284744) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691192343) (lf 3293523) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 7600842277067709333544) (lf 3825639449) (lf 3825639449)) (node (lf 16174948557) (lf 1157533965281181708) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167084) (lf 1126015364959453196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 1108007568621101266) (lf 1157536165243994138) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 945840589646282774) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 110512261177481) (lf 1153061709118619838) (lf 8707755000186771390490) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 8043492068447412797464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 9372062984415078187066) (lf 57729796874249) (lf 57729796874249)) (node (lf 14967038159) (lf 141304023384180) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198697611) (lf 3260711) (lf 8707809067571555745862) (lf 113811198697611)) (node (lf 16174686383) (lf 7600833264370896437278) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629963) (lf 9372081016405773746266) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835915977) (lf 882782497342144524) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 1414164371881811994) (lf 9371783751342576058408) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 120410953392339) (lf 1157515273717448718) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194665) (lf 1062927584632946702) (lf 7584194665) (lf 7584194665))) (node (node (lf 1319057) (lf 1144021519950659638) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9371864819434403758126) (lf 1548449) (lf 1548449)) (node (lf 16711885013) (lf 1157532867380150308) (lf 16711885013) (lf 16711885013)) (node (lf 140204310323383) (lf 945847186716147734) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13624369291) (lf 3416479) (lf 9003056027753991962650) (lf 13624369291)) (node (lf 128655344107658) (lf 9372026936926361485336) (lf 128655344107658) (lf 128655344107658)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 1125977981295116296) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072136) (lf 3350935) (lf 9003074068540780544074) (lf 82209907429036952849072136)) (node (lf 1387172460931514421) (lf 7527109338470707314718) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6375989323) (lf 1157503178686709768) (lf 6375989323) (lf 6375989323)) (node (lf 893035) (lf 8707556834106585333772) (lf 893035) (lf 893035))) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 8855419032465845207080) (lf 4094074925) (lf 4094074925)) (node (lf 134704470319301) (lf 88521021014038) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 7231871352502177021966) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125906229502117) (lf 7526974222785304559632) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 9298239972726016966702) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356819) (lf 1157540564095877158) (lf 138003676356819) (lf 138003676356819)) (node (lf 113643749955257345633878072) (lf 1062960569982205974) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1613957) (lf 1144052860663316666) (lf 7305649328194964455450) (lf 1613957)) (node (lf 1035927981531660455) (lf 7896026197850478526480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 7896107283534492270646) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369933) (lf 1157540566243360838) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479126669) (lf 3408145) (lf 1126010968523489316) (lf 112710479126669)) (node (lf 130304007577765) (lf 7527109337371195686940) (lf 130304007577765) (lf 130304007577765)) (node (lf 129206509478091) (lf 8855392031758801862734) (lf 129206509478091) (lf 129206509478091)) (node (lf 128658297356482) (lf 7748371176069194350600) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 14295670937) (lf 3424585) (lf 14295670937) (lf 14295670937)) (node (lf 65424633159703) (lf 8855419026968287068190) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965263) (lf 137449759113224) (lf 7583965263) (lf 7583965263)) (node (lf 13429788191944845393964) (lf 8707754992490189996044) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14832345229) (lf 3252619) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 9371864818334892130348) (lf 8523341883) (lf 8523341883)) (node (lf 65427317907479) (lf 135248588226582) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461525) (lf 1126015365093670926) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 84122371432583) (lf 139105067180221) (lf 1125991176642805786) (lf 84122371432583)) (node (lf 128104447402149) (lf 9150512881256066826256) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 9298276005921082507318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604059) (lf 1157554860700041298) (lf 8523604059) (lf 8523604059))) (node (node (lf 1215997190170869775) (lf 3359007) (lf 7748524331441874059332) (lf 1215997190170869775)) (node (lf 855780697969049742) (lf 9371927859933582409756) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535388872717) (lf 9372026969911710318676) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1126027459319103496) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 16174948497) (lf 1157540562351046668) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007367613317292) (lf 1126029658610827276) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 999887088878043278) (lf 3441021) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 516157) (lf 8855274920576303972398) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 1157552657918656538) (lf 5973401625) (lf 5973401625)) (node (lf 69826975260727) (lf 1107970178647539734) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 7379454313395251101828) (lf 1056895) (lf 7748542322750639390746) (lf 7379454313395251101828)) (node (lf 12550791341) (lf 8855193843688383250456) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 9298077857433082495048) (lf 114912455614661) (lf 114912455614661)) (node (lf 14966972575) (lf 5682227753418909384712) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198828687) (lf 3457321) (lf 8707908146763358076998) (lf 113811198828687)) (node (lf 11879653521) (lf 7379481342685233922078) (lf 11879653521) (lf 11879653521)) (node (lf 114912724033677) (lf 9372081032898448162936) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 1044912086343401484) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3959660571) (lf 3228003) (lf 3959660571) (lf 3959660571)) (node (lf 12685107355) (lf 8855337967672552390696) (lf 12685107355) (lf 12685107355)) (node (lf 119861130453186) (lf 891801246435426318) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507057856689) (lf 6051225688587089690638) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1315079681447624741) (lf 963883583041880142) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 8855364992568851546158) (lf 2105529) (lf 2105529)) (node (lf 16711884953) (lf 1044925284308811812) (lf 16711884953) (lf 16711884953)) (node (lf 1144050661371723958) (lf 891820483057057814) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 42333143965709) (lf 3547567) (lf 1126029659550351386) (lf 42333143965709)) (node (lf 59926672416805) (lf 6862900449926877265948) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 9372081006510169096264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105565) (lf 1044909887320145928) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559503) (lf 3506497) (lf 1126035160329797706) (lf 114910844559503)) (node (lf 16443187381) (lf 7600959365160463040542) (lf 16443187381) (lf 16443187381)) (node (lf 6375989263) (lf 1157509775756574728) (lf 6375989263) (lf 6375989263)) (node (lf 15906726091) (lf 7748371178268217606156) (lf 15906726091) (lf 15906726091))) (node (node (lf 837756402579759242) (lf 3244399) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 14564368581) (lf 91270269943830) (lf 14564368581) (lf 14564368581)) (node (lf 68727329415221) (lf 8560036925811680657422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1026919682362613892) (lf 6198817656675055681552) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 9371765743541136310324) (lf 117111747322053) (lf 117111747322053)) (node (lf 120410684874907) (lf 1157559255793827878) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775325369) (lf 1044950569250865174) (lf 136905775325369) (lf 136905775325369)))))))
set_option maxRecDepth 524288 in
private def p42784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b245a98049183949f623f886b10d20f8c1ef869f0f521b040f48254a4f724144da899aa4f3012493bc051001949d634a9166a4e720d44df887911da0bda938c5870f4d49be0b18dcea4db30c43258af4a4d7122412e8c2500722d4a934c3070401499e3118196a4bb1a44482925b936a256a92ccbbb0e9230c260ec86713ae307492c8075001a389c43386890d0a004400f8d191c2e12042268c24a4b3371c43389d70cee0f941f183df07b20f446cd81c115ea06946b68071001a004492e920514c930766a4886713ae1a2433f83e507c60f6492d8dc703422a7492c800d00e235b491e810915ea288c0ad807d016e30745c5926584be2eea92cd25b1a92219c33f83d907ca068454e868907c6000c008801f24ba043492c8a651446046c03f807d18522e2c273850901ca097c173526386d60b9a92dc15710ce21b461e88691886275c675885d07c60f6492d8a9d0c460e040c988bb10fa270c41a87090e262e2c1549261803a497a92dc8670332352492d9261022a4974532526190ce275c92fc075001949766a488670d120f941f183df0022007468c810d24b2288c0198b5304a60aec911525b804e00ac92ccd6d10ce1a241f283e31a32042c0768a22a4af0dbc176525589e638b2929c6b122cd4946436886b19221c44667524f80de061a926c5b70885492e71f81111b2d4926034800ca3731a24342801b001e1222441c9b51105236e46d91b90849491e037800ca48b21b443487010e6905d631581750341490e16c81e904a518ee43185bd0c7619ba920c5bd10c60cd41d087bb078e1fd45c988fa88870fac221521b8a6a486a308c611032d48fe33b8516a47b0f4433b81c2a47705cc00652398d4a106291bc66f10a2271c4a6523591d60be2919c1d3070e0eac1f352318d4e07fa90dc3ff090134d61f4852f0ca248ac90d868d093a175420c4d339a6634d41f3522f8cee19e41f3522d87fe18b4273476d90da1db2915c6250c4e1062914c49d0a21489e47c83c6a44b1d5c3a8521b8a5e486c3464adfa44a02ec05c8adea44b2bfc05b8bc4a447094c12e92218d76089290fc3e9082d48760f4825ca3df47bc3ef521b88c2144290cc3eb085a003290bc0690151485643f8958972721e44d546118cde22d44de894e8a8718442a14b91937a23922c6cb911726218c2c645438c76150a909c8130c1548460e98635014e06822a1c5bb0a8619bc2b3894f241f26f449c495590fa255433749c79392271a906c25b005a121a905c5db100d48266eb8dd507cd481e3528416a3c70d9419482ec8dcf1b9c40448e7a3c6239a696cd2f1a5a0f9a6f4cde91bd60f9a902c1d523e21a141f35203832e0be445b89ad11d9480635d869ea3ff1a8434f51fd87160b641f351fb8d5a1acc27251f98dfa1a7a8fbc02d001947761f491dca3eb17648f851f3860e04a22eec1d50bba05528f8c1d502a906f60e883af0379225644a89b7125147be34d86bf0d7a00bc006518d8d22463410351eda24a24a28f0c38123c147ae06288d5112f267c44b51e98d661a7a2cac3ed0e0e12ca2c6c5950b1a19ba8f2c70523c9479e4e488f2a3cb0db413c443b87d610ea8f1c98d117147864308623078e065c47c89bd1169477e1e3898b131a23f28eec5790ab9476e4de8986a3b30fa4231843aa3af01ac14a80a89e070c1c1858f02a3ab1ac434f4971936a25c28e9c31704014746436886910ce32d43a38caca39f0f8c1ec802100360aa28e6c68907ca0f8c0508108a36746cc21151cb929624628e4c02301c5471e10381e3238b45dc46851c3897631728e0c5790b72156a8bfc06722fd3316436886b198921d643a890ea37f453421151bd90ea236a8ddc8db084e46e643a891aa36f26dc44a51b5844e08c41178d1d1bce004c0fe51b39232252c46c51b1802a00328d7c01d001946b6436886b0d961b3461d4cc58d961b3466251ab802a44da8b1d1630d2124ae4cf892aa3531bdc34851a790ea233a8d2c3ed23471c1434f518b90da21a48c551a187da006c26a8418a33f158c1fe519390da21a48c9519d824e00328cdc74b0e8e30b28ccc2270da124de4a58936a32f02046a251958d22258449ac9811269464e14b8736a323118c374518f8d22463646989b712b9462e2698734a31308bc0f151878562082a8c2c705230721a4433918186da20728bfc01b001945f6349886d10d61a2434286b909021bca8bdc00d04ca08028bcc5770f4d45de4da88c4911326d44445175803e15e40985173a2b612628b8d127125545be43588690af61e9a8b6c043021545ae3e18bfaa2d31eec659516790d621a48b2c3090f51458e4b1915d0935458625c849922bf451c1fc515d929624b28adc92d0d2221cc4b1515990de24141fd515790da21ac4338b8316f61d1c59f515580ce454e015800ca2a313cc24d914f884e45368968928a29712e48a4c49907fa451e4939145936a24128a1c86b10ce16bc3ee5141863e082289fc86b10d244f618587a8a277003c34e913980ce44de011800ca26b019c006513389720ff2898c691084e44be4ae912d936e244a4afc95f0d212ece435886917662f843c28be2a257389c2798e34a25316d43ee5127933e257a892c9b711a5448e435886910ce1f843ee82e50d261ea2890c32d223f1afc3ef511d87c60f7c1068254a2371a24342842908fd) (q (ReplayFast.packedGroup 6 0xf64154927f03d21ec295bc86910ce310c4358c4118661e0c156886d187a0f8c1ec8d451a921c4c3d88b8b03d20aa2953c86710da30f4295886b1882172c0e689d700f603e444f88a1114621dc43c887b116a22b447e8953029a06d454e926b812a00320dac86910ce310c42e867707ca0f4431183810cde06541e381b502ae070457a491d855a219c4368c3d10d2310c344867f24d61c4c3888b8b18524ad4953891d09d601ec05080a714462a740e782cf0c460e043f5889f10ee22d40cb52b590ce21ac620868507be0cfc95492b3a3e22992953c86710d63104619886918861e0c9538d131a324ac635187a6a54f219c4358c411866170c4348c430f0621743fb89af10f6237c4d58879114221b461e926b0e2230a43898b8b055a1a2433f83e307b24a7c3f584eb0552100423c81d91c9208dc3d881e916a51fae03d80a11446073c3f5526b855a219c4358c4110da30f44348c4310ba3454723846f08f24a7c953898910f226ac954926b18661e0c2e187f6a4d7219c4358c41055a34549548e4708de11e470a8e25088a158493585bd255f1094956c3fb2557451448852a9867a0cfc5a9805914c949ae1568d151c8e11bc23c886710da30f494f92a7131221e44d588ad19d221ac6208869188621743fb87f50f0a49ac5ff814d25454a9e156886710da30f442e86890cfe19dc3ad85230a3e14ac6148c31144613ac07d8516a53f0b341678b5300ae288a943c68507be47c2935c7b3055a219c34286771c8e11bc71285b90b4230e248ec2ad10ce21b461e886918860ffc61487111a2a11e472347eb8a5603e2156c86910ce310c38482ad0d5221ac62086a1250e39243c18c330f0a2ffc0928a9d0c460e0442e86930fbe392c3f587ed19ce047c532891d029e4a84455491d90ce21a4621886b18820ab435092870d5239243c18c330f0a2ffc3558685023e2994356868907c60f7c018926a855b1c04433886b188221b443486850cfe1cd4156891d0b86171c2e58c33184a29941ff8589023e1ea248ec2ad10da21a43808735250e1c24433886b1882310c42e86850cfe4a7c3ba87830f0a30cc5ff8589023e04941f883ff14ca2a74612862307022474950c877137620ca48ec86710da30f4293886b18820cfc0e6885d0d0a19dc455891d1352052c22c87f50b421ecc2db8c38a53f4a1c384886710d631044368c3d10d2310c42e868907ca0f8c94f8a9d0396188c1c0929d106a0f1419e833f1376270c5a98a6510ee21f44c388bb0eb6065c293852b00f63094511805902194a7e43688690e021cd439b92870e12219c4358c41187a217494f87f7135226ac4d8887710f221f44dd898911624a8453281cd029e00c494d8a23254b0b3c295875aa54321a44338c4310ba046408b8c3317fe186c1bd8834a53f0cfc19c8a65022e2ffa94ec3810c461fdc41a9293935219b64de89ba855b219c4358c41055a2d4c19e854110da21a438087350e6e4a1c621885d253230cc949929d253e1fdc3c28bff0cda4a8494d8a2300664a8e08f8a64a5371a241f283e325354a86436886b1a2615e48be86ea8cdb219c4368c3d059a21ac620833d250e1c2442e8031046e237446f887910f62624457875b0cda149c295814f184a288c02a8a64a53f21744348867188621ac62092870a820ab45a9833d25324a4c619886d187a0b3438087350e12275c34486850cd616f42e3875b187230944c483ff10f21a7c46e842f046e00c4240529d90ce21b461e82cd10d6310419e88690e021cd439b92870e12217434483e507c626ac4d7887910f6262446f875b046e14ac0188a232537028408652998f06170c30d87f7252f15a490789a8a5270ab443688690e021cd425a873704f64a1c433886b1882310c61992930af615e47248e130f0a4a5693e83fca527219c619886b188212d44348c4310da1bcc22283ff25260bbc3c287a918394a4e9469291a30a386a947c86f118a0792946c3f524fb243c932d1a703c90ab643688690e021cd425a873704f64a1c43389d710d6089c15687a70f521a7c2b0857705de07a40ef86bb24ca49f2945d1c5041149f61f183df07b20f448c28de8a4cb077446288cd10de21cc468890d07fa08246f748cf919a21d64a5890c855b219c4358c4124fa30942e3886d187a149c11388690e021cd425a873704f64a1c62189d7055a2ffc0f4869f05da30743c18c330af2047c532926503bf378470981df119e21d41fe526590d2219c4358c41067e0734380886d0e6e4a1c3848c3d10ba0f7c35d92430062053c456887913121d6c1619264983b461472b42ad90ce21ac6208c250b8e21b461e852710d21c0439a8737250e1c24621885d07c60f443c2837b067239243fb86e90d7626a44d58dff10ee21e44dd8989106a1d6c31182ad059e2a745dd8a23014e0afc0668c1ca4fb1c0443389d724fa4a0e36c869ea4fb219c4eb870110da21a439b873524fa4a1c4358c41188639243c28bff25060bb293ec86b10d21a2434287a70d3e0ffc36c927ca5131b0434f528790ce21b461e886b18821b1c61286c916a61b1438089d70d121a141f183df05da0ba494186930d561ab4244825500920144112928584d60032941c86d10d20f8c1ef873703d20974024805104ca0032940c9ad137d49fe4348867188621ac6208c330f0621b461e86c7184a) (ReplayFast.packedGroup 6 0xce43fb819513520aa443b81d924692bd6102886710d631044348af5188530ce0ef820510ce21b461e886b18820ab44348c4317161c4c7278af58f0a047c5ff41df840a219c4368c3d10d631040688c250d8e149c4348c4310ba1dd40ef86a30f522bd45c582c90e260dfc3ad898710ee26ec41a8623024a2a7257ac1df0d4621ac434886d01a21ba43d486bb0de61dd410282ad10ce0f8c1ef83d9248607a401882a92546247603d886710da30f44358c4101a2309436385c70a4e217419f87f7135621e40ca81cd11422a7404e8a23059e03e20cac07b10ce21b461e886b1882034461286c70b8e21a4621885d253a06543888a23014230a20efc775040a1584433886d187a21ac62080d1184a1b1c2e382ad10d2310c344867f1c8e1c4c3888b8b18522474275807b0142029c5118a9d032a0cf419c8b5317fe07a40ef491d8b0e0816433886d187a21ac62080d1184a1b1c4348c4313ae30cc3c18205003e105c90386af1c9108164348867188621ac6208c330f0621b461e80d1184a1b1c15689d70d121a1433f83df040a30a427284eb00da01ec48e87b11c9e1c4c5c580a1014a029c5118a9d253e0cf419f8b5314ca0034498c04523e1247633f8689055a219c4348c4310da30f40688c25040a30a4275807b09ca01b44358c410d8e275c1f183df1c8e1c4c5c580a1014a029c5118a9d253e0cf419f833916a629945ff81e904ba011400642058e220fcc70a40d1855a219c4358c4110da30f44348c430d121a1448e8031040a30a438880d118661e0c72784c925621222264c86b10d21abc3d340d190ce21b461e82051852148c4348c430e22187c48e8031055a21ac620885d0d121a146e183f101a2121c3628af51872288c167875b130e21dc49884c900fe2a74092858717fe1e147274c3990ce21b461e891d00621a241f283e302160334067925895eb1a2448e80310d0a034424386c51b86101c1f8886710da30f41028c290a4621a462187110c3e275c42e83e507c647dc03d84c9126221dc4c3875b059e288c8bf810a81a3370c20383f1055a219c4368c3d10d2310c1028c290e2233a4291861f123a00c44358c4110ba0f8c1ef84631872391c3648b5304ba096c360822523ee01ec57a84c9255224c443b894f0cde034414a80ac81a3219c34483e507c6042c06980d124d947de433820518522474018868907ca0f8c08692b71445370e433886d187a21a4621820518521c4448e8031055a1a2434283e507c6120461c8dc3021a3514511807f256e048c54e4dc3a3ee2bd6433886d187a21a4621820518521c4415683e500d2019c91e8dc31ad62bd40d28d96a3ef005c48e80310d0a1a242408c3910ce275c0064c3990ce21b461e8869188608146148711123a00c4156867707ca0f8c1ef83d907a200ac21881c5240a365c61c8af5027a2992102c91d00620ab443389d70d121a1433f83e507c60f7c1ec83d1040a2d4c8fb83ff24361394275806d002e0034015810b240a288c0198a64a3ef219c4368c3d040a2d4c48e803110d2310c34283df23ee1c4c5c5929b144600cc95951f790d2219c621886b188230cc3c1886d187a08145a986c9055a391c72787b18d4621c2102c91d00620ab443588690d121a141f183df23ee49fc72782050d8a122412e83ff08020c5c3d84205a3ee0ab493f8e4f0d1219fc72386df10e20ffc10284ea90e321ac43487a6840b0ab48fb8227096a247401884450d121a1433f856107fe486c70a84e507ee01b4482890710de21c44688885040a219c4eb8c31802e0032102c91d088a0ab4433802b005a10b401d8d6b1bfa30c405d8204a4ff247401882ad10ce21ac62088691886275c34486850cfe0f941f183df0f061e146198bff07fe486c09284e509d6005c036800d005600b40859243015147de48e8031055a219c4358c4110da30f44348c4313ae1a24342867f07be1c4c95a8b8b2536288c93f84e509d61224240806d00f6029405386c5153a4aa40ca878517fe47dc92152a990ce21ac62089d70b7a30e4218800c832b21a44338c430702188c4368c3d0a560b3c0e7886b188221741f28194a53f21a44338c430702188c4368c3d0a560b3c0e7886b188221741f287830b8606563fb89a9135621dc43c88b5114225440ca80f50cde055c0d680b5247a2bd293fc86710d2310c95a886b188221741f883ff18661e0c2e1861b24fe1b143fb89a910ee24e42b5527f90d2219c62183ff186621ac6208783080221b461e891d00621c4c5c583e307be09740f487b10eae392248ec2ad10ce21ac620886d187a21a462186890d0a0f8c1ef891d0d8a1b245a9927f1a2a122412e87130e221acc5c58c2903d20ffc5ff87b10f0a346293fc86710da30f44358c41123a1b245a986c5055a21a4621885d253e4aa402c804900ae01445328a23039a172c295927f1852187c38892b700f603e444f88a1114621dc43c887b126222b44a984c9098e053433783f109ee30c488d8c390fc2167c72852b790ce21b461e886918861c4415689d70cfe0f941ec8d4500fe2a74953d25f034149fe433886d187a21ac620891d0d922d4c02b8a2300b22994028804925524a7c15689d70d1219fc1f283d9254e13ac27483ff08024adc93f8b8b00fa2a7495cc1a100ee003293fc86710da30f44358c410d922d4c156886907c6))) (q (ReplayFast.packedGroup 6 0x8b4689802324fd4a7e17a8bbb18c2247443389dd07b20f8c1548017001a21ac64d886d192e499c5b386c90cee0f941e88dbf03320dac055817f01960712946c86b10ce326c4368c9724ce2d9c3648dbf0cee0f941e8802924ff364c0e08d69034a2c42936c0331a25499e17a8bbb18c224741ec83e30552219c4ee923587be097412a9203804a44be007800c9b8706946b44c6185ea2eec43389dd10d6326c4348c9d10da325c33f83e507c60f7c1ec8b9f0e26391c36386c918c22d9c8fb825d00ae014451d86f3155e4a9c620c06b01592396897869085eb0c1c4358867193621b464b88e516ce1b2417a801910d2327460481ff0f0a1ac43538e4891cb0bd403d81d910ce21ac64d8869193a21b464b885d188231842e385270d8e23945cf81e918121e141bd83390fee370c4d451db90d621a43d448e585921c4c1bf828b0eb6476c4724c4185ea01ec0ec886710d232744368c97240600c402b8a3b039e0b3c29580f9113e21dc4728c41181207a45cf871306fe0a2a620c867240601645388057147621ac64d8869193a1e14620520385ea0064433886b193621a464e92030f0a1e0c6048c8903d20494906c68907ca0f8c05980b100ce042a901c2f5003201ec0ec886b10ce326c4348c9d0d120f941f1920d1476042c0339235155e02c4311838103d2302419c81cb240548d617a80191776219c4348c9d10da325c04e8b9f0e26393c8e9c6b123a548365dd886710d232744368c97241a07a45cf8713062e393a906c86d10ce325c29582cf039e0bd403d81d910d6326c4348c9d10ba30241bd8339188229c417c88eb11da21dc43c889f11f222dc07a83c7241a499c557520d816a21ac434886707ca066408c923d0f562c440d58dc69b8721dc91a4c4190d6219c64d85cb067221a464e837b10da325c29582cf039e0bd403d81d910ba19dc1f283d105f223ac43b889f115623e407a814b078e02d40d881c516210bd60ec886b10ce326c4368c9705ea1b1c3648c6116ce30f451d8c41039e370c0f581e903da3024435886719360ce44348c9d06f621b464b86c916ce1b1c6308bbb13ba0be4475887711564834018805914e249662e5814ea41b1b143448685091210642c387571c9d47de344868507c60f7c024920ca2e300b412d4dc39882219c4368c97177621a464e8b9f0e26393c3588317003a0802620c86710d6326c4368c9705ea1b1c63086c916ce30f451d8bbb10d232743c28783181232240f481ef173e1bcc0928aae987b1a241f283e300ae043217ac86705ea0c1c6044c398d4e21b443586bb047e1baa17ac86710d232744358c9b06720dec3c281d910ba0bd447588ed10ee21e44d489bf0fee199c4184c33a30a3932614c69122e2125a5ddcbbb184b1aa49224bbb984a0bbc434886d0e7609ec433886b1936327464b86890d0a19fc5dd8783191230a492286930d421aac2c48c330fd21b1c630847f228638649468de69867378494a8e12985321a443682970e752eee612886910da1cec433886b1936325c5dd81e903ee2d9c39a86c90d321bac7244c2590d221b439d886710d6326c64e8c9718122a743c2829717752ffe014800c977721a4436873b04f6379492286a10d56392470b86c70d922e2e1fc8b53919e07823f5c0f90fd6228254ec86b10d21aa43d44a6590d6219c64d8869193a1e143c18c091912049408f8aaf14e2072c3118381032e172c19f814f144722d44de88aa93af21ec4c5473f8052042a39dc73f0d2a1cea48ec3e307b201ac15446f3831209ec389807d0166351222ec31f19f50b0e37986930de10ab66848d050896344a102c98d1241077e01081b5802a09720cac3e307be095412d8013226d0346436886b10d2219c42e8c43187a31040688c250a4e171c363819514ca073419f82c317160b24389875b131221e4456814f036a01ec433819514ca0344612868907ca0f8c0188035021a288a0dac86710da30f40688c250a4e21ac62086c710d2310c1618b8b0e262174164875b131621ec4a988fd131221e4456898710ee22d40ef82ad1c9e1e145ff819514ca0cfc0e682050b8e04940a581b515390b0e433819514ca08144368c3d10d631040688c250d8e0ab44348c4313ae1a241f283e307be0f6448e878517fe117461487111c8e2bd41548127024a01ac161800d015600c401c810b16a600a49214af590da21ac0fb81e90de50b0e156886710da30f44348c430e2234544358c4101a230943638e47032a299419f85c70a4e21741f183d115ea1d6c16182cd059e2eec5a98a23049203ec15f4af5839a26243f5c879115a053a22ec86710d631040ca8a65067e07340688c250b8e21b461e852715ea117403d80a701422a7451182cf0fd6227c45088a310ee21e443d88b5115a23f44a981b50299117657a886710d631044348c43123a1e145ff819514ca0cfc4368c3d01a2309436385c70a4e0ab4344867f07c60f6427582a907e207640f4845d16a62494166823710fe238a48ec86710d631040ca8a65067e077c4368c3d01a2309436385c70a4e0ab44348c4310ba1a2433f8e4f0fee1c444d78c2910f6248457a845d123a0fc42754af590ce065453280d1184a00c401a929b14450656102886710da30f44358c4101a2309436385c7055a21a4621885d07c60f646198af5023e04645ff8a9d06f6) (q (ReplayFast.packedGroup 6 0x21ac43483e307be322412e831722cb1ac43d449dd855a11544ee4c738cee1a142d9886713fa31cc7128e3f0b2e3942604c2f5173e1a143448481008221b4435886707c60f7c6828e091c26114463c8c7d13fa1b2470a8b61256e2a725cfc6850d121204436886b10d21a8c161916511f127f6436886910ce31fc3888c7885eb21ac43482f50d461ea40208b1105ea1a8c35c886d10d61bac374844525620fac4fe8e1500860c5c95e80172519010e436886910ce010c5cf8cdc93fb0f8c11386a316220104435886910ce1a241f287a90f4e302417783170ac2049c006891d241a043495e8de31a8a0774041808113f94af61f183d90552010c5b352bb802e4ad6036800ca5630c2c54e41dd83ba233e46783fa85eb2c440208c25250e0bd2946c91d001932263448685091221b443588671912391c66d8c7924eb1b345bf4c9b8d6207fa17ac3eb0cfe0f941f183df07b20bd412e8317003a1ac4100800d0252024c03a81a085eb1a24342848910d621a443386f319121c4466f8c7f14f62e1436382f499131a24342848910d6219c7238e151a2a11549548c7c9623010443386890d0a0f8c1ef84c91622322464d928d09124a8c95a9275005a096c37987111c8e385468a8dfd046211545b0527596224ad4951928d0992322464d804107c60f7c93a92b1256f0c5c12e52b58d52302293ac009099232249468b112546326c02083e307be2a74958825d04b6085c93a91d4a567386425c8e36a5631a24342848910ce1bcc39f87111476391c954c6c916c14a8e43588690232045c3d54a6d8d121a14244886d10d6219c53b8a79147629b294fc0371a254a364988b10993721a443386890d0a0f941f183df193600ac08591f1149629ec498926790d2219c4358cdf10da33743448685091231fc36380351a25326e434886710d6337c4368cdd0d121a142408931147631fa644c025004e32243498c9790d621a443386850cee0f7c1e8830b05d21eac197857b225132266048b1098c321ac434886719be1eec6664c0990d621a43d481250f4d2e4e33787f7172625425cfc71517612d9e434886710da337434483e507c60f6408682a914962ec404087151a892c460008b11061604c2588c00110d6219c342867707be0f442bd830b025229c494380270b6a476c34987dd155f0cbc174404390da219c0214a7187c60f7c1ec83d1004a481251dc6c7055a384c4eec44d1c451cfe436886b0d0a1a2424082c310ce31f453c8b8300720ab2379c86d10d60b0c4338cdb14ee2dfc63c86cd05eb00e468940438e221c5c5d6404190da21ac4348867192e32744ee8bbb05ea318493383550de61c4c5cf891d0e7e1a8c264800d00820b0c375917d0f521e9c02181250155010602080ab12631a8c43588690f6204943d448f990da21ac344868507c60f7c12984810d761ba2264c58709911cfe17a8bbb10ce21b464b8869193a1bcc3898b9f123a499c4ee886b1936003439f833d12622d9a39fc86d10ce325c4348c9d0de61c4c5cf835511f2027451d852b059e073c0cc807b18c21b144358c9b10ba19dc1f283d10e7e32242e18783227a1fdc6e38c09135626c408b887910fa29c445088b1029603d40d281c1162123e693382f51776219c4368c9710d232743798713173e24744ee800d06aa01ec630886b1936217434483e507c62abc05581cb0c460e040cb88b5008221dc5b382c311f20b34021810b019a032c5eb8b11074a0cf41e3473f98c21b144358867193621a464e885d023204945388c090b9644f2020c68907ca0f8c1ef80410e7e094a89ec78506f60bdc3fb88eb137a26a2498c86b10ce326c34283df067e24c45384ce9905a0fe2624c479082929961fe882d919e078a379cbbb18c220b41aa807b0de52616351913e91e721b443586bb04921baa416c8f306aa499c43389dd226a20b2479c8f3130a00a441649859776345417a8de310ce0f8c1ef929e905b3184362886d10ce325c34483e307ca042c51d82cf10ba14ac3ad898b10f6254c47e898910f226ac5dd8d6b19d221ac64d8869193a19dc1ef83d907a2365c90281c514e22c442e5833f036606c43fb866f105a0f1a479c35500f631845dd86f390d621a40188a651c9e1a8c89e4355a4ce318436282f51776219c4ee8869193a21b464b885d0cfe19dc1f283e307b20f441548b9f05921c4c1bf8ce9251a28ec379852b155e1d6c0d08985131e055c03a800d110221f447988a5254600c401180f71b2e07141b58b11189206c41aa52a3a4ce0bd45dd886d10ce325c4348c9d07b20f8c1548b9f0e2619fc1f2928d14761bcc55781a100ea27740068d451bc60f7c68a80ed1ad600a494fc2531bfa08b45b3528d90ce0f8c93389dd0d120f940868109226f01c489b526785ea2eec4338869193a21b464b83e307b2499c00b82a9173e1c4c0088d14a4ff013402782c2a4cf005c01883df07c60bd4433926716ce094c0018001177621a464e886d192e1a2433f83e507b20aa40868b9f14761c4c6a2807d01da2abc6b581a1057609c40b780e0a4cf00c417a8bbb10ce21a464e886d192e1a241f283e307b2005c154810d173e28ec3898de31a8a076c03e8c0902422aba630c2f510d6219c64d886d192e499c5b386c91bc22eec630891d07b20f8c15489dd0cee0f941e88017001a4a7c0ab928d1bf6) (ReplayFast.packedGroup 6 0x29e42e281790002001c095812f0a3e253403d84db014e027c0cc8baf14920b24595802300521704240873f032a1a5434c86e8965721ac433885d0d1219dc1f2923d0a222cac659864b017219bc07a92a112a5253628f800710d6219c4f1885d0d1219fc1f283e307b2139c0d086ff02ae17045998109096632cc524817102ee2cac62b864b01720e7433781b906ea2532599c689247d1706003886b10ce278c436886907be008c014873f032a490c35087368a3f219c435886d19b61a241f283e30a3e14ac5998cb31492136c067810882f30fcc0bc80110b82219c43589e30ac21a2433f84e7247319fc1f283d9257204aa417c66f0f6322b44d6895082f3219c4358a7910da0fcc2b088690d121a1433f83e507c6120439f8c7d0b82139c08686ff149200d415686a10f621cdc47c8d1915ea05e22e0c86b10ce278c1f9801724d6159e2b0812a8a8705f4435886713c603541f9861b0d1219fc1f2856715860e042a18789182e046c417800d0b822cac95b923909ce025c048921700ce48f295bc6890cfe19dc1f283d100624adc0e0888180ee139a2e0c86b10ce1a2433f83e507c6170401892b709ce01dc44084a100e6355465981090172292295bc86710d621b466d807b012e02440cb8baf149222e4164852b01f24a8643d88a28b83219c435886d19b6217434486850cfe19dc2408c7d0b82149c91c84e700f6019c30885110c9632ca91cc86b10ce1a14344848118fa01dc4408daf1b66113467f482f87c60f7c1ec83d1240a219c43592811656001c56186890cee008c91c8cb30a22127426d8181105d4a06342867707ca0f7c1e891f100460712417c6890cfe139c245886b10ce20bc59592811966127466a815d0c8236bc0c98563117a17a44a4c87f12914a061f183df07b20f44902923990ce21ac4368cdb007e008c0238045149231f45c182c301721b2c6b4482f8cee0f941e881c08a8721ac43383f301aa159c561838102fa278c30d856110d22174344867f106a270c43e88bb032e064c03d84e7105e046c440800d0a86332e35487a69103055c435886707ca12940398cd5247a0574595482f90d621a443386890d0a1eac70b8e27026200442408d19089a31f22b3c86b10ce278c344867f07ca0f6408a92a3022e305c3c48543001a025427380770341150e7138e170d121a142a180470901150e436886b10ce31f4226844b1a32392402282c282fb21ac43381cb039a2b0c53c92a3022e33ac0bcc789182d03561f9856110d6219c34483e507c60fa400f86ab09c6105c41780d5039a073c53c8a4900aa043206ac86b10ce20bc00f83e90ac21aac20b83f309c6134c30d86890d0a19dc1f283df07b2035433285bb0b8a332c53c854302ae16d48f8804700aa15740068a4902f205d40be806f16562b0c62b8511073a0e040c98cb3116602e444088bf0371150e433882f10d603542dd8ccb07d215841f984d30cfe19dc2a191850c15150e34286770aba16d21bac9c9117d03564358867105e21b466d83f309a6007c1f883e90c362174344867706ea150c06a92390cdd03561f983e907e2007c269882f06ea158435584170ace21ac43386890cee035466a81791656192c31ec50f196505e634283df02f205c4006812b008e47c206ac86b10ce1a2433b863d0c8232cc595851101b6035400645678c3621ac433885d0cfe19dc9508cd50c0e15042b38833250224ea950c86b10ce19dc1f283d10c82070459552398a3e14ac5998cb314921444064800c8a87186c42e92a1129d0dd643588670c362174342867707b20e041ba837f1586315c5d7921102ee05bc91d8cd516561904599866f0a86253c66588771272159c2a085b49667219c435886d19b61a2433b851f0a5632cc52480cf0a2120be1f8861b10ba1e0c2e1856b127621e44df882e87e715841f983e924190fce91c886910da1cec17a804110ce1a2434283e307be491434a86970d5a1a8423f8b330f06385c72483f30d922d8412a825d004a0044434886d0e760a6c6a484bb1c6a49ee03c800c96671a24342847f10d621a443383e307be2ccc63e8e091c261b2c2288b831a0a09540088025001a099440e8e1aa4e7024c006523985ea01042b0886d10d6219c344868513c2336c3c1920d1c2e0fcc63c847f0d424912906c6ab18e545963fa87b30b7131ce00f8418968f007c91c4b3390d6219c344868507e20fcc23f8c7c89f70dfc41a89bb137e21dc43c894f127619bc2b484fb0b26107a17ac2f510d221ac18587aa933b053c5118196930b26dc4ce42f585ea1a5c89f44c9847a326a17ac98516661b042bd856109920bd40088b1100821a1433b925306160ba454e928d06320cb42db80431ca2110470a8e3f1b2e1dcc222859b0f9649ec1fd4b3389920bd40088b110eea0104435886910ce21741f183df24a60c2c89f8a9d251a1a8c02182551c8e37f46f1822f17062e145a38b330c3e0ddc19c9272981301a491e498589921a243428c09130a11fa604c86b10d20c2c8b2804109923094185857b10d6219c342867723b61a4c3518c09008638547128e47089644a46394c099622132417a8c2513fb004494642f5808221b4435886910ce1a2434283e307be0bd42408b9f1812277463c8c7d13fa1aa454e87350dfa0c5c12e8b6119131b2472649fd8d0a1a2424089fd173e)))) (q (q (ReplayFast.packedGroup 6 0x4a0401f802316fe0b0c2e08b29148a0cf46738d931ad20b2c0d881a523c236fc0cc8ac08bcb47c453b444f90da219c344867f07ca0f8c1ec84e7094a01cc03b84a119a204240d0923d195e29145608b29017205746aa42c190ba1a2433f88b51376065c41a807b0e1213aa145ce271b3621b443386850cee39042da817d8b3233220bcc33f0fe6053c4d8811992ae22c2066c86d10d61a2434281190902033435082c302fa0a5c47c40cd8d0a1a2408c848125620354436886b10ce0f941f180f313b631e463e8c6d02f2339c7248785180a049408f8127154e29b419f828b16c20b3428f8a33021a042c03d806723c2003406580cd160e0e945e6428b823203cc34286890902219c4358c7d256205e47248785180a21b443483e307be09742a186ad05161cda0bcc67f02324ac434288670d121204079886b18fa276c436886907c60f7c2e0825d04b60074356817905161cd439b929b0a860a9c5198c0509ce1e146a480ed1ada01cc5ff428b90ce0354342868902321204636886b18fa4ac433b86ff0a1e31a41458c050f0a44aa145c1d910ce21b463c88690d1219fc09281e9154e1cec5ca81cb0c460e0427382c900f60a2c473819682f321ac4338c7d1a321e141838c04823321b443588670d121a141f283e307be0fa400f86ab02f2121c20a841709a6138c2bc810d0582336c63e8a4907e62e0c12d8119089e342443588670d1219dc437863c889f21ac433867f0cee114401a8d371c3e387453c80ed14e23584006806f0c0e36cc2f38cd482330f7c1f1886b10ce21b466d86890d0a121c63e83e5021a29241f98b8304b60b3c0e7852710ba19fc33b8e231a2638f46a1875b089e03b401a8987131635a453c887710f600a408f8119116a254c0068c17158601bc1bd86230326181c33785e519a90fce365929e85831aac00f83e90d121a140bc8487082a134c33b850f256205e43448685090e1aac00f83e9082e0f8c1f2841509c604341f984d310da21ac43383df0582096c27d887118f21d245e68211041a21cc2798e270fd21f7c714487390d6219c71a87e90fbe38da438c86d10ce1b1c522886f10da219c7138d090f0a00d460a811f14ed21be22884f31a1513ee71184f31c610fce436886718d232bc52086c71a26392401a878514e6047c60542c18d121a1424388670b82388c6898e3109e631a45b78037148105e6355886d10d60f8c1ef81790dd20b0c34c86bb2326094a0bcc6ab01aa21ac433868502f20b0466041798d8a0354436886710ba1a2434283e507c60f7c0bc83f31776138c90d810d197e32dc521852b059e1d6c4c48879135621bc438833f09f521c642e86850cee4592437c8670d0a0f7c2e584fba3e229d21f9c6ab096a49120cbc381032d05e606a86c50d561a140bc82c1a4364912156c86d10ce148c28e8cae82f3162c1f4886d10d2219c42e86890cfe19dc1f283e3197e483426984e3021a290c0e7852b059e1d6c4c3898b10ee21ec45a895302f232e42ad86050c0e1bf440e815702ee2adc3118381032505e630a863a81e727741568e0908a2384a06ac86b10d215841f980d502f21e0c07982c119961a14344848110da219c1f183df1a32385c713844d18f213ec4378b6104ba1a8447c486f90da21ac11386c90586392227dc86713b60074356886f00190b0607981790b861e0c06a83f3096a158443386890d0a0044160847f0e7e33ac7248e171c4e170422589db001a13ec6f286ad10df0c1c344867f07b204c410080a71102484227dc86710da31e411380110c36158442e83f9120a24344378873122223340f181e105de13ec097852b00a628ca160c86b10d21a843d386a111e612d470b8e2705821adc51d42c191e637fc67586c510da21ac37486eb088a089c1278de507f22414486886f10e6234448888cd0412081c21281e303c20b041bd924081e705e43c180d50ac221b443580f3004a2534350887114761adc4f186e8947737fc6cd83df07a20cbc72a831f01a1278e02486ea929b1a24342847f129a17049588e48929b009400083e307be011412a858d860e04ba079c0f302f21e0c06a856110ce1a24342867707ca0f8c1ef83d10902042c2c6817d0e7e34647248d6d1c2e11542e08a3304b6083c91f81c515bd1cfe43588691995163634483e307ca03cc08580d50d0a05e41f9856107be1cc48f8858c8b8321b443385c10d8e49d22e0c86d10ce4aa463c458d8d0a1a24240800110da21ac097858d05862bd447c458d8d0a1a24240886714da150c3798a3b1466147c5b0454387c60f7c90e451f8d9249b2079c00102f21e0c06a83f30ac221b443588670d121a1433f83e507c60f7c1ec83d1016a008c0148481240a04ac09780f309ce043437f851f24861bcc1618a3b14662d843648d13006629b228fc6850d121204436886910ce0f8c1ef817d0e6e096c35486ad0de634646ff8de5147608b45b040f387c60f441ec83df240a1a14344848110ce01ec053809f02fa29b412d86f3147628cc29580f282fb21b443588690d421ba434c873681e7073c2e1878310da219c19f817d01e603d401a82cf18f105f60e7861b10d621743428677113e2284451887710f221ec49c89bb115a254c2b48835029e052c2a0837f006a16d42c6417981aa0fcc30d856110da21ac43386890d0a336c4f1817d0a86) (q (ReplayFast.packedGroup 6 0x27843428677162200340be835500662dfc8fb80d50db216d41568cc9027a2ca21aac86710da1a241f183e5007e0434522868519e6027403f921b06a905f6433886d07c60f441ec83df240a29dc34483e5007e043452286850cee31e4379803501aa343c2da817d1a112c46433886d07c60f441ec83df11d6481453b868907ca00fc0868a4514862c1c66885ff162231e401a81111a1d2cae48283fc962321ac43486890d0a19fc20384890b12049c35187a8960f17845218077031206141b58a42855b19dc1e883e5038a21b443588670d0a4a04015802914ee16d43ee82ac95eb007c00640cd8e120332521c86910ce21b466e83810c46072c57a8b0714ee21bc0c98dc7117621f44e18a42960f23ac433886d07a219dc1f281c1026a2ca243fc86710da0f4433b88eb07ca0704594886919ba21ac66d885d0d0a172c19f813d0276332406885570b6e1ecc583878510fd2c1e1c0862310624a4c3f94af5821e23aa521c3810c4621743ba883091d721a4433886d19ba0e04311885d148621dc4dd88eb0e1220ca475c03f1a4e365c433886d007e0f641f188eb05522eb41428d7c956f01c40064aa78d66105a53cc4e900860102475c1d9148621dc475886910ce21b466e838110d6336c17c8307182929d6039800c85f31e1419c82f8832f219c436868907c60f9401f810d148a26ec49c88b510d233741c08623039621ac66d885d0cfe1e0c2e188350e12065c2b5807f07e213ac1aa4a4390ce21b40e5886b19b622ac5218a770b960cfc0a54a4390ce21b45218c1510de0c2c6cd4a7384c20032536ccc90f760342521c86910ce21b466e886b19b61e14177803f0d1219fc6cd87ab05ea161c95884ea947736fc3f48dca946721ac433912091bf22bc4c688de933b07344ce49e390d2219c4368cdd0c46186c5608125197d2776435886922f1276e4d688ac9357262c61848fb91f60f1a4c5c3e500ce302201fc03f10da219c4f0894d802e24c6035800c91031a94374487f85ca3052439c3e307a20f0e10782be81ab001c000886d10ce21ac33b83e507c60f7c1e8802b005a071412d825316521ae4353894d0dd2332490c813d195e02e46a8409d800e000443688670cee0f941e89219005632bc67b81c501722ca201fc86710d621b466d803f14ee0cfc2e5807b10d233744f083df07b203541e1838106f60dfc5608c15175a06640929211013a010452285250fd600c401a803318f22dfc8fb924303d22d1c36f802d11f10356433886b10da336c01f8a77067e172c03d886919ba21741f280d50cd2188c30d861f158232fc0208199024a029c04f8c15175a29143c282c7058248f459488730fee1b143f58035006631e48fb8b7e8fd707343f5487b915a26b44504873839a26ac4d8887910fa228447d88b101ea0f1c0d8814a858321a4433886d19ba21ac66d8125182a1e1453b86850056008c014921b058231e449880351a310356433886b10da336c01f8a77067e172c42e80d50056008c01482c10d8a21cc3fa87f70f661dd4156888090e7219c435886d19b600fc53b833f0b96073403d886919ba2174342867707ca0f444d489b110ee21f445a88b1032e052c560819903822ca409e8cc90b6a150494c913d0c2332fc0928c1485831a2434283e307be096c24386f2855b21b443386850cee0f7c1e885b9065e332409f80d081ab219c435886d19b600fc53b85cb039a01ec42e86890d0a19fc33b83e507a207145948873058221ec09e8cc9129a14442da85b9195e1ecc47880d510fe155c2bc8cd109ca010424682ad1c66358c308804301722b0404e8a4490ff000401f886910ce21b466e886b19b632fc09587830332371c0d28d6c81ab219c435886d19b600fc53b833f0b96073403d886919ba217438480cd01aa00c443f8cbe91e31a2433f82f522de1aa435784e490f7219c435886d19b600fc53b833f0b9607344348cdd10ba052c44088ab0eea21dc4dd88308583219c436867707a20f940e28b2910d6336c01f8a77067e172c0e6886919ba217447884d510f6332409e8d510296220445588ad0eea21dc43c82c111f62b040cc80a7013e35e45d68a4503560b1c1e3487b90ce21b433b83d107ca0714594886b19b600fc53b833f0b962174342894d0b6a16e42a087b310f61dd42bd87f3252e32fa49ec87d127921ee33b886710da00fc53b83d107ca0714594894d000e1a2443d923f0b2921fe0a7817911561e1443f494d90da219c34483e507c610d40138431195e042c63c8a45006a02e467b48f190ce21b433b83d107ca07145948007007e29dc4f0886b07c60f7c5888881027a332447884ad095e21ec34a8699004e00b421886f30dd2096a478c68911cf19dc21a85169103219c435886d19b600fc53b833f0b96073403d886919ba366c0a587830f0a22ac65f887f982a21dc09288b5032e2b0243dc86710da19dc1e883e5038a2ca44348cdd10d6336c34285b50aae17fc65f87831b8e35b40d28d9a90e7219c436867707a20f940e28b2910d233744358cdb0d121a14320864b0c8e33446578cc9086a16d428885570bfe127465f8b110f06371c0d68d6c90e31a9c374486f90d2219c4368cdd10d6336c3c18785197e047c60a463d90fe23c201fc3e307be0f641e89205001e01ec436886710d233744f0886b19b601ac0068045008e) (ReplayFast.packedGroup 6 0x21a4433867707be01e413482650a2a05e492982a901aa1aa4273811513ba09543038821055a3934160828b15861b2454742c1807e21ac4338a490d92284a156c46500bd0a2e33f86770c0e0f9491e88671c9a0a2c0cb8d2b1aaa03b467f428b807e21ac4338c570d922d5a0cbc16302b62c9208ac3eb10da21ac35c86eb087e118c08a417980f2098413483eb0d82088408a81338d5e1a7a08ac6890cfe139c06a81ed03d2476a06ac3e307b2309415440cd90ce2a6c4338bf324de2f0204ec077008b1a2433f82f509d2139c2c3873e807f21b443386890cfe0f941f183d913c200fc0228ac10342027400880cd25460bd406a8027001a01bc227810908ca017206ac3d9007e19fc1f2886710da0114560809d002206844f0925f10ce21ac4368cdb008a2b0417c80cd254629dc0e6809d006221742e581790f661a1433b83df07a2009419785b914d9033604e82f90cfe00fc1ec83e510ce21b40228ac103421a2433b83e307a203340038023004e04246b6828b038a291459480b9195e14441b585ff030d03361ec803f0cfe0f94433886d008a2b0404e80110342278492f409d85f200fc04e81331a91027608a803f10ce21b40228ac10cfe21a466e89e110d61a24951819701aa1eac2c384eb089e033404e800c81ab219c4368045158200fc33f8197254604544f08689024a0ab404e92390e7e13a204ec86710da29dc34483e307ca00fc0868a4501aa2dfc379803301390ab64368867007e19fc0228ac1024a32fc4f1819710d6336c9518a77067e172c08a82f910d233744f0885d0d121a1406684eb07e21abc2b584171272121c43b86c513521fda0cbc86b10d2048409187aa82670454433886d0d120f8c1f2803f021a291417c867f07b2011456081a113c21a1468c80ed1ada01bc9438a77006a31e40998001003e139c27584810dfe1424259817101c504ce433886d0d120f8c1f2803f021a291417c8d190cfe0f640228ac1034201bc9438a7700662dfc08a89e107be003401482c10b1a094a08ac86710da1a241f183e5007e043452282f90d0a0f7c17a8d19022a2dfc01985e4822b00fc1f2886710da0bd417c8d490d120f8c0868a451a3203b46b6819710d233740998c79022a033415642f990ce21b40228ac110d233744358cdb0f061e14308411590ce21b434483e307ca00fc0868a450cfe0f640228ac10342278468c803501da29dc6b6811500de454a099c86710da1a241f183e5007e0434522819707b219fc0228ac105ea06844348cdd13c221ac66d8685026630543c28d191a9203b46b6806f055a0334015800d003e122436f9244855b19fc01f83d907ca219c43680451582068403782f51a9201044f083e31c9e0aa4262801d03da385c00684190af200ac1454197808200fc436886910ce2eb439d8043232d011601f886910ce21b466e886b19b61a241f283e307be0f641e88197021a48145228a77008a010403f8cf3006a00cc63c8b7f05ea35243c28c15026605f639d80431a8904ce1f183d90a8607a436f80f1a48a0aa2022c86710d621b466d83e307a20f641ef8197240a29dc19f85cb0d120f9401f810d148a01144348cdd0702188c0788783197e0d549168c79006a05f2078c0f10d1200fc022867f09ce007c274870910ce21ac4368cdb07c60f441ec83df032e481453b833f0b960f940868a45031221a466e885d1a324a746a4803500661b1403e8c7916fe2eb49168543026503c6344803f008a19fc27384e90d561c24433886b10da336c1f183d107b20f7c4758197240a29dc19f85cb07ca0434522886919ba0e0431181cb10ba1a1433b877513ba20d44dd8877129e26a43f987b30b6e33242cd859f1a7e343c078866e832f21a4433886d19ba0e04311886b19b600c41568cbf06aa0be453b85cb032d05f60e5817c85f30d54022886910ce21b466e83810c46072c01f886b19b62174344867f07c60f64437811f182a064c45b88bb10f221f447689c305f220d40ec8709055229e21aac045007e21b443386890cfe19dc1f283d102ae0704594815b02ba3154668860710fe29dc43788f10af2352470b8e3509ce12ec02042ad808a21a4433886d19ba0e04311886b19b6217433f867707ca0f443c185c3055a055c0e08b2902ba33443038541106226fc43c893b0ad10ab6433886b10da336c2e1886919ba1e0c02283810c46072c01f885d0d1219fc0c988b7117621e443e893b138615ac41a83f109ce010417a84c51a91065e0e5833f02fb053c5118192808b219c435886d19b6065c65f85c310d233743c1817d148601dc0ab83810c46072c0c489e110ba00440c9800d025622d4022804710ee2dfc2e089a9067a1fda0cbc17d148621b44338b0719a217fc03b815711d621a466e83810c46072c01f885d0d121a1433f81970b121dd417a819309d622ec384887d138620d20cbc86d10ce2784342867707ca0f4400a800d0046009c0e285b51652332409e8a7710de161c145417d90da219c5218157032e05f465f419790ce21ac4368cdb07c60f441ec83df240a29dc19f85cb0d120f9401f810d148a21a466e83810c46072c42e86850f06065c0c98877116e22ac4d48879029e1fdc49d80350d8a15ac63c83f1091105f6433886d07c60f441ec83df11d6481453b868907ca00fc0868a4514862c1c66885ff00ee))) (q (ReplayFast.packedGroup 6 0xb044d58b2c85830f0c434886713ca005c95a886910ce1a241f183e500a6042c52586770a2232d405c8d6309e635820b6c4d500da02aa046c8a712062492029c86910ce21ac66f803f0062014c36386c918fe2e14166805900ae29ec525833f0b9614ac04687ea811f0f9433f83d9254d023603d803f10ce21a44358cdf00a61b1c63f86c9170a015c525852b00b229ec2e5833f039a014434486850d8a11fc1668031078627941f2867f0cee0f640a788ad135a228407b808d001a04ac91c81a10a2205b436c8cb4811b01ec434886713ca0f9433f83d907fe327403f92a71589014e434886710d6337c02982c100a60b3444e8479013e219c434808d1496073c018808f12ae229407b80f905ea264448188e3116221ac66f8523170a016492c8a7a85eb01ec01f886910ce2174344867f0eb6208438482f51c11148e11a8203049d023e433886900a62274166803110d6337c470824f040609245c2833d046902360298031078621a4433886b19be0f9434483e3009e042402b8055170a29ec19e886710d2148c64e886b19be172c03d89e5001a02340478ac51762188444f452390d2219c4f2873e813f00c4434886710d6337c01f83e50d120f8c33586690a56148c5258c9d0212015c02a80a1013e01ec5c28a7b17622b1419e889f86fa267244ec6890d0a014c23f801511390b3601f886910ce0b341678b8500ae292a410c86910ce1a2433b84fd113d093e344867707c60f44410405390ce21a402983c313ca004402e800d0d120f8c1f2806b0211014e43488670cee0f441f281c5165a072401f8c7f0a4e00c41e189e510da21ac42e8011113a0b0c127805314960b3c00688a301ee22944ab898f116a1c2495248b59aae0f0c434886713ca00349468bb11ad60a140358d22914721a443386890cee02e465a80790a21227643488670cee0f441f281c5165a0f0c4f286891ad2388c6c981a51b7e003403b889c913f145c65a43c38cee0f441e18025004e1a241f188218a2e0afc31d43c390d2219c4108c7f07ca1a24342867707c60f7c1e8810b14960f0c0168155038a29ec596803519ee02dc43bc2bf17f90f0e01f886910ce21ac66f882118fe1b1c3448677078635a47118877113b38c428884f519690f0e34483e3104221b4435867707a20b0c28b83c30c7721a44338cb50c7600fa43bc86710d21a241f183e50216292c01f886b19be208463f86c7000227946b48d130c2203cc07686b3082a13546a1482190ee21a44338821196921fe4c7887d92ae229243cc3e50d120f8c8b648218002001c4348867007e21ac342867707c60f443a48bfd057e29c410c8025005a29ec62191ef104121de3448677085a145a437c2cf0a5603d241ac86b10ce1adc3ee48218b720be239fc09100191bce8dc800c8a3f292c28f8b848c771d245fe45e590d2219c4c5806900ce2cb46e18dbe85eb13142758c9c85830cf419f8b8500b229ea0c7c86910ce2794344867f05ea063c2f2913f0d261a5435786a905824aec27245e5831e21a443383e50d120f8c1ef800123a618ec016802b004e094c0858a4b0bca1a8c1aa463b90d2219c3448685227e1a4c35786a308fe31fc0798025192d17a6621828b8fc20be20c7c18f051644fa1dfc0110019063e17a886910ce279400b8097031e0032153c6a303231adc34f418f85ea0a9c26a803f10ce21a40508a4b0a560b3c0538ac5002e01ec4358cdf13ca0efc245803f0a56073c434886710d6337c342867725022cb40c78cb5093a335c30b864102ba064445988bd1392240c4a389590bd218ec2a08ccd086a16d20c7c03f0a560b3c4348867031e056c62c874904be2ff21dfca7b025204ac19f85cb0f4a1fac0188033006a1c1c9338b85250631fa153c03f10ce21a417a80a1149614ac16780a7158a025c00b807b13ca0f9433b83d1054e1bcc0ab8c310e7e0efc3258cb5031e0714596464b8d1219dc28a43bf87ca1a141ef8023005605545cf85870255063e0e780b90c9603d444e88a31392263445f88b903720efc0c7473f90d2219c4358cdf007e0f94344867707c60f7c1e885e50c22009401182550a2207145c28cb5165a1b2405c8d68854f21ac43486890cfe0a9c18b84e50b0e1eaa379c86910ce1cfc66b83e50cee0f4437981c116591cfe33f867711e2181a379c03f0a560b3c0e7886910ce1a2433b861702ba06446db88b5137a227c07a84f9016a145465a46d981722cb2308c03f10d2219c344868507c60f7c12e8487170a0fcc63f45e590d2219c4358cdf007e0f9434283e307be00b4013825502aa2e1428f8a7a82f301a4618404590d621a402282f502f21abc938417d90da21a40be80408b1b0fac00a8465082905e6344867f09ce13ac37f81788ad71abc4ee42f990d2219c63082f91999150e4ab88ba889f1ae4244435590da21ac35c86ea85f304fc6d042c18d1219fc0bc869f0d5e13aa022c86b10d20a2c3d387a9008a0fac8ce41978516099c34f4169832e2afc55281691511065e0cb8afd02ba314a145c3e307b21ac435482a884d30c2c175409d90d2219c33f86770c161bf440e4045813a01cc022417990da21a4134409d813a01e40bc42698d521cda0bcc6890cfe045427482f4822b21b443486a90e021cda06ad1df0eb5027604e83e50d120f8c084867f07b20684001803f10d6) (q (ReplayFast.packedGroup 6 0x279400f8ab6808721a4433886b19be00fc1f183df00a609bc02a8043023a35a436386c918fe2e14232825c823b21b443586b90237118c440404380aa014c0c7886910ce21ac66f83e50d120f8c0d9824f0582046c525810b006211bc021411b80aa09bc671803f10ba1b1408d811d036222d403d870910de21fc952411d8ac209bc02a8d571aba21a44338011002e04740918cf71a4629ec5628035006601f45a983fa8237063c02a8d6d04de06cc029886910ce21ac66f89e507ca19dc1f183df07a2330c3c38c190ab607146a88b2d046a004408d8cf714f600d4019813b18fe2e14621842904a6083431d4235836621a443389e500aa09bc2ae80530d720f0c33f8677036222d400686a100d201b434f86fd0c1506ce02a8d5d031e35b443488670d0a19fc3348d64836321a443381b1165a0f0c4f2800d00aa348c434886707ca1a2433f83d900ea06846aa8ac502ba01fc66b8c9d094a139a0d8c3c310d2219c4f283e50cee0f4492f81c280ab014c1f2868507be06c402a846f02aa21a44338a7b10ce21a434483e307ca014c0d8805508de042c525867707be0f440e28b2d016e02e45fe8cb50852333441a813d05f233ec6218033065e08345c2409f802e04ba02ac1b104de014c434886710d6337c01f83e50cee0f8c1ef83d100aa1b245c2825d00ae01645258a7b038a2cb405b80b917fa32d488e84290bd101560d8886910ce0f9434283df013e29ec02a8154813f21a4433886b19be172c04f40558362014c434886707ca19dc1e8801100aa292c0e28d93165a069405c8dbf196a01d490c409f846a00c404f81b2846b09bc434886710d6337c01f83e50d120f8c1ef810b04ba147a0d9c86910ce21ac66f833f031e39241378de119ce1114029803f10ba344c0a782cd08ca22c47098957136223844c787f50eb61dbc29191a90406258c4ad8235129626d448688c507f21c540f041b180a6106c434886710d6337c01f8c7f0a4e1b1c2e385a508b624844c688af0086339c0d88a7b067e053a0d8c86710d206c460c803f10d6337c63f86c70b4a010c67385270b8e014c20d845b123e26b44a8885d07ca19dc1e8811f022e07146c98cc3158a2cb40d9861d0cdd06c62d2803f10d2219c4358cdf18fe1b1c0218d1304de0044673818f1c92378429385c700a6106c22d892312ae23fc1e189e510ba0f94344867707c60f4419c82f3001a07146c985e5165a06c408483c7059e292a021c86b10da014c35c86e90d421a941e1886910ce279421f8441058600fc63f852719be171c20d86c708b624844c688af1246255c4c788ff1362063c1f286850cee0f7c1e881c5165a07241e285af008634640aa8d1d14f61fb40a7404390d2219c33b83d107ca071459681c904de0f0c4358cdf13ca00fc42e83df00220924006928d065e2ec462182c9066a0e8c3ad83c700860a1c1be8283193a2b1404a8d2e878b09bc1e1886910ce21ac66f89e5007e217434486850cee16dc36c87b300221fd41e2875b001a4a340218c9d094214522d2c86910ce31fc1f286890d0a0f8c1ef80310216292c01a815514f50b066b68d690fd235ba137c26f10ce21a434483e307ca0b040858a4b039e0074029841b07862794342867707be0f440aa81c514f62cb401a8c7f0b4a10a431d8307001a09ac17545a590d2219c4358cdf0b960cfc0c783df07a2333409e86471b36052c45489c9127e16943d987e918c2364c6218c39065d09be160886910ce21ac66f83e50d0a0f7c0aa8a7b0b960cfc13746d99a0a063c68c886910ce1a1433f8d0f0cd316242b18cc284df00fc43388690d120f8c1f282c10216292c29582cf039e053c3f588b112ae263c13787571a2a1846380866a85eb1c1c8c5426f807e219c434868907c60f94160810b149614ac167801d00a60f0c42e8d130eb609bc231808e85830764434886710d6337c01f803105820b3417a805700aa2e1453d86c9067a19a40e685cb11be053a17ac18f10d2219c4358cdf007e0f8c1e886110d922e1411e86d91bfe0bd46b646d990ce21a4160886b19be00fc30886c9170a016453d823d1496073c0298465013e0b34018801d07861a2433b83e307a21fc43f7814f0fd622b44d688a101ee023c15f8bfd0c760ac428a8dfd0e0e19ae3569192811f01ec434886713ca1a2433f8709011e13ac562807f193919a619e82368c23014c160846f1ad20f0c434886713ca0f9433b83d1038a364c59681a524c236fa291cd6910d2219c1f183d10a450b0600e8053078621a4433886b19be00fc1f183d118fe1b1c1378d690582017c11e85239bf60bd6158887685830f9434483e30212014c137803f10d2219c4358cdf18fe1b1c00e83c313ca00342f28d9284df21b443586b910e1093e35e914280a7093c1f183d110ce21a434483e500a6042c52586770a2e18ec65a82f50c221a9429183c313ca21b4006826100ea09bc0e18737165a02e445a424f8d12014c34282c1049e121a160c2c110ce21a434483e307ca014c0858a4b10d6337c01f8c7f0d8e093c6b48d1301da350a17ac2c110ce21a434483e307ca014c0858a4b0d0a120417a8c7f01e6093e61c824e8a470b0443388690d120f8c1f280530216292c00f801d05eb1a14344848110da21ac43488670cfe184416188f90d4213ac5b38c9c85830f0c434886713ca) (ReplayFast.packedGroup 6 0x112c9228a171c35288e3c18b70943300840fe4821936e208250bc69b0d26473c20a4a138b8221ac43387e111be0c643a38745116927e68d9820a93cb267c4bf49e38bce328245ec8bd13930dac44e48bd917a26ee72289658226373a45ec69b0cfe19dc4b2855b0abe26ec44e836b0c161a6443686c30bd21a6c435868507c60f7c1e888bd0046037419784af05d2486c161830704a522f62f4869b07be0f4445e49bda24a241a4ddc69b12ca157c36185e90d3209e41b589e30bd21a6413a869b0d2600344de89bb248a27224f1c69b12ca17a434c82750d86156c1ef83d100460cbc17492430af245f24f0c7110081277692e83fc937719fc33b860b093a26ea4e4c3e307b2473c15481eb002645f24dec69b0bd200341f183df22fe003c00c825322f926ee2f4869904ea17a434d869910da21ac25780e524fe4a6a025c01707ca1a241f1804a935721b44358c75199e1b345bb494790da21ac4a341e7845e079a4d4c22f03c126766598be113231d1c65548bf90da219c45f8bda931f30ac4c5c7b91949237e43688de92c31a6c2f48960924300a42f483e50cee0f4449048a190da21ac43488a09313472c21349058cee1a142dc886d1c5a393472d8da50b82168448288df96e6331463745c190d6219c01f85c111be1b2c63e49839b2625f60888e3c92cb1a1433b85b892c3003417483e307be08740f78011244525666c085991bed24ee436886b1275252636486cb1791251e5fa8b3d0d9a2f1a49fc69b0bfe157a482c6990d2621b443487450eae109c72989110e6a134c4da84b51c3624143f6493b97da2cec3648bea9273373c0878da4924b17a41f2867707a214240158921838203aa48fc9610d21012e025810c91e321b443588f1235a30843648c22921b0c7c6d248f190da21ac5a78b510d8e2d22476d18f041123ae61a8b4d0d9230da471c6850cee0f7c1e885b9065e1212470cb6b16da1b1c5ac48df90d6219c2e08b82890b21ac433848491b721b44358be117be1b1c5e248c38cee1a142dc886d10ce396c71692551b4a168445fcca90e8e328a242c485117e1ee43db8bb6917f219c435848501a21eec5f748bd865e467417448bb92521d4c45bc9b712f922d68dd820a91631b1c5ba48af8d3622b63428677114f16e42af48a592ca1a42451c95d0d21228666c8b7d0d9a31da44fc5e90d361a24342847f2356121a44ec3df07a221c2440d25119a521fe2798e2490ef1a6c349801b082921c619782ec9043244c21147f18e8a286405c8ae68fdf1d145f847ed88960fe23d8c23d03f91e7e6a684bd1ca51b6636c873f8e961d2401f46d990da03343a28bbf24de2a622b5c56b1cad17a6433869910d246042f44669942e28d405e8a048c8f0f8c1ef83d907a238b47298de909ea12f41428b968bd301e471c80710bd218ee27c8d748bd301e433b80710d12145403c867f00ea19dc30583e500e248f41ec806b03420f8c34481091aea373c2f4826104ca17ac31d8a2702b627e22f4cd4d0d321a4c43688690d1219fc39b84e91ca612f42f4463b8bd602dc54b815d17b917ae436886716322c543a38ae28bd3010443688690bcb32043a28b970e263212032cadf1455018e032800100c516960e5833b029d149e3cf869e8a470b6c084451f8df61d4424b915d13051296329885a890b2ee48b58bec89070544097441787de061c2af865b03890f16241868309090f0e1ca8846867314b491443358a6a189c34642f98a7a0422179c7a30c5e2112166c869069a1e5c40242c9870220ca160c0150d4a3122145c6ab082909be3558418846b19c433a84e88367173c32b852f0d1905f60db85eb1292230a0aac5bf027a052a079c01d246103c629680a709d1023e1f7857b0ab9014e19f85cb0cde1ec40a540438086014c011807110d2219c4f283be80a7219c434868907c60f94079810d1496073c4358cdf0d0a0f7c0aa8a7b067e172c04789ad115a014c63f8035029d014e433886907ca0f7c342815514f6023c4d688ad0d120f8c079810d149621ac66f85cb067e073c0298b850066053a029c86710d21a241f183e501e60434525805307be1a140aa8a7b24ce1204021802b00e2279436f91af00561a241f183e5021a01c433f867707be0f641e882530576038407281c10a120dac27380f104e1023e43388690d120f8c1f280f3021a292c02992670d8a00fc29582cf039e010c05a885d0d0a19fc450898901ee21bc952803500661c2463f8b8509d6120464e817d00564af40f5808e81e7010c038886910ce279400b800d002e014c021886910ce21b443586890d0a0f8c1ef802b0052120463f80f30586094c353829524d105f64338869193a2ec4040817c80a7010c00f807110d2219c4f28053001906c646d820880a70f941ef80430d0a008c0aa802900a60474352886d10d619dc1f183d103620cbc35b86eb106a094c2da83070af204ba0d8c86710d20f941ef80430d0a008c0aa8a7b00a604744358c43051621ac43386850cee16e435b87de80a721a4433886b19be279401f86890d0a014c0d881b30d8e1b2463f8b8524f2121a0d9c1b100a621a443389e5003e0034021886910ce0f94344868507c60f7c01180291a26121c12d815518fe2e1401c8a7a836301c4021418f8826105c35584e880ab0aec13c4053808600ac021886910ce))))) (q (q (q (ReplayFast.packedGroup 6 0xafc34c82750d3619dc34485170092258425791cd016e09e41b58a48809302dc02580b50bd21a641e883e3057e09d449286770d12145c21c898f009602d41e883e3057e21e42f4869b0d260f7c12a825b22ce07a40f58bb3001a392402488da887302dc02580b507a20f8c15f88b0816f1cfc1f2804b016a17a434c83d107c60afc13c836b247a09d433b86890a2e21e434d886d10d60f7c21c898b0d6e095412d829503d6042400688af009202dc1588dfa816f28fc05b8a2b0d8e28f251fcb150d8e2bfa4c5c2b11c0110e61e883df0f660cbc21c490d963202dc52048af962e02dc51f44398bd2012c05a83d107c60afc34c82750d3619dc3448517124a19fc13c836b0f6610e430584af239a0f9491e86850b721f0c4358867121a262c6544439915e10e254ccdcb021e36823e1c86b10ce1f0c8b480d08f871edc3e18c2e93ff1cfc47048b18cee1a2402580b50a2e0f7c1e887b3065e2a2243cc8790d8219dc344804b016a145c35f86bb153222c47258e2909fa2382458c92510f21aec726887915321b0433b86bf0d0a17044ff821b11e21f0c2dc88b093ff0f9402580b50d321a6c2f4843910f21b0433b86890a2e23844b08a8f247a12bc4368275128e473405d80bd1412280c36589fe95331b0435d85e90d361a24342847f090e29b601291b090f3012c05a83e307a20afc43c4a2195e602e4510487186d621c2518c7e90f9126ae58280b91461238643688e113561b343648c62935721b44358cab0d9631924a4c5c10d0a19dc1ef83d10b720cbc471ca6d116121e621c804b016a17a434d869910da21ac43383e504ea238c43c86b90d7a380472582b1128e10ac50d84f91c6e12bc54791cd247a1fc44d548798d3246144a488e30bd209e41b58879131f1adc72d48798cee1a2402580b50a2e0f9491e8879128e263c6df8a990bd521e633b8689009602d428b83e5247a17a434d868508fe121c00a800d10f2292450d8ae31b7e2a660d28d9294930f9402580b5247a21b443384fd0fe236cc6c381a515d12916118820891c729144718a49230a2a62524c7b314912a6635c8485085e251c7264a8f8bfe12ca544cbb510d6219c5f287b917c1238e52287b311c529ee37d849a929319dc344804b016a145c2f4869904f20f941b5923d14f62524544466b8d1219fc335829509d5291653d8a44951336ac2f581a51b0129162f48a4494f70ac40254a7990d2219c2fe881a94ef109c538c7c9122e26864c089a094db1f0c4784a4b846206c2524c3df07a20cba50dc86d10d62cdc5f086c917bd26ae01f8bfb0d922d0a21cc04b016a10e436083d107c60afc35c85e90d361a641ef82751356095412d81eb144d26ae50d85e90d32012c05a84390d820f441f182bf04f21ae433f8677124a0dac30485951c0a0ac44d584f91c71286e2f48699009602d421c86c107a20f8c15f827904ea1ae434d869307be10ac21b8a1b04aa07a40f5917a943717a402580b508721b041e883e3057e1ae452282b1128e286a522d1e51c09290e12a825b146b004c513c0270019286e4928e4c942f00940064a13943602e4574498f89fa388a4acc86d10d6328c6528c8916d124fe4c78ca8887324fc2f48699087224943428677127e1afc2d98689009602d428b85e90d321a4c43688690cfe0dac304859512c2284c12f8737120a25647294a138d0a19dc2d98905117d251e435894691c321b443588e091d721b443588ea93f3180c40d49059c5a241472d495990da21a46518ca70e262e8245ec86b1179252627e8df2927f19dc34285b5009624fc33b8689016a145c2f4867f124a1a641e883e3057e09e41b586090b2a258443588670fc2448c4a482e512b22ecc72b495992b20ac46f94959856225624d5c86d10d62f7c5f08c89166d252633b8689016a145c4b088be928f251c4a48b3f0d8e2cd249fc93f124a396a45ec9ab16f21b1c5ae48b190d622c445e493f8d0a19dc2d9804b124a24fa4b0c4f909fa387249fc0b507a20f8c15f83df065e38141588484924b1a648c14921863e363c0898d78921b287c05b8aee920b165c72248df921a3812458c86b11be331445848c5960a2f2405b8a3080971a6443488672302012a45ec8df18e21b245ad489f83ca1a4492d88c4887309e410d82ec809735d402586bf0d8219dc35d85e90d321a2415d802904f20dac490850f12c2227c10a890480971a644348867230222f435e86b90bd21a6c34c867f0cee0f7c1e88439127e182c0258d751c0a06542848925095e0cbc34d85e90056003435c8e4d0d321a4c436886907ca1a2433f867707a20bb412f873703823694071831f013623c420184ea809710e433f8677117a24fc30586bd0d7217a434d83df07a235bc70081950a122494197869b0bd200ac00686bd0d72392c34c869310da21a41f2867707a20bb412f8737236a39443ab81c11b422d3c56780e30276012c52f493f8d7a2722496c9c90c1110e645e86bd0d7217a434d83df07a224b42af842f0872003419782e913f238147268e5b127e36924fcc3e307be07bc12a493f863e23c2496c8bd0d7a27244dd48bd8d3221a443391811c5a35d445e893906d60bb43ed83190bd21a6413c82ab0d6e227c34d819504ee1a4c7028e4d1b4a082c50988d90b32252c722892d127e157c71c85e124aa1bec24989f9096a) (q (ReplayFast.packedGroup 6 0xf4434f86a70d421a942728879002244dc15f81c503ba001c13c836b1292109c2f58919129623646ba91871b0206946d541dd814e19dc344850f07de003403581dc832b46140ca42138df61bdc7194195832a38b2107c6fb092d07761f183d9055238e46ba86471a99065605b88711872029c1f7804910da21ac3428677032a1a5437588f3238223e20cac0a70cee1a240ca851710e20fbc05b804910da21ac342867f0d3e1a84352840700f212bc27581dd002e003401282130de1077605b8049014e0fbc34f86a50d4219fc344840700f219dc0ca8517095e13ac4388c3910da21ac34282e905de005c0068025090216e4161855b044e083c2b08275090a09ec6f38e191a3a11340ee4407814e06541f783e50d0a19fc33b83d10efe0bac2dc81c50ab604942af860b00ea05fa0cac0b710e2012401482bb044209240388c39014e0fbc436886b0d0a19dc00685b9032a156c34a86e9080e23e2438ce2d10e21c1c03c80a707de02dc02483e50d121a1433b83e307be0f4434f86a70d4a227443c836b002200342dc832f0382008c28b82bf090a35bc6e58da1131613f40d28ae2890b1f0c39f848490e319fc33b83df07a222b4438860a915b029c1f788ac814f461405345b390d2219c40d41eba25a231a053c0a71c59065602483e50d120f8c0ca40a7809221ac43386850cee44a40f580a70e0e22fa0f5c677009221ac4338685225201c43448677014e1c1c287804910d602dc43686950dd61ba434e85b3187223cc15d802903d623e22d9c0a70e0e27244ac41eb81ca45fc61e40a7924a02dc2d98c390cee1a240f5851707ca19fc1f183d907a222fc1f68079095e12cc304836b04ee238c15480a7038a05fa471c04910da21ac34486850d42134c37488f3090122fe33b83e50cfe0f44302895900ea0dac47145b383d60f441f182bf0cee1a2428b867f0b660fb403c84b303cf079c13c45b383d60f441f182bf0cee1a2428b86850b6624144a488be83d702dc02483e50d120f8c03889df07da07ac0cac2bb0052015413a8221032a092400680e1013204320f5c9df07da01c433b867f03d624b425941eb8d0a19dc2d984ed139224147028e5b10da0f7c1e8832f11be28f40f549df8d1219dc28789df00aa2b040cac3e50cee0f440ca49df8cfe19dc30286890a1e01c434285b3120a38e44ac925506d622fc4ef8a3e816f461405b499184f609da05bc0b71c59256e4ad8690832b0dac0e040b7832a02dc52187051321290e8c18a42958301c415d802901d501560388054948702dc0ca89919466381246dc07511870dac13c40b791861c1c03c83ed032a012434486850cee461472d8e4d1c0a1a7c52185171aea12bc27e80b70b721f0c436886b11c22b0410688bf11b61edc4c848d3a2b6126c2f088d315870fbc2af4a498df6458a4f1c015090d256634486770a1e38e492a89e29187065456186890cee143c34291851cb638e452492550efe0bb42dc8da5118616844ac8bda9493461472d819515861a2433b850f0d0a16cc5248949120a22fc3e18959841a25624f1c6770cfe181c34285b31c72391448289e31b9d292634286770b661a242878071057647945244ac3a30a381249fc81b0bc2458a3e1c7c310d6219c49f4ac190d6219c01f8cb30d8e31a2521c049057600a413c822106d6229a4b0c701053609da4a4c96109e6358a469c58b226122c69558424914f0f9433b83e307be0f4415d802904ea00340f681c104ba0134070477f87de1a1433f867706d6229a2b5d14d0935085e15d80290449079e1b58608832b06548c28e2c832b15ac34a804910d6219c1f183df07b20f4410b87df0fba0c642c591851c9a234c4db88c7032a01e43bf82eb04ee0bbc0fb827b03ce37a23bfd1851b4a0dac0878dce88731ddc3bf8c10832b085c101856b0d2a46144928e4d0d2e1a24342867f0cee143c71c925511620aac1588d7500e2065413c88e106d611fc202860b0ab9085e34286770b72080c2b58a430d2a460c72d84391c9a1a5c2ad8217129110e61ef83d108722aba521c56b0d2a290a489c2bf04e9234e48988d3084e1cfc1054abf922226d45954aa5a55a108a54dd2ab07f126ee18c82e892bb0dc44348867103915ae4dd8203009221b4435886910ce1a2434286770fba162c2da83ef0d3e1bd438287010e0e143c71c8e2d1c9a394c92a8757084e22c46558cad12260ac44db8d7512ba01c40ca869111c21ddc2b5847e937726ec10189c8937746144dd83ef00921a1433f86770d3e1c1c453c60b114d26ee10189c9137529264828e3924aa22fa4ddca430e0a26ea521c20307be0f448c1887113752906024869e947f0f7c1e8924f030a0364006832f02420b9a51ec0d10e8e30d250fc00f249127e603c83e507a217fc1b58416931f21a443389f8924b012443588670d0a19dc89449218ac60fea471c1c5030d22c6024886b10ce1f7c3ee83190b1622d244dc8f7113522be8f5820a9133252c44c4879809221b443586890d0a0f8c1ef82530de3120437845e98b42109a21cc3e307be07c412a42178d121a14202847e842b238c2e041eb924222d205bc6890d0a100423f404b95de02e450f404990f217a434d83e307be012435d8217042a003417481ef00220972024c8790bd21a6c1f183df00921ae452140498bd2012c05a83d107c6) (ReplayFast.packedGroup 6 0x30e41db8cb3109132fe18382ea9973162c65bc5610ab532d617591e3187232846128cb38ce2215a657c601158532a60878fd0980b12e46024ca787de491a652c1c101d5328e1c582d107cd3286412881d0c52309264ecdbb1b720f9a64bc5630f211e363f4878c991312d42c64c7f85ba1da263ec95f0d2224ac8e5895698f3268446b4c658d76319263ac319041131ce27a849698df113474a4c6d8b2e1092634c531087d319611f8220832b11540ca4c6386120ba2630d1452265316629c852290230bac40887ae98af11142c5844098ab1a4c21f4c538d7210fa624c49b0bc22b0c2c58b46988715848994b4f88f22d3a5f7c4b917dd02ce087901e815f02cc00180ae987b15742ad85a70bed30e6411881d076e129261bc10f1e9930d6412881b07122122618d041021e3f7a615c00f00c130961c7884898470d1c4024c21893630662f0855c8ae715cc2ae4c17821e3f224abc4f512ad3056835810f1ffd255e4ab842298230aac1054c0b897230264af8691125621d4602c49917ff17842ae8bfd8ac20ff25f9c46708d617dc561855d0b5615cc346417d8c8205f25f8c6a508c610525f7cb2d0d22267e2768875133d2fb6300855c97d715d42ae4be18d5e15dc20c4bdd8af2156c2ae84130b4e117c2fb4961888a25825dac58b17692f6e1a88804979b19645614bc98f4a1ad22fbc5ef0bee1a325e3c5cf0ab52f1600d84149783208c42483c910ad2efe18f8512977718bc2ae4bb98ae215725dbc5770ab52ed62f08ac28a93257c348892b10ea15225d9c1111f592ec62798c28975f14dc3b44bad8a621da25d0c01f08292e7e34185b6972f04447a44b9582223f125c2c5d10b6d2e0e0888f4e96ff1d5c3694b7982223f7a5bbc80505852dce351869e96df00b459a4b6d87f20224448890e96cf0054232921e96b3117c21f4b578d72118c21f4b53845a07825a8c8e5168d2d3e00a885a969314b420a4b358d722cd25a3c4f3084d2cfe279841e967704447e148f5863e082a460c8c111e92cd62318440966723942124b2d897230a2595c5d110092ca61f486a50d3d2c9600880609633451c24b4b17845a46322a4c3fd0a92126258ac0fb00bd2c462288424960f12e424b84ed087e11140ca4b058632089c1114aff88aa3a3a57ec23d03f12bce3f4878e899313d48a78496862b132411e83150442088c1d983e695df11142124ae986ba0baa562c4ed18512a9e2ef812e951f12e48cf431386260802521c1111f7128fe1da81c4947b12f44fcc0ed0111277e27a85e893930bbc3d649b7889a10924b0c961087d26d611981e0935b089c0f0499f887e265622283f8932712e44c6d15f092d262e48489190e3d04ce1f4813293031fa44bfc8a3130a1f224bac1111f5d25a618c8967860e0ba24b1c8270eaa1c624b0c4ed092d25661b782ea92af125c22284b50829254e034819903092546232802700b9253e25e849692970d04197494985d6250e17781e490c713d421347f18332005c09846d98bc21b620bec1c902f907363a587f0831f0fa40c741978092065a029c1cd00a518d603b8a8e8b4b17142d244838022120a156c015055903c631a80f082ab07340aa42c990c20b223fbc34923f91b9e43586e68feb218c3fb41cb90c61fd20c9c1cb0325214642f88508fe7218c3f940f9839e03e207ac1cf01e91d6e432875a829f07340a74149839a05220a5c1cd029505360e6814c90632184418483390c220ca491c957128523de4ab89229183255c460489191ee2242447c94b111d221e4a58886926726344994941935a2502496c981132924664cf8974911b267c4464905936e25a2442c9b71109240e4da8992920326d44b3469192c61a42337c9530cdd23fe4a8866e91fb253c33743c791fe0f1a47cc8fd078d23ce1f4917e836f07240db41b9839206e207bc1cf01ed0ce63288338894b219c25242f390d20bca471c86b24150f0e43483c28a47075c29142f983ae0be20b6c01b02d923760108aa685170fa4145426f87d209ba437c1cf10dd22fe43292a48993004c26448ad87d231ca44ec3e9245505d60e9817490f30d2492148718032475a42dc3e9240d216639f91d0821b075c086410783ae041a085c1d7021510561f484148213075c08441a183a60682257c3ed095d07160e881c4838307440e0476b90da1daa3b4c86d0ed11d9e43687668ecb21b43b2441387d2104a20cc3e90831156e1f7855a8ab30fbc2ac441187d21042220c3eb088110f61f5843c887f0fac21f455d87de1572255c3ed095512ce1f684b2895b0fb425644b187da12c2424c86910912026435880890af219c42d480790d6201a402c86b100906fe0e881be838707440e1485590ce2162423c86710ad21164338854908721a4423483590d221123bfc86910851bc6035896085830fa4160459580f21652323c9ad11b917ae1e3866f242a24022afc3c71206240228cc06701f602b2289c22f0411101e348912712fd077628c86750a25029e8c280a71c59065625c83f8814f065451980a6816f029400640a7816e012405383ef03ba1c1c34f86a50d4e21e4008913713f224e20eec195146621ac0ca804910ce1f7c18c80b7106a162c43681dd0d2a1ba43758445044e06c470241dd814e065402486890cee143c43588670fbe0c6405b88350b160fbc1f2867f07c6))) (q (ReplayFast.packedGroup 6 0x207440d836f0c0d355637e81230d1219fc33b82150b66139c30383710de134c63f48e349a270fac660ca3b0019315e091886d10d21a2433f873b0e6e10042734a41814e0fac3808123013a21b443486890d0a19fc135825f0e761cdc200848909ce28c6013912e926f029c35583eb126d260e520873a926f012417ac7010d3d065e3808d608247029c17a8123032e386a3e2c7e90f89065e17a81230dfe16cc30185fd1b5e044c7074123813a1bfc51d8983009201e40918197087e110c2578595088a162c25a85e107f2242c49a88a7230a39120cbc983024635e435686ff00f21a8404e8a3b07da065c13d8731042a12c42f080491c8a24dc4668a311bd5065e1f183d10dfe027428482bf0cfe0bd434289830eea048c2c48d79032e1a8443688690e7612d424e85b3146621b443588671c8a393472d85630fd20ff46608cbb168721d46db4123813a1bfc51d812316852f7e0d280c48247142453c80790cee0f440e2893907da17fc0c0855d024600325a1cd7900f21a8404e8a3b05ea0fb402486890d0a10fc1df84889683013c0714a319c9a26d4518800c967b49f41fc4b398a1235f259bd1cb0845290613d81e094770f8c1e8802b005a0afa4c1c983183928c60088d2093071bfc3548a40842b0274436886910ce1cec12f881c83cf093c4c14197a30a370a04ec09d0c22065c6f5807923c9065e04e80790dfe029c1f580490d3e09d439884b104f221640cb821500f2079c2ff8dc7021e366a50dc76f1461251e342867f0aae16221aac2b1040d08561f18689014e027437f807907d6012434f82750e6212bc25886a10c220bd434283df07b20f444a3824f0bfe286c066825d09120d540168435065e35748ab8a3b021e332410a8da086ab1a1405383eb013a1bfc024869f0d420bd4344848907be0f8c308825d00f209d439884b1044211046ae855706a903361f580cc94370fac2b0855b086a0034008804910da21a41f183df04ba08846ae91570f06010c5be87471681251e04e80790dfe029c1f580490d3e09d439881e709610d561f1861107be094c053809d0dfe01e41f580490d3e09d439884af0a120bd41aa8b38926f24dc43a8563114e315c1fd41e78cfe19dc8f281e6914f1dc42b185548f7b009c22040cd804e0efa04ec86d10d2029c1f5870100921a7c35586890cfe2164273873b0d521a84308886707b21ef4453807504ca068440e809d019a06d46a68e1b1c72395c25d8dc31851229e1ef83e3009200b4110825d11860124016822107d61a7c3448677128e229c28a494787d6012493b843e90b31c0414d806b04e91ef63de8611014e0fac38080490d3e1aa4355886d10d21a2433f867709ce1cec13d89470a2a267442c8a1b056246146ba4a1b9bea374c6ff86fb0f0a1ddc44f49a99b86395a4a3c07100560f8c344867707a224ec08680e1038201c4461493b805601c46aa47bd814e0fac38080490d3e1aa435586a10c221a241f18b37005601c413a827b0e620a6c3de84ed01ca10fc086804f00191ef61f183df04aa21ac43487bd1c62384c7248d430df612ec6148bd50eee2f4a3dec04910d6219c4a38a1b088a10a43ee893b167a1ef471b8df51c6a1fa411791568f7b1ef48bb8b43135237ba3dec6fb12f6256c3a987bd1caa47946e14b43a2ee45140f083f9045e12ec6984b3d87c60f7c1ec83d12412376c6f28d2d1bce1bec25d876f18512cde1f183df04aa012434486770a2a344c013843f088a2cdc6ed8d571bc213e450d4b37966e2674436886910ce2cf450d8be517c62f7c7098e490e821e0c3bb8c6a967b2cf41178df509f2356259ece3109f235a259bc86d10ce2d0c59e8745166d344e1f183df04aa1a243428489128e38c46fd8d131ad2378411684f9166d370e3b787711cb6093c7224dbf9b86396c1278e450ee236fa6e1c76f1b7f494c72b4a13a2ba12620fac1f505d524364868d591ade0c7c6a8490d90ce24345098be4921b219c39f890c9b7719b447e4c6ba4ba0fea3f7c7ef0f952fde62b86d4933b2fd4436886b10ce26725f4ce45022236925f3c74517ed2f663e387ef9342247a0dac6fb1c71063e344867f07c60f7c46e81b5031d0d56344868507c60f7c14b825306aa12243f78dfb056235a23f7c86d10d617043a38cbb16e21b3463546d990da219c5f48be70e8a2f62066c86d0e7e1b643f780cc9b6f1d043484db3805a094a6d5d28b03c1364e00a91369b1f228c48286d498eb0ba48928c749b0f46fc24b4bfb847a35aa5fac73f10da21ac4338bf50e8a2fea6c0ce311c3a112c7054d7d8dfe01b426d84ae9af31bfc520c3ed148135ae012822093ff27fc4a342f58d560bd26b1c44b1ac5359695584229ac72a6c2114d618d5a1a7a6aecd5d1a2608bc6804d5d845a08cc6fd4d5b87c648d26aac0111a930fac0064d3f8dfe12ba379c0670de50d5635083549a6f0d1c4034d2b800e000c084810705be01821c6c1a1071a04ba693c6311a470e1c0d04d198c4a182a687c0210829342634a869908d611042e886e899ff00b41124ce78baa173421d4ce38eae1c7466fc91912bd33766ad8d5d0d19336e3f486d099af11143764cd5803a07f2669c2d5021933462cb8426999f165c5a34ccd8d2e0032665c4f3092d33266c98d9107cd3316448892e998720c433692269833158460c4cb39942) (q (ReplayFast.packedGroup 6 0x128434b83e50cee0f440e284170302028c473923a816f1a5453c86970c6a02dc0538079049e12bc607825f039a1a54359866a839b267433b83d10382027443683e307be0f6415480a1014a039c946802d065e243454c87b9233635d40e68a88921b0f7c1e8832f121a0342607c0a70d2a1a5c04e86890cfe09d451d800d081e005c27540b78d2a02741f183d9016e1acc56282a9171301e413b40b78d2a029c03c8277159e12bc3358a3b0d2e1a5404e83e307b201e413b84af016e0aa2567c07904f12b1603684d5095d297e04e876f0ee2389a4e5c90516fd260627c8c2892cb13d46c348df896a361a31fc58b083d18ee2bc855a8a5303c405341b590d2219c33f86771af103c670f80f1049e396c04e8e53036a11141ef83d10c760cbc46f85288c77387c222863f013a394c0da8049005a10fc27689811252241464782210eae4662078c4451c3e38e402480f109da10fc015863a81e306d470f84450c7e115c722867f0cee18144b2867707a201d41b58187030a071404e8e5310da21ac06f82710eae03c46494981813a394c71c86f9092d18fe71c809d1ca612d46c08bc50f3d185601684408a531b1404e886d10d621a4344867f07c60f7c61f8c3b11e21c4c38882551712309c14a84e888af1b1459888e0874f1dbc4c041b5813a06d40efd1851ca506d62948c0f014e1b1c01f81df0c7e1114362885d07c60f7c685918519da36fc702845704b634840da8615074d115e71c8049004e115c562843e88af12d42c68d80874f22948de85c70d9a115c4aa918d0412272c1d38e3c8a53303c05383eb0d8e1b14366886d0d120f8c1ef82550a5200ac62b8d01159e4a1c52f8d311a4200d450888f30219340604e80492346394a62bc0a7088a14a40158c0f0d8a0f8c1ef8255042a029c22280490a5200ac21f8071013a1a2433f83e307b2034c07d82a909d209d42c68705159e394a294c1df181e1b141f183df04aa06d430a80a70d8e00fc31f844500921a2433b8529004e315a567cc0f0d8a0f8c1ef82550d9a1b1c04e886d0d1219fc2728e4116c514a636385c70d9a21b442e868907c6042c50881cf0a5225544e5886d0d120f8c0858a11007e0274342867707be0f440e291f1159e297c1d4803510a234546808cf70dee1ed4158918c9fa302d428a4fc38dea1a7a607cc0f014e1114024802d087e0fac36286890cee0f8c1ef8c8f0a2a088403891af04b938f63dc8850991f1a2433b82bb0a29303e22280a7005a012421f801107d600b43448677001a01c428a41df83be029a45ec02311e51ec600987b083bf0fac0ef86c50d8e1b3401f87b5088a19fc33b83e307be303c1278e1f0c0a36fc71e88bc981f01248d18e5a8aab155c2db41df813a01240ef8c8f1ca5077e36384450d8a342c2aa88a112b625c438c84b503be3902598c04907c60f7c60745559a161b3436384450d8a155425a8717166239066c080a71c3f0fac6984d819c7212e470d4d318092468a685c0490df238e4647c0a707d6468a2aad1730aa9303e21f802722e1155671c86c7088a0274344867f191e13947208e1f0ac2012443588670fd21e1471b87df0fba162c6078e2f232a1552607c86d10d2219c2ab8c0f103d323e36686c7088a1b14024886d10d621a46478b63123e077c49a8d811c16115468580270882162c7e18e2f049e155c3d38d311c6d3f0e43588690aaa229c2b087a71c693eb6015843e9c830274344867f243e104400d84e8966302744368415239e077c5984c0f85ca303a71eca3304a938b67288e29849e492a713ce3f049e3942704c0491c1226725fac04909da38245fa41df83be1052711c90312b5387e2c38e3483bf0f8c1ef81de8247161c90f409d824602746e542ad804e0ab204ec0a707d6012404e81158d560bd204ec6fb014e045470e809d252138768c289a8842b004402f409d814e027438084ed10da21a44af892b092e12d425d873b042a0a6c6a64e0f845e081a0dac44510d621a445086cb0d8e2e0204ec1b5088a02740248e09947610fa49bc021001906d649b81b49bff1dbc3b88e4b049e38f26f9ce371c6a35563b786908b67395c6e18690836b048c43688690d1219fc38081b50d42355439b41b5822a06d42d98e48822b1c04091886d10d21a2433f86a9022a355639a8cc18536139a2d9c1b51c2635541fc9145198216cc725876f12b535560918e3110da21a425a84bb0e760a6c6a14cc182461bec71845b3836a029c1278d551c9906d609181b5014e1c04127895d0b662fa2520c0a707d60f8c1ef83d907a2005c097800d004e48124aec0a7049e19fc33b860512ba181a0dac12310d2219c33f8677148215040da86fd1af1315e28a843e953b49741fa4a73a38a081a308d1bd12dd06d672d8a731cae1fa409181b514821dcc2a0809d00921a243428677014e184451d8deb1146241436a822f1c0a0aec28a924c94e7048c0da8a411cb61dcc30881151bd609ec44f82ef153929068c28e451482395c3808dfe9483461472d87e91c8a0fbc6f986c50246027402480a70e021a7c3558a4114e601ac00b8cc094e7386c43586890cfe353427391c294831c04053809d0d121a1452084890de2009c0088a7318ad37fe1f780491be937de1f78df58d521a7a6f9c1231b97461471c4dc7863236be17782e89b37009400892849af3) (ReplayFast.packedGroup 6 0x37fc726881b0bc22a621bfc0a711c20124276896909f20dfc35284f708121d5c4f08d6908023eb2204c37f09da029c02485c3005610fc2048697156d170e27b837f0d5e1a944b484f909da029c0f3886d10d6355c6b48d6d13fe10142328a2319ed13de1bf86a512d213e439f84ed014e23840f3804910da21a402188c30e8a28ec5be843f080210242328c95097a13c4689806b1a5e08cc67944f19ad20fd64798d4286ff028c04e886d10d21a2433f84e507ea01041bf874519290fd61fa86890cfe25a427c84ed014e238434b86850cee0f8c1ef83d907a212e425e8cdd1c2634cc01586f313fd0dfe4708689014619fc04e84e513c200fc0f383f50d6a25a427c873f09da029c1098695009221b4435886910ce0f8c1ef83d907a22d8c6498bd1147610fc22284f706fe48241fc88750d221ed46f584f11bcd0dfe34480a30cfe0274272886d10d6324c01f86850cee08bc0ed83f9175233720edc33d0eea242443a89190d221c743da837f03b6301c3d28c870c36170c41892930fe513de34480a30cfe0274272886d10d6324c01f869510d2219c70983f910ea1a443da8e4d1c9613c64ae881a87eb1a24051867f013a13944b480a711c2079c436886b0d8a1a8c161846f088a2fa44f08689014619fc04e84e509f213c427b873f09da084c1f183df07b20f441fa92091bca12e454443f58d12028c33f809d09ca084c43683f50db22d8c5b884b9181d0fd601f8689014619fc04e84e510da21ac42e84b919262a241fa485d8d2a012443488670d121a1433f867719ba00ac70d8443128e206a36cc86d0d121a1433f867710ba321c36c84b917cd2176436886b10ba186c60784b9192629e419e85c319d62e4a607ce1714f21df43c48717113d2fa627c873f09da21b443486890d0a19fc33b804311861d145be8c950972375c5f3ccdd1a0a08b45d4c2bb1bdd2e9e0518e0b014e027410986850cfe15842c483fb049e21d46f94a238466288c5bd49ff809210fc51d89fe93c31d144f04b158ee21dbc717824f1c6d2a76452895b234e45140f2878907f52a26436886b19260fe43bb925c92d3028c6e548e1813a077a43fc36b05d90b16016822283cf027405182130d661ac435381e71c2a393c723887f14be0b142b085631c7e093c2ad8e510b16247c4d0896914350b1635986b103ce027435380a310fe393c52f8213058a256c04e86b322b23852365c90112b50b1635986b1003a079c04e86a71c8e028c43f82c511c2385434b86890cee111422a86cb1c1234548ab8515004e035e06b800c933b21d41fd48e1813a238472742c583ce02743588e4f01461acc353887f1c8e0b14470c7e91c590b160f3809d0d6638540518e3304261a2433f91fb0d62393c3538e47058a12ec6a2801910fe297c33b895b12021b3c22284551c12345428a8027162921fe04e8e471c661a2434286770a1e11fc43f88e083cf028c35386b10d66079c7188757133a38c471a8e0b10da21ac43486890d0a19fc66c88a10fd211fc71b824f1c5e16242b18cbc933b028c3598e0b013a084c344867f23f61ac471a86a71c621d5c16284c51a721a54436886b10d2219c38b8e3910362a2405186a71c621ac471a86b3009221b443588670fd21e143c18e370fba251c60681f7174d0b16436886b133a324c5b187770f061b3454e41e78d12028c33f91fb0d4e1ac4359869510da21ac4348867058a392470984b9008213ec6ff81e71c96393440d8abf192a324c53c87b7128e322a55fc86710d21a5440d85e1013a028c10987451533456c24944fb8d12028c33f91fb00821a9c3588e49013a084c436886b10d219dc28784fb190a125c6418c8122ba1ddc6db41e78d4e079a162c6b10d66028c436886b10d21d5c16284b91c2e029c54c8cd90fd24acc3248e1a95330f7c1f183d109721acc1ec84bd1a661ac470b80a310da21ac38b8d810c924acc3f48a89852a2ea2324c6950146093c0da42c58eae00fc34480a30cfe47ec35386b10d660274109804910da21ac433885d0d0a26746498b63067a1b3462d847f151233ac1fa8c870b86186c1628e550fe61f744d8911b190219242788954858b0cf442787b519c60dfc1628cc287eb385c342867f0ac216241fa824f10ea39543da8690951321b44358c930d0a19fc3f48a790eee1e0c2c4895b049e45141fa8e1894f321b44358c930f06321a4cec86d10d621a464a8b650d9232624c7c069033202c24a1c3e307be009c6d949398e1e0ff2486c6cb03c1230e021886d10d22f9c5f1466b92321c722d9c07909610f9601f87110085028e051886710d21a541f2881b17d10f9633586f701461a541f288c300ee16cc7228e5b0ee624346f5895b06d609dc8bb82eb124b09ec4a1490d9c8a21b443586850cfe1acc35886a71c36162472b8e4d0ac61d5c3f48cba9187028c33f8677230a18221f2c0a30cfe19dc8c2860900ee028c33586f70d2a0f8c1e88a33124a0f9415f88c287cb1a5c34a809d00921a2433f8509005612bc21f800d096a10042228e1b09d60fe48dc887507c919ae04e866b1b2d239e8c791868cd7027405181111c7d16ce34a898e882f2afc213440b8046329a05bc22d0361028e05b869514f2029c28480a312710f9635185b281471a5405181cd80ee17fc25840a38d1219fc04e80b7093a157420584eb1586)))) (q (q (ReplayFast.packedGroup 6 0x1a9c01f80a71286012421f851500e21024021869707c60f7c13d840f07e6094a207c09d13f90fce27686a7014e250c05186a50d46089c64783f31c2e12e470e8c2887e71a9c35186a507c60f7c1ec83d1081e48240f0917712b61dbc1f989a8881f1a24051867f013a1a94272886b10d212e402084390e8e2f545e98777081d10e634480a30cfe027435284e50d2e21b44348213192a467453c440f897221ac4348bd517a6256c3c18c608813035c35386a30146010c01f8227013a378c727840904f60784053917714be256a204c03f01ae1a9c04e86a31c9e1a240518043044e1a540248677014e250c21f8a5f0a2a01c413a82ab057646346fe4401a2ee078a1bfc7850f06299206bc03f07c60f7c06b86b104aa079c0c7c03f013a0f641f182a9123a1a5c6ad40d7807e028c04e86890cfe035c35991fb03e2063c7238e491c2612e427d80410812084a0efc86b10d232643898b9a831f077c0c7803f01ae07c434480a30cfe47ec0f981ed0d66010c113809d06fe3854200843908961b1c2078e251a8a2fd422cc4bb185110e604e804910d6219c6c787e91ca21f742c5869123962cfc7148e24881f02743448677089611547128d151662146428a440188021b2c3684401881e027470a886d0d0a19fc3f487830f0a39446018c0d08961002207c09d1c2a21b443588690d0a19fc6098cd918ee1e1c3f4844b197a3944200ce25049e16221bfc1df007e035c0f88689014619fc8fd81f30d661a5c33b83e307be0f641e88757014e2cc428a802b042612e425e91351a65084e436886b10d232546498785180d077e0c7803f014e2cc427685c31cad063e01f80d703e2307404e818f0eae077a0c7c86d10d621a421c8c130ef6336206bcc1d007e0f8c1ef825501ae0974012809d0d6a005405186970d2a012443488670d1219dc3b8876f1466390c72d80a710362cc4220800d0a2a155c033818e81af00fc05180430d1219dc06b80a7166213b428a809d1bc61a5c1f183df07b20f4461484bd1a5a019c6ad40d7807e035c1f183df04aa09ec0f3c03f01461a543448677014e2cc40edc515191e06d6038827481af028c021895b22ee26b401f4043813a084a01fc0a30d2a21b443588e103b61d5c02184b5007e0b0c71884b9097a384c6a1801b082615e40da8e4c807f23840ed80430e2a1d5c1bf80a703ce02740518213007e12e425e80d71bc2384c6a186af080a39246ff88a5234e079403582ef1481035e25c86a50d46385c06b83f59b861dbc1f9c6491c31035e25c809d0146084c30d8e1a807f111447081db00861c5401f875706fe029c0f3809d0146084c43588691bb638c435286a31c1638d458a8ba70d22229443a91a707f607942b187871c5e32c4214855a8087076c4708757014e0274051821310da21ac0218e310d4a1a8c1618e0b1c6a11141fc8b1524b9010e01f804303b61d1c470875706fe029c051886b10d21a2433b80d7040a32145ea8b651932145421480df067a323458787b70b7a19141d481cb134e271c428420581460274344867f0802139206bc03f0086076c3a3837f014e028c04e886d10d621a4344867f0cee0b0c06b8cb119322e045fc8c7b0a2a13942078a3b01a6017c1f98a4681af21b443582c3007e010c0ed874706fe029c0518697013a21a4344867f0cee081462f8c671796139420785151476035a102c8e103b61d5c0f3803f00861d1c3ac837f014e106c05185c7040a23dc4d883f50d5e3924204cdff157e39321fac0a3013a21a4344867f09ca1ad45b28775067a1fd2102c09d10d21a2433f867708b2116c1f884e5190a2f545b2851501a600dc51c41db807e0dfc053841b11c2028c024886d10d621a443386890cee33646568b7d0a2a0cf405a802b07ea1ecc3ee8429058631dc45085c71c62072c4d782050812076c64a44098a4212e422c43f58d12028c33b886910da00fc1bf8cad0a2a029c47081e7013a19fc1fa86af09ca32548c28d8087eb00ac05a80a3013a21b443483e307b2076c64a840907ea01ec25e82a91bb60a145d5440990d221ac4368cd90086028c04e86b525660b0c3db8429198d0fd601580b510d221b45be886b19b2010c35283f508ca10a466384f10f6e379c1198d1c87eb1a9401588a107e9076e051809d0d1219fc27484e5080201ec35288a109e100fe1bf80a711c2079c051809d009221b443586890cfe1024272896903b61ad4161846f0de600fc39f874519262d8c6408429085a322c3db8de71a3a08b427b8e008e8b0274051821309724acc70b876f0c36360239fc04910da21ac43386850cfe1f7412784290b1232ac6408c9f09721e0c70b46f3888a1c4c051809d0426461472b8e1b13522a746f541db91c21a8c0ed86d98eae30ca0edd18503b5186e43388690d2a24fa0edc03f0d461a24051867f013a102427288e103ce084c436886b1c9a386c6c08deb19262d8c0ed86cd07f110263578c1d03ce2384053837f0d4a1024619809d0146084c43686890cee46146e18deb12be2794912861b004e00b40158d5d0a2a2daa30dc2ab0d2e0124436886b0442381411782b116f635d43c1878500e22dc48ce8b448b87219c43486951036178404e80a30426458a21cc86d10d610e227bcc8f0441102635786a506fe029c470809d0146084c34a886910ce1d5c3888e311c92) (q (ReplayFast.packedGroup 6 0x2384021886d10d61b64649405191c20274436886b0d1219fc1f183d909d20aa402840438086007c0b180a7049e46140f8416382c6372c47086f9014e00fc024886d10d6461472d8e571352386c02b87e91c9a1a4437488751329058e01f913e8087010c06b40959396228a049caab1616056c62340458c020602021c043008a01ac8c2809d0d1219fc27488e11b9621b4434867700ea373c305879f00e235d40d28a8116162c3458781630e262bdc1328ad4811b29f456c816315a501161ec804501ae02340358174811b012c4348867103e05cc04640458cfe0f6402281a1012a024c06b40958cfe01141ec81a11b9e010c470886902de05c406b8067012a35d40d28add0e2a2c3a0b8c16f0cfe01141ec81a11b9e010c47087110e26035c03380951aea069456a416f8cfe01141ec81a11b9e010c470886d10d2035c03380951aea06945938b0d0e2e2b6a022c07501ad010e021867707a207040e2806f014e0fac0258af4808719dc1e881c1038a01bc06b86890cfe027427280430cee0f440e081c500de011402b88e1014e0fac0258869002e46bc0b78d4d1bd60a145ce40458cee0f440e081c500de05bc382837104ed010e33b83d10382071403780450702010c06b803f10d621a40b840458cee0f440e081c500de00fc4358869008a035c02181718f52049c3d3416f814e0fac025809d07c60f6400b91af0551010e33b83d1038221a443381f3008605bc0b8881e808719dc1e881c5038201bc06b81ed11c2372c04e886d07c60f6400e8017003e010c1548aad0e262a420f6c04b013a1a2433f81ed09d107ce6e588e10df2029c01f804910da21ac72b89a90f0607c41278e5b0fd23934374811d088a31ac70d41f182223912022c67707a207040e2806f014e0fac02583e307be0f6402283bf240906264e185430325011633b83d10382071405a806f03e20274344867f09d2188c0c48157014e0fac0258dcb07c60f648d78193055222e42a192a1138620c43c18785008a07cc0948011003e04340218a1d04262e1c03e886e83e7029c1f5804b2339011604e86890cfe13a44708dcb007e21b44568043008a2e620f8c67707a2070405383eb009605e20f6c8f309c9079e11386d483bf24144c286d5160a1f22020c3e50081063e118820681af029c1f5804b00190346025806b1a92029a025c0a7009600fc024886d10d600b406880d7086a10c437481df1bf50346025802d0056356434483e3004e042c33b83d1038a00fc024886d10d60f7c1978e0101a210d421886e9166237ec29484570b8223c43dc89aa81a3012c0168e0107be0f44197802b1ab2372c32584f90f85012e6e5803f013a0124436886b0d1219fc02586eb0dd2029c015811d085a10c443984e501ae03446b78e5125660ac427c8bce81a30f7c1e8820301ae0cbc242404b814e080c6e586890d0a19dc1f183df07a2009c01591f1038a042c12d818f088a10b421880d7065e012c0688d5119ee35bc118831f158e2d3409e8a5881a30f7c1e8820301ae0cbc06888eb03ce08c422e8d1c83cf2b2c5b480b9141903461ef83d104060cbc34291f1013a03440f38d9719f6368437c82310f821eec6c741e7863e051409f8d1d0462294a068c86d10d613e46168b4b0d9230ba025c3df07a2080c06b832f0cee071443583e307b235a46648e4b0f860c7c068804b0f6e28820c7c3e307be0f641e8818f049e079c4be8cc883cf080c0c780d7086a077e1f183df004e096c4ff418f87c60f7c101802704b61a24015810b1b9600fc342867707a20cbc0c784350b6e077c29484570b8223c40f384f91add079e33b83d1038a21ac18f87b9135635420efc03f013a0f8c1ef83d907a235a47238cc91c961be418f916f1c9237fc47341dba24a461a0c7c02b0cee012434485150875035e024886b10ce1f72051cc5102b62af2046c0a707d619fc1ec894d0341016603a818680af02746c08e5280a3077c64940458e26321a021c3e307be0f641e88043097a34cc25c8043813a385425d8d44807f011401f868500861b7c34486b3091208f41e8805908fe07c40f986b10cfe0f7c0978589049e2aba022c043007e0f7c1f186df04ba015c02891f7040a028c04e86890cee029c23286b5011a31040228ccd00e214548c28d751c7213e404e886d10d21e7c2f28e52811b00fc02186df013a0f7c1f1825d00a247dc34b928c808700fc11380a3013a010c71986f701ae09ec0f68ddb014e063c0f086a322ee023206bc03f01460274344867f07c60f7c06b84e523f61a940f3825481af029c051809d008638cc37b803f044e1a5402486890cee035c69c837f1bb60a140f0917707e6250c0ed843e87e7028c1f183df04aa1a8c046c08d1c690dfe04e80a31c661acc35886a703e2382c71a8e31098a1d5c10940d7814e00fc051869500921a2433b83e307be01ac13a8a3b087e145464780d301ae02b400c825281af003c28c408d962a256a021c40901ae1a9c35186a50146010c01f82270d2a0124344867707c60f7c0538943087e145405a807107e609d415582bb01a6094c018808d1c2e37bc1fa918c811b1a8c60e8689014619fc04e86a509ca12e434a82750556029c20d86a70d461b1443484390eb2077c0468dd31c3a4632046c37f173a317c51c82850b8e21bc046845a87e71a24051867701ae) (ReplayFast.packedGroup 6 0xad406b4b998d2a1e9c1a687ae97270bac1a082ec889f19cc33a8443089e10f25c4c70318691a361d582010d1a326a22ec52d062a2b0c22e855c970f0fe4247c48f08452e0637b895a91bb0fa446e4b7d86ca0cac1764b7b801e44e25b8c3f50ca212c25b6c6b716512dae4af89e52449230601580e283730e741ab88c103712da635c84630d4a1bb25b2c28503c12d8e1848c9a9697018c02e801304a92d16013801100b92d0e345868116521a7c35084ea967f075c0e891c894b7296c09e8ac8966334342288e3a96331a1c0eb868b03aa016c031801508fd2c560eb81d1005614240714a73845a29cc5a94b0fa38a0782586c22d17152c166d8844d19f92bf600b80aa95ef33e41168d7a95bb0f740eb83e103aa003c02d805d07ca095256dc7f90f512b66495849295a7337c38f4abf83ae07440e980e101ce000424e80aa957b07440e981811aed179600b85e4956f052c4ed88fa955b0e044184a9d84461a1c33c86bf0d8216e254cc27b03c91796692810f000607440e985e51a5104de442813700792a262b082ef025929f622a844b1a0d0d761ae881c93ff0d241a0822281e711543f483fb13fe1b52074c30701e5039e073800701d129e62378027087d297e1748a4787060bb2520c4bb16d928ee030805b0b9e14f4078487b8df6332a1ecc2d305ae0f6207bc33f0b96053443d80f69473149430c88fe8c670fa41f68633106e1392330c34305a6083412d41c38cc207120dec1c3037a0bb20e1c3b50d0a070c32a8ac290ef135443b4a338d32089411182e905da0eb41698349060a035a511c5d50b9a1102510c6c1005a183430586510b56110a152c6710cfa1452151c62b0c110a7e152829f01ad0a7614e82a301ad28761db86590fb2215a179c38f05e527fe43a896c93fb01cc28484ae93c31aec37649cb8d7e1a7a4d7c53d021526b625885330ca2145a4d5c23d0026009435386bb18ca07fc3d889a984460ecc1a0803e934f1acc0ff499989121102131c69504c607ea4cac3bd0cc2070a4bec629108523ae1db885483df00040f7822087bf09d4001800704421a4c0fe426184c20acc12f83de84c308fc3538003000e07f41308c6487bf08fc353827504ee20b41ef82b9068223aa4b5c2970d5a1ce24b4c6a712bb1adc8d14947916e25ca4a1c295052e13aa49fc70707760ec4567491d8e0e0ecc1d58ace91ef1c1c3fa8595087e110c39fc64f0e7d23c614b86ad0e7923ae1c180d691c336ec41848c3855609d245cc4bb16320ff2450c7070c9609d41d682d301ad22564488978910311541fc4873958615742e685b889ef00b427b486d81da00ea435c53b0ed521a6009823d10b9219e31680f090bb07f41c581fe905b08fc35d81fd0002088a3fbc02d08851fd603c84ae8fe714b428a47c380262bf23ddc7df0fca174440447b98cba21523dbc44d07f11e96012824504391e7e3608cfe89f713ec36a47858ca2195c56147838bfa2b0a3bbc279070a09d23acc00704e91d1e1248d6a8e8b26844b5473f8b9e05ca388c4f909351b7e360802d0dbd1bce1a38df510111b9e31384e68dbf088436382788db30a6c00b8c408d9701e438386c1005a2b3c11086c784ea0eac346c3430c911a2613c864904e91a161da865b038919fe24d8895018919de1d781c48c971c1c5c4464985b20e1406b461b847e1aec37745bd805216f22e3c1d703aa009400985c68bef07440e985e586d605fa2e3c23d00b5170e0eb81d10b79170600e81d303aa47ca2dec2bb01c1155600f812a8a87074c0ea812a8a531cdc39c838f0c6620d2290c53105ae1daa28cc42309f7472c4b644f78d8210fa278c737090b14dc3b5447780221aac2bc88ad243e156c2ae84770c9e05ca22ec5cd08b7195c07844578bfa12c20bdc3af0caa05ec0e041b5821a041c16a81b488731f4c61144318ba2201a207c5cd0aa910261a886e6880f2e4414443f589a634fa1f9c2310daa184410443e7860a0b9a1f2c6df25050f8e391876887bf1a9c0fd43d98d361a5c37543d18bfa15721bfc4e317890cd60358275075a09da18ac6270c5a1572127c0b101560b6c08542138aea04c4095834b23e1081637e91fe807f00fc65141f3807e2f720f8c03f17e507b601f8314836700fc61e4175807e17da0b9c03f066905c601f81b282df00fc69a4163807e1fda08ec03f246503c601f868c81af00fc1f340d18ed61d9416b80a7852209d2024c4b509da12ba020c0a3164500fe02083ed007e012404ec7070d3d025e203875280af1e44932899880a320b41fd404b8a1212ca020c041230a3692020d1850081010e32683a9246d010602084b50086238405383eb0096372c01f809d10d621a433f867700ae1e7c00d841902f215e46e7860b1c8a179c4404041a30a014402188e1014e0274436886b0d1219fc6df809709ca386c0208c9301a211145a183f881a3029c01f804910da21ac3748c5d01e2393204bc0a7023a393402188e1013a21b443586890cfe025c27487571925025e028809700a2008402180a707d6012c6e5803f10d619fc33b841902f215e46e7860b1c8a179c648409781a2008404b80d681a3008401f926880a3058c02180510d1219fc04e84e5003603420b1c04311c2029c01f804910da21ac4348c9319321c4c8c28deb02c61bac374811d044e11145c58e1a82c7))) (q (ReplayFast.packedGroup 6 0x370406e8db50df20b2c07b81d70316369c4388d290326373462d88270e3e25cc4bb9125111e457424b808909da074405c80a31aa62b041038da8835f30748ea419380a607440e9818301ba36d40eb81e91b821be416580f7003a08dc0d789f7144a064c51b423783d207440e9818300a6037416580f703aa299c5378a4d03270e7430b837303260d5c8f388b2835f089c0eb81d5006633f402d80070046009c55e8d531b6204f4264418b83a2074c0c1805307ae1a040d781d103a6060c029823703150de635187f90dd10cee35187f90dd508de0ec81e903a2074c0c180531b8203746da86f905960f5c34081d5104e210c38f8705104a25dc4bc8875234e08dc6d691331512079211bc7050cf20f8461d813304e609dc0388c1c83d307440e9818300a6370406e8db50df20b2c0eb868b0d0213a4272806b07d2006c054827b03d23734382882518b609e44258827188e0aac38f8dbd12e61d5c45b874e83d3074c34081d10306014c1eb81af9092062a06ec1d103a6060c02983d70d02165403c87070962037442481d103a6060c02988231b9903766e086f7096a192c13d8707159e0aac27683ed0cf21a2c06e8da90576145c360869f0d4636f43ab9225128e1c7206ec68b07c212d43838acf0c9601e41f68681079e080c15f8b1501ba06bc49b8942835f080c13d83ed03ae074c1eb83e11b4e0aa40b68add1b5a33f40d4cb05161903de02981d103a6060c07b81a9035e07a411b83ed0d020f5c4248dc10eae311c6de42378d020f5c0f48849035e06a407b81d103a6060c0298dc10d160b2c3ab8dbd046e311a165cdb51b82075c0e984b5186612e40578871187636b211bc63313a507a662d81a8835f02ec0d4c053034f07440e981831b99028e15581d703a213b405140f780a607440e981831b9a02ec0d480f700a607440e98183034e370437b81d103ae1a2c1f087691412212c0e9874d12f625c438c871b096a01fc13d80af1a5106a607b805303a2074c0c181a701761a2c1f0876909da075c0e88a09164e202c0d48ae70147039c05141a983a2075c5048b1f1096370415584ed03ae074c37b874f12f625c438c871b096a01fc246827b095602bc77841a7904e316a07bc1d103a61a2c1f080f70ed22a1a07bc1d103a6060c02980f70317316c6e640f783a2074c0c180531b821d5c6de89d107ae1a044218849188e02ee3828824814702ec6a94053814605ac02940a380a607440e980a302c229fa051c16700a730fc34583e10596075461f8a69046e313c2e5833f0b4a27640e98aa303ae28a40e88afb07ba071c1eb868107c20b3c29580530146210c42480f703520de41be818b18022e343f587a1006200cc5aa81e910f2097435d91a281ef27640ea8a6903ae28a40e88afb03a60ea40d581a7074a0e8c0b480f7177a306c6238031006619845aa41a9835214ac16785eb078e063443e811910de06940a541a9859e06a2029c2cf0b960cfc1c08053035306bc0d48ab680a70e04311852b059e172c19f85eb034e014a11bc5a5187e075453481d31546075c51481d115f61a1c1ee81c707ae1a04426823706760ccc19b8b55183630043b68c5f189a05a4295864d0c8e2124402840901461ecc62286230b92010a323c1d514d2074c55181d115f6071c3ba879d0f2e312c051861d0b8a23822d2cc3f0d160f8443282cb8ed2313211bcc3f18ce213416581d514d2074c55181d71452074457d868707ba071c1eb868107c20f1c91388fb10fa0464418866d0c8e31146288b550066169462587951092202405186c50dc2188c1648237189a0764295871301f22e3403d82a898a330fc633884d0596075c514876d18a214ac6264c6783a22bec0e983a9074605a462f8c1a909b074c61f8aa303a22bec1eb868106f20e04600884d014531460ea8a6903a62a8c0eb8a2903a22bec34381c7078e489c08c866d106231142048795189618742e285eb0352052a418c1190b9231423cac7750f2a028c31188308597075c51482cb059e2d543b68c4c98af1a1c0e8833b066e2b34575879d0811273634383dd03a227344e288510f6620143ba879518ad1f3633c83cf0f9a215a630c1d103a60e641cf8af118be05a2426c79710910b360e881d302b6317c0b481d7140e14ac1b98687038e0b346118a571646207c3ba8e591062270c426895498bf19e41e787cf10ad317633c83cf10aa316e382882298af20c45914c51806a053a61fc15f187d311e33c83cf10160a9c42b4c3f83a2074c542c16515092c8617687d91585250647f89410b452aee55d815b1641295e0ad8623164529460e881d303aa295c0ad8a508edb1a2c1f086e30ed930f633c868b00e201e428a4c3b83ae074c1eb83e1055201ac00d80aa986736d469484bd1b8130be3cc8808985b0cb41764c27876e252a60ec3bb057e1afc42b4c1385a20aa21adc35b05d5303e244853b0a6a1cea606c35905d526665f38998980f112c5994c03857608825fcc62b03412fd632d81c08feb1c1c3fa4bf3869a1e74404458385b604322bec57d0b0603c25f4c4d3096119fe27c82b10cfd2f9e220852f08851c36386879097bb1bf44124421a55a10825e9c4b10a5a12ca5e8c6fd106e208a180c30105d52f2e00a8412978b241446347bd88ca1ef25d5c36b197d2ea61b5864a974f004c89b4b9b857a) (q (ReplayFast.packedGroup 6 0x24b48d387910e2e0792323c1111ea1191637c86418972277231ac44b18d518ce0ea81d302591886226822d00a1136626c80f08c3b1cfc259461b9ed2185e0878f528c2b47c42ee85d30875183e09491f5026118360888f4a8bef0c9417445cb82223d720d3c76f034d172637b8b6a8b871bec33f41c98dee338a021c1c90085025637b80948b7b1be459641ed804a07b2163c6ad058d073e0e78a388b671ac4346426184da09822d2c0791141160e36f879e8a571dc464b45258ede1e3227fc76f15e507ce00f81f2898f134c5b8448f80da2afa0dac58303691236365879e846f1c0411b43798d6e0de219dc6b70675115e3118aac887300a460142598dfe2fa2091c6af003e048a12bc25907b6095a207c017131d1026327840e87c70b441f144078e06115a1ffc6a710590f1e03885c2878701c42de43c18d4e186a02cc36b00b10ef61f78634874b1c1c2d940938762024a1d1c3b517e90e7e2eb8bf2873701cc58a43998d821fda1bfc6b914f1070e1de81c286fb1b0430a43738b8e26aa1abc0750bed0cfe2e88438859f1aac1bf42cd8e0e2b3a165c6b31a1d0b2631b83c2813b0fb404e42c78e020a5c0fd82010006004c13a866105d10a2622a83fa850f14cc08441e98c5e210a0d7c3eb2511064e4ff82e8831b13f415888b482d30d645cd415b8c32131a0a7c60f0ce218320a6c5a10849046615891870dee1d4c07cc9e511a903d6314883481ab1a6434984cb082a14bc2574093902e194c42a40539092081441a4041832601040b5804103260584029408da41e22aa029c193008207440e9816714fd01060e980411546064c0e88a848083064c029870903a20d5c528815b01aa03d404983c118c207a42e5808d0082295c16489bf13b603e4087814c81f3064c1ab815b03a2075c5038a5101aa03d404983c100a61c240468a5700820b244e18831160627044eb839b15ca0e64578803100662b3433086c50dca22fc165408d83260d5c528815b01aa03d404981d103a60e7c0b4839b15ca0e6457881d7140e0dcc029870902320b2c07c808d0e5e07444ea8679079e215442b87d7234503e6295807d051223a45c8887d130e03e43ad803100661b143308acc823307444ea86790d160f841e787250ed621544ae885681eb075c0e8819306ae056c503805303a6219443082cb16461c9c3948b0b015e01fc67040d583ae07440c9835702b6281c029867903a60f3c16382cf011a0b2c391872901aa208c42a40d583ae07440c9835702b6281c16782cb00a6074c163808d0e562c2c03f8729103e1bc46a5409383a2064c1ab815b06e629440e381d30126199433385bf0b8a172c2e48b1d163607a458187cd18ae05a42af89cc812707440c9835702b62944029870903a6024c199833f066e2bc40f48aeb18be05a406a804114ae207c16489c31372271c07a8645163a1f4c14382cd059503d60eb81d103260d5c0ad8a07038e2554295885105961ecc14340d580a60f5c340879717ba20d2049c1d703a2064c1ab815b140e0dcc52880530e121a1c0e381d30d1623e491383c7126604644188b0306fa03d40c685eb14ae188430e8093029e2c6c393803107fe0b2c24486c501a906360c9835702b607445818663016a07440c9835702b627540eb8a0700a61c2433c81d30d160f3c27f8b130a2a145c24586ff085210ac58e864502d2215441181af161601fc26340f5838e0d5c1b9922706fa157c4e288f92542075c0e8819302b6281c029870903a6063407a866300fa01fc04680930e6620cc020437d83ae07440c9835702b6281c1b980530e12074c292852b01260b2c395808d00fa101a0c6c8f90bd64a840c680f486af064c0e8815915f50356167852b01a90b2e0e881d31572056c58f428783261a1c1ee880714a2075c0ea86e30dc2018c1438d1f006600e4517428783a2074c546815b159907a60c981e9189d01060c981d103a6010211bc29704e507a60e881d31575064e02981d103a6060c0c986f11a51077e03684b0834f1fa40ef41938326014c0d386fd104a30b433c83cf10ad06e623f805c835f1bf4396869e8327014c0d386fd032601e432584b10e66317440f419383a2074c0c18db5035e014c0d386fd0d160f840c984b5097636b435581b903d21dac39c41e983a2074c0c18da900a6069c37e81af037236f41ee81d707c209ec14b8da704aa08bc0f0917712b61244546807f141d06e625d8dad1b5207a413d801f096a0b0467e86ab082a11142318db10372369c5a988c722ee44b4247895a83d30f841e7827704e601c415f41b9852e07f43728738832707440e981831b6a06bc37d8c2903ae07442768192835f07440e9818300a6069c5e88dc50dfa0f741eb83e1079e1dbc3b888251b922c8464e419389f213cc6a98db100e223020c5c5af158503de37f806d09b612c206ec5770ab9028e43a856707f9014e05180f703d207440e9818300a6037416581d704f602bc694818b00fa2aac3208a9f1b820a1c6e681b90e0a02e413b8c3d1551062e0e881d30306014c6e081e903ae09ec0578d29050e037416580f70cf21a2c5128a370c8206e47e880f703a2074c0c1805301ba0b2c0f481d7146e19044e78a251b8209ec0578d29050a369c143867907ae1a041f08dcd03721c144128c5b016a19a40d78848814707440e9818300a6) (ReplayFast.packedGroup 6 0x544a84b1b80ee2c6a542c0771509314603a8c508d1b1ae43464c938556030a648c3ed005629d2647c19902fd32361f6927a8b070fac8aa404d809a28ba1e3c02d078e01c42c14c8b937a0a22643c4eb095921b622a823310d932161178daa990711bc37741ef83f607bc0fe46c780520f1c3634c818a76173c2404b85970a1a8c35d880b0d422e1635d837f0d1a11bc1248657170a1bba455c6bb049222aa1b4c7050d760da263dd1f10cf60682623c011226d26a603882768d8f01c43634005800a00244d4461d80e61424015861c987b30f489691250846311c1034369878e0aec02a843904ea0da4123864894df112c53391cb10ea29ba58dc70316352a163818a8498f3112c11781b098ef1f9c3774c678b9a1f8a630c53718c131963778c6185c21da262ec6fb1f2926a635d89a898b71fe43d34a67919a23645334c57a37a299a61fc701187d3146380829906be09da627c5e70935313632c88448be71bfc2f94c4b8a7a1222623c22719ad3116030805d05be095261fc29b09b61ce261ec7550ea111b6236843c987720dc3d74c33a37a461a616c23f03f930763808df498371bec87d4c058df641a22f9c5010a0e03c426b85f3096129a61778a690f59300e25d8ee098031bec7fe4bf59a6e1eb25f9d0850ee641ca5f4d0070ee64062475c8eb03c12f7649b91e504f60aac5514bbd850a3cda5d8c65910a92c1e37c890f125e2c1a400c46b10021ba230ec43f0c3a110a3dcc7b90fb927261778a788b8f068409643138fce2722149c293062508f62e3823c972f1fe43d6461d8736142430e89fc833b06741274b91852a0802491c92311dd21a63fc87dc8f631c1413c423d90d22fec11e87b1044607fc16883b313fe035a4d4cc65047e07fc4d481fc971b27fc01f4b838762215a2c1c2bb0b052dc63d787a7069a10c22acc75b0ab107b63d88bfb05a207b25b5c4b50fe92d5637c914a921b1314142890c965b0ac40624b2793721f8a591cf330d523cc207cc6f701f12c8625c86f9163d143613d807d04ea0aac05f45058a1a14140784b1f90ea45744b0c96107f12c7637d84f922c52c6e30184b0864f0acc1934a67845e299a193c2b9064d2c563d0881c962713e428f480b90161a32587c4b3161e12ba3dcc7e3076e1ee2587c49d09ee1cfc1cc4b03868e2022499c3af038115ae27a856b10c503e63ab80f88cdf24cc3374afb96061a9c57d4b03a04a1a8c8144afb8d6241da578caf10d521a8480549d78896275a578caf120112bce7dc86a11f752bc6351901095d73fd43508ff695cf418c350906095cb223c4664adda0ca1a8c8304acf8d621abc80e4acd9df21abc7764ac18d5e1aa478b4abf9f7a1a8c7dc4abd850a499255dc65f03812ae655c86a10d4641f255cd0770d5241d2556d0290d66412a551c22f161e383a54fc39104ed0be602d82f900c12a3635886a91e012a2676b86ab1dc12a1e26287ec950b180c2594a37889a28da53cc82711f129be21180490fd929a63f386d494cf07843868e0e94af08941a1822094a303ec054424d849a0c340fc4a3985de078a363c6950d260aec10b84390d8e015251bcd650f6d28be110822506860972514c6f7214519961198664944b1134211490d8d22257c4ad8875123245dc48683f891d723ac38e4715936a1c541fc466b8cd62422507c44d154903e63a880f91c1d2436486871c94130cb43f14a078b32109a1dcc3b9038127662259177228a24040f087ed0e2b1c5436949d78b3210924eac0d7245e1a1c2da49d38ca23462405c02d06fe09246b58223067e202a4e8c4450b160df24e7c22f045a39d24e6c1990255271e007802700d633324e2c6971461040e081851493871a541b082ed076609e24e0c359071609da4dfc4b3095e193c313860893730d3440449ab8df62d424c7c34b130f174c8f8497b8a2e12ba4bcc455046601424b8c1d303ae02a24aec32d043d251e1c583830c95086610c82ec926f0db413b48fb87b60afa47cc1e50e3e23ae48c88c891d3043c7ae4525876600fa0cfc8270a4902b608180ac8163067c05848e190ae206a461c6830b7123061d580d689b3133c26c479f87561e7a45fc693117d1e7e1d6879e916b204c45a48bf8b4e288c2ad48b5871220d2459c23301e5228637b84b91761116e2598bd308b50c9e06b8327114122ae012822291430914111487d89e62a92437c44b0b424aba430c3b90389214637b8690909b07540e98128901710a4405884c82170b54085484d88522eb416148318a5a10fa416c5a708d60df240fc3bb10a9202e16b82c28fef2b0c32b85168fd71bec34846cda2ee451448181e307f61b343c747cd86a220223cec32d05d11e5e7b0810f1e951e5647587e28f2311341fd478d97063e323b6cb971ee918363068f7c8eb7189431684b0892712e42494753845e0c7c1048c79143518ce2b086328cff19fc7cd474f8bea16e222ec45d09611ca60878f4e8e4f112c212472587f64aac6364723889a4aba389c36d05d51c3613d88c28e1704447ad46f38c9e16e2371c5fd080e117622e84b28dc31bcc36fc5d70ab51b2e31280f08d1b009c23784408cff04447ac466986d60baa333c5af0ab519960f187870da9198e4de83fa8c9b1be460240578c9a015c1fe890f1216469c496870d03c9015e387870b00ad193648f88a513ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c22a8dab119a0c6444782ed05d2097c07383f7061629d21fbcd4113f2359a0d4c3f10d161a044a1826502ba127403283d707c20aa439884b5118a029605283571b4d029641083d707c20aa438383ed06ae34a413d81d703a20bd405280e71aa627e4445888d110a23244368b531b7a1aec6d440a584f60f3c12f82ed0436361c0d440a38cf20f3c1b691a3103a215c176406584ca057424e870700f20fb41f8868b0d02250c13d84b5014a0034032802d07ee028c67e8cf9077a123e0888d0c814701e41f6800d005a074c0ea848f0ace028c466456796a60d5c6d4448f8e0e369c6bd8435877a04446ee43f7993a074c0ea810f1afe2bdc426812b05de1584532406580f209ec0eb81d103a601941e1848f04be05fc0d488c5086a0fdc64e41a99b5233f40d48da680cb159c032482186ae33f22b3c07907da0034101802e87ef0fdc0e981d5045a159c532406580ca33e41ab8219821e33f2032c35700ca36c46a98b050f6e241c27e882080cb1a2c1f88687090201e41f6800d04f610d410c8cc100ca043c6a74cc1821e361210cc25f043132760878d7a886b37c43db890f234e37440f283f785de2132132c3f10d161a0466084e482bb010413283f10d161a044a1827b02ba029425a81d103a606041f6800d07ee16540208cf5086a0db45618dcd021e2d760898d8a9593043c6d443f78b2a13b402081d703a20e6c1e18ac907ee28dc6f843f787ee28dc6ec43f7961a11341b68e2a82bb07440e9804104ca0604133825f07e21a2c340894304f612d40eb83d707c20aa439887330e560fdc1cd83c302ba2b2667e88c5821e33e20aec3e107ba094c34583f10d0e12041e7815d0dda29d419d832f086f0c2c174415d87c20f74129868b07e21a1c24081d103a6280c21b841f17162b245458b5d02ba369a21bcddf161a37e220fc233046237421fbc3f70b2a0fb434f86790d1610dc28b43f78b2a074425a867903ae1a2c0708c8d013a107c68883f6883f01040e881d303020fb48ce830b0aba32721fbc6871a2e0f7440383f10d16122427681d30d02075409687a90ac21624561858b0866280c2f288c507ee241c484912d111a107c4fc8d5e9a2f19e434586b90a2d32761f884b50d0e0f740e9868107c207542c4812d05de0b94911821d07ba0f5c1f083cf1a2e32740878d8a9a2f04446bd8d7f15ee36642b18a649a231af428b48578fae215a53ac68707ba1a2c53a4cf58cf21a2c28b48c58d0e0f7440481d703a233d46888d1b1a2e1fa44624d8792962dde35e869e94fb043c6de4a758d721adc2408b76942b0fb453a4a0394fa34442268e2080cb13f42268064817b285405e8a0280cb075c0e880649b03143c0714d798df645222bfc57f0b0a03c253ac02314e90bee17d82e88b6f195c2db4d758b0e1abc3d64cdd88964aba1d7c3af19b9291e1968a470f39257635f895c9adf2b0c2ae85cd0cae16e26b6c6bf065a35a25ddc64f0ab91dfe3bf88490bde2eea075c07301d510c640384310dbd35a611182d30449359637e8c38856f090415b8d6a9abb1dfc4be857310852f3642b84a51799356e1a582e88bb3174c2ec855a9ab3447c67589b98ba226e26abc2df021935467bd84f31ef135362e6862f01e1352e1c788349a93434c86e85e720b9351635681fc9a870e2c1754d3985a6016a69ac6930d321cd2699c3ab065d34c650b82be877f008c1df4d2f85aa09d2696cb9b02d20c0c1754ccd8a7e3332663c309198d3486360823c83070b94561855d024a060c0c2806f0d09261e1a289869a3f152c45140b180da25c407884d9016123061a088c08a4b0d0449b852523c92f4641b86fd17a2207432986250c0d270634a806b1382303268ec3251a2b0bf41744d138ac204ba687c6a30af615742ad8b970c9e2a9c2dc4d0b825204bc31881a09a0f1ae434f4d058c4a194c0784d01845a471a082c10504a211ec0314cff865207023b2c5310a1e0f1c360870108721da4121876499f71c1c03c8361057209e24d3c021134d32c63ad8cb091e31c044784cf78c4e12743054cf380f21c1c13a4ced85f617da670c6270c15053e670814e83df0acc0f74ceb865a1afc3f2494b85da252c1754a9f80ea2a7c0bf4ce3913a1822670c6090c4e1fd266fc17f19bb0ed417641ef847207ba55dc0e1157603923acc2a90e0209e231bc63703410b26164863710b206821efc21f043a1a643ac41ef851a0f7c34c869503dd33661b5807504e13336171810887bf0a3415983de9997000418482e9198f16cc1754cc38ab60004357873e997b0ecc16b80d687c708fc35d83ff07c6087a067c0ab0a66033c1274cbb8e721cd41c9862f1069117634c845c9963173422d4cad87fa0a1493e4cab8c4a173432780f08e7f1cfc90f4aa7954e1eb2653c4bb09311cfe20c873f0ab9328e3298ac2993f195c28a4867a43e10542e6886698d3119c63486e8993719540c24c99850a0792386c22d16a61c341034a39845a28e242fc06d00ee3ba206dc0db030d02de22680b6864f1afc19345f380ee17ca0f6c6b103d9010e42f804286d301c41b4480b8d82202a64bc48b180908f6012823c90031ae44004aad959e2ab2371c7030dc51f163b787c4800b1a9c0024adb8d462b6a62dc6a318b50a4e00e8292992b0fbc8d1424d803a093249bc705126d131e37f84c692a3) (q (ReplayFast.packedGroup 6 0x16fc0a488a913b60dd447f81b70bc60ea41ce8ab3156a2a8440b860482ab362c0898d768173362401b856101da33e400880b500f60bbc33c81d703a2074c345868103aa360c27384bb015e0574532807d044e2a0402d80b9004e144455440af8b8235ea01cc4950bc22bb201bc037003a213201bc219085602bc6c181fd1a4a13146ca86ff096a107c6a787750d0e0f740eb81d307ae1a041f083cf03aa35ec0968589007221340018011080e33e441a80ed0e7a1a84664825d181e00dc5864039843210ac05784b51b0607f469284c51b2a1bfc34386810eea07540e98d7b025a16240e68d77097e130c20f8d4f0c6633940eb81c704f60e943fa84ed0aae21340088cf901da00e40d6815913e6279c4fd82f10b7e20bc0aa403981da075c0e881d5018227a44499177228a078401c83fa815f12d46c181d703a6362425d84b91a4a365414d80ae8857107c2158d4f0c6608646c181d703a21a2c34081fd1a4a139c42683fd0022242467c888d01da021c21aca0502b20d5c6bb442b883e353c31982191b061dd434381d30d02075409681fd0b12349442683fd00060044483890919f246dc44680ed13f2021c13d870704ea14341558159018635dc27683bc883f18cc10c841f1b06075c0e8884d0006000400880e319f213b421584bb1b120e6c5078d8488570ff44838909225a24ac5128d850736083c6c4441f83fa34921b8c0ab00ca25c2019c0710065086600f884c83fb005c42641b98222043c6dc4053852e351201bc3dd07ae0f841e78cf9199211546c1403387ba075c0e883e103aa0f0c0198023167e00dc02981fd08562d2a029c05307de00cc00881b883fb00cc0eb802303a20f0c1ee803707c22c6412a81fd174d014e02983eb073606e41b68856837344dc0194053806e00cc01181d703a20f0c34383dd0d160f840ea8b1903fa09548d180130d6606e201bc0330e0a008c01b81fd0022075c1b8403787d61ae41cd8052806700cc1f5839b006e1ae4029c7050d161a0459491a3040a139435381d703a60f5c1f0893715fa0aa201bc03703ae07441e18d7f06ae2b2201bc1d703a20f0c10c80330056038401b870507ba0f5c1f083cf00a633245ee8d7a80a7107c029835714f9014e155820711a245dc0e881d3126e09ec12f89b502fe06a201bc3eb235d00d637c894e806708640eb81d107861c141ee81d307ae1a2c1f083cf086a344468b80331afe014c12d8cc908a208c43b58a0b15162d7c3ab8d95006a35ec43882971a4a01f4597403587c20f3c1ee83d70066014c66481d70e0a07441e18bdd1afd00ce0fe8d11086a08640eb81d107861c141ee83e10066113401b8b6d1bda25a41298dd5045a00d20fec3ed0012340a01ac44d0e0a2db41ee83d707c20f3c0fe89d51c1a166401a41fd8e0a2db422681d103a601140fbc10f1b5900de10c84350066114468881d703a20f0c343867907ba074c1f0825b0e5600dc0fb85b5008a29f20fbc0350b3218ec598403583ae0754506803514b900de39583e907ba0f8412d87051a2e1a1c33c81d703a61a2c34080370072107c43888dd0596008435981fd23460a5c27481f70b6a155c3ea8a0283ef075c0ea89ed0b321e0c59840338e0a344468b821903ae07441e183dd07ae1a041f0805304b61f6c410836d126e01042478033145a107c0fa829716c6212440e87d70d3e07dc1754a2d83a2075452d403383ae07545168a6b00662d6a3edc7050d0e19e41eb86810b6a0fbc68687db0fb20db449b87132346207439787a11091014e6868d110d6e1c1468b81d703a20f0c1ee83d70d161a041f0836d0082123c4b482a7040a094c0298769103a317c1614d178d0e1a2c2438b6d090134460eb81d107860f741e7832f1a1b0db41764cc19aee16846e4448f87da0fbc0518cc0886b36141ab8434843333e40e881d3091e011410c4d038cf2075c0e8868b1b01123e2478cf899eb1be460d4cc18cf21a041f683ef0c0d327611681e2985b00546464b8b8df6313a20fcb8b083e37e260fc9171342286a5c5c22d0462377a5c4c03913d1128e1f684a316852c361198a0a96031a9c616426b8e0a09ac61c4aed83a2074c03a818094eb074c0ea85790aa9298e269828a940715dc5c4440d881a15724a1c6bb1651231611682069117118c42d4857800619e40e881d30d0201040bf8606904307440ea873114c629540a28a6a8e631cc460f813d15d91cc609f813b16011cae3958a031c0d087e11f86bb043d1cae5018e1108a2340a2b3c36f0c02010221ac10f1b610f9637e8d6086e3075402e83e500b509966d6810f1b05028e33c81d103a61a040c0817f06e21812032c26500f20fc43458681128609ec25a81d103a60194051818107ef06a4008815c835332746d3415d83a607540d440a384f612d40e981d5014605740d4c84d02560bbc2b0929482bb004403240a589fa109a051c3f10d161a044a18265093a35ec051810f1b4d028e383843480cb099438383ed07e21a2c340894304f612d41eb83e102ba127403282a90e621ccc39580a50352028c64e81d703a20f0c17a81af0d76280c5c583f90466242444683f681470f5c1f0870707da0f741e78567014637a22b3c3e107ba094c05283d705521c1c1f688210ace0bd2410c1570cf21a0405186088acf17f470183f104f6075c0e88b0d045a) (ReplayFast.packedGroup 6 0xc9e019852485e300cc68242c5806632aa14fc033118100160198004853b00cc2f941ed806607b2140c033161d09f6019832684cb00cc282426180661b8a10cc03309b107f6019857c82d300cc0b441f780660a720f9c033053d07c60198a3a83cf00cc5cd41d7806616ca0eac0331465074e019826083a300cc23b41c780661a220dcc0330b4906de0198648836700cc47b41ad8066123201fc033007d06ae01981f2835300cc0f84175806606ca0b9c03302e905c6019817282df00cc0b84163806605ba0aec03302c503c601980f081af00cc06b41558ac64522051c0330c4a1a4c0788d050ca21f94051843b068e1b6c617414980661a4c221865117ce156c45f86ca824f1b044d1896d0fd2049c3a08cdb0d9e089c22282c506fa04d618c858b1435049e3f4802d0d82268c4b687c50f8e162c18c8441058a11140f340bf899602fc077c003095d02fe22f84cb095e10540038c5481731a3c45c40b58212148c69740b195ca27e2057c3e90d5e272a055c6b923b1028e35e87dc810f1acc50c40858b5e32ba019c3570065020e35584d307ea000c20a4081802a285201bc695176e15dc2ae8819101e00dc1764065800e0172022c8e5140d010626986ff0e6900ce0228a75006500de3e987a680670d5c01b810f010200cc03284db00820e6c05a84b51aa634a42e081a9010636f404283f9120e22144368cfd004e0044646408583ae07542228455168a33f2041c08100ca1bfc01984db00820fb435c8b4280cb020401980b500ca1a1c33c868b0d02020c2754041806e043c05a8033096a00dc34381d10d161a040ea8db1008213ac0428dbd08fe1fb42258907225a10940a0813914a902160408079010200cc26d86ff010a0f840ea84b3010e2cfc05180250492004417c40a3816a020401986ff00ca0f841e78912810f02d46d8808100662c140438cc10d6e128a043c0b5006612d454d8424810b0204019868b0d021284043808509d5021e01980b500ca01ec2f28970810b00cc040849d093e00dc1f686a1032235bc0dc4083802e02c2040c6810d1600cc2738041808202d203ec57b06161eba019c037006607dc0428033006e159c0574033810a00cc58d83a50bfa01160dc80368067021c01980b9010a07440e98044806702140e881d30066011603a8045014500ce0428033010e00dc6da8d53097602ac07685c119fa0fdc13d8081026a074c0ea8a4d03ae0754530807d13d502060eb81d103a60204540807d140902060eb81d103a6020c04089ee817334a4020c06b008102161ab8084816b0d5c13240af82223832055c03703ae07440ea8a05026a27aa044c2ef251e249a043c10f006d021601b810f1b9901fe0088a1680a315848a44037806e36640e981d506ae35dc0898d8b061615ec0964041802e075c0e9837080730c2c389403783ae074c01b8d25002e01ac055897100ca010201bc0af0072353c1ab8d770226362c53a805100e600e46a7803705de01ec1ab8d770226362c53a8051073601fc04284071b4502162768d851b060fbc3458681096a13ac37f849d1ac635bc6c886a1032101fe0eb81d1167e039c0718cf9055600a46808d7e80a3360c6bb807b0cf207440e9868b0d02362427384bb00fe2a040b08051161501fe6c484bb1aee19e40e9868102b2059c55580518066182a01cc0390083360c53a80ee8073014402084ed007201fc1ab87070fea01e46bb84b500ca09d41fe82ab120e24248db888d017e0564043407f87e201ec0eb81d103a61a2c3408d8909ce12ec21a89f680a3074c0ea856100a2362c2b185551b0501462b0804109da00e401b81d703a2074c0ea8a750256360c001801d002215946bd8cf906ae35dc028807f13ee0564502407f897613146c48d3f1b2901466c1807b05de33940eb81c703a61a2c34081d5096a019427384eb010a1bfc13e82810c9609d417282ab00a2224c05f81ab02b2279c4fa8333156d01460eb81d103aa22248bb9145010e078c1fc8159171101062e08357008200e46bd803705de0794466888f011201446bb80b91b0612ec6c4807900fe02d2020c03700a2049c6bd82ef0cf21a0413d82851b2a02d4003800b00f236240a481e3119a45746d1836d0082178430384950af212ec6c141499af6075c0ea822700b633e457b82331afe364435d80c18d420bd205ac9371b45014601c803705de01442a180030002004403f83571aee35ec17781131b16156c04282851b2a1c0413a827705560b94061889322ee078c1138af7153a35fa042c1d703a2074c500815913e101fe6bd827b03ca0d5c46388cd1aee46dc44780c102b20212028c1d303aa0074095403983a607540768cf9002204ac01c80370ac203b467c801105de075c0ea8951004e360c02d805d044e111402880ae807300e40768cf9002202d403f827b07da0f841e780790e0e34c413a407f807200dc2b080ed19f2004405a82ef0cf2075c34581d501de15e46c1807f096a13146ca86ff0b8235ec0f288cd10ea0fec222805d000e25ea077c35702a902e62bc8b5c80ff33e4008815d015d00e601b80ed19f203bc05a82ef0cf20f740eb83d70d160f841e781d51b1202e44a885791b0a14444ea84f502aa055c0a4807d00fe00e449391770b8207946bd41499b163624672867903a2071c0e9868103aa2a0c5278ab10b26))) (q (ReplayFast.packedGroup 6 0x35a2d9c4fd0b652aae409897c955319d434185b4904320844944a9f899603c254ec6a9187529365268cbe953708bc47f4a8b8bae0e7c69b82e88fc30bb404987e084a71fe434a869906f21bbc1708252950f0ba4531ca6305d92a061cd84e494fb01dc2fa86750ce20ef425686ff09d529d62fa86750ce21b6c56186ff0cae321a05fc501017d1b8635086970d2a1a4c19f86e094d71f8c3ef83b11761298e6b4822513fe1702530c6a509c929761818ae890d31a9c00e886894b7155c0bb812c94b32b0c2ae8a558b5615c40784a538ede388c27f4a4f803e1acc526c307147721a417445239026148a519c32d24ad28c65e6881a945b1a4c3d64a198a5e14f4071498990a213f44c44a178f3a0cb417680931ab12236225888d0e4d197e28184ae8b6f11042db843e81bf197c06f886091c71a944714a158a6e0f5a206c6af0aee1044206921e941f17fc36d4a0d804600449234a0ba34213540368695095d28262fc85e2940f1cac2574a05804e1ef43e8843e81a714cc06945898c621622501c307197e0034174869710d1280617d830705d60ba430781ef023927ee185879c87bf090c1ef486b8c9e182a423c6f910d508e6197823901ad096e1e6832904b50eee88682118ee644620fac1f507761a4c1088cd4877707d41dd82fb13ee21545d888470ce60cb450483ff18c620224fbc36d197d129608781131fc1083608781131fd107d61dd82fb05a2035c1c9825f007e07d4173832d041a1294423885d0d2a208a17dc32305f522ee37d88bb0e21024612480908e231bec388404b80e6012a251c2fd094527d668e80250f3a1afc1968d6d05da170411249f3800227c635e85af13df2b0c2ad89ed88862f9c3288625144603c21c3c38702ee18da4f5c333027e052a053c701014d0a7e1c1829e901b20343ee488b8ca214b4078462d8bb62012238c6a5002a1a345a7858d06fe1734316865708e203c2259c4630d721a942d784410876000444584b3158500163538005240127a61f58d0693cf01b41304869875608040ff8343036d1a1e2eb8c66818f1adc43440918d7635ac01283e908f20054160805f0a72285c06380910d0d278e1b6891d85d62474176496590b230fc2908d7c91c72cd45ab84630fa3195c4b246d78aba156c2f685a901e1042e1a387d102150d4e35787ad0f5e0fa400f8123025e0bac0988353071218dc2ee923a82171b5c47140d381a6042a4eac76f0fd2363a4e9c4f90df612ec24b491d86820b34325891d007d26be1728c38933b39f44bdc4510fd525c62798d6292d312ec4c647db8df21f6a4b2c01f082a487c29683ce8a7f14fc29c873a929f253c2258c6e929f2bfc82a4937898a277249ac07904c1244e2fe91dc91ff4a2c0f148f9805a3eca47bc4c5050a23e246ec4bb0df63022467cac30ab617842b08b54918312e46014677830219dc0c248b9911e1a42458c4f511a522a614d840e914f115411981e311272f1436a488fa39621d4212888d8b1632dc1fd40518ab6178402848719a560172435c4b912c91fae2798b370fd5216e262885a90cf1bdc885485b850a2cf242bc455046633a2024d1cb10ea108c02483f8909b29141f988d90f0e2672395c0010e55212637d8ff2873717fc1cd8ac2906b0acc06b482f8be22faa410d12d168d199e2bc86668293052456148198af22fb23edc285113d1f562d78fe68f3f112c45887ec871b0e34095439b8d2a17fc03b839a8e7f112c4588a868e6b115411989d912221092395c199019d1b961588aa28b8f027c2e345118d2a0b9458a43398ca2000419c84130a5e1444371c55b0bda05ba36dcac307370e6c2ae46cb85d62e4c01f46c980ea495c19386688d170b544d7427d804a09f2344c365104a0edc176468785aa0422340c4ab095a1a54001841886a31a94445919116d200041a88b2b166919e620c89e3082119261d580d68c7f0eac0db46338712035a303c68f099100ce0198c628c0315ec2ad45e585c217922f9c47510b51796372886a8bbf0d4c2ef91f08bbb011c2ee41458c5a14d4078413d8bbe0d4c402413b8bca04ec52e814514b104ee09d813d169917965658a53027e2b1a2f1c5ad158517061c183ad01ad16ce25d8d628b4b1bec14284bd0eae23aa2c9c323244115fe4c7812a8afb00040f183fb05de344a2b3c3f50d5609640b18a628acb15b407845558d3a28c2216c42d0a5e121a2a1c77311ca31b21b8c57706e1149629780f08a47155c3d7450d822639e2282c5d5178d13a646781e4867b0cf436481ca89cb007c2bc83f689b3180492b818312b1130e03a887f0cd20dac46d82fd04ee0ecc01f444f8ca2113a25fc6c107322f9c32880f0834b06948f544b38ca218942b6826501e2058c5a444a386d60b3401f8ba88943195432d8ac286bf0d7c54f4495851e0acc13842458482091406b44718a5a11c420a44918ab6274c561448f8aee0fda246c3ef040911fe237802700bd075e00e81d688ef0f4c1a48d0a88bb1dc44318911122e44b48a2893511460ff424888a687ef0fdc2ad445ba376081a21ac2ed05d21e7c1c180d6885708c4079441f8c7e156a019c033198d101e0198cca87ef00cc39f43e1806634b21eec03317190f5e0198866879f00cc2bf43a9806635321cec03319790e6e0198cb086eb00cc22d43718066330a1abc03308b9) (q (ReplayFast.packedGroup 6 0x151665587490a8a21964328d059e261aac798486582222a222a2c51311a224048bb88d910ea46f41178147089631e40f183fb0da61b5443287871a8e3ccc0ad85451149340e03c86da99fb1a543bf881a8e931d24655ccab16451eae3d5891a99571a8476f84310d4232aa5c3c1111dbd1d2618c874905da0db47874749863208bc5c38cfd0e92231c6d781e299fb0bb466fc36d1e491d268928207120a44b422584230e921b4a5c3ca89170e10c43558cde970f2a24337c10f08623bb22c4ce6b0d56398a28ec6930b1110d6425843482b7243c48d844b084610943f68b8707f6190c28e815b0c3216ec3374cf99df2043c7714cf7828e3cea2c4c12f0252288c2c44ce5800e323a23ec3191b5501862ec847d00c12c8e7708a8d821e10c477b41478d523b8435481470af62a320a3c7751646330c0a382ef0d520d1c5464b238d522c8c78f80270d2e33dc008830b02620bac91d8ce499ef15ec3548a8d1dc133260a985b6985f158495743478aba1aa435182eb15560d1a591c77519922c8c20d8c2e99eb08bc3d58a3d19d3246c4464ce59dee043c7704cdf821e3bda66ac22f063e23fa665c2ff17d933263548cc782223b820a3c6a90eea3b8435486cb158211540a38a8d82223cc20a3ca8d16b6231c4428233007a051c04f4ac195823cec3558f18998739ac3548e6c93171be489984b913151dfe3bf838f15d10d4e185835292b3000c1b789590c0604840c24cc186060d6a65ec07704c132c62c585e10ad532be176818305d532ae0878ef4991f16bc0a44833852209ca3c7cf2f0d423cc21bdc78f0f160dec4194af1919a23643864ab9801e31523d5d1bd234e2792365c4311572043c57844318d2a01d44e186ca868f156c17487ab068e1f4c2184c2f8d621aa4351830b011e1804617809f05d20bac32785d9155616e43e987aa990f243c3264c6f8036137c209419f85de067c4d74c6d8d262a1a09ac693005a064c09a81488c670eb43194c5981423162633c04f0a7a0432632c34306920ba2426c2ef13762132123c6950d32091c3fe87e30cb21bbc2dac5cf0b693186262828501622d925d8c3cd1761317e1a28d5a8e571cac0bc4c5780d2323a62ac3ed256930fe58a82e8987709cc0ae82ea985f15e42bd86b4981f0d8468e80d6981b1a5461a4bd98d262d7a21ac7e90ede2f620c9c02d1ad2064c21a4c038d8228123e8c02d0d8210fc3e8844097ef13f42f44bed95d20ba45eec32301ad2f4627985e889632f4c25884d701e12f1e3ad85d5178b142c078425184a2035a5d8c2df15752b2e1428aca8bcf179c58e480b8d421a8c40545c989da0aac2e44ba7856217225cdd1a718ad24fe49f88548dd31bbc63086e88aff15fc0984b978bda03c25c6c6c70d2e004403f8025049222ac3a3806b07660acc17c815101ae2e261818c0c92c712e489983f90ac211144b145d78f521ebc2eb8d3697071fa45fb8a1a96270ac45894b638d7a2d7e0168b5d8f3a298e1968a62947708b447f42358c4e08d430544bf8c4a288c25f420194760baa074c01d0d4e0c1c65f80e905d218fc10043118622120a5adc23303c51e6e3cd89b888bb158c22e41278d1e049a553cbd1153916062c08aa696a71bec8a843b988960ee25a6c6f922c102362e2808c84730d0c11c472b80d21caa45dc4f911750e061968d58819f001c067418987020622501c01d140528162328a048dc31aa4370425b8796096a1a9c58706a5124e37c8492897f00b425f4b4b86c6337a58ac34916291fee00b87fa93d716fc4f542118ee2084224ac06b09290c5e0098d2083af0c5c0eb40418d5601025a4c48b19e92d161858d749687194467b430186b20c021b4c02906d108f6009823c967f1a8c5cb463f868618fa555c3891555222e313888a828b17540a248b58c5222d23a3c6bb0e8d2cf63fc86a30f4e0e3c5cb46598fc619643ef4af58566029a165c3e915e9014e01080530595238634488e0858b2aa416246238e0e2b1222bc28516a50b5616a8335057d042663286e880bb042402e41f18a621452084c0f10ba6042408382df03e1062622b862303112cc60b98ac2965f19645c14b1b9046194c40e4b19875a00fa58ac2d924392c3e313864f01e12a761858a9c92c7316c4b18378961b1af42d7843a961729642fc80f0960b1e7419686bf14c52bfe1748ac30ab61f843f286b7073d2bf632785b90cf6182a57bcd0d064f0c9c38946cb80ea0dac46d86cb04ed15fe2bf855a85ff0bfc18280d694b7003c2c1409f86160bac300857b011e04b404f8a5b0c56348a576c7030bfa12aa572c6ab09a60fd42638ac88ab31af403c87070b5e1e0c3dc85070bda1562283c5070a0203c42eb86d6959712f40e44ac9915a2e8429783ce958f13e47a54ab781ae07dc125c24b03f117de17f85f6956b0fbc7eb869d0226130c7d74ab386d624722f9c5d70be528f648791a7120e44944f2c20912d7371c0f140538e02014c2f2896a900300b436082208ff7066490b46318bfe01dc25685070a02157456186770b9a18c407843518d72118c35286e910021fec2eb835091ab168418f818c8ea313f41aa82b111aa27943a8457d910645dc8a2803d028e15f21dcc423154a44b468f40e581c60ee4072448f80060cde357848e82970a1451e408d866e15a4046814a80cb000c0324ab1876a) (ReplayFast.packedGroup 6 0x26948bb8901237a1b541048f0508aa078c73082ef05d20bac2418d32826b051c1bd85ab0b4e03c465581c300ca187c2ae86930326102444585010a6211a409a899b22ee240c21886a90d2a182c0cf82eb116a260a234c1c30d52167a204c1471956070c30f86a909ee1114204843119f110263f481350e8a1b5210ac469087e14cc10a424192b622948bb91bd13c9019665586c5028e0dec0ec8591048215d477280270b56169c34980f1002211a421f80650a66064c194805f021e09146608efa8483051c2c8802706f610242b085ab0b4e162c0e186ab19561a4c12087e90ede18fc76b87531e0a064c09a899b1202240c27f878b05de1cc441382eb0daa336c0088beb088a1d54078843f0a6614b42e7463f804e16ac2d386930c7e1b3c21f463f8b4e16ac204863f0d8a07642ba80658852009c2d585a701e20044066853300be01946328255023e0f34557463f8ede1fa401385610d26064c09a89a3133621d448186cd07fa0fec3c582ef096a111441382eb087e00445f580f10a6614c42e7c05f0c7e1cea120ccab028e16441bd85ab0b4e070c3548ac11dc6173c785824109ee1b3e23486ce848310a434986a90326102412086951e86287441242418d26064c2d585a70d520b9412086cf8aea03c2120c0270d2610fc0c983290a66004402f824117da3d0a2e7c0270ac2080c117914119aa2364177887505d20bac1fd83ab088a16661978c5f06862c922c8c56106f6162c0e186ab0d5232ac2cc822f0b22173c5608ee31cda322c8a045cf99561d4c544842b1cb916662cc8ee5021e3bec26c8f448b330dec0a384090ac216ac2d3858b03861aa42cc859f9dc6043c77c84d91e85166665581c30d56051c34987e90ede16640168193026a0c644d1899b10ea45dc48089030f16209c2cf8589046626d45f58cdb0daa09ec0788755088a20c439d459f8d260a241fd83a7088a2fac21f80f10a021bec73345998b323c121bdc14703861aac3548cab0d8a05242ad8ac3005a009c2b08a8b06f63c2c7828f0d0b3322cc730437b828e009c0e186ab0d5232ac1bd85919e363d04737856588aa21344bc437b995608bc36281d9028e00b4013825703861aa41bd8ac11dc639b48a084550afa23421bdccab045e070c35587e916ea0dec76b8589063e28ec17782eb028205ec568437b8ede1fa4117842b19e233bc72e91410b3e164446c88d110ea0dec1fe45458a021d2227dc5f50bda15942ad41c388623bdc65586c503b233dc3ba86b507e2043c54441478386051c3c78cc70d422e1a0a3c1c30a8a13ec2e781471a0a2a242cc86cf065a3cf43558f1a8d9f31b4174802505de16240f5cb5b02b707ac58841478b9e13ec0e18545028e112c0ad8f331e820cb47718c6d13ae00944888e6d046615f20adc5cf09f6070c2a286cf1a7a34ec79a832d18da0ba401282ef1cd225e45ad88a722ee469c3bc815b12b51b3e362856302221b2e772832d18da0ba401282ef142d173e27d81c30a8a3c7c7918f1d0d521aac1968f211e2231b41748563004a0bbc4bc8e6489f7070c68881c310ca070c2a28147089613ec36585cf1db91b2e2b187248b9f1dbc3f4844b022216840a68421122e39a44d0802513861f2227dcf3308a7044477141c38a8a070c27d814708a61b2c79d8f211e82112c77185a1111e1e7c95788cd12da12d42b0855b0aba193c2dc85d90b9e19b4113823319860094592466d83c6078436982ef04f61d5417588b50e75114e0e184530c3f3b9408784311df5114e59186a109f6151453b8edf1db2112c447844b0fd21dbc4b689a31aaa1b5436782331cba009463683190e821f1a1bdd14512061e2c1fd861f08a623f4336837a94ef043c53b84311ddd29de0878b230d4213ec2a285a108623bd422587e9111e10844d18e5f143600944e1c31918d913ee0e1854515822a2454686ab1e363c443508f150b421fa42108e63004a31b418c8a1b1346472c0a684451336240c480876f14ee0e9c27d82270e6213fc2b0855b0aba193c2dc85d916491cc63498025044e088434b82ef1b360baa27dc6a10d563c543a18cda884308cc22884fb1621070e21081c31e3e1aac78841c38a8a10845828029004a1e741778ac10eea2a240ec81c31e2e39ac3528f3904662d6c22888c7225a22144c28425007a04fc68341c385de0cb435086ab078a0e0478a8e63038608cc5ad8451118e44b44428425007a162c39844218a8a27d42104139827200f2210c545065a1e745828a4705da001c210888d0bc634344e14a179dbe25e472e49c38a8a051c19682ed0d26270c42a8a6b07020d3436e80d705662572446c557012633aa210c545160a00a450b855b111a162c78f8ee11cd63b34226810f08423bdc27a839b1e51285e0a383f10a8a07642b0855d111a1ad41968b05148e22ac17680010afe05dc5fc488d8a8a1a842ae8147142d15162a28ed5021e10c47754749899a12ba2a2ccab0e9215144464d119e3a337e0888ed8911b223428940a786b201c405380d6911b08bc468917703c60bbc66f82ea8cdf1a4c56180930fb9151665587490a2623648e588750a8a22342a28cab0e92144c46b89a111b2472c0ec8ac11a0e1aac3378ed69a0f1dd436286970d6a007c8ee85790ab6162c5888427084a286c73584451e7a2f2c2d48b0f09963ca427a91371d99)))) (q (q (ReplayFast.packedGroup 6 0x2fe22f8501017e260c4cb46d79d463ad41178e9e87271cf41c9873a8a431b5c2fa855c87630ec442a41e9871207a2041c5310a76020a1c9c6a10a4105be3578577176e05bc20840418d561bfc020825907261ce24cbc69508290af620984190a5e0af230ac6ff1975140e2818bc487270e4c07a442f803e15e431d841308ca007c3a085790b56104c22f8429085e2964078862b0c29260e0008003095e1a6421f41b980ee17fc0dc84ac92db17b45dc49218fea058c1d2458d8ae21cc4078884d15851186230858d004e2f2c3498a22908715c452a8b311616124421d47418ada11842088413000222fa0e0ca2d0e821e9a073c0e7075e07023dcc02b08791d9e3ab89208e830e3c4214681803e04c2283c6bd0a0e1ee22f9cb35111600042f943d780020f5a255c5a70b560dd43a084ab0d2a1a023a0c5a70a0229543a046818b56169c1ba84ab0d321a0422f896d16b11a062d585a706ea29543988680895702fc39884aa8bcb006c62a42e185c217945d68c530ecd06de0db891c8c6303c43ad86d68373142431841b798ca0d641b081b7037125be67d80d692db000420a496b8d5e2dc431480dc9243063c308c6110d9d14b622f921f0822000429648fd869a2caa459c45f004e2d9c5e586930a5b14b45ac48a7a1e2426c1428f26911f30d45978bc091171ae423186a5021114961ba857115da149420a47b188c6103226bcc130f611346072810d19a60f34652437589a22a7a14ec07706ea1bfc03b829d095d0dd637f84d7099a2c3c1ba48718d721232432c5af165d213632786570955197e039865e88e72ee407840ef8822106429780ee851713742398015051520f64fe8627009510d61b682ed05d6328418c843490730c6468648318aee2a72410c38f135d1f16410887a8f8724bc64340518b5e01440c5479f90a213f459b478f803e009c2328b67023e3112079c6c10ab603cc561446b8d722f9c23584408f171afc0c585af01e6156a1abc0770bfe0d5a3c2c11102263f023bcc1111fc91d660888fb08e93043c7f2461582621854095474582223f02335c4c50cd60fe23a0c55d0e6317d45cb472589ae1334078471f81e213ac32784aa8dc704440898fb08da73f8408790448d9f08c4369461586961852235c46b01e11b3608790728d970ecc1d583cd07921d6413846878d820fac36382f48cdf41cc336c10f200d19964ea89d1074d18fe59f89c918b5187e25c871e8b9f001c53145c18d2a170417643658d2a0d9417682eb076e17062888ca08b3f165c43140978df6025a2c8c6f718350eee3b783ba8b1320f441c86b48a1f10c44f18608857b1a543c2850f057a1b8c2ae42bd8eb61754078403f856a0af401f85c1135115962508932809f1a5c34a807101c6003450c804f03690e2e1ac838a8a7f0aa4139438b871609ca146c027191d092e009828d049514ae2bd834684a33194128451d93b2234225fc69506b230ea241c329064611a6159845386b2035a1bdc0651645070e0e1801d1401070e3498bfb060e32fc12f87c2828f1a541b682eb10460bbc413852a81e700b425f406580ca1a5c34986951ac203cc7694137983e1c9a079c0650d2e1a4c34a8d61021e10c47744065828e32ac0e186a900ca03cc5608bd91e1610242c88f33191e16bc013855b1986158414440f383861aac0798ed7026e0444682413781e6070c355814719561b14354806517b23c14349818b191e27cc2d780270ab6162409b8483147504de17782e905d60c9430781771a4d03ce0a38cab00ca2f6407981371daa3b7464785af004e156c72e85610ac904de0a38cab038601940798453026e11a40138c8f06f504de093896f081208bc22a8289109a199451d8137118d11a60798453045e1aa436286931cd216bc2ad8469118e4494289848386320ba43438b2688d3078c17782e905d61b843374127a34e46f4093445397b23c240c58c8f13e616bc013855b1cc215844bc82ef1a3a043c175860f02ee3baa204c907121e44948d3812681e704440794127845e25ac28940f3822610c4768406583861aa42048453195603cc1178233044e102403281c3028e11a435586c50d26009c29f85630222120c0938875124211146648b2489071b2c7864127932e004401387710d561aa427f869105de0ba4175851d0756317c093832e81e7102403281c31956051c079859f09061aac29f80270d26173c43a89210222044c2228ed1088216dc066801100de1a0c2e988708b9f1a4c466896d1346078c6e38b828b3f167c20440f3881203cc2cfc1c30b231aa422940f38812070c35580f30a7f044476b40f3881203cc241c1111dc903ce2b18cab01e611a60888e5c8813019476e837b821e10c47794135920245dc22a82330cca03ca032ccab028e0dec032855d026a089c11984310b4e11a40b9840888d3085472e810f1cbd08563498027042904d6032855d026a17bc2f884099dce043c77e41359956070c1bd861f0b161aa409a840906320ba417784690ede078c4639177120a26144ad8cdb0e821f12234cee3063e3c2a204c135028e0dec2d585a701e232ac0e180650c3e15742c586ab0d5210245608ee31e16450466a8dab11b22344177827b10ea45dc48082e905d60eac45a832f0a7e317c1a1846907f212d433644699582111422a8063198510263f48a1b1336) (q (ReplayFast.packedGroup 6 0x4084117815b13720bb43ef91dd0bab205c83445998b1613748308319206604a482882e90ae6410c810822f02b641943a98fb482b7417c17482ef02524144357857707ee00540f1815b1d2115ce1778727122245dc8c483072041137626e904314c2417a26ec0e90b1640cc22190210252414405b8e91031a3d9c82f83ef188d110e18c826288570fbc060413d827a23f4097435d863e3ed218bc18d20d23d9c171c07115ed098e6869068847315ec62d855d0c52203c305418f923e09044d0822718ee1f220b9c30b0022343a094d05f031e03cc0c786c10252410c0b9906120be162c2d7814920ca419c360802d150e0c6422140538042156c10085610ada0bbc5298c050dee2cc483184dd00a5063e819905f0252410c0b9863b031e07b634984e4831f16bc8338fb5063e162c83083ef029241941ae83a720421bd48f441498b5e16ac2d386af0aee25ac29680f0825305cc82f83f105c604a4360802d031e0df40a48317133217542ad418f82520b8c0b9905f0b5e419c2c5802d0d82418454383190ae61b0417d83ef23aa0c240f6823904c62002094c2e302e6418482f90330252063c34986bd20ce1664832855b0ac210ac74880131499032606485148b33063c35e86930b3117266458a448b33156c561830915160bac3d4881320d1063e830855b158615844f6802700563a447b382b1031d04a6171905f0b5e419c0948383803a00ca094c12920c90b8e810817305c60e0c36086bd206641a42cc8fb4831f0a244de818e8b33419c830834719a90e0e82f838301e600b43c58a8720ce1dbc8349065143a325428887128707417c0b99061206608bc1c1855b158615844f680271d22115414489790af6241c83289050ef61b521c1cfb50b5e419c1c18cd4868f0bbc389426584ca10fa171d02102e6418417186c10d7a40cc8338fb5045e335412082ef0e263012171d05f204205cc830834701e600b43c5858b150e419c18c82e30ae74194221c3a71436266c48183798dea419c602819f0e250b8e830802d150e03cc81082e30d52418c1bc8e910dee24344e38ef086f300c44c3809e868f417c7da817320c20fbc819822f04821bd434f8409068e41941ae855b0292158401382891d210d762c585af0ea6419a1a3d05f02e641848198fb5068e419c2d78600868f08bc1f78cd5063e45041778241190a236437a88750d3e1aa41a390630ac224e20b9d05f02e60a1e530904282e7417c143903302e61ae40168a8706460ca43c5906701e616ac41686c50ede41a48328add0352314c0e480f10a6227844cb830515d105ce35c802d150e0c8c19480f30f1620b41bc87751846287483488710efe418c37b84430d2a33f41ae817301ae265c28fc4670ec60b0a221c8710d7231a40ba81090ac2111463543798f16419c079858b005a1ae436283ef20ca2b745b981d50dea0c6435c891f20d2268443881a90f921f9c6348108850f0a1c0749020850f417c35c828720ce16bc0c5855b13da001c57b9068850f3ed4101831f06f21dd41438e9114760e0e177871320d10de635c86c515ba0b8e64a906884b71abc2bb80dd176e1ebc32785230c52182a11cc3090d62318c2eb825b04720e241754287a0663ed418f87b307d6009c346801106fe11bc1a4837905de23f447f822708fe0b0c17180c9129a0a1a1bcc2e905d60eac2cc4129a0661ecc1f5801d060e32fc17483ab065e21a41e98343068a41840fc812f0252342c2b092730856009c748434987d6289a14fc4550ecd0a0635b848d0d42469441b87f906f22a9c56d86ef0ebe0a7c1c183490fbe214c06b404f9432013c810423184623a220e4c5ef0ae502562258846809f013c3ba8afb0d52409c56784b9012a358c80f4095809e1aa4813877515f61d5c56784b90df202540e48f5f1626125c28f901b12520aac4eb8801120a22dc81582270e9a1ed436841c98eea2bec04a823112763a22027c6a9204e1dd457d8757159e1be434a869309da13e42798f5f203e00ac04a843f088608c42228e8914b63ba4335827b1352013c32d8932812b1aa4813877515f62b3c34a86930c3a3d7c0e4807b10a2408442f89c517021d5c744890108aa1b3c04a901b044e00b414085c90441214630e8f5f0d52409c56785bd89f216f230ec6a9204e2b3c34986950c3a408401584b90d2621444cf85bc83933ba456786a9204e13143ba8afb0d2a1a4c42881c910ea457413d888113a63a24810802700f206cc2e482749447323c2d7818b00563d7c52a8a23204129562f08b1c945b1be425c805094471e0c8164a1993c640b250bcaad0ee2408c2ad89c9205a162c2ae85e10bfa2d4c8104a0189ca40724f2c69f102a1ce24ebc23113ea3a22118c23113932ecc81149a5958622342ad42318462406c4d2902d0f370cb468642319392407c22882310f36162c0d883191a1a40b23cdc9c9203e40b43c1902109e61e6c1588af700e23d7a4e4c9a50d7a16bc0c5855b13da001c57b902c934b26948158773204640b44e1901d0d1e11542bd89c893a31c4c1b68d0d0e0a1e8c61c49c9953a15741e890270bc2458481049c38d5e13924d2d02b0ede40a24d1d0390d9242f2331c2090896198a4cbc0d704860cba4c1c5df025d09962d382648f3711448d9818e8dbb1b743cd47e58226401a39cc7dd16061f9231bc3950c6d) (ReplayFast.packedGroup 6 0x16641b6832705d63284035884b1dda1f2c25e854f22e5051e0a3815582223efa0a3c0130b06117437c84b90b321c142eb903b0ac6055489985e1121624b40a384408baf1be43b98645114622943488563225a44948d385d7199e41622ebc5d5019a1c3474c45d5800e2c8222ec0130b32175422d907d20ae165c22e8f6d00e20c9a2eac59906f21c141b682eb184e32822e4c1111f6516d60888fba8b071dcc009845b204e1be44ad91450b322a3c81443c58d421bf44f44383870616d48384383870616d4822438380260f1481a848d20721be42c1838320750f1668683c50632004c22d85990b6a414c836906f0df212e43b78d55114645748928c7304163da4155807123c916d6686845b0885166635184418882468a2c1c6a3192915ce25c887b0f8a249c2c5914509ff310c2ad445b840a11060058326878b004c22d83eb040a0f142219034878b0fac10283c50ede1374221906e84cb00ac1328440878b13fc37c88a512b61a448d3914522ba0db41e282eb0c9a28e474944ff87d60814221906c89bb0fac35191a288b7408c4388443992a0db41b2894a8843165c3b989aa880b08bc51e87ec809f013c8d143ff8df223b21ebcdaf19a90f1625c8027163d0e0e3b78c0a86f30fac102435d845a23b218bc2ef14750c4e636869e85ff11442a142c78d7e1f7c3f18659103e089455485b507ad0ade452895b18d6469c480856114d2078a143c0170b05098e17f82ea83d3293c65f41d1845a229447691a7063236bc5ad412f8b0e0c2c09740a782d20d84053415b89fa0ac422d413d803e2d141858587130504a659f81e915b5004e00981111f69041611688a312b644948bb80538412371c64e40218ca6205468c401380a604f4082905f02b6004c01980211586156c65f856f026e1a4c2ea873880a704f4830810520be056c009803320ca008483381290d66014a094d067025241447da85a120be04f483080210ab6158466e904282b7417c010855b0ac22b0c7488263043e074418c9033027a41842e4815a84c7008482f8ac30ab60414833813d20c22a2c13190650ede1fa41438693026d0a1e09490511d224184228905f0042156c1f78fb50b420534638912d078a10147e188a284c71ac41848c6305d6175c1638aaa827b03a40824137803a2932082c13720420084094905120be156c561856103a240cc10f8319020a418411785790cc6410a082d05f004204dc10f855b0ade04f4192832b20d22cc452e80d7020a047c389421f95860bb40498afe827b417c09b80210ab62b0c0e89021027a3a420e8c32d111a0bb209ed05f0042156c2b0812920a240cc0ad822d0f22188448382ef18e904de09e90210042417c2ad813702b715e48214137a0ce417c010855b0ac204a4828813720c2112c0ad4137a0ce0744748813720ca1dbc82f80210ab6158409490510d7622ac1948fb50b4241a424690631312015c7b382ef056e2fb20e8c1d12086417c010863a83a304a4828905f0042156c2b0844d02b74abc2d08fb4827b40cc833835d025241447da85a1062d04de82f8601004300840ad832d04c5008610f906500420a1c830402183a204dc82180210d66087c0ad86bb047e2c044d3885d11fa1bac16e815b04c60ca45ee4137843e419483381d10886056c2c5812920a204f41b9813720c104f610f906507e2419c0e8844302b6162c09490511d2211344db92af122e15844d08a1b003a04f483086a70d7608fc3758c810781087e1c181d182b6162c094905120420744830821f06f207ac189437985de1e72189c9f51d21087e0e89061043e4194143c58b0886419c50d899b12060e9c1bc8262843f087c82181d120c240840ad858b0252414482f83ef0aee123c357828714da3a42143c421062607aa10fd06703a24184221858b0252414410f813720c9087e0ad858b204207448309067043e3a44012812920a2112c82f8727255e0ffc48885610aba193c57e85b9153a174c831873f13b23bc41138c2a843f04a482884210fd2087c83241d182b6098c196902102524144131815b0d76417c0e882490122410c143833f07fe2e3437743ff8b16111428292af0b7215845dd4287825205cc82f41d1a0be419c1318e91130e0ffc83282870ede04a4828815b0d761b14221858b089a07444db92af0f0e29c21ffc09f20bd087e22584210e6a07ac95787e720c60bbc2b086a90f59075610f8b1907fd06c617683710d5e15dc0ea8b05128606c2100c62b0c1507460949051089a417c1f7876f136e24448969177228a228c0f283f90dea1c3c573869e836315745b8864f0c52484a0adc15b09ba4184819858b20be074481081b1208607de35984e4836304a4828859909fe419c676844b0362089c1838cbf12ce08040fc83ab0d5a07dc831873f1de1074682f858b20661374830815b09fe419c2d4812920a208bc63c85130362410c468844508a245dc748857923ba07445e59063161e2d946378ef089ff417c09490510ae640842cc803320ca04dc50d904313361acc48183f70402158417784fe8b33004c0108e91208611545254573a0be04a4828822f18f2144c0d8904311ae11444d08e911436005419b906482b70c641748307025241442c5903309ba418418c905f05d215cc82181ed20be166483384dd063240cc174858b20c204a482885732086))) (q (ReplayFast.packedGroup 6 0xd2482a47b18026409c25c902509121ec2331c08b0cc641ca3dbd13b1ed1198e31d808b009e40b433180130ece41fc25c905d0f6e3a6c25c83ef119e162c00884c9226e3dc23dbc22d147a1eda3e2cb7b1df9198e2d7868d043e156c24883190ac22c3422283fb120e4494104822d1d3518ee04586630c7641ca3d5c22f0f5518ee045804f091218ec8164663885641ca31dd05d19ea41ea2eac2ef153214a2244c5af1586156c2488d1913da2c346738675004e1222045c08b0eb2175431d844106da09a435a463b8baa022c5d980130c761aa4220463b8e12343431d86628bab022c3778799002616d42ea86408f331a8c220464182223ef22eac6f90ac61dc4320408b8116175481186598fbe41aa2eac08b009e004c2ea86590fbe411a32cc013009e022c2ea87990cb21f7c83a857320a9196600987df20aa1c2457b8d0d00e20c6432c8f6b197206323d5c44b09e61eac21147998026013c04585d50b5e3254146818b0f8a32542d7855b03161ad45e487990fba205c17547c5843e0c6437087dd102e0bac1778a3b15363a522ead01d204a175481384b9145a1ec64b8901e8bab0fbc37e869f0462407c57b828180e201ac7af85b31dd108c614682311445022e009808b050241142ea90530dde1da6382906d1a1a0db418c832705d601c46508f69109613d408c46ef8d4211022eac3eb040a41b40098d0d06320c9c2ea807111b20f668c38f688503022c0278013091a325434a83d90dde1dfc57b836d040e01c4411884b05023d8a377c0130c7f1a5468682070fb2233a1ecc69500260cee3bf8af706da081c038882310963db4140c5e1056222ea103c77f2301022e02780130ff21a8c045904520461374829828120da468c382800b0c7e09ec13a82ab07b21ec48928207044e0cec377853b0ed11ec637c890712e6258a31fc4b90df218fc2b0898b252a209c1778ada888311046864281953a0a042b0844510f9031e35183ef032215ec047880f18b5022e02783ef0d46022c0c885f702e6031a11cc8b71879031e1298505090219d411c408b8d460fbc0c885af018e2054561404f809e160404587c908dd16064ba903488f311e4188c6af003e161c09e8b450616160418888068e831abc502813c809f1d0402787448f5312d41604479824611e409e4473885e15e450287bd004e22cc45f85ab161e11ca3a0c08b009e41cc237c7210af211bc8ee4721885e15e48ee83150ab616ac305440d8aee10345db84110c9e3382200cb2908c61a94390875d0e82210c20843ff88c61a941b885770f622d5c5a1841086a31a94272907282372da408d835117b504561f48114828f15dc5db80dd12d621aa027c04f0f52051c3ef9078828f1ea4027808b00261f143f181470ee61c14686836d06320c9c175806b05de328442587db045e0ffc3f487c70802266a1ffc3ff20f91f6e83a87db1de91f8e322808a8f8b1ea404580130f8a19143e4906b20da41bc37c84348fbf18ec68647c98c8a110a3e2c08b028f1abc0a347a98c3e022a3c3c55d0da3156c367c5e10b162d4a358c52d02e9013e04580132056187c0279024886b1c1421a404f8c8a409c37c83e90e0a013c21a9028829305245db464587d21aac8fc461f8d4a051e1f491a28117051c045904e8a3b2f447d843d7992e0d762cb8b508117051c3a28147011642121a4c1270f85022e0a3903f028e0f5c8398319028e004c816808b06ba0d2483d907f0d9e4174117851c869341ec83f86b1045e2364468887522ee06545b2834886bb004c64b83ef0ebe063e45191250d61022e0a38013192e004c0a3902d07de063c3b7866b0ebe41fc04581898ae64172045c01320fe12e41f78b731f820d7474d80270aaa3bf414287c3164222444bb808b0312187a2aac06b0aa90d7618c822d1476450417788d905d621d41d5835922660cbc6ae85611731063e0a3902d031e10ac348915d12b64514451912d07de004c30e835d0da2191477b8fbb16f616844318f6c8da3193482b435d86320d740098e970c8b19142b085998aba11be57e855a831f0c64215869122ba0d74009861d0b320dfc276818f0c8a3064249418f8d1a162c2378ef700d627140c745998da2004a1a4d07f1d360d2477e43d7828e16641eb902c8ef712e463947678df241fa3afcc1d0cd51d4e2898e948b33051c2cc90728e4f2f447db4599a05a004c3938753192e16623a9c3ef0cd6417435182f50ae641fa2ccd02d0e4e1662368c69122ba256c8a2864d1d2d1666009842b0d2245744ad9145114a469c451912d05d20bbc64e85990c9a415c4ef8fba8b331874451912d07de16645e886d08e4f004c3a98c970e4d1d4e21b866a8e9b3334031472788561a448ae895b228a22948d3801305d20bbc30e8c9d0c9a3bdc74b870f80d603321a4c5d5001e0d22368cf471da22dec73c46cf8a2641ea1ebcfc107ae41ea358cfc1177e41ea335c76f210518ee18c863a8cc741dc2b186598e0a0c641b6844105d61bc4177837b09760ff494a890704f6449460882728c770d1c54d45d78bae32520a3cd0d028e117422086b51a1a11042eb8d0c8c3b12ec60445d786da1c144a58d6507661cbc13945999eca3a3c5bd8eee8b0708bc120445d88820e0e382836d05d61e844d741479a1a0c640098383028e41343b9845b20921be438288a3130a) (q (ReplayFast.packedGroup 6 0x5220a6c1890eb205320c4c195029a013c0f5841b031209ac1968b5d05d20bb452f8025024e0bbc1b087e7069a11a406b895d044e090c0f1894f1126290a135c04f0f3606520f5c14d032a013c08888f916b906560a681950a82004c0f5824597e60f5c0aa41eb809e004c1fb815503d61be42da41eb8ee60d720cac14d031217240a68759029a06543a24099805a0fac1e382bb00e210e410b8593001a090c1708329132e342455d83590b6e09c404c8c66832b0fac0a6819503d634348d1845d0d6907ae0a6804f032a1c141b68d0d23c60bac191832704d62004139838b048a2c520cac3eb06f21b14009836d1a1a468c175832705de01ac0ca856302222bcc4608cad1da106265d9814d829a06240f5804e84bb2f640d741eb8f3641ca0c4c14d009e062412e901d06d2411c196879d09122c1410f82ef208200942c581eb1d1909760c4814d06d20fbc0278013065a1e742448b05043e0bb417780250052162c4a7825d024e1f9c1a689b908d230744ae82270706078c463912d120a109436a90548707409c812901f012a3d7a12ec3cb079a0eb412e895c86d306240a6804f05bf0cb452382ed024e0d843fe80d708d2090c4ae4189809e1e6c0a6c04f0026062416f9045204641ac839907106d2414c225838320da12e43f68907225a05347db43838df63edc22585a1255e301c2b0876f153a41ba1b4d07107d600b41b4906d0df22c84348876f234641bc1c1819286d31bf401683eb0626468c1b6832306521bc417583271de60bbc13584bb10ae200425f82451d250b7e28f90850a3e413c28f81890ae2062428f852b009e00b40098767150e03cc18c858b20f60e9c1b49082809b0f0c15d807108720b7c026800c86d313741b4452b8a3e14ac827451d8a3a4102295c1890a3e14ac2b8c5990ac215c483d458580d644ba2b8cfc110de4172295c013009e062428f83ef005a03cc543858b06321d7c60e8c9712fe41ec3f490828a3f013c1fb8d0d08ba0ab228cc5ef17d51376185852a87ef1bf457b836d0e2634348f1800713fe09ac110815d04e509ae159826b107e035a19dcbb1145d062619d90730676413c1fb833b002610ac0c4907e87ef0cec839833b07ee421222fc24919050fde19d904f009e0cec1fb845f002600b41f5866b0ece18744a68efc88bf1a8c1b4440981320d6413843f787d603021b4c08f00fa18a4510433b809e004c19d879907ee41c4822906f20a61bbc83686f9097235548ae836918e63da21fbc48d0f320ab219dc04f002600b426e833b20e24114837876f06f241b41a8c6f917dd0cee24682ad8e0a1dfc38989af1a1907264cb80d70a3e03c20d4c82d0d46478c07981a9039216ac27b80f10a6227841218cca84cb03c4233826484631aac272404f8042013c81f408b89e6234a027c04f004225d2027c021009e40d404590350cce40c400981d18af21b448ee408b8042022c0278013205e325457b800700e201ac6478f611dd616cc81840c988462a9448a856112563082045c02112ea008481b9035009e0084009808b14c240ba045c48d20720fbc38291a3054e18fa010c02106a2022c00981d1019208c41568c9700620fa408a8a4308be2eca156c64506da3434175832705de01ac15687df17650ab681290770ee21f6a118c08b03a2013c097c01507d234740918353025e17744a642158d5e161c1858810819300843a281d1004e022c232843f09da281402787bd06a2008400980c90d5e2ecc23286ab002a0fa4013800d148608bc1f88d1d04aa0b7c4a886fb042a1dc483e85a500d62b3210ac6ab0d5e458c61485e1096a2f2c2c2811f181a1f6417440c9802a0fa4013800d0b620ab410a80c883a300841a8808b00262ecc118813d0fbe325c74d840503a108c6009907b1d2a191483a86f9027a41dc3b88104840f20e44764201803e15e48ee855b0afe16b41004037829216bc0c5855b0ada102468c402186a2022c0278013004208c401b820720a641cc3228768840f0d44027808b07d2004c1038c97067600c483d83f708bf08bc83f87570b4a41743a8834887ef0054355828b07ee15c42b680f10b5a178c204c6530e710cee009808b040e0d4483d811520fe3a6c117905d08a20bc2103c3510116102400a864507d2004c19d87df0026415427987051a1a081c89b8319109604647b5433b8e0a0cea204c3510fbe3a546868713062f0c6418b403787d2004c357869f006e41ac08a906d027a414c11786f50eae16943a887b71de50bc6279851916fd00de3578337006e03745db8015081a16b42d484870cfa182a118c04f01160d440108741046219648394231802616bc0c587bd043e156c2f083190ada1ce432982f11a32117c40b8b0d0df60bac27682ef093628ec49491250ea5008681190250042407c81680130c8a409c11883f109ca15e450b42318df2257c49584f30fd62e9c01a84511ebe3ba445e8e88804340941f485af0462062c0a4855b0d3e00842b6873886a30d44045861f0e8910163b89082808b13cc02243518116187c1a843499ee21f1474d412794d60bb2045c12701161d120cac111157d049e093808b209d049e04580130c761d9c3318349204641ac83684b9024e10148294127897206547498027024e10244978960832b10240ca43498cc6022c31d804f0f6241fc24480130ae6) (ReplayFast.packedGroup 6 0x27220cfc0130df6067c138822f040d09c60aa8147148641aa0cfc0130df6228c8928270828f067c02781470d7e40fc027869309ca067c82781ed0502051c027819f00261eac15bc6bd20b9051e0cf9085009e067c1e182b7207e1b040098c9703da0554335905d028e13cc82780c98896032215bc013033e325c16382b70116416a15bc2c7078607b4140804f0d26004c451912d056e139428e42b792b61a4c1709031067611541198135056d0cee30e8eef0d360e7c74742c787860a040f6819f009e1a4c00986c1207a325c163895b0d821a4c19d8e8b08aa08cc09a838886771b04013833a8787067c842804f033e0a040f6822f07861a4c133866a8787004c64b82408503067c81641ed82aa41ec0cfc013009e05540cf81ed048e0a0434983c30d7e0b1a1e1cd0d0e260d0457b800306da1a643498c39071e0b1c36091e30436035c1398291055a0cdc3d1878720810a0614086bf0d7a40c422586fb09e625a4775835d80d62bda140c28106ba1b0a1cfc06b24050d7634c836d15ee343438991e300d6086c19182ef179a09cc1c5882504f6035c2f081e5052223348d386fb22ba1f0c6538ef685031b04140433b8d3618742c28eea85031bec34c836d15ee3434389806b18720bbc775882711ee18744d18837064d091e0f68013009e055438982ef1a1a0c6454d819e83db0554009804f048e07b48234247848e0a0482a8af703d60d72140c24704fa4152123c19f0d321a4c35e833b0df60a04123836d15ee343438989d1187201ac1778a9d104e3bd447b907485031bec57b806b0c3a3bd20cfd0250d262bdc0cf901f050228020cfcaf700d63ba40388f5f00061c4c68686990d7a1b04815901b0df609c427c88d911a24574481849713a6067c25a901d17c240a215bc2b720b10e2615b903a867713948234327a07a1dbc81d42e188961a4431a84f32396158420f42c789ca40ba123d0790ede41da0aac04f0d761adc35c8155048e40f48188013084240d2123c04f0d6e055400986bb0d720cec12390850d6e0b1c5f982e0848f1ae435b80130712091c83886fb1a1a0c6419380711ede461c0c691250aa2228a123c2470d6e1ae41c48013073e1dbc3b9906f06da1adc34c8d0d05d60c6461c82ef0f4628ec5a78e92873f1bec1b686911146472c8928b470b2e0bb418c8327230e01c47b442478d6e1ae41c48013048e41c482686fb09e6343418c832700e201ac7b78efb031a154422c42478d6e1ae41c4836d00261bec123876f0ee641bc8228aa720da0db434c8d0d05d60c9c61c82ef00d6209c47b8ef2848f1bec34888a3239644945a3859705da4114123831907b10e26009905b20a61dcc37d88a3224a343418c8327230e01c47b2433ba03640ac811901f205a165c5a3891b237a09c20aac04f02aa1adc19d908483d713cc0f5433b80260b1c64b84f3067619ac469433b8d26099e03e808f04d2099c1c4897c858f1ae482e426780fa023c300884110d50556027869302aa139435c86b720b6004c82684f315ee09f403587871df6158405c4155809e1a4c2728013009e1adc35c826702aa0b1c3b7833a86f3023c3678600867713cc34c836d15ee3434389806b18721e1c2b087a3209602e477c42c78026013c35b82670d72055413ec6fb01150556349815509ca41020aac6fb0d3209f40aa836d15ee3434389806b18720bbc7778827106e23dc82b427d8df62bdc035861d1ddd099e35d901b0d72407c13388d904e32bdc68680710632461c7af426789e61bec8e5915d1891091e279869b020a1a4422c91cb199e3a4c5bd8ef283d702e42b0878683631dbc30e4155a0b61dbc82c414d889a032204cc75d1a69013e027814d013206540f581b102aa088e1f4832d048e009463682250446272c16382b904fa09b41f382e70f9a0e043398854848f0cb45ae82e905da049c0038001069a0e7c1b0846912ba071c34a921f083214d42ed848683d7013c5af80988363013c0a68099032a0554196879d043e06c44dc8126834f091c52f82ed06c2099c23483df181d0656027809902aa0b7a0c4c4f70b6e195c3418514813302640aa801304e242145f982e106f1026604c8155029a06240ca90848313013c0a681eb005a09c40c484650f7a13dc2db86570fe611820c4c04f029a055413889c9210a004c09e802d07d2325c0c4894d034e290c32088a3032624144c2831917060cec1d341a7a0d641b45658ef28313004c64b813d0d56062452188a3005a1f44222864113aa069c19dc2330b3639e20c4c6ab031241ba138c14d02aa11ba0f5c02d08721b1c15d8071140a0cea04cc155029a013c04c827117e607ac1c1c66b210909c6027814d02aa02640aa801304e20de484282e1992e228c89684f305c22d1a1bcc5c920a50b862f485971f6d09c6530814c84d72014611834d05d1052606b83591a8609c204cc02d16ae2dbc32b809904d614540a48b9e813300b45ab8b6f0cae1a1c3b280990292046a0aac04f0f36053400982e10e0a2ca437d815486d32714502435d80d63bd20aac35d0e0a04cc08a8641148610d40aa435d8e0a04cc838906f20d6045421a42e18e0a04cc08a82ac84d700b408d8b6f16ae14c464f42438d5e161c09188ad088a237a0f5c5770b3106565f981490cd5062601684e511c61f44749906b088a08cc4ea414987fe))))) (q (q (q (ReplayFast.packedGroup 6 0xe222bd12522ee1c32030c053239621d403089b680a708b40294443821e3fb221ac18f008910861f491aa883f044c022441980ea03321f3c59f0ee6239201cc9e30072083e3648044834b13e415881a506a906ae2798b8a811713e410740618b1632dc3c8403993c600e403081ab0832298461b841107ce043c7ac86fb0ae6022c7ab876f091a1adc7ad41ab80c206ac20cc10f0fbe3d52208c08f0c021374134830b0a450f9e0878f50835700e4030820306821ca20bac5790356137c0ba43df824a057a1a3c70515ee1c4c1b68d0d135e01ac31b815e80c301844f18346876f1dbc0824347876e08b41aa88d122ee0d1a1a0c8710d720d021a3c34719390ede0878e7b056213e41db88d91132457406281670e210ede41c918686832bdc2218ce519290aa68ae871084ab1be412a41658d7221c435284b308c61ac42bb856d0236210c3b18537175a2fc40008b5680c3343401c806113c6055c57b806b0a3229740d0831906da106c0ee84fd05620594457428d8b16249c2ad914517f9057e0b28a8302be2be212ac4b90992162c467406180c20f7c01387050072278c1018af70e260db4686800300d60bbc1a0831915360a344a583c9079a0ecc1db825504e6207408f82a90e5e1ccc3c7855b0bae10cc0878ff51dbe3f8c15884f909762f3a146c3ef051a2dda12ac25505f10f7e03087131a1a0bbc18c8a9b042b043c7f541dba3da1c42091c5c105d5018601c8203024601820b5d12506a9018601c80110e0a080c57b871306da34340b98a5d000e01ac0b58ca1076e252c12887cf0fb2018402f847b166105ae68683190e260bbc1b687050406123435b894b076609cc13d81e503b6231a091c8710d1a1ae42d7844282172d1410a84370246042c099411985621bec8c640398226185c1ef803913c6044c0b584f5021e0f9c35b870506da343422d844105d60c6435190010232212c65043ff8df222921efc03913c6044c0b584f508361c1457b836d1a1a01ac0b0815703ba30e431b85c302cb05940ac8aa086bb1be43bd4239851e035a103c6ab0821064627e82b1047100e61ae80388207003c1bf868d08fe195c081416b821e3fca01cc9e302d6044c01c8f911f323b2414284188073044c0b5803913c6064410383df07fe1f7c79743ff850a0ffc20cc4bd0df21c141b682eb05de0794466816114250ffe874883919090f7e3ef9100840f0fa435286b92345064678e90d713c6434427c8035125234348928319230d05ae01c811302d63e341068f9d03223e6c3b783c5040e3e5a0c8c587153905ae089803903220f1410686ab13c605ac1a983df09f21bec15883ff0ede1f7c88243ff840604148c68c2919121b5a0c8c9e321a21aac37e835321b206443ef90d483230fa40c890db09f21bec158876f162e30a43d48ea8841b1af432240b18d7a281201cc4a5041a044c0878edd021e044c7a989e30226043c1ff8ff314ba00e405886b50e0a0db4686844105d61af465940b189761ae48008285016239f40138b07234e0db44a44207845e278c7c886fb040d0ffe089810f078a0f9e1b68d0d05d60c641778a9b1ffd0f7e3ef910282d70f143ef90e882c3055c2f0816b02ce05844128823132a18dc53f40b1850a02c422b436f8d72067a06dc3df0c062a1403983ed12b20dbc06d924687bf2a1403b86030e060dbc1ef865d10490f7e92b836f147e061a024c44d00910f660898c16814302841dc4053919a236402943658d561abc1b243d7845e2d921e1c7030bfa0adc06e83c2879711340248af0878f15ec1e843658bfa33f41b28bcc87871dfc3448a3080bf017c66682c287730b5413a42e1845e0b821c4c345065d0cee00b8c54862300542b341638dee243206ac0d50d2621dc00d84d5158a058c0ef40d580da1a4c43b91a1158a03545e342e1850a1d5c37b88ea82b71e0c0ad85ab0b4e1c9215bc5fd158615742e687030db6000c269884d0a4909160878e7c82b70f443c185fd0e06062c2d5815a833f46943c185ab0bfa062c1e8870307da2384293877f07521cb42808aec831f043c7f4415b911e18bc4118865103504f60228147009e004c09e818f02b640fc35f824482b7063c20d813d002601140aa804f0d361a6410186c3050241ec3d5904f045e067c15b854d02b62d1c7b891cb00e2299a15bc6fb231a25ec1588e9b1b263dc20cfc7ab209e067c0978404833f13cc524418f827a172402782e10026051c0228155009e0a0415b908517e61bec0c7413d808a051c839412f825e04f2022c045028e0554027801306760e241e184f30ee61dc40cf903b0d7e42020cfc19f0d7e25d20cfc773078e1a3c18883b9033d0f1e81b86bf20f10f0e0228013009e05540a3833b0712106c10186c30d320db468687d7104a17842a88b528713408c32c90350d7e41c43b7803920dd0cee022804f06761dcc3b883890d7a00e482c43898072420219dc147009e414c19d86bd028e408c0aa906b045e004c1c4906d0b4a0d747794389828e0114838876f20de0db4553433ba06a1b04829419fa05e1afc826404580261bec009804f028e067c19d83890d7e40d481880451f5d0e26009814706760e241e1905b008a3efa1e1c013028e0cec1c488a3225a333c2e44389914644b4838872720a50cee0cf804f05c31b040a38580858f1bec0224281828e) (q (ReplayFast.packedGroup 6 0x8410180971e92043c28a8194812f00847d580211eba019401082130236228c89281050916025c35c820307d60c7c087914111ea065411381030182059a081ce73020605f603a834082cf084c08d895b228a257c49588a3130a3e9c89985610ab615742c585e10f961d2c249411b8ede3ea2010c02100ca080c245808b84ce09a421b809f06c60e22010c02100ca022c80c40ab8362080c28a402180ca008424582030a2a1c82045c203091602aa010c02100ca3f3c245811b0d32130c0d8402180ca008424581670d32130c0a3810f0115059e245811b011730047f283270115046e24583eb02360bd421881b08237122c2c8846a815714540d8408b820a090430e822f1dbe1c3c73f402189161ae403283eb012e00841fb808b1f99025e08d8401015500861f586b905420082045c2a10a820c9c45286911136457427c82b1012e1c4404580c5109e184c0b3817c88d70c7c235831f222a132c86642a18dea47fc5a4402180ca00847f290190d720fac193869110ea457432680c105410086032848b0d72080c01044cb98661f0a235c76f11cd0fde101848b0043043c28a8020874f4064193c76f202d0a860f683eb202640441db876f1d021874013894d1dc1084e2458c5c841b162c27f41a98af61fc2055c2130236132c0d480aa83db1be480a41a98a6207b2042c67b0ce6169c235406580ca06a43c58489010906c6087814681470c8c19485251042035a042c065010a028c360878b07ed065e26c848b09bd028e04280650f160ab2042c0650d820fac106819700ca1b04079858b005a2a1c18c848b010a051c37d80a30f1606c211bc6ad026d0836032802d0d822a1c1918329041a087e0f7830101ad0836245859100ca00b43608a87063203cc2c5878b014602140a381b1821e40641d39016810b019401686c101e62a1c342812080cb153c208848b0a9e06c42d78085043e0c942ad818b16fa1af41f582370dfa08341f2869f028e1b8452e856f1952203406b8b310ec2019437d805080cb12d425d873b0542019211bc1a90a9e06c433380938b5e156c0c586bd07d615bc39c881501261a7c65f86b48363153c38287131a1a26bc0d88837061106c62a7870506da34344a583b304e61c4c4d786c90362122c15682370e66051c2178ca88363153c38286c90e260db457b806b0616252c193868914aa06c2184c7131a1a0db457b8309060a252c03583cd076614fa0d8cf831d8e1bec0d88f84864f1374193876f021e3f622a7c1a90916153c2b9c6bd006e16bc0c585718bf2159e2ad8d1d0c0215bc40487950e7112262bd86010b4e12222a7c5150a9b0c5481f44dda07a043c7ed448989ba10dc1858bf4806f00dc244451586d614544a583af18ad145603a8bab06830dac112c87f0d96252a110c02d0d8208941108319044e1992154c6730a2907262f082a8835303a436280a3068203cc2d5878b005a20b435c81a904d62a1c8f1832314ba14640e443418d8a0d0405144018d72100229ac56d0b19084e25582128a5b1e6c1fb426789ba099a16fc6bb05bd1036357840c8a570d0c4cb4415924210520e0c6930381132e34185f28083134c020447986b2303a23bc2d317610d3e1a7847686b719c41ad42b78d560ada202c40520e504be097847882371ae408d40ef899603ba234c2b908d1064e360819289631bfc2584525a3c62fb2227c7e115850e56327844e819f000406742c9872a0b2206ac01b01a910ae35b842a89371afc2e743bb8f660eea22fc3ef001901963848064858b1c1c68141d98aae0b1203ec4dd00f902fe26580be8073076401c42658b4e09921b8c0750595084e25986b90426046c2d581f084271a9435c83710a4907c6109800103e22d5a109c4630d4a28545f841ed8d72046c4458bad07b620120cdc6b908bd028e05190bb0d8200b454380f30d0a122c090837f03d904861f7836b00ea19a492f812102fd028e530819b09161ae41f782130b5e2b0c4f8855b0ade178400385610a5607b42488d19195210ec33a844501460fec34f89090dea24ac0878ac7093514ae2ad85278bf2107e1b5866910fe049451f817e8427066c245821303da0c560878fdc84271ae41f781570426156c56185610bc242ac0608b551345084e43f868506d601d44a5817f03321b2a0cdc48b0f16084c0cd42a58b7a3f2a0cdc48b033607b447486b909160fbc087831509ee0a94510855d0ac23f940609015097244cc8a3808a862b03cc35c802d150e043c34285ab105a0fbc222842908ce03c418a8fe5018213e480a8b4d0972059c58443a9821e3f3a1bfc10f201d0d6e31483a90ab9066e0cd86c1005a2a1c194832301e616ac2d3878b091610a428a853106fe0ca4191835a86ff09ac1618cc1132d066e360802d01e616ac2d3843f06fe119c0cd435b8d4627844cb830506b5084e01686c1083d066e07885f10336000c293419b8336084a293c19b0ced149659a8b570aee16ac2968514883f2dbc5ab85ab054a1fcc28a853102de046a0edc6c9083d05868c3816103b5148e01c851f93c61b2460b80448a3b278c280c4d909bf043c02244bf8a0a312c2d580e4894b1a4c5b3448d8d6e0812243c4f308b511fe37b90f884cb1ae42d582648197315c06587fa88c3044473d445d87d6454a22dc8a322c644b42a7842688b304447f3403985c6) (ReplayFast.packedGroup 6 0x17600a8465004e001c3de843f0cae16dc341805c810b1bec4c040218d1a22ac3e9802080bb174c33d805c80df001c5c24065869e0be2026c10f1fad001e003802b13e2001c015804d11e602fc27282cb00ca10bc8ee86ab00de03a411a404d87d6013435c80c1000e01c401589ef04ca19f41ad85ab010a253403e857517d620bc1df826b0c56134407e810d08520ba4176810905fa0d8434a803f036a2aea026c09b000e0b8c04b802b00e20fac8d780e5077e0134090846b028d026e0b2809a826b0bec0c5409b800e025c072809b04ca19f41ad882f028e05d400382e30752001c03882e307d61ae406080970b2204d40878e87076e01f480b4175812e039404d800704ca20bc33e85ab000e0b8c038813501fa153209ac00707d60efa07ec6b9000e00ac038845f0576064c21c8cff01c20ca429584091aad0396003802b00e2117c1718ac30ab627bc312869909861244305843d09422d041ca409b812e05f400380710056026c1018121028e05d412b80e501fa001c17180970752051a07ec097000e0b8c21d810f18023a1c807822d020a11545b087bf0f6a0fca072c4290269026e003802b05c605d402681210a99025e003802b00e2117c28487070fea165404b891d098617d42b280e501d6026c29c80fd19a505f60be800700560b8c10181210e92051a090c36b12960ebc090417d800e0b8c0be819f215505f600382e3005605d40be8ac30ab627bc1ca83e51a3105f60ba800705c642ac026c00700560fac36082bb032610e40268a2f07460b6466c41759276001a086c987074604b417e832f079a0ecc08680e0826b001c01584be812f001c03986ff012d03f60038071026a00ac284870713fa012c41e85f5077a13ac07e80e4803300645c841718df6427a04bc007005614241de809682b71bdc85e41358842001a074c01f02ea03a204bc4af009635f426685f50e6213442d3846c8043202c0cd40078542001c0ad8020800f27dc00340338dee24da010c02102e2080c0038195012d00860be8135000e00840198ffa826b008426c813482fb001c3d9817d02e1087e261813482e30d04003802102e2087c0ca90b482e30d04003802102e200cc85a43418f660a860038097043f001c360802d05f62a1c0c5c329043d046e01686c102360e620b8c00705f6478c10f4135821e004a003c135000e02fe05f84ab09f62b0a0adc6bd0b5e062c0b88400826b056c003813505420aa47b842a1826a056c4744135800e0aa409a80070373278c0a2c3a9205904d600383eb026a1ae41b78171028a06e43838079033e2dcc2a682a108d64212150c2a1064e405437b8105019a3a1a150c10f063e19ac83f86f711cd0a760879084848f043c83f41b98dfe1a844f4414582e21ae42ff81b900ee0e6c150855d1586169c2d5829d0cee05143748125195e09ac40182e906c60cba0b8c36f0d7216bc0c5855b0bda141c5868ce7048d04d6003815b068204d4383891d098605c41b084dd08ce11ae087901888cf1c1c26190790562383c55188d104f645dc6799189057e0bbc1ed8aae880317d42b3413588020d040ad8007123a0d8438384c300f21ecc2a68467201e08bc1aa88d10912033480b81351d0d119e38384c30a9a1ecc087831f20f62a6c64282ef04f60ba467988fb065d10ee6268ca3108910ce2ff80770db51006200815b1fc910060ad80070e0e130c1c4c10f209d0d06003819f805a1b045438323123a11a40d6415b800e1e0c0cf843315da10440ad4167821e3f52003c02102ce001c079c4d9213d001e0b380f307120084200800710fe19a4261807506820c64177855514763ac2200c02102ce03cc1c490b5000f16bc4f8818b0ab6001c29343f785de19a21c4c0f30712059a1f2c69909850e263d9851481e703cc2d5802d0d822a1c51f8167005a048218bc76f21f90c260878fc682cf051c184802102ce043c7fe41678042043c0b3430981e600b43608a87143a00840878ffd02473254296836d02450aa61cd835701390a861cd81b90bfe03cc0d7855d0b56127c0a284f6848f119c39841718d7a16bc0c585590ab617d43fa843b19ce05c211bc23308aa15f2109c62d0dd5059e7e380391fa9059609b81c3012d022e208808a82372f9c154899881d3146440c857923ba156c2bf838d0b4e2fe41e991f080cb15e425284728043008411b848b0042059c01980648127046c7d5403393e616bc35e83eb1586156c019809302ca1acc2b689e4812727cc01986bd07d60f94074809280cb0194101870506120ab20b3c0210916059c0cac0e90ae505f6101809682cf019410180970041058638084c2812f04dc1838cbf003a1a5417483ab065e0f4c6328c5f03f2007418384c3006f0a54685402180ca008401c8097006e3d2204bc02109b2122c03282470e0a34341b68af7063201ac0b040378916019401b802080a313e4596403789b2043c12340218042062c2d786bd091601442b8803680a3008425980971fca0fac35e82a100a212e40609014812f00842d7855b09161af40c589f1000e043c29381948043008404b8f4900ca080c245810f0a2a0a0204bc0211f5600847ae80970042084c03282030916043c0a381670116046a0b3c31f04060fac47689cf004e287c0be40978916025c03282030115040e334831710fd025e24586b900ca))) (q (ReplayFast.packedGroup 6 0x3d744c4901482170cb435f8d0d044500d601a878d006a06cc01a810b005a172c7a9810f06e23da2085c10b03673e240888f4c8267191438281330879067e32a81c4806b00d415d90dd006a0aec1ad41458e0e01e467d836f028a2bd41b58262806b00b4582819f006a0aec0d983ae82ab044c0aa4035805a2c1415d8035075f1de486442b98556088613d8cd880bb021404d4035833e0aec02e8221006a443a110c6c102290216380802d0d820dac03a8c5111b609dc57a82b907ba035c1919262806b00b41f590ef221613e404283bb0d5e300c75e80350441021604284bd04430ebc79b405d85760174088901880bb067c15d805d0d56300c16783eb0d8230743b981111802229444d900f1dce3a1c80b8ffd01da088427c8c9280bb16440888773114a224401683eb075e1b0402e8ee71d0e40540a58ffc84bb09741e283eb0d761c145b9843c84bb1c1412e42bb93c60aec0ed845f9fc210fe36484de886b1b04296843c8577042c21a82bb0d5e0fa408891a30d7e3fbc3b9820e85770aec21ac6c908690aee21f86bf057604441f2845b0089083e088820f08b7179c7f3443f8c8a1e6c21e410b82161b043228b63087b0db43828cb51a1910ee5bc90be8873036c371442f82261722216c90f19d110a600d8c7c884306ec37d84f508b510267d582a71f45100e3008cb1011d10063fc87a7167a35720dcc1b91ff50ffe27a844d132503be49a80ee81ab1a6406a43f38d2a13921efc3ef12990f5637a899080df12ec0a5889500dd00d601a8cc502950f360368a0687930b344a98c570bf621820e6c70709aa0f240e6817c879301b41f684d50c4629b4395870700da0fb426a862314da17940ef82a3819e194415143c387da4802188c07906210ef611984550d2222944ad8875234e240438a40f792ca1aa407b43b78df63aca19bc4bb09723c02122c14b11220ffa06ec2451d2502be19b801b0e0a250c357848f01ba2edc2bb8831015e2dc441d881309ae09da1cac6bb07290e8e55e87c285b32b0c16c855c872b0fbc5b9438f8df61bdc875438b8df611fa189cff320061dbc189418f831e414a15dc7730ee243920fec6fd153a20dc58d81fc843b442445090c6842f1bec24381bb8aa2154c5a941639fee3b6c0b18ff482bb043c5f441498df643ba02ac1bb0c0900a603882bb005205740a486990d76015413a877706c22aec16d80d706461e9461f821c8293057403882bb0052085c21c8a57065211dc0a4435b82223fc219cc113009d0c4e4ce8ffe80b703ec007805a828b1aac0a2430982262fca109c3bb221d07c610986ec835f009c382836d07d61b040d7831304ba008461c858905d614b43d08c24836700b4360846312862cd45ab85b70cae07c468441ad805a1b040d6870719f62ea40d982b307ba037c931835f17b90b2e0128ab884b301d400382ca829f01c401587070a12012c4fe89bf029e1ee41ca84031921057e28c81a102bd060e1b5887f0cd2060c62b85f9147d066e171870507920f541c5838f057e1e6c4d740f38336106c07984d905c60db44f18713037a051c0ee835b07460c22079c19b01e609642458fcf0f0e043c09e807510fe19a4293818284b303cc19c819b09e6122c8478fcf036201c41f784c30e020efc12c43a9865a21fa0aec2bb098621fc3348cd90d320ca40ae843887470f7c3c3430993c60c2219cc0f303a2066a165c7070751096685183a31d410706267865e81df070438380ee838305940e041758eae05d20bec079003e15e4165896d23ba0ce42fa862302f9081e0b2836e81ef1c0407b40d180f21c040b28259098e134c06885ed01d215b423a8206875f006c49841c188361abc0e043a98bfe0ef45e987f6838315dc06e8bb712da02742fa85b90ba207021cdc10f02790b56088839b1f9d0a6e383829b09b6216416a86d8874712e451b419b8336147c0cd839b93c6076a0cdc19b2141068e0d18058873301d404d412d891604b21c9c8db18262ea21bac6b70dd90b3e00d84e3059e0a6c42c868b18810dbe1fa84c700830104041851686cb1c1c03c83c907aa0afc3bb435b89e613f47b9434187fa109c25a84ed09590be62ff855d158617342dc865714f90b662c58c2e857b044c14042a18ee6429a133c3d90279099635b83ed0dfe47fa0ecc8e5144906060ec85b90cb60602102c6bb0409095e44b91b7122a24a44ab424f8a162b2211ac771214906e627e8cd082db01dc00f83ed09aa0664395816d049e2b1429e8695174106d6228879e833b0d941e1416589a6123c4b68164821301b408440f781ee1bc20cdc1111f9d06562168412832717642b782fd0b8d05162698259098e182433d867d0eb619e2086c9e3028a2acc08690a0828b1bd44f184330289034603c8041010603420c5cb95212503de6be84db10b203dc14d88b5072505f63fa838d0bb20dd20b7c56f0a4105960b783f481e703cc09681650226004a0b2c6c9213d04b655980f3021b278c089902c81e70434096816501e505d63088a4482cb0434154812d95664262086c1b9021904862088266821b0c24009410989aa006c2bc82bd141503be2bb86af01de148207ec6c30d3d03a637f80730a061c9425740e5803601a4270819c817f177c096409b822604f2037c0ed18c20a14113871d14821d5466b4021804201ba04bc4bb0a91) (q (ReplayFast.packedGroup 6 0xe242d0810f01de19ac4c440bb800e17f41e889e70e061e0c0ce88731ade173433886750e3d00d605d8125028a052c01a848b004206c4003887f098619a4196870105de43841d181831e4505160a280bb0249051605d80350042001c0b1887f0cd2051402cc5e115861a1402c41458df613e48b1876f0616439a05dc021006a1e6c8f18bcd06da051405d81c91199052e010814b01be052c01081630986001c1f990c082c7008401a848b0361052e0108035032e1e6c8f18bcd000e048c34984e51fbd00d6010814b006a037a04ac0950ab900d60a58021000e00d486941558bfe01dc17c8ac30aba17340cc81808297008428e800713c63f9a0a2cd0d0e26048c1b6870504360552092c02101bf001c7f840958f3a178c092867681230fcc26140358e0e130c087800720b9008601080351ea600d401081451f3d00d604880350042401a048c035029600843cd9004806b0244010803501be05140a58163021e04f40a483a902c20dac1f89109043a0ffc04a8213220e3aec43f866917260c143a383291069058e876832d10fe0e6a0aac92504e5052e010814b200e0244010814b0f6600d4364813d03760db43828af71a1a0bac051806b18720bbc1598edd104e09cc47b82912001052e06f8021012200d42d0810f17ee04f448a892b028a052487784c906ba274c25a910b11523cda06fc02102aa037c86d8fe9065a043c43f905281bf00b4582802102aa401401a8091004205540a58163005a037c5828149005a13e4087813d010a442425c898d088a06241be414b80420554048805d21b6052c7f44163805a2c14876415582aa00848038155004243740b181550042024401a810f027a0dac042910b04d20eec2de416382aa008404890ee82ab00840a2805d1fd10516048843e8043008410b8144804300840488646828b00840888f4f012200840a28035005a2c1411181111ea2044c09e802d0d8202141a88f56828b0444010805d1e9d046e185866880bb00b458286c11a1a0db4382844105d630e43d084348043008410b809100ba1e6c037c1111ff90176037809100ba43fa037c11100421dcc3d9809100ba30040dc405d8122076a010c02100ba27d40888fef006a04444fa83f1035e406202ec0210122044402e8fef065a044c43f813c80bb00d404883eb0d8200b4582805d04ba3a147fd8c01022604f42188085202625340378ee480bb00d40168b050d8202441f8811b028a4062010c0210d821dcc04883e5027a044422d402182aa024401a805d00421dcc08881b480bb05543b98035012204440da809100ba1dcc0b1803507e206bc012877306a240520b1c09100ba00d41f5839f0122058a0aac15501220f9404d41558222069c3b98035012205540dac35b0a5a3f9c2de8fec82ab02440da808502a906d601a825d012206d43b985bd202906d612e8ffc834f069c296835b012201720d3c1110ee602440d3820f06b5069e3b987b3006a02441f8811b028a164401690150d222c8475983bd1fe905161f591a3086a34341b68a1d0a220baa099c33b06f50246048813313c6401a099c09113c61c1c26186cc81bf1b0435f90da8123278c08881131f821c1c67d88db01220acc2fd81c506be035c19184a324c5024638388db00b2037c2ca4035806a04cc048845f219104ce01a87790d921b8a048c0350122432406d86d282170cb435f807919f61c1c09382e905da0d3423481c712b9024601a843919f61c1c089904f09460dac5d488db24c60f2416883230576314406b4035806a04cc0a28015012200941f4925f036a0c44145813d0cda04f4355841b02160db40fe81a70376043c8028ff320061dbc63e41bb821e21220dac1bb004a0fa400a925f036a07320ddc41b0122042c01283e9002a497c4f1813d071e0db438283e9021e40047f9839f1a1a0bac76e8c3905de0a1425e8a78829728cc1cd4145826600d40a5870109860fa420d8701059e05140dd81cd8cda04f20ddc36d0d920814553813d021e0c4c80241458d561c044f183c30289052e09980350376052c7cf81a78d92185c09e414b871e106c0e681a7046610c40a58be9200239f47f9824508523b720a5c431071e052c87784f5221e090c1dd414b871e229434882f11122472c8ae8ebb221243b40a5895700363cd2178c69123962fda119c13d0cda07363648705128604f408790011cfa3ffc7f9845104660bc20ddc133006a106c38389e3039a0aec16781bb0c350b3e5b6810a85771c1c03c836b1752236c609894706be0e449318c9b147d06ee43381bb02bb05745f941bb8d22472c803810f17ee41c2099c133002a00941f4925f0376026a111c7731f5506ee09981b5804a30b2099c035083604cc0d3c32d0216069c5b64133806a06d40dd81330e1604442108ffa826700d40da81bb04461aec0998c5d0ee61a94348915d0a8611140888ba1096a21ec7a84223806a06d40dd86bb02660444600877303730f9c34891cb037106ee35d86a5013906d601a81b503b6088c7d582bb037643fa15dc2bb00360b3c1c58113022204f42188c7d1ff50aee7628113022204f41b580751dca03b48068451046600ec44288c711460f544da4223806a088c62e8fa305fe39da111c11118020f9c7fe41b5806a106c4f181cd028a04441a9821104463a14809900d036a3d6a111c5970367) (ReplayFast.packedGroup 6 0x1543c240c58e0e135431181df082a194428b867d0a1d01be00f8051191a01e457280f900b201ba058c01f191a1c1c1d287f50cbe02c4285850f079e19ec0ca4059803e323438384d50c46077c02c80cf0a16031207cc05100f22b9400f8c8d0212080c1b280f900aa044c74d907f0dee041207cc70709aa188c0ef8415019e1944062c62b0a1d01be037878481630e943fa850b19c501be38388db00aa03641af405989aa093c31140558e0e0e4a028c12f00a201bc87740518212007c1f480590246401c02a91371f3e0ac427c805101624372028c4f905621a3c0288405034a2f7c11782570d4a441a028c43110fe095c18c805102820632058c09508e202c488386ab01f2442a02acebd018a3e7c1168055021e101202ac43106d6045402a8125177a442a062c22d0562069468083f7080901660848059029203141f4801f226e3e7c27c8119185208bc25a82c1220d031608480590292041475e405987d2007c02c91370df6257c44b892b018a05547c7871100a217840d18d4882ab1bec4af892b02aa06ac218813c818b0e64066405980b2007c038845d02121bec0828e87058e3aaa02cc5cb0df60ac44af84f9112e24ac6279163018a016409e41818ee243f20bec771222505de088850c82e7441c88583d71e6d058e261833882ab31f42e5414f82223a1a0a5c07511b60dac155827704f629ca0a2c26b058504b63b890e680ab007c4a98c57113a0152092c47d05d9048e3b88111202d042e3b89114821304b4084801f00be0fa4015924704cd0426079818a81cb01c422e40bb800e053a059c3d3032502be18b90fe814b19f407240a3800e042204ec00702e50256108821280b7008c02d4091802e2732042d089005300a4000408380ea107a03fc06b0771017e01082d50002422402ec52305aa008485040598bc2068a01aca8102f9008600380f30042136480f8541021e0172010c0f3000e425a001c56f071900060108001006a017402c8003006a000400380b3000e000426c909680bb3f240038fc480b300d419686bf0042000402c82ed029616b468e89fb1a1a0b7c1d887ba80b32d8c8494035800203ca010c00105a9000e000876d000203cc0c580210832000a010c00101e600840c5402d84d24252010c02100020fac0168003006a01648468e9f213205e427c8eff13a612ec0768929124e46dc44480c3057227e202cc03500060084000805d010a0a8459d8111054a3f1a01ac1ad0005008600080f30316000c0168370800700044e483d90003008401a832d05da2c14000879d093627d40a58003012a155c0bb857e800700d435f832d00420bb402c8a6b0f3a052c1a6846912ba1b74001809d11d2051a02cc79b006b000c010805f006a13647ae40358042000c01a805f09b2020c1f78f8b18ba01fc0488f9306d621fc218807507ca016427982f50b161a142138fa5030e245425c85e115b102462d08f9513560dac43f809303d60ca413184951d9d01fe010800300be136403f4083800e055202fc0030106017c7ae40838042024437e91e3179a020a048c4110559017e010805f0361020e686836d0246028c10d883280bf000c4f1805e80ff001c7c7405f821e3dc201ac0350462008201ac035000600840578f5c806b008411880350122008201ac035091606c401040358006008401a80af1f2900d60108a810042001c0be402583da3ff2001c083006a008400184d9055200942c580599586156c03a8526804b01647fe40038042000c0a5858b065a0bb43ce82ef0d7e00d43cd8127069a11a405d4003804200d404181bd0006001c0ee813d00fe042c27e83ef180202942c5855b158615842f08d19154a18e433984450892111c225844d024209ac012854104fa452419384b71b3a367c4a040259cf63fd4012839f0492004402f40a5814a44b409083a71145042e0108035010606f4001800703ba04f403f846f1fc901fe27e83468007020c01a80210006162c2ad856113c613f403f8aa50896113448e900f024a3a1a03fc0830042000c2c5855b13c615e47f24003804200d404189e30006278c0528911228a13f41f78079021601fc743410b858a17d40038791028a28da001c083006a02948e58fe50042000c08590190d2203bc193410b8d1e06ca041c02101061e74582832d13ea126c00082ed0216052c4c7810f028e02540bb85570255052e19689a505d9042e01080830f3a126c130810a8177257411381e3118e44b40524083806a008404180bb0296136403a816300b243fa0b1c58b0ab6149c561414b873602ee01082a90175051625a85610fea156c46185168177020c4f1829c810700d401085a10106122c1cd805990fe130c37a80590ad5020e0108083017614040a2810f028e058487d4145806a0084280839b10fe19a419482ef06d616845fb898912220c5c8bb826303ca0acc11040bb806a00844f180bb0552247403c8cfb06b2043c83f8af501ae0c8c68a40bb855202ea092c747090622aa05dc5a10e0e043c4c4866b072a41ec39a873f1d360b2c77e40838176020c09290c5024a02ec0418021046243ea08ac3e50229049605d80830a020082041c02113c60aa41c482470007001c0b286ff040e1aac269800304de185404185348177008405d85010736024486240af815e0ab205dc709004202ec15480350042)))) (q (q (ReplayFast.packedGroup 6 0x1e402a8203030e000c018802b008e041c0508039000e01cc158809104f633cc1d6804b057e0b5c05280451dcd02960878111014200e40a5907280e7028401c81191eb9015605086f50149012e1d681228057028400d800300621bd4039802b16721424025804700aa05ec052c27904ee0aac13d8090814300dc086803700be01c457b817080b3016403c80030dea40fc04a803715e203a204ac0030dea413c024905c812329cc001405980361bd402c802880ab01cc0718cd301d5011e00d86f50a89011600186f515e2000c116889901da030c3a18a10803701144f1801b008a056c012c02903de0c0417d896e8037007c00d8003008a01e437a812515e2009402489e30e91006e00d804513c61bd42198156804b006c003804513c6011c012905c808f006c02280790dea283a00dc04513c6219c00d811302ad006e01b804513c6053c101801b008e02541b28055040601141b2800300f21bd40928af110ea0fb40188179079a12d405083fd0ff6158414780910fe20bbc1a58d0101ae0aac1b382cc812b01144f180030062025200dc04513c6053c00180310036025605d8094803700dc022820306ca015402280030062135400d8623014a0e9420a86510a1d055e37b907e829f053c022800300f21bd40928af10092278c089816e829f000c02280790dea0494578804913c6052c00f904e8297000c37a814a824b00dc02289e3145100d601b8034823304447cf40c1831242e205acb9b08590116022859080b307bc14b86ad19e6192c0e980b50c6608ec0fd830f00b102d6356829709e223c2001c0370005029e03c86db016a02660408730811f1b6c398817d0ffe0c942274081836e14142ec8062808310cc087905c800701140208003200e044c08c4041821e0462001c119021e011409280031fca001c02280410101000e0228e87024a00a400180450102034c7734003829e04640538029024a0d9402f807b07e2001c0ab807907da011437a8011000602047f88a6f201e10ac04786db14ea030439880f50e4a02620a7c1190052011418a4119824a1bd40148045023240fc219814981b642e208cc01f024a029c02286f50292053c08c84331ee1046605381250292053c022811900be064c1548fc08327001c02282a9209e417467a88d520f610ac842414f808a1bd426190728293011437a811109863f0208cc0450dee41fc12c811910cd049602286f51802130c0878c0481d303cc84b40bb956602ea053c071008a053c0538149024a0eda053c3ed029e01c437a8029008a064c06980a7077e2b9475e86db086629d42f680b301d1064e37b8071008a0efc760414f83260fb40388045077e053a053c195014e0a640f382cc832b33cc0b4864a832701140888c0082cf42bc1428f06808b278c01b803505c61bec00086c902ce011201ac0390069019600883db02a201920c6c10f1569062e0c581110d99062e3f28fc0831304447ee416f803e43220b2c01f1fc9036e08880da81e300dc84580392181036e06d8fdc809b013481a40db8226036c7d740c78af61a8c0638400815b14840b78575015a03c2068c4cf02de0864056c7310bc5010603c83f5098e0adc0b280d10081023e0088601011e02b400186f281a7216426d8d7d0db20a6c07d80d2830f2ce414d417d8b5218c204dc037013504b609690dc81f303e47cf4173874e043c1c14131886e04c404f86010022261a0b6c8e91ee105ae743810f1d3501de43a91cb00ee17fc561855d0b1615841a0413184d20c2c03e857b011e0e1c0984121861606a409041559d7a1dc47614153806e03ca097c037057904ae11a90a081d301cc07485ed0961033e06790cc824b0fbc1df40b9997202e2033c06714a1048e16982be82330444040411586d621fc5c98ab082130dac03a818481f31dc47d440d58cda1012062c32b0189033e3b790ce818b0d8c17640b18bfe0b62056c6ff06ae37da01bccbf060e0ba41d580191756092c01b845280db01b426780ac81472eb45d787f48007054c33d8002812b1bdc87140818dee4052023c6f72195006600e830700322eac17582e906b2342c1a2804680df0074183801917560a4c03780468033006414a806b13821a5435381f9066a09d41748343156e1982023c0471a1501be00e830d069e07fa01bc01d07a6054401b824c80b314a43b584850cfa352c47840519eba0c7c7d5404798f6183a00fc01f007207a401ac2e300bd007e02881f7003d00960878ff0803f01442bc801f07d21574272855b0862193c01291370afe18ac305891d0146348a012c0510af215742ad864f0b16139421886a50d561a4c2f089c3000e007c02f803508de182c0a38d1d0b520804315862710121a04095841305de011c22283df004a01640378081045e3c940f188cd22ba126425e84428103001c10a406f821e1f5202cc425122a246c49591bd00b243d42b584991f4212f476540598a260c640934025821e0092028c1e9025e01bc028807915ca1c1c08483e9012a130c5b6840501020efc02c80b1096a19b43b8810b02fa0b847a14081803e01440378707012a2db403c8ae50212033c06a808106d20312067c7070986101408991071f3e05cc117816b118d01be028806f156619ba040c70709aa188c0ef85e502da0a8a037c05100f22b9400f820300de02040668365018a) (q (ReplayFast.packedGroup 6 0x1c85880e30142008c02884f5012602e446e40a5897624bc4878bff014902860608fdd01c60fbc087903f0022497a00ac0c101c6005400390b10212011c050805108161532071c0c1000e42c408480471d4a038c0e890aa82130524154854c8117066c686406d8212022a007c00f00d9043601b8280821309a421b81d70051038e279821701c642e2050c0a10181041e034854c820b1c1c1e54101806e424a07dc74d06e902f656f80bd145503d617980f50ab9006e034801a810b0214003908681df1cf439b85370dcd03661f58b76814315e48ee855b0b16178405040cb9fae043c5599034809b42e4364804c817f0c2c05f87ac80d301a40cc836b0212032c62b8655059a0cec06c886081db122c03480cb83321b241b5810918ae195430286250c4e1fc42078303051e0452034c06903322d2c1f781790196060a04ac5630ee20252075ccd908620e7437640cb998219a41b582fd0472032a059cb89058a1c1c0e087310166035c14781948007000c2c140e98006100a071c0030299038600188b08193000c45c40c78006064204bc003012d030e0018c6a8163000c08240a980060902053c00318e502960018ca68143000c2b5409d80062b4a04ac00313b9024e00184c8811f000c45240878006256a03bc003113d01ce001849880cf000c0ec40479faa011c7ea810f0026136485b405b824204c2004c00916f5003600780090019002e0c2819f02fd002602d800b0012280a031c0031665016e004800b00de018c02d806700ee03ec0398abb0d3a00fc0b482ea80ef0fb434d804f021e012c1f787e480cf016c1768a5f05d20024005869d001e0d8406b8101051e02a413a81171a71016e17e83db00c601bc17482eb00b6012c1f7818a80b7019c1a2834300b5019e1d5800f023a035c1c2806680c70fb434d806f009e018c0c640738012002c1d983b501c101be34e84c280c71a5c34d823d0051015e001869080ab000c451405180e61832002c6b704ca1a8c134830b234a04a2000c3ef00ee001435b800100c63074063400180aa0004002807708563e9a000c0510eea01dc002800100aa298402b86691ee10006000823f00dd014602a88e8800b000c0438077000a023c03980550126001c451912d224a3e3c7d580511eba082c2d085e90e961fba048c6a107de1bfc34f891d058a029c45a875d099a34d2047c3730001021e002809d00ed0016002809100e5001603b800700020bec04786bb047e001435381f1012a0f04282853b09020f8c043832903e631fa04acb2b0dbe2012048c00300aa0244049803700be041402a8e768123001c01b805f00aa3e3c73b822d00c23e2c5db80ef0b16024417788ff03c60c64463887f225a2bbc20640918cd2096c1754077812201cc00f8076812300040f4807780ee01cc000896700ee01cc09a8000811f000409a8c6280ef01547c5803700be01540038f8f19ea3e8a031c67f00aa3ea202bc2ef00e600dc02f805507de3e2c02b8911239645dc02981e5050a025202bc073006e017c02a80071f1e33d417780a10b162b0c2ad856100ae024c7ae811f0b1e16740528423088a111c03b8063045209fc0a18daa80ef000c02a8f5d05de015c3b78d731ae2001c7c782831056079494a898b119a232446584c101863e5448c892d12aa194448e81b700ee1c6c3c989b1037e0b9419e813a80c700dc02f82ef000e01547ae809100ae1dbc7c786211cee35cc6b880b10bd625541cb831d136223fc0e5822700c6032494a84b9098a030c7ca8ecf094e12a43288533128e040404780d68193032446c88d110ea240c1fe87170f2502c6001803700be35cc6b8882909820ff453289071212242c8928919125a032438c87930abe26cc19e40a580aa001c7c7803700be015c7ae859d0b1e02443b78d731ae213b420e80a509d2241c485828304fe449449680c90abe26cc05881cb0bd620a43c940b180aa001c7c784ef1f2a02c40b640c9863a0abc10540a180aa00dc02f80071f1e0bbc4db842709da030c05080c9050a3b3c7ae810f03063dc2064c00303ca4a548bb877d12b5030e25a84b90fea3e52052d13307fa2dac7ca40a1800601541f782ef006e017c47b80959d9e3d740c1810f06910246115831b11fd01ce7c3805580aa0164000406f85f62c14196879d12ba101c17681f503aa0e0202cc1c3026d0156003804b1ef201547bb891303a23dea02ac04b00aa012c003848b1aa2000c025805907de01bc7bf848d1f0212e40038f79092e249c8a28929225a0834213406f8006122c02580071ef2032402580071aa1016602580591f0601bc1e38f7a80df012c02c8f83000e0de47bc405980963e143b780071ef209f402acf7b197a1e5a025c0370072017a001c6fb000500ae7e981112159006e7e9810f2061000e00d89e300361bd400180290056012c219854c8097000c014802b0181011e08890b2803700ac37a80030052087c7ea40038036000c01886ad00dd00ae00f804b008e00ac00180a100721bec024d0c500720184024404b8df6011c01580a10072434c0038049822243ba023c02b014200e4600404580720592015c003014200e437a807915e201140248165021e007c050814b005600e402c404580560284022814b003e30c2022c3f100f2028400186f515e200ac01c8ff10296043c04a402b8036) (ReplayFast.packedGroup 6 0x1e00a80370012122c003810f027a021c8bb8055224a002c334887f05de0c640f282b90415003e13e8008800f005400580390012122c039800f000e01b40674007801e01cc00a800b007200242458037000e0fbc0788787021e04f403a866910fe2824177919d0632020c51d80231d4d003e00a800b0072002424580370406001c1f7800f0022000403883bf021e04f407684c306d619a443f85151e4a1c045c982ef06320f841d18a9b003a437a008c00f0012122c01b839b001200540058039000e03b443f8f25063230cc052400f8012122c00a800b007200dc1f78cf500c2003c75f8011226e000400b810f0065003e00a800b00c2003c68e8b8900720fbc2158017000201c40f383bf02d6007635b8d1d17120024245805b0016005410184310cd221fc0628cd905de035c13d887905ba1bb43758445067e32dc27440178012122c00a800b007200dc12a80930976043c79f80ed0279003e004848b002a00dc055400b806e0082004c037008203cc00580090e0e00544f1801f09862e2400b8d5d00fa003c045801d021e405480b801b1dcd007677e9083003641fa007cb89002a278c6ae807d123a0d8438380790db617d42f684c3036e007c101800707de02cc02c894d005e020403f8219001e1fd405184790a5e0514032401780121c1c0058079002a278c261820301a6012c0478b9b02d600244f181310e0e130c03c83ef077e0244035400b8016005400489e300a2007c024891d08f2005c38380790db617b41548041009a068400e8001015a146c2b285f5127e22d43d9808b020a021403d842b09fa00947e08e9b1dfa420c83f847b098a0a14014849d173a2b543be8141082d00a65d28b8f15ae010c5d140258012278c0878ee7202a1314142802b093a00a2005c0150012278c028801f0092247423c80170e0e01e436d85ed055201340d085f5127e22d413d825f05b60a44044808b0016002403c8041002a041448e8479002e007400080ad0a360aa42b287070db61ecc4f182b109fa009474d8efd20fe11ec2628099093a2f0c5ea8ae100862f5a04cc0bd17c62f945718043889220a40214025808213f400a82b10012278c0878ee7004a4052005c00913c60144154800b2105022e00a89e3209e043c0b240898092002400e8001002a0aa4372807b93c601ae1bf907a802f0a3c00b405180121c1c02489e307de0a9c026807d026203dc6ae40498092002438389e3098605ca024c00900f21c1c04f85d900a1002e08790168013010401b80f3002a007c00a800900724312004c049002a010467a806b00aa002c03d83f10112002473d4089802a00dc024804119ea01ac02a800b00f601a41cd407b8082005401b83ef1e4e399c00891371db60004087813d08620f94063400b8082005403580c9088a02a4113808f234e2e2467a8049001600dc03d801b01120bbc17e81e504f6022c4538ff7021e04f41f280eb10fd022e035808f234e012400a804119ea002c00d808905de079413d803900b62e2407a807b006e1c04261813d021e0fc47fa8aeb0baa03bc39e875d17d6139a044c07b006e19a409e810f1fee3fd417583610cd20ba45c48015040610ac73d80111a160544197406b802a010467a83f10092016c01c803707de3acc05790f50012004435b842b1e5a44dc7fe90fb050a0004087813d086219a4177806a8093005401c80411ffa0124039c01f0029002e02d80150082002c8798cf5003e430a005c01500b601cc334887f05de0c6451d8eaf09861c0487b866905de21fc03a836b0862005401b820307de007c5c48069141a430c79586cb0a2a002c42d8251022e111407d407380b600dc09e810f1ff101ae0f280c7118d01060208007002a00dc848803921a5010638389e3000e010406f401d8e0e01e436d85f50986247423c801d0159012e0398014801300240458009002a00dc02f804b00d6001c034813d021e3d747f88ffd01d2095404490150e022e6c80780e108560e9a045c01500963f940348388811313d448d892f10c62ed453d4085816a005203fc099058901ce043845700a9019601b82030d6a03f202cc0790e0e0054101807f18b226b43fa401d8d060b142f680ff003901361ac891c808f1adc19287fd024d00ce0b0813c80572b540ac8a9080532b5c0ac8a92804b1314012849d152e0564571402595c2056454a401d856a140c073401b810e45dc14284c5006607943c4809c803302c400a400d80d6003200ac01900b2005200cc029002b006c00a8025042e011a00ac0250032005409e81130035005636480148037006c02640198056006400e80e507d628d4013806b00ea0c1c03282e904960bac1808648805700ac00dc007011601cc00d8f0680e702840f48025008e01ec050808b000e150404280a7215e059c25e84e523ba2e2421885e117f201cc0449174814f08c4050c025008e001c04590a90a8202847838fd3021e40c45d584c30cd2021438082ef074642ba050c08b000e006a049c0a7051a181a045c007004a011c04984f30142051c00a871305c62bdc1b681dd037a01ac045815e8143136400a409393ee0052007c28f001e1cc41624051800e1b6c3a78600802f005c06880ad0fea14cc620402580a20094065802500f2098400a4051804a036a00ac015020e3c3a00ac0152156042402384bb0182))) (q (ReplayFast.packedGroup 5 0x11140128023021500b600080190e02001400a8035000e0024005803700be0a1c19b80950053044c086836b0cd209a4781812b012d00660148015006a001c01b801900be0a84015836b11b60aac04791bd04160c6417382fd007d00ae002812f000d00660008029002a00d400384c306120062014c005000e002400580370d7a058a002c001002a00d4003800900160fac01880370e0e01e405d805f00962bc43b88773098600a435e80d9000a03e460e843708123e9c18c845502e90016443811321060014015907a805300041844007800200240058031002a00a401c80070e0e01e40258af10176130c0ae800100720fac35e80d9005a2dcc06a402d805a000430d402d8002221c60a802b845a0d5446882b110da0a7c11b8132800f00040148015007200dc803810f000d00a60008015006e0172004c03701e600b4014844d002a08b40158a2500ce28dc488891b0c32220c8bb91bd007a32740f082090b8a0ccc3c08377001100ae00a802d005200cc4638c9d05de00ac4dd80b68057113401783f90c3201544638c9d005608b40a1820911b2221c09c402b8f0208b4046803d110e220c46c8911118a082421283a106621f042dd8643005500ce2268015005200b401783f9045a44b44429125084a00f401d82090b76190c09f8033039e276c4f5403380023632017c22d089a241c4878875225a221489291a700ae109401e8209193a07843c085bb0c8604fc19987c106ee168c49182f6805b00a4226801502a61c8c11680c30f222a944838643110a449401e88c5041216fc09f833307421f04015c5a3064218f44a24029889a00a40618029089a154495740298a9611342a38062804b084460e91168007000c00a4023808e094a010c5530a9635e2005c015003e0004005802100d2063a005c021006e002c089806902790086010802319be10bc559842f006e0094848836b097602540164025885e009404b8458804b000400a8039023604b2011c001002a040401c90dc8043000421d401d822601a4138401780e201bc1df4011806a43fa007c11102262acc73c400b956610ba004c2f70ad224f44774007820604f2000c017002a0044005800f000e00241f78021016203840008071003a008a010c0090916016c010800100e2003c0088007001600541f7806100470efc7414021802a00440058cf5001e001c01c800904aa007480883a70856402a00ec0090916016a007c00f002f005400380450015003e00480150eea0044003800b00720fbc67a800f074e403c2159015002e0954000805300e20efc743400f801e004200bd15d10ea19340044011800e0054005803901bd) (q (ReplayFast.packedGroup 4 0x5401a8037019a01d40e640098006001c0048001002a00d400b818a8013000400a80350316002400a803508620f94261866910fe1c041778319153600048778f9f220e442c063892906b900260888217002a00d47fe40078002005401a87070986062a001c015006a000c0038eb31566044c74d4007802a00d400180071ce2044c0348e9a800700040018015006a055408d800101b9000e000800301ba000401b80031d3e0dac03482691cd23ae400d81611d6d000e0bb806902220044001817708c20dac03a8015006e017c1018ba9059a09ec168807700d20afc17786cb24c5000e007808722ee000c00481110023001c72e4009806e3a7473381130026130c334870105de32647564003850e00dc00580f3000600dc00e4007812e12ec0104005802a00dc01a80050012427c01180090032001400a8035000e00c401b820300a602c443a877303020fec1448011088a43d42fb82528047002400c8695000a005401a80070062158401180b103020c2c13487af0cd209b416480be8047001c2b18009000a00dc84e830b0cd200aa004c001000a005401a80070012002c01b80230ac6009402f8287005100960038023002a152c058402380321c0434c8015006a001c004800b07d600c401b8203005a014c05888750ee60fec89982892222) (ReplayFast.packedGroup 2 0x2a007c00a803500061de40008003002a00d48644003800a000c0038037001203cc0054009806e24ec02f4007800e000c004800b001e004400683e501350036013800d006e044c027836b00ea005401b82030449004601b86bd08320ce2007c00b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42784 : (runProg 6 (evenMask 217) (s42784,get4 s42784 0) p42784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h85 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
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
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s42784 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3092,(R Z7378 u75 75),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z4769,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨Z2340,Z6444,Z2340,Z2340⟩⟩,⟨⟨Z263,Z3341,Z7486,Z263⟩,⟨Z1112,Z5064,Z1112,Z1112⟩,⟨Z1866,Z5792,Z1866,Z1866⟩,⟨(R u112 Z2480 112),(R Z6774 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z391,Z3619,Z7818,Z391⟩,⟨(R u89 Z1338 89),Z5271,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2004,Z5980,Z2004,Z2004⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6954,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R Z666 u73 73),Z3823,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1535 32),Z5415,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u74 Z2178 74),(R Z6244 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2956,Z7102,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3155,Z7403,(R u65 Z71 65)⟩,⟨(R Z985 u81 81),Z4846,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5668,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2363 48),Z6578,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z289,Z3394,(R Z7551 u61 61),Z289⟩,⟨Z1137,Z5140,Z1137,Z1137⟩,⟨Z1901,Z5823,Z1901,Z1901⟩,⟨(R u113 Z2549 113),(R Z6805 u61 61),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3656,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1383 u25 25),Z5304,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2041 48),(R Z6028 u61 61),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2763,Z7006,Z2763,Z2763⟩⟩,⟨⟨Z721,Z3855,Z721,Z721⟩,⟨(R u32 Z1577 32),Z5482,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2209,(R Z6288 u75 75),Z2209,Z2209⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z173,Z3201,Z7444,Z173⟩,⟨Z1021,Z4882,Z1021,Z1021⟩,⟨Z1815,Z5706,Z1815,Z1815⟩,⟨(R u48 Z2405 48),Z6644,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3465,(R Z7740 u61 61),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z5189,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1941,Z5851,Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R Z6877 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u9 Z525 9),Z3719,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1440 96),Z5338,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u55 Z2789 55),Z7034,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R Z773 u75 75),Z3877,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1628 32),Z5541,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2253 48),Z6330,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3015,(R (R Z7306 u61 61) u75 75),Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z191,(R u48 (R u32 Z3280 32) 48),Z7462,Z191⟩,⟨(R u85 Z1071 85),Z4957,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1846,Z5760,Z1846,Z1846⟩,⟨(R u112 Z2437 112),Z6718,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z347,Z3514,Z7789,Z347⟩,⟨(R u96 Z1245 96),Z5226,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1968,Z5879,Z1968,Z1968⟩,⟨Z2671,(R Z6927 u75 75),Z2671,Z2671⟩⟩,⟨⟨(R u9 Z625 9),Z3771,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5381,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z2882,Z7069,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4720,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5563,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨(R Z3048 u121 121),(R Z7355 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3104,(R Z7383 u75 75),(R u65 Z27 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4780,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1754,Z5624,Z1754,Z1754⟩,⟨Z2344,Z6536,Z2344,Z2344⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3372,Z7494,(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1119 u21 21),Z5072,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1870,Z5801,Z1870,Z1870⟩,⟨(R u112 Z2484 112),Z6779,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z3635,Z7825,Z403⟩,⟨(R u89 Z1342 89),Z5277,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2016,Z5996,Z2016,Z2016⟩,⟨Z2734,Z6964,Z2734,Z2734⟩⟩,⟨⟨Z671,Z3828,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5451,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2183,(R Z6262 u75 75),Z2183,Z2183⟩,⟨Z2965,Z7130,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3175,Z7408,(R u65 Z126 65)⟩,⟨Z990,Z4854,Z990,Z990⟩,⟨Z1796,Z5679,Z1796,Z1796⟩,⟨(R u112 Z2377 112),Z6596,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z294,Z3432,Z7588,Z294⟩,⟨Z1147,Z5157,Z1147,Z1147⟩,⟨Z1912,Z5827,Z1912,Z1912⟩,⟨(R u113 Z2553 113),Z6849,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3663,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1397 89),Z5309,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2048 48),Z6042,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2775,Z7011,Z2775,Z2775⟩⟩,⟨⟨Z737,Z3859,Z737,Z737⟩,⟨(R u32 Z1582 32),Z5503,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2218,Z6298,Z2218,Z2218⟩,⟨(R Z2994 u121 121),(R Z7171 u61 61),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩⟩,⟨⟨⟨Z177,Z3210,Z7448,Z177⟩,⟨Z1025,Z4902,Z1025,Z1025⟩,⟨Z1820,Z5724,Z1820,Z1820⟩,⟨(R u48 Z2409 48),Z6664,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z330,Z3491,(R Z7753 u61 61),Z330⟩,⟨(R u32 Z1216 32),Z5198,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1950,Z5859,Z1950,Z1950⟩,⟨Z2646,Z6894,Z2646,Z2646⟩⟩,⟨⟨(R Z587 u10 10),Z3741,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1450 96),Z5353,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u9 Z2090 9),Z6092,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u55 Z2797 55),(R Z7054 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3881,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5548,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2260 48),Z6342,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3023 u51 51),(R Z7313 u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u112 (R u96 Z3306 96) 112),(R Z7467 u61 61),(R u65 Z225 65)⟩,⟨(R u85 Z1078 85),Z5007,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1851,Z5767,Z1851,Z1851⟩,⟨(R u48 Z2462 48),Z6724,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z351,Z3533,Z7797,Z351⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5234,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z1974,Z5934,Z1974,Z1974⟩,⟨Z2675,Z6932,Z2675,Z2675⟩⟩,⟨⟨Z634,Z3794,Z634,Z634⟩,⟨(R u85 Z1507 85),Z5391,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2159 u10 10),Z6148,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2890 u119 119),Z7075,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z920,Z4734,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5571,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2317,(R Z6398 u61 61),Z2317,Z2317⟩,⟨Z3054,(R Z7363 u75 75),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3140,(R Z7389 u75 75),(R u74 (R u65 Z63 65) 74)⟩,⟨Z969,Z4795,Z969,Z969⟩,⟨Z1759,Z5647,Z1759,Z1759⟩,⟨(R u48 Z2349 48),Z6546,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z277,Z3380,Z7531,Z277⟩,⟨(R u85 Z1125 85),Z5093,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6785,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3642,(R Z7836 u61 61),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u74 Z1349 74),Z5284,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2025,Z6006,Z2025,Z2025⟩,⟨Z2748,Z6992,Z2748,Z2748⟩⟩,⟨⟨(R Z693 u10 10),Z3832,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1559 96),Z5467,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2199,(R Z6270 u75 75),Z2199,Z2199⟩,⟨(R Z2971 u50 50),Z7145,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩⟩,⟨⟨⟨Z141,(R Z3181 u61 61),Z7414,Z141⟩,⟨Z999,Z4865,Z999,Z999⟩,⟨Z1800,Z5686,Z1800,Z1800⟩,⟨(R u112 Z2387 112),Z6608,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z298,Z3437,(R Z7604 u61 61),Z298⟩,⟨(R u55 Z1167 55),Z5166,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1922,Z5835,Z1922,Z1922⟩,⟨(R u113 Z2557 113),Z6861,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3672,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5323,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2064 112),Z6052,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2779,Z7017,Z2779,Z2779⟩⟩,⟨⟨Z741,Z3863,Z741,Z741⟩,⟨(R u96 Z1602 96),Z5508,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2232,Z6314,Z2232,Z2232⟩,⟨Z2998,(R Z7297 u75 75),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z183,(R Z3234 u61 61),Z7453,Z183⟩,⟨Z1034,Z4916,Z1034,Z1034⟩,⟨Z1828,Z5745,Z1828,Z1828⟩,⟨(R u112 Z2429 112),Z6684,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3498,Z7769,Z334⟩,⟨(R u96 Z1229 96),Z5205,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1955,Z5865,Z1955,Z1955⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6917 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z605 74),Z3760,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1457 96),Z5360,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u9 Z2099 9),(R Z6108 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7060 u75 75),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4124,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5555,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2274 112),Z6350,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3034,(R Z7322 u75 75),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3320,Z7472,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5028,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1856,Z5776,Z1856,Z1856⟩,⟨(R u112 Z2472 112),(R Z6730 u61 61),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z366,Z3579,Z7803,Z366⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨(R u55 Z1980 55),Z5955,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2679,Z6938,Z2679,Z2679⟩⟩,⟨⟨Z648,Z3810,Z648,Z648⟩,⟨(R u85 Z1512 85),Z5399,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2167,(R Z6165 u61 61),Z2167,Z2167⟩,⟨(R u49 Z2901 49),(R Z7081 u61 61),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z924,Z4753,Z924,Z924⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨Z2328,Z6414,Z2328,Z2328⟩,⟨Z3067,(R (R Z7369 u61 61) u75 75),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3151,(R (R Z7397 u61 61) u75 75),(R u65 Z67 65)⟩,⟨Z979,Z4822,Z979,Z979⟩,⟨Z1763,Z5652,Z1763,Z1763⟩,⟨(R u48 Z2359 48),Z6564,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z285,Z3388,Z7539,Z285⟩,⟨(R u85 Z1130 85),Z5111,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5814,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2511 113),Z6790,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3649,(R Z7852 u61 61),(R u74 Z498 74)⟩,⟨Z1360,Z5291,Z1360,Z1360⟩,⟨(R Z2029 u119 119),Z6020,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2755 u50 50),Z6998,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u74 Z702 74),Z3849,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z5474,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2204,(R Z6282 u75 75),Z2204,Z2204⟩,⟨Z2986,Z7153,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z161,Z3190,Z7418,Z161⟩,⟨Z1016,Z4874,Z1016,Z1016⟩,⟨Z1811,Z5697,Z1811,Z1811⟩,⟨Z2401,(R Z6628 u61 61),Z2401,Z2401⟩⟩,⟨⟨Z309,Z3455,(R Z7617 u61 61),Z309⟩,⟨(R u85 Z1185 85),Z5183,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1930,Z5846,Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6866,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u9 Z516 9),Z3708,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1426 32),Z5333,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2071 112),Z6072,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2783,Z7022,Z2783,Z2783⟩⟩,⟨⟨Z748,Z3873,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5529,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2240 u75 75),Z6322,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3006,(R Z7301 u75 75),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z187,(R Z3261 u119 119),Z7458,Z187⟩,⟨Z1039,Z4940,Z1039,Z1039⟩,⟨Z1839,Z5752,Z1839,Z1839⟩,⟨(R u112 Z2433 112),(R Z6710 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z343,Z3505,Z7779,Z343⟩,⟨(R u96 Z1238 96),Z5217,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨Z2664,(R Z6923 u75 75),Z2664,Z2664⟩⟩,⟨⟨(R u9 Z619 9),Z3764,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5374,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R Z2130 u121 121),Z6120,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u55 Z2843 55),(R Z7065 u75 75),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5559,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2281 112),Z6366,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3044,(R Z7329 u75 75),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3333,Z7477,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5055,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1860,Z5785,Z1860,Z1860⟩,⟨(R u112 Z2476 112),(R Z6764 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z379,Z3615,Z7810,Z379⟩,⟨(R Z1333 u10 10),Z5260,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u55 Z1993 55),(R Z5966 u75 75),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u49 Z2687 49),Z6943,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z659,Z3817,Z659,Z659⟩,⟨(R u32 Z1531 32),Z5409,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u74 Z2171 74),(R Z6236 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2949,Z7098,Z2949,Z2949⟩⟩,⟨⟨(R Z930 u81 81),Z4760,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5584,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2334,Z6426,Z2334,Z2334⟩,⟨Z3080,(R Z7374 u75 75),Z3080,Z3080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3093,(R Z7380 u75 75),(R u65 Z20 65)⟩,⟨Z936,Z4774,Z936,Z936⟩,⟨Z1751,Z5613,Z1751,Z1751⟩,⟨Z2341,(R Z6446 u61 61),Z2341,Z2341⟩⟩,⟨⟨Z267,Z3351,(R Z7487 u61 61),Z267⟩,⟨Z1113,Z5065,Z1113,Z1113⟩,⟨Z1867,Z5793,Z1867,Z1867⟩,⟨(R u112 Z2481 112),(R Z6776 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z392,Z3620,Z7820,Z392⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5272,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2007,Z5990,Z2007,Z2007⟩,⟨(R u113 Z2724 113),Z6956,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3824,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z5416,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2179,(R Z6254 u75 75),Z2179,Z2179⟩,⟨Z2958,Z7104,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3156 u121 121),Z7404,(R u65 Z115 65)⟩,⟨(R Z986 u81 81),Z4848,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5669,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2364 48),Z6580,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z291,Z3395,(R Z7560 u61 61),Z291⟩,⟨Z1138,Z5143,Z1138,Z1138⟩,⟨Z1905,Z5824,Z1905,Z1905⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3658,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1388 89),Z5305,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2044 48),Z6032,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2764,Z7007,Z2764,Z2764⟩⟩,⟨⟨Z724,Z3856,Z724,Z724⟩,⟨(R u32 Z1578 32),Z5486,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2212,(R (R Z6290 u61 61) u75 75),Z2212,Z2212⟩,⟨Z2991,(R Z7162 u61 61),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z174,Z3206,Z7445,Z174⟩,⟨Z1022,Z4888,Z1022,Z1022⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u48 Z2406 48),Z6648,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3467,Z7745,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5191,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1942,Z5852,Z1942,Z1942⟩,⟨(R Z2626 u119 119),(R Z6882 u61 61),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u9 Z528 9),Z3722,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1444 96),Z5339,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨(R u55 Z2790 55),(R Z7035 u61 61),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z774,Z3878,Z774,Z774⟩,⟨(R u32 Z1633 32),Z5542,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2254 48),Z6332,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3018,(R Z7310 u75 75),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z192,(R u48 (R u32 Z3283 32) 48),Z7463,Z192⟩,⟨(R u85 Z1072 85),Z4992,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1847,Z5764,Z1847,Z1847⟩,⟨(R u48 Z2456 48),Z6721,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z348,Z3515,(R Z7790 u61 61),Z348⟩,⟨(R u96 Z1247 96),Z5227,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1969,Z5882,Z1969,Z1969⟩,⟨Z2672,(R Z6929 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z628,Z3773,Z628,Z628⟩,⟨(R u89 Z1504 89),Z5386,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2144,Z6140,Z2144,Z2144⟩,⟨Z2885,Z7072,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4728,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5564,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2300,Z6384,Z2300,Z2300⟩,⟨(R Z3049 u121 121),(R Z7356 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3133,(R Z7385 u75 75),(R u65 Z30 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4789,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1755,Z5631,Z1755,Z1755⟩,⟨Z2345,Z6540,Z2345,Z2345⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3373,Z7522,(R (R Z272 u2 2) u5 5)⟩,⟨Z1121,Z5078,Z1121,Z1121⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z6780,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z404,Z3637,(R Z7826 u61 61),Z404⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5280,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2018,Z6000,Z2018,Z2018⟩,⟨Z2742,Z6968,Z2742,Z2742⟩⟩,⟨⟨Z679,Z3829,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2189,(R Z6266 u75 75),Z2189,Z2189⟩,⟨(R Z2967 u50 50),(R Z7136 u61 61),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3176,Z7409,(R u65 Z127 65)⟩,⟨Z991,Z4860,Z991,Z991⟩,⟨Z1797,Z5681,Z1797,Z1797⟩,⟨(R u112 Z2378 112),(R Z6598 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z295,Z3433,(R Z7596 u61 61),Z295⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1918,Z5832,Z1918,Z1918⟩,⟨(R u113 Z2554 113),(R Z6855 u61 61),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3665,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1399 89),Z5311,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2050 48),Z6044,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2776,Z7013,Z2776,Z2776⟩⟩,⟨⟨Z738,Z3860,Z738,Z738⟩,⟨(R u96 Z1599 96),Z5504,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2226,Z6300,Z2226,Z2226⟩,⟨(R Z2995 u121 121),(R Z7172 u61 61),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩⟩,⟨⟨⟨Z178,Z3211,Z7450,Z178⟩,⟨Z1027,Z4903,Z1027,Z1027⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨(R u48 Z2410 48),Z6668,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z331,Z3493,(R Z7762 u61 61),Z331⟩,⟨(R u32 Z1218 32),Z5202,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1951,Z5861,Z1951,Z1951⟩,⟨Z2647,Z6895,Z2647,Z2647⟩⟩,⟨⟨(R Z588 u10 10),Z3756,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5355,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u9 Z2093 9),(R Z6098 u61 61),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u55 Z2807 55),(R Z7055 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3885,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5549,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2261 48),Z6344,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3025 u51 51),(R Z7315 u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R u112 (R u96 Z3309 96) 112),Z7468,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1082 85),Z5015,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1852,Z5770,Z1852,Z1852⟩,⟨(R u48 Z2465 48),Z6726,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z352,Z3564,Z7798,Z352⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5242,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z1976,Z5942,Z1976,Z1976⟩,⟨Z2676,Z6933,Z2676,Z2676⟩⟩,⟨⟨(R u9 Z637 9),Z3797,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5393,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R Z2162 u10 10),Z6152,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2891 u119 119),Z7076,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z921,Z4742,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5573,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2318 u61 61),(R Z6400 u61 61),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3055,(R Z7364 u75 75),Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3141,(R Z7390 u75 75),(R u65 Z64 65)⟩,⟨Z970,Z4798,Z970,Z970⟩,⟨Z1760,Z5648,Z1760,Z1760⟩,⟨(R u48 Z2350 48),Z6548,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z281,Z3382,Z7532,Z281⟩,⟨(R u85 Z1126 85),Z5094,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1892 u33 33),Z5811,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2506 113),Z6786,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3644,(R Z7841 u61 61),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u74 Z1350 74),Z5287,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2026 u119 119),Z6008,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2749,Z6994,Z2749,Z2749⟩⟩,⟨⟨(R Z694 u10 10),Z3842,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5470,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2200,(R Z6272 u75 75),Z2200,Z2200⟩,⟨(R Z2972 u50 50),Z7150,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩⟩,⟨⟨⟨Z158,(R Z3182 u61 61),Z7415,Z158⟩,⟨Z1005,Z4867,Z1005,Z1005⟩,⟨Z1808,Z5692,Z1808,Z1808⟩,⟨(R u112 Z2388 112),Z6612,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z299,Z3451,Z7605,Z299⟩,⟨(R u85 Z1175 85),Z5167,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1923,Z5836,Z1923,Z1923⟩,⟨(R u113 Z2558 113),(R Z6862 u61 61),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z511 74),Z3675,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1419 32),Z5326,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2065 112),Z6062,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2780,Z7019,Z2780,Z2780⟩⟩,⟨⟨Z742,Z3864,Z742,Z742⟩,⟨(R u96 Z1603 96),Z5513,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2236,Z6316,Z2236,Z2236⟩,⟨Z2999,(R Z7298 u75 75),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z184,Z3250,Z7454,Z184⟩,⟨Z1036,Z4921,Z1036,Z1036⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨(R u112 Z2430 112),(R Z6688 u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z336,Z3500,(R Z7775 u61 61),Z336⟩,⟨(R u96 Z1232 96),Z5211,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6918 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z606 74),Z3761,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u9 Z2102 9),Z6110,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7061 u75 75),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4220,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5556,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2275 112),Z6352,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,(R Z7323 u75 75),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3326,(R Z7473 u61 61),(R u65 Z233 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5035,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1857,Z5778,Z1857,Z1857⟩,⟨(R u112 Z2473 112),Z6738,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z375,Z3589,Z7805,Z375⟩,⟨Z1325,Z5255,Z1325,Z1325⟩,⟨(R u55 Z1989 55),Z5956,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2680,Z6939,Z2680,Z2680⟩⟩,⟨⟨Z652,Z3811,Z652,Z652⟩,⟨(R u32 Z1522 32),Z5404,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2168,(R Z6167 u61 61),Z2168,Z2168⟩,⟨(R u49 Z2907 49),Z7087,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z925,Z4755,Z925,Z925⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨Z2330,Z6416,Z2330,Z2330⟩,⟨Z3075,(R Z7370 u75 75),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3152 u121 121),Z7398,(R u65 Z68 65)⟩,⟨Z980,Z4825,Z980,Z980⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u48 Z2360 48),(R Z6568 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z286,Z3390,Z7540,Z286⟩,⟨(R u85 Z1131 85),Z5114,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5815,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2513 113),(R Z6792 u61 61),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3651,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1368,Z5293,Z1368,Z1368⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R Z2756 u50 50),Z6999,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 Z704 74),Z3850,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1574 32),Z5478,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2205,(R Z6284 u75 75),Z2205,Z2205⟩,⟨Z2987,Z7155,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3191,Z7420,(R (R Z164 u2 2) u3 3)⟩,⟨Z1017,Z4875,Z1017,Z1017⟩,⟨Z1812,Z5702,Z1812,Z1812⟩,⟨(R u48 Z2402 48),Z6630,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z310,Z3456,(R Z7622 u61 61),Z310⟩,⟨(R u85 Z1186 85),Z5184,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1931,Z5847,Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6867,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z3710,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5334,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2073 112),Z6073,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2784,Z7028,Z2784,Z2784⟩⟩,⟨⟨Z765,Z3874,Z765,Z765⟩,⟨(R u96 Z1607 96),Z5531,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2243 48),Z6324,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3009,(R Z7302 u75 75),Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z188,(R Z3262 u119 119),Z7459,Z188⟩,⟨Z1040,Z4942,Z1040,Z1040⟩,⟨Z1843,Z5757,Z1843,Z1843⟩,⟨(R u112 Z2434 112),(R Z6712 u61 61),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z344,Z3506,Z7780,Z344⟩,⟨(R u96 Z1241 96),Z5218,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1960,Z5870,Z1960,Z1960⟩,⟨Z2668,(R Z6924 u75 75),Z2668,Z2668⟩⟩,⟨⟨Z621,Z3765,Z621,Z621⟩,⟨(R u89 Z1498 89),Z5376,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6130,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2866,(R Z7066 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z894,Z4588,Z894,Z894⟩,⟨(R u96 Z1652 96),Z5560,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2285 112),Z6372,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3045,(R Z7330 u75 75),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z247,Z3335,(R Z7478 u61 61),Z247⟩,⟨Z1095,Z5056,Z1095,Z1095⟩,⟨Z1863,Z5786,Z1863,Z1863⟩,⟨(R u112 Z2477 112),(R Z6771 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z380,Z3616,(R Z7811 u61 61),Z380⟩,⟨(R u89 Z1335 89),Z5263,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u55 Z1994 55),(R Z5968 u75 75),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6944,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z660,Z3818,Z660,Z660⟩,⟨(R u32 Z1532 32),Z5412,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u74 Z2172 74),(R Z6238 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2950,Z7099,Z2950,Z2950⟩⟩,⟨⟨(R Z931 u81 81),Z4762,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5585,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2336,Z6428,Z2336,Z2336⟩,⟨Z3086,(R Z7375 u75 75),Z3086,Z3086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3101,(R Z7381 u75 75),(R u65 Z23 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4775,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1752,Z5616,Z1752,Z1752⟩,⟨Z2342,(R Z6448 u61 61),Z2342,Z2342⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3352,(R Z7488 u61 61),(R (R Z268 u2 2) u5 5)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z1868,Z5794,Z1868,Z1868⟩,⟨(R u112 Z2482 112),(R Z6777 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z398,Z3632,Z7821,Z398⟩,⟨(R u89 Z1340 89),Z5274,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2010,Z5992,Z2010,Z2010⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6961,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z669 u73 73),Z3826,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),Z5417,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u74 Z2180 74),(R Z6258 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2959,Z7105,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3157 u121 121),Z7405,(R u65 Z117 65)⟩,⟨(R Z988 u81 81),Z4850,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5671,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2375 112),Z6584,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z292,Z3397,(R Z7565 u61 61),Z292⟩,⟨Z1139,Z5147,Z1139,Z1139⟩,⟨Z1906,Z5825,Z1906,Z1906⟩,⟨(R u113 Z2551 113),(R Z6817 u61 61),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3660,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1390 89),Z5306,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2045 48),(R Z6038 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2771,(R Z7008 u61 61),Z2771,Z2771⟩⟩,⟨⟨Z735,Z3857,Z735,Z735⟩,⟨(R u32 Z1580 32),Z5487,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2214,(R (R Z6292 u61 61) u75 75),Z2214,Z2214⟩,⟨Z2992,Z7165,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z175,Z3207,Z7446,Z175⟩,⟨Z1023,Z4900,Z1023,Z1023⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u48 Z2407 48),(R Z6652 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3488,(R Z7747 u61 61),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z5192,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1943,Z5857,Z1943,Z1943⟩,⟨Z2628,(R Z6883 u61 61),Z2628,Z2628⟩⟩,⟨⟨Z531,Z3724,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5348,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2086,Z6084,Z2086,Z2086⟩,⟨(R u55 Z2795 55),(R Z7036 u61 61),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z775 u75 75),Z3879,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1636 32),Z5543,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2255 48),Z6338,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3020 u51 51),(R Z7311 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩⟩,⟨⟨⟨Z193,(R u48 (R u32 Z3284 32) 48),Z7465,Z193⟩,⟨(R u85 Z1076 85),Z5001,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1848,Z5765,Z1848,Z1848⟩,⟨(R u48 Z2457 48),Z6722,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z349,Z3528,Z7794,Z349⟩,⟨(R u89 Z1281 89),Z5230,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1971,(R Z5891 u75 75),Z1971,Z1971⟩,⟨Z2673,(R Z6930 u75 75),Z2673,Z2673⟩⟩,⟨⟨(R u9 Z630 9),Z3774,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u89 Z1505 89),Z5388,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2150,Z6144,Z2150,Z2150⟩,⟨(R Z2887 u119 119),Z7073,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4732,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5565,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2308,Z6392,Z2308,Z2308⟩,⟨(R Z3051 u121 121),(R (R Z7361 u61 61) u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3134,(R Z7386 u75 75),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z967,Z4793,Z967,Z967⟩,⟨Z1756,Z5634,Z1756,Z1756⟩,⟨Z2346,Z6542,Z2346,Z2346⟩⟩,⟨⟨Z275,Z3375,Z7524,Z275⟩,⟨(R u85 Z1122 85),Z5083,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1873,Z5805,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z6783,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z405,Z3639,(R Z7831 u61 61),Z405⟩,⟨(R u74 Z1347 74),Z5281,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2021,Z6002,Z2021,Z2021⟩,⟨Z2743,Z6969,Z2743,Z2743⟩⟩,⟨⟨Z680,Z3830,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5459,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2193,(R Z6267 u75 75),Z2193,Z2193⟩,⟨(R Z2968 u50 50),Z7138,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3177,(R Z7410 u61 61),(R u65 Z130 65)⟩,⟨Z992,Z4862,Z992,Z992⟩,⟨Z1798,Z5683,Z1798,Z1798⟩,⟨(R u112 Z2385 112),(R Z6600 u61 61),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z296,Z3434,Z7598,Z296⟩,⟨(R u55 Z1155 55),Z5161,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3668,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1401 89),Z5312,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2058 112),Z6046,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2777,(R Z7015 u61 61),Z2777,Z2777⟩⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,⟨(R u96 Z1600 96),Z5505,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2227,Z6310,Z2227,Z2227⟩,⟨(R Z2996 u121 121),(R Z7293 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩⟩,⟨⟨⟨Z179,(R u55 Z3228 55),Z7451,Z179⟩,⟨Z1029,Z4912,Z1029,Z1029⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨(R u48 Z2411 48),(R Z6672 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z332,Z3495,(R Z7767 u61 61),Z332⟩,⟨(R u32 Z1219 32),Z5203,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1953,Z5862,Z1953,Z1953⟩,⟨Z2648,Z6896,Z2648,Z2648⟩⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2095,(R Z6100 u61 61),Z2095,Z2095⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7058 u75 75),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3886,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5550,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2269 112),(R Z6346 u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3031,(R Z7318 u75 75),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u112 (R u96 Z3310 96) 112),Z7469,(R u65 Z227 65)⟩,⟨(R u85 Z1083 85),Z5020,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1853,Z5773,Z1853,Z1853⟩,⟨(R u48 Z2469 48),Z6728,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z354,Z3566,Z7801,Z354⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5248,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z1977,(R Z5950 u61 61),Z1977,Z1977⟩,⟨Z2677,Z6936,Z2677,Z2677⟩⟩,⟨⟨Z646,Z3799,Z646,Z646⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5394,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨Z2892,Z7077,Z2892,Z2892⟩⟩,⟨⟨Z922,Z4745,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5574,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2326,Z6410,Z2326,Z2326⟩,⟨Z3056,(R Z7365 u75 75),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3145,(R (R Z7391 u61 61) u75 75),(R u65 Z65 65)⟩,⟨Z971,Z4816,Z971,Z971⟩,⟨Z1761,Z5649,Z1761,Z1761⟩,⟨(R u48 Z2351 48),Z6552,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z282,Z3384,Z7536,Z282⟩,⟨(R u85 Z1127 85),Z5106,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5812,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2507 113),Z6787,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3645,(R Z7847 u61 61),(R u74 Z496 74)⟩,⟨Z1351,Z5288,Z1351,Z1351⟩,⟨(R Z2027 u119 119),Z6012,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2750,Z6995,Z2750,Z2750⟩⟩,⟨⟨Z695,Z3847,Z695,Z695⟩,⟨(R u96 Z1561 96),Z5472,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2202,(R Z6274 u75 75),Z2202,Z2202⟩,⟨Z2984,(R Z7151 u61 61),Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z159,Z3184,Z7416,Z159⟩,⟨Z1014,Z4868,Z1014,Z1014⟩,⟨Z1809,Z5694,Z1809,Z1809⟩,⟨(R u112 Z2389 112),Z6620,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z300,Z3452,Z7610,Z300⟩,⟨(R u85 Z1177 85),Z5171,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨Z2574,Z6863,Z2574,Z2574⟩⟩,⟨⟨(R u9 Z513 9),Z3703,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1420 32),Z5330,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2067 112),Z6064,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2781,Z7020,Z2781,Z2781⟩⟩,⟨⟨Z743,Z3866,Z743,Z743⟩,⟨(R u96 Z1604 96),Z5524,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2237 u75 75),Z6318,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3000,(R Z7299 u75 75),Z3000,Z3000⟩⟩⟩,⟨⟨⟨Z185,(R Z3258 u119 119),Z7455,Z185⟩,⟨Z1037,Z4927,Z1037,Z1037⟩,⟨Z1834,Z5749,Z1834,Z1834⟩,⟨(R u112 Z2431 112),Z6704,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z341,Z3501,Z7776,Z341⟩,⟨(R u96 Z1235 96),Z5213,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1957,Z5867,Z1957,Z1957⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6919 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z616 u75 75),Z3762,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5368,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2104 u33 33),Z6112,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2840,(R Z7062 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4236,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5557,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2279 112),Z6362,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3042,(R Z7324 u75 75),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3328,Z7474,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5041,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨(R u112 Z2474 112),Z6742,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z377,Z3595,(R Z7807 u61 61),Z377⟩,⟨(R Z1329 u25 25),Z5257,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨Z2681,Z6940,Z2681,Z2681⟩⟩,⟨⟨Z653,Z3813,Z653,Z653⟩,⟨(R u32 Z1523 32),Z5405,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u74 Z2169 74),(R Z6168 u61 61),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨Z926,Z4756,Z926,Z926⟩,⟨(R (R Z1733 u33 33) u50 50),Z5581,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2332,Z6420,Z2332,Z2332⟩,⟨Z3077,(R Z7371 u75 75),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3153 u121 121),Z7401,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z983 u81 81),Z4829,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z5662,Z1770,Z1770⟩,⟨(R u48 Z2361 48),Z6572,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z287,Z3392,Z7543,Z287⟩,⟨Z1133,Z5137,Z1133,Z1133⟩,⟨Z1899,Z5816,Z1899,Z1899⟩,⟨(R u113 Z2516 113),Z6798,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3653,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨(R u48 Z2032 48),Z6024,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2757 u50 50),Z7002,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z706,Z3852,Z706,Z706⟩,⟨(R u32 Z1575 32),Z5479,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2207,(R Z6285 u75 75),Z2207,Z2207⟩,⟨Z2988,Z7156,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3192,Z7421,(R (R Z165 u2 2) u3 3)⟩,⟨Z1018,Z4879,Z1018,Z1018⟩,⟨Z1813,Z5704,Z1813,Z1813⟩,⟨(R u48 Z2403 48),Z6632,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z320,Z3458,(R Z7626 u61 61),Z320⟩,⟨(R u85 Z1188 85),Z5185,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1934,Z5848,Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R Z6868 u61 61),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z519,Z3713,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5336,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2074 112),Z6075,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2785,Z7029,Z2785,Z2785⟩⟩,⟨⟨(R Z771 u75 75),Z3875,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2248 48),Z6326,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3011,(R Z7304 u75 75),Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z189,Z3264,(R Z7460 u61 61),Z189⟩,⟨Z1041,Z4946,Z1041,Z1041⟩,⟨Z1844,Z5758,Z1844,Z1844⟩,⟨(R u112 Z2435 112),(R Z6715 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z345,Z3510,(R Z7781 u61 61),Z345⟩,⟨(R u96 Z1242 96),Z5220,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1962,Z5871,Z1962,Z1962⟩,⟨Z2669,(R Z6925 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z622,Z3767,Z622,Z622⟩,⟨(R u89 Z1499 89),Z5377,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6132,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2878,(R (R Z7067 u61 61) u75 75),Z2878,Z2878⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4620,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1653 96),Z5561,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2286 112),Z6374,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3046 u121 121),(R (R Z7331 u61 61) u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩⟩,⟨⟨⟨Z261,Z3337,Z7480,Z261⟩,⟨Z1107,Z5058,Z1107,Z1107⟩,⟨Z1864,Z5787,Z1864,Z1864⟩,⟨(R u112 Z2478 112),(R Z6772 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z386,Z3617,(R Z7816 u61 61),Z386⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5267,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u55 Z1996 55),Z5970,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2712 113),(R Z6945 u61 61),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z664,Z3820,Z664,Z664⟩,⟨(R u32 Z1533 32),Z5413,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2176,(R Z6240 u75 75),Z2176,Z2176⟩,⟨Z2952,Z7100,Z2952,Z2952⟩⟩,⟨⟨(R Z932 u81 81),Z4767,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5586,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2338,Z6432,Z2338,Z2338⟩,⟨Z3087,(R (R Z7376 u61 61) u75 75),Z3087,Z3087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3103,(R (R Z7382 u61 61) u75 75),(R u65 Z24 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4779,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1753,Z5621,Z1753,Z1753⟩,⟨Z2343,Z6534,Z2343,Z2343⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3357,Z7492,(R (R Z269 u2 2) u5 5)⟩,⟨Z1115,Z5069,Z1115,Z1115⟩,⟨Z1869,Z5798,Z1869,Z1869⟩,⟨(R u112 Z2483 112),(R (R Z6778 u61 61) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z401,Z3633,(R Z7822 u61 61),Z401⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5276,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2014,Z5994,Z2014,Z2014⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6962,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z3827,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),Z5434,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u74 Z2182 74),(R Z6260 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2962,(R Z7106 u61 61),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3158,Z7406,(R u65 Z118 65)⟩,⟨Z989,Z4851,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5677,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2376 112),Z6592,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z293,Z3399,(R Z7566 u61 61),Z293⟩,⟨Z1140,Z5156,Z1140,Z1140⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R u113 Z2552 113),(R Z6847 u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3661,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1395,Z5308,Z1395,Z1395⟩,⟨(R u48 Z2047 48),(R Z6040 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2774,Z7010,Z2774,Z2774⟩⟩,⟨⟨Z736,Z3858,Z736,Z736⟩,⟨(R u32 Z1581 32),Z5490,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R Z2993 u121 121),(R Z7166 u61 61),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩⟩,⟨⟨⟨Z176,Z3208,Z7447,Z176⟩,⟨Z1024,Z4901,Z1024,Z1024⟩,⟨Z1819,Z5720,Z1819,Z1819⟩,⟨(R u48 Z2408 48),Z6656,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z329,Z3489,Z7752,Z329⟩,⟨(R u32 Z1215 32),Z5196,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1948,Z5858,Z1948,Z1948⟩,⟨Z2645,Z6888,Z2645,Z2645⟩⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,⟨(R u96 Z1446 96),Z5351,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u9 Z2087 9),Z6089,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u55 Z2796 55),(R Z7053 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5547,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2259 48),Z6340,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3021 u51 51),(R Z7312 u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u112 (R u96 Z3300 96) 112),Z7466,(R u65 Z221 65)⟩,⟨(R u85 Z1077 85),Z5003,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1850,Z5766,Z1850,Z1850⟩,⟨(R u48 Z2461 48),Z6723,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z350,Z3531,(R Z7795 u61 61),Z350⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5231,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z1972,Z5930,Z1972,Z1972⟩,⟨Z2674,(R (R Z6931 u61 61) u75 75),Z2674,Z2674⟩⟩,⟨⟨(R u9 Z631 9),Z3793,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u85 Z1506 85),Z5389,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2158 u10 10),Z6146,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2888 u119 119),Z7074,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4733,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5568,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2313,Z6396,Z2313,Z2313⟩,⟨Z3052,(R Z7362 u75 75),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3139,(R (R Z7387 u61 61) u75 75),(R u65 Z62 65)⟩,⟨Z968,Z4794,Z968,Z968⟩,⟨Z1757,Z5643,Z1757,Z1757⟩,⟨Z2347,Z6544,Z2347,Z2347⟩⟩,⟨⟨Z276,Z3378,(R Z7530 u61 61),Z276⟩,⟨(R u85 Z1124 85),Z5087,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1874,Z5807,Z1874,Z1874⟩,⟨(R u49 Z2499 49),Z6784,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3641,(R Z7832 u61 61),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨(R Z2024 u119 119),Z6004,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2744,(R Z6970 u61 61),Z2744,Z2744⟩⟩,⟨⟨(R Z692 u10 10),Z3831,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),Z5465,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2198,(R Z6268 u75 75),Z2198,Z2198⟩,⟨(R Z2970 u50 50),(R Z7144 u61 61),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z3179 u61 61),Z7413,(R Z139 u75 75)⟩,⟨Z993,Z4863,Z993,Z993⟩,⟨Z1799,Z5684,Z1799,Z1799⟩,⟨(R u112 Z2386 112),Z6604,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z297,Z3436,Z7600,Z297⟩,⟨(R u55 Z1166 55),Z5164,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1920,Z5834,Z1920,Z1920⟩,⟨(R u113 Z2556 113),Z6860,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3670,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R Z1411 u75 75),Z5317,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2061 112),Z6048,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2778,Z7016,Z2778,Z2778⟩⟩,⟨⟨Z740,Z3862,Z740,Z740⟩,⟨(R u96 Z1601 96),Z5507,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2229,Z6312,Z2229,Z2229⟩,⟨(R Z2997 u121 121),(R Z7294 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩⟩,⟨⟨⟨Z180,(R u55 Z3229 55),(R Z7452 u61 61),Z180⟩,⟨Z1031,Z4913,Z1031,Z1031⟩,⟨Z1827,Z5744,Z1827,Z1827⟩,⟨(R u112 Z2428 112),Z6680,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z333,Z3496,(R Z7768 u61 61),Z333⟩,⟨(R u32 Z1221 32),Z5204,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1954,Z5863,Z1954,Z1954⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6900 u61 61),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z591 u10 10),Z3759,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5359,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u9 Z2096 9),(R Z6106 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7059 u75 75),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4016,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5551,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2273 112),(R Z6348 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3032,(R (R Z7319 u61 61) u75 75),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3318,Z7471,(R u65 Z231 65)⟩,⟨(R u85 Z1084 85),Z5024,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z1854,Z5775,Z1854,Z1854⟩,⟨(R u48 Z2471 48),Z6729,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z357,Z3569,(R Z7802 u61 61),Z357⟩,⟨Z1307,Z5252,Z1307,Z1307⟩,⟨Z1978,Z5953,Z1978,Z1978⟩,⟨Z2678,Z6937,Z2678,Z2678⟩⟩,⟨⟨Z647,Z3800,Z647,Z647⟩,⟨(R u89 Z1511 89),Z5396,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u74 Z2166 74),Z6164,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u49 Z2895 49),Z7080,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z923,Z4751,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2327,Z6412,Z2327,Z2327⟩,⟨Z3066,(R Z7368 u75 75),Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3147,(R (R Z7396 u61 61) u75 75),(R u74 (R u65 Z66 65) 74)⟩,⟨Z972,Z4817,Z972,Z972⟩,⟨Z1762,Z5651,Z1762,Z1762⟩,⟨(R u48 Z2352 48),Z6560,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z283,Z3385,(R Z7538 u61 61),Z283⟩,⟨(R u85 Z1128 85),Z5107,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5813,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),Z6788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3647,(R Z7848 u61 61),(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),Z5289,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2028 u119 119),Z6018,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2754,Z6996,Z2754,Z2754⟩⟩,⟨⟨(R Z697 u10 10),Z3848,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1572,Z5473,Z1572,Z1572⟩,⟨Z2203,(R Z6276 u75 75),Z2203,Z2203⟩,⟨Z2985,Z7152,Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z160,Z3189,Z7417,Z160⟩,⟨Z1015,Z4871,Z1015,Z1015⟩,⟨Z1810,Z5695,Z1810,Z1810⟩,⟨(R u112 Z2390 112),Z6624,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z308,Z3454,(R Z7611 u61 61),Z308⟩,⟨Z1180,Z5177,Z1180,Z1180⟩,⟨Z1929,Z5842,Z1929,Z1929⟩,⟨(R u113 Z2603 113),Z6864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u9 Z515 9),Z3704,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1425 32),Z5332,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2070 112),Z6068,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2782,(R Z7021 u61 61),Z2782,Z2782⟩⟩,⟨⟨Z747,Z3868,Z747,Z747⟩,⟨(R u96 Z1605 96),Z5526,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2238 u75 75),Z6320,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3005,(R Z7300 u75 75),Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z186,(R Z3259 u119 119),Z7456,Z186⟩,⟨Z1038,Z4932,Z1038,Z1038⟩,⟨Z1837,Z5751,Z1837,Z1837⟩,⟨(R u112 Z2432 112),(R Z6708 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z342,Z3503,Z7777,Z342⟩,⟨(R u96 Z1236 96),Z5214,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1958,Z5868,Z1958,Z1958⟩,⟨Z2662,(R Z6922 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨(R (R Z1490 u21 21) u61 61),Z5372,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨Z2110,Z6116,Z2110,Z2110⟩,⟨(R u55 Z2841 55),(R Z7063 u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4512,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5558,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2280 112),Z6364,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3043,(R Z7325 u75 75),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3331,Z7476,(R u65 Z238 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5053,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z6747 u61 61),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z378,Z3613,Z7809,Z378⟩,⟨(R (R Z1330 u10 10) u25 25),Z5259,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u55 Z1991 55),Z5960,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6941,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z654,Z3816,Z654,Z654⟩,⟨(R u32 Z1530 32),Z5408,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2170,(R Z6234 u75 75),Z2170,Z2170⟩,⟨Z2947,Z7097,Z2947,Z2947⟩⟩,⟨⟨Z927,Z4759,Z927,Z927⟩,⟨(R (R Z1734 u2 2) u33 33),Z5582,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2333,Z6424,Z2333,Z2333⟩,⟨Z3078,(R Z7372 u75 75),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3154 u121 121),Z7402,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z984 u81 81),Z4843,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5666,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2362 48),Z6576,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z288,Z3393,(R Z7545 u61 61),Z288⟩,⟨Z1134,Z5139,Z1134,Z1134⟩,⟨Z1900,Z5819,Z1900,Z1900⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6799,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z3654,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1380,Z5303,Z1380,Z1380⟩,⟨(R u48 Z2038 48),(R Z6026 u61 61),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2759 u50 50),Z7004,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u74 Z715 74),Z3854,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1576 32),Z5480,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2208,(R Z6287 u75 75),Z2208,Z2208⟩,⟨Z2989,(R Z7157 u61 61),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z172,Z3193,(R Z7422 u61 61),Z172⟩,⟨Z1019,Z4880,Z1019,Z1019⟩,⟨Z1814,Z5705,Z1814,Z1814⟩,⟨(R u48 Z2404 48),Z6636,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3460,Z7734,(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1199 u119 119),Z5186,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R Z6873 u61 61),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,Z3716,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2076 112),Z6076,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2786,(R Z7030 u61 61),Z2786,Z2786⟩⟩,⟨⟨(R Z772 u75 75),Z3876,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1627 32),Z5538,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2249 48),Z6328,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3012,(R Z7305 u75 75),Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z190,(R u48 (R u32 Z3274 32) 48),Z7461,Z190⟩,⟨(R u85 Z1070 85),Z4948,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z5759,Z1845,Z1845⟩,⟨(R u112 Z2436 112),Z6716,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z346,Z3512,Z7782,Z346⟩,⟨(R u96 Z1244 96),Z5225,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1963,Z5872,Z1963,Z1963⟩,⟨Z2670,(R Z6926 u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u9 Z624 9),Z3769,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u85 Z1500 85),Z5378,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6134,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2879,Z7068,Z2879,Z2879⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4628,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5562,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2287 112),Z6378,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3047 u121 121),(R Z7353 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩⟩,⟨⟨⟨Z262,Z3339,(R Z7482 u61 61),Z262⟩,⟨Z1108,Z5062,Z1108,Z1108⟩,⟨Z1865,Z5788,Z1865,Z1865⟩,⟨(R u112 Z2479 112),(R Z6773 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z389,Z3618,(R Z7817 u61 61),Z389⟩,⟨(R u89 Z1337 89),Z5269,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u55 Z1997 55),Z5972,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2713 113),Z6952,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z665 u73 73),Z3821,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1534 32),Z5414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u74 Z2177 74),(R Z6242 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2953,Z7101,Z2953,Z2953⟩⟩,⟨⟨(R Z933 u81 81),Z4768,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3088,(R Z7377 u75 75),Z3088,Z3088⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42784 ok42784)
