import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s20625 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7896044219945569435678) (lf 22541666230281) (lf 22541666230281)) (node (lf 135252682408119) (lf 1157522972178006058) (lf 135252682408119) (lf 135252682408119)) (node (lf 104576584825608357357895706) (lf 909808495569223700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105473)) (node (node (lf 1252047979033116695) (lf 8043618185729653817398) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 81365337014280) (lf 16980091061) (lf 16980091061)) (node (lf 1810649) (lf 882795693897973796) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 1315079681447624741) (lf 17247092744) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 1107962482066243596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 3288719377) (lf 17247289366) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 909820588183601166) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672183) (lf 9372080980121890029592))) (node (node (node (lf 1155085) (lf 9371927861033094037534) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 1107983375673507890) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 111055640772630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 6107144219) (lf 9372080996614564446262) (lf 6107144219) (lf 6107144219)) (node (lf 12819226783) (lf 97859890626568) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 107759119400998) (lf 15906676901) (lf 15906676901)) (lf 3490125)) (node (node (lf 22542605918217) (lf 738678858970333196) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 693635708220506126) (lf 42336231399437) (lf 42336231399437)) (lf 111225898279994892218925104) (lf 6862891436130552741904)) (node (node (lf 16174686353) (lf 1157515274522755098) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 111057654333454) (lf 119311307530389) (lf 119311307530389)) (lf 1153058410180837560) (lf 6641584557038233780252))) (node (node (node (lf 5301854223) (lf 7600959370658021179432) (lf 5301854223) (lf 5301854223)) (node (lf 103916399583387) (lf 1157562556744679498) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 137447141605398) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 33537051025421) (lf 8855401035659521736776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 738667307118739468) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 909820590197129258) (lf 66527500509225) (lf 66527500509225)) (lf 3440993)) (node (node (lf 128654538801323) (lf 1098966829160628236) (lf 128654538801323) (lf 128654538801323)) (node (lf 130305886822541) (lf 107756703105038) (lf 130305886822541) (lf 130305886822541)) (lf 68727597867093) (lf 8043618164838932889616)) (node (node (lf 64324987412501) (lf 1157560354500165658) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 81366410772500) (lf 135804250415315) (lf 135804250415315)) (lf 9372081034555501134042) (lf 9150422815860589019164))) (node (node (node (lf 1243039678521868309) (lf 9371765739143089799212) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9224227823600260169882) (lf 76967290437640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587351) (lf 9002893898167406329882) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 52228882915343) (lf 9371909873022863589454) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 1107962482066112524) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639371844329504812) (lf 909834883848290372) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3178869)) (node (node (lf 130304812884139) (lf 10805379086) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448841) (lf 765702099425329166) (lf 5436448841) (lf 5436448841)) (lf 139104664330421) (lf 7600770210677578252312)) (node (node (lf 9002857885867424759956) (lf 97867339808806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 765693303332323348) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345131228) (lf 8043537107742221467678)))) (node (node (node (node (lf 1188989885655154697) (lf 9297996769550045495326) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3825639449) (lf 909820591874850858) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 1107966880113295380) (lf 138003542139083) (lf 138003542139083)) (lf 1056881)) (node (node (lf 84628054252200188107210760) (lf 9371846809433940754486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 81370839941128) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 945846088681275428) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 99517413531813) (lf 97867339808776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 9076599801972504543244) (lf 1663051) (lf 1663051)) (lf 17114734799) (lf 3506557)) (node (node (lf 3288670225) (lf 107762944606230) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 1098971775351734286) (lf 119861130461395) (lf 119861130461395)) (lf 140204310192311) (lf 6641539521041959993372))) (node (node (node (lf 95118293082253) (lf 7822230227550390878248) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624059232283) (lf 1157540566109143108) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956382669815962) (lf 93465468026902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408145)) (node (node (lf 50031738740763) (lf 8043744288718243676218) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 6979633160) (lf 516153) (lf 516153)) (node (lf 1099008066820014244) (lf 1098989367538040870) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227987)) (node (node (lf 89464347826477860678565896) (lf 1157518572118163468) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114897932) (lf 801722100888010766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577896691) (lf 6862900443329807499280)) (node (node (lf 168229171789875) (lf 801729254693158938) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307415701) (lf 115455700910094) (lf 119311307415701) (lf 119311307415701)) (lf 68727731871803) (lf 7527046286976412385308))) (node (node (node (lf 82209907429036952849072140) (lf 9298077839840896450600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015911276699) (lf 1108000967859552338) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 909811792090546202) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 85837127663781805736230924) (lf 9372062992111659581512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 909804095508955148) (lf 2105529) (lf 2105529)) (node (lf 15906726059) (lf 9224281857446180896810) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 24741897609229) (lf 10804707342) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 129749620015118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1675407238955171892) (lf 9298077826646756917264)) (node (node (lf 101716973740181) (lf 1157518573728776228) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716439) (lf 6051225691885624573972) (lf 16577716439) (lf 16577716439)) (lf 9298289549712696230074) (lf 9298077833243826683932))) (node (node (node (lf 117110136316053) (lf 8855355984270085161004) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107771) (lf 945832893064773640) (lf 8389107771) (lf 8389107771)) (node (lf 778333) (lf 8707809043382299934746) (lf 778333) (lf 778333)) (lf 3195187)) (node (node (lf 999903581619609754) (lf 9150666042126304673878) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358017413317) (lf 738667307253137420) (lf 125358017413317) (lf 125358017413317)) (node (lf 130307900154029) (lf 945866979402203210) (lf 130307900154029) (lf 130307900154029)) (lf 3408249)) (node (node (lf 130304007577741) (lf 141303753916430) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 93461307244558) (lf 7583965201) (lf 7583965201)) (lf 9150688575524852891828) (lf 6715371531134182948888)) (node (node (lf 1499191) (lf 141300800765990) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 81370840088596) (lf 16711885013) (lf 16711885013)) (lf 9445872510601273245884) (lf 8043564129339985739806)))) (node (node (node (node (lf 352269) (lf 8043699237328807100446) (lf 352269) (lf 352269)) (node (lf 8120639513) (lf 1157554858015686698) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356811) (lf 882790193923571734) (lf 138003676356811) (lf 138003676356811)) (lf 2105585)) (node (node (lf 972878685320454292) (lf 9371900852629469298742) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228243487) (lf 882790193923571720) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 945849385739436070) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 125355869667493) (lf 141303082745864) (lf 125355869667493) (lf 125355869667493)) (node (lf 129207314784459) (lf 909804097522712588) (lf 129207314784459) (lf 129207314784459)) (lf 139654084772046) (lf 3408255)) (node (node (lf 11879702697) (lf 17247830038) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1107983372787269646) (lf 1744981) (lf 1744981)) (lf 1144050661371592886) (lf 7600770212876601507868))) (node (node (node (lf 112160656195725) (lf 7600878305864728363048) (lf 112160656195725) (lf 112160656195725)) (node (lf 32439015923739) (lf 1157559257807093828) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 107759119400982) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 102265185861787) (lf 9371927876426256826426) (lf 102265185861787) (lf 102265185861787)) (node (lf 96718788214909369626001440) (lf 107759119400968) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8121098345) (lf 1098993765584617510) (lf 8121098345) (lf 8121098345)) (lf 3391829)) (node (node (lf 12349415588) (lf 909815644810723340) (lf 12349415588) (lf 12349415588)) (node (lf 121509793849541) (lf 81370839941134) (lf 121509793849541) (lf 121509793849541)) (lf 16846348531) (lf 7527028265980833103888)) (node (node (lf 102266796671155) (lf 945844442769276954) (lf 102266796671155) (lf 102266796671155)) (node (lf 9003002018649834406084) (lf 129749620686862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1702429936633724986) (lf 7896026204447548293148))) (node (node (node (lf 936845490254913676) (lf 8855401018067335692328) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 138001260109995) (lf 141303619682408) (lf 138001260109995) (lf 138001260109995)) (node (lf 8523604055) (lf 6567806586843004485658) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 8117288054694580748428) (lf 9150566957436944203852) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445588753034933305504) (lf 666609713215078412) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846250187) (lf 1107978974741200938) (lf 16846250187) (lf 16846250187)) (lf 3342701)) (node (node (lf 90673421238059478307651596) (lf 10804838414) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448523) (lf 882790193923571726) (lf 14027448523) (lf 14027448523)) (lf 139104933028069) (lf 5829873772398985314328)) (node (node (lf 134702322573477) (lf 141298250874916) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901719) (lf 9002704743684521541652) (lf 8120901719) (lf 8120901719)) (lf 68727732084797) (lf 8855419025868775440412))) (node (node (node (lf 116560313385109) (lf 9298239971626505338924) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107757) (lf 84664140283912) (lf 8389107757) (lf 8389107757)) (node (lf 761937) (lf 1107970178648178714) (lf 761937) (lf 761937)) (lf 3391797)) (node (node (lf 270365) (lf 9298276037806919712880) (lf 270365) (lf 270365)) (node (lf 1695945) (lf 765688905285812236) (lf 1695945) (lf 1695945)) (node (lf 139104396091565) (lf 1126010965705162826) (lf 139104396091565) (lf 139104396091565)) (lf 3506553)) (node (node (lf 6936768500368374268044) (lf 1157532866306408468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432137) (lf 115454224154638) (lf 14027432137) (lf 14027432137)) (lf 69827109511255) (lf 7896017195049270280216)) (node (node (lf 65424633258007) (lf 141303082745894) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 765693307493105684) (lf 1794139) (lf 1794139)) (lf 14093889002893577273406) (lf 9150395795362336374814)))) (node (node (node (node (lf 614415) (lf 8043744273325080887326) (lf 614415) (lf 614415)) (node (lf 16711622839) (lf 1125993376136511530) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1107970178647539734) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 2080612379) (lf 9371927874227233570870) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 801730896981164040) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 97863514603558) (lf 1990891) (lf 1990891)) (lf 3539273)) (node (node (lf 1324087980348211239) (lf 725160913262510092) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128657491853515) (lf 1062926485121990668) (lf 128657491853515) (lf 128657491853515)) (lf 139653681889454) (lf 7526956208386795044880)) (node (node (lf 11879686289) (lf 135250735710230) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 107759119400974) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072) (lf 8855148809891132719132))) (node (node (node (lf 2080514063) (lf 9371765736944066543656) (lf 2080514063) (lf 2080514063)) (node (lf 94905178124558541550600218) (lf 111061479784522) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 1098993765584617494) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 119859250970779) (lf 8855365006862502707272) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564833) (lf 135247849914376) (lf 1564833) (lf 1564833)) (node (lf 7047028777) (lf 801734199140040746) (lf 7047028777) (lf 7047028777)) (lf 3391835)) (node (node (lf 1342104577880981547) (lf 88520082128908) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130305886871693) (lf 84664140349454) (lf 130305886871693) (lf 130305886871693)) (lf 16846315699) (lf 7896026197850478526480)) (node (node (lf 133053390700723) (lf 1062938033081122842) (lf 133053390700723) (lf 133053390700723)) (node (lf 1761367) (lf 1108015258624950286) (lf 1761367) (lf 1761367)) (lf 139105067163867) (lf 7600896313666168111132))) (node (node (node (lf 29139004497941) (lf 9150666016837537234984) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 141304022384744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070927) (lf 9002776804577094483994) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 17044242358287) (lf 9298276018015710412876) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 765688905285681164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727060930637) (lf 945853785262669874) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 103915460059301) (lf 107762944606222) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 1098962979258581006) (lf 1695947) (lf 1695947)) (lf 136905641205941) (lf 8043483061248158040088)) (node (node (lf 103915996881045) (lf 1125990077601628196) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 7748371182666264117268) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672121417788) (lf 6715371534432717832222))) (node (node (node (lf 47830836387863) (lf 9371765743541136310324) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 115454223958024) (lf 12685107357) (lf 12685107357)) (node (lf 1827033) (lf 909817289648685092) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 1319069) (lf 88520619204628) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 945832893064986636) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 1099008059235991656) (lf 130307497500845) (lf 130307497500845)) (lf 3219847)) (node (node (lf 1433647) (lf 1098966829697499156) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 135247849373710) (lf 16174948497) (lf 16174948497)) (lf 69826975031351) (lf 8043618169236979400728)) (node (node (lf 104465954169010) (lf 141303753916454) (lf 104465954169010) (lf 104465954169010)) (node (lf 67626072694859) (lf 9002812830075578630164) (lf 67626072694859) (lf 67626072694859)) (lf 17114816703) (lf 8043600158137004769310))))) (node (node (node (node (node (lf 40133852274697) (lf 8043618172535514284062) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252682399922) (lf 882798996258062378) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439179) (lf 945837292588253204) (lf 121510733439179) (lf 121510733439179)) (lf 1056895)) (node (node (lf 1253401) (lf 9297996782744185028662) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 738671705165299720) (lf 12684992669) (lf 12684992669)) (node (lf 1810641) (lf 9002893903664964468772) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 160531650773029) (lf 88521021014024) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027399365) (lf 7453250294686092181516) (lf 14027399365) (lf 14027399365)) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 3288703017) (lf 93469293232150) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 945849385739436046) (lf 185823505596499) (lf 185823505596499)) (lf 136905775308983) (lf 6198817663272125448220))) (node (node (node (lf 24740957921293) (lf 9372026940224896368670) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 1157560356110778418) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 115454224154646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 50031738724379) (lf 8043699252721969889338) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 107756703236104) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 1098986069003108390) (lf 16443547845) (lf 16443547845)) (lf 3539277)) (node (node (lf 57727112241189) (lf 1157515273583230988) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 738671705165299726) (lf 59928551710733) (lf 59928551710733)) (lf 16175177905) (lf 7526974222785304559632)) (node (node (lf 1466419) (lf 88521021112346) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1098989367538040846) (lf 134704470319301) (lf 134704470319301)) (lf 2056315) (lf 6715371533333206204444))) (node (node (node (lf 9346855575561) (lf 7822320299542938452008) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 115459526295634) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353237) (lf 738675008263716890) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 51129237069837) (lf 9150548940839411433544) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 76968364195852) (lf 2105533) (lf 2105533)) (node (lf 1941739) (lf 8707773023381373927466) (lf 1941739) (lf 1941739)) (lf 3473761)) (node (node (lf 128655344107691) (lf 1157559254048997388) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306960629901) (lf 111055640641550) (lf 130306960629901) (lf 130306960629901)) (lf 68727597867061) (lf 7527172381168909221904)) (node (node (lf 64324987297813) (lf 1125988427864424474) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 765693303332192276) (lf 16577667287) (lf 16577667287)) (lf 9372081034555501134010) (lf 9297996768450533867548))) (node (node (node (lf 1243039680132481045) (lf 7527109346167288709164) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124085) (lf 693631310173929480) (lf 4094124085) (lf 4094124085)) (node (lf 14967038111) (lf 9076680874462378754074) (lf 14967038111) (lf 14967038111)) (lf 3506477)) (node (node (lf 52231030431771) (lf 9150666037728258162766) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 693631310979350540) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441399271468) (lf 945863680867319876) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3277173)) (node (node (lf 130303739125901) (lf 17247830030) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448785) (lf 90166933094414) (lf 5436448785) (lf 5436448785)) (lf 9298276040563618513108) (lf 7822131139562495524888)) (node (node (lf 9002839869819446395028) (lf 141299189956646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 882786895388786708) (lf 16711885015) (lf 16711885015)) (lf 9445872513900345131196) (lf 6862963501421172195358)))) (node (node (node (node (lf 1188989886728962057) (lf 9371783745845017919518) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639541) (lf 945849391041364010) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 1125981278891212820) (lf 121510733373595) (lf 121510733373595)) (lf 2105599)) (node (node (lf 84628054252200188107194376) (lf 9371864823832450269238) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 1098959680723648520) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 9002956954059747770404) (lf 2105561) (lf 2105561)) (lf 3227973)) (node (node (lf 125905692598437) (lf 115459526115336) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 7453367388276404027404) (lf 6107537483) (lf 6107537483)) (lf 17114734767) (lf 3539325)) (node (node (lf 7583703081) (lf 111061479538710) (lf 7583703081) (lf 7583703081)) (node (lf 133055269994707) (lf 882803388063301646) (lf 133055269994707) (lf 133055269994707)) (lf 1144050661371822294) (lf 6715326497336932417564))) (node (node (node (lf 112711552868493) (lf 8855247895680004816936) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 107762944901188) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869909) (lf 97863514603542) (lf 6241869909) (lf 6241869909)) (lf 3440913)) (node (node (lf 6107389979) (lf 8855419042361449857082) (lf 6107389979) (lf 6107389979)) (node (lf 516145) (lf 909820588183601160) (lf 516145) (lf 516145)) (node (lf 974953) (lf 1107996566926999590) (lf 974953) (lf 974953)) (lf 3277139)) (node (node (lf 101166882300068) (lf 801729253753634828) (lf 101166882300068) (lf 101166882300068)) (node (lf 114912724082885) (lf 882786895388639246) (lf 114912724082885) (lf 114912724082885)) (lf 16846332147) (lf 7895918111459421437968)) (node (node (lf 168229171806259) (lf 882794047985975322) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771093) (lf 1062964968028782606) (lf 134704738771093) (lf 134704738771093)) (lf 69827243499579) (lf 6862972507520915324956))) (node (node (node (lf 82209907429036952849072136) (lf 9371864816135868874792) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015911211163) (lf 129753177489512) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 945840589646381082) (lf 6376087639) (lf 6376087639)) (lf 3227941)) (node (node (lf 86322065875085) (lf 9372081006510169096264) (lf 86322065875085) (lf 86322065875085)) (node (lf 1450145) (lf 76972793380876) (lf 1450145) (lf 1450145)) (node (lf 2056427) (lf 945849387216158762) (lf 2056427) (lf 2056427)) (lf 3244397)) (node (node (lf 59926403964965) (lf 17247158286) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 135247849242638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664576213) (lf 9371864802941729341456)) (node (node (lf 103915996995749) (lf 801730904430362660) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568621101266) (lf 7231817312605183361044) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9372076526007534436538) (lf 9371864809538799108124))) (node (node (node (lf 117110136348821) (lf 9150503889449974857772) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 76972793364488) (lf 4094074909) (lf 4094074909)) (node (lf 778329) (lf 9076743924857162055706) (lf 778329) (lf 778329)) (lf 3277107)) (node (node (lf 999903581619609754) (lf 9298239996915272777818) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358554284229) (lf 7231862344203410636812) (lf 125358554284229) (lf 125358554284229)) (node (lf 132507057823949) (lf 1062960569982451786) (lf 132507057823949) (lf 132507057823949)) (lf 3424633)) (node (node (lf 103915460010125) (lf 141304022384654) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 97859890626574) (lf 14027448525) (lf 14027448525)) (lf 9298276040562678857908) (lf 7379454317788934766616)) (node (node (lf 34638307680295) (lf 115459526115366) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 1098959680723795988) (lf 14564368537) (lf 14564368537)) (lf 2089087) (lf 6715425577628246376478)))) (node (node (node (node (lf 614413) (lf 7896134291938117009438) (lf 614413) (lf 614413)) (node (lf 12416639157) (lf 1098971778372239402) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 945840589646282774) (lf 122610245001371) (lf 122610245001371)) (lf 3187075)) (node (node (lf 118759605141657) (lf 9150548930943806783542) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341855) (lf 84669374873608) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 1062942977795899430) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408201)) (node (node (lf 125356406538405) (lf 141303619682312) (lf 125356406538405) (lf 125356406538405)) (node (lf 1053962173398221003) (lf 9076707888363561631756) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139654084772014) (lf 3506559)) (node (node (lf 11879702673) (lf 129753177489430) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 1125997771565187086) (lf 64327135158341) (lf 64327135158341)) (lf 1144050111280234678) (lf 7822131141761518780444))) (node (node (node (lf 112161729937549) (lf 7896026211044618059816) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949035) (lf 1157560357318737988) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 111057654333462) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 119857371906203) (lf 9298239979323086733370) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564861) (lf 111057654333448) (lf 1564861) (lf 1564861)) (node (lf 7584161865) (lf 1126015363751493670) (lf 7584161865) (lf 7584161865)) (lf 3359063)) (node (node (lf 12349472937) (lf 945844441829752844) (lf 12349472937) (lf 12349472937)) (node (lf 130305886871749) (lf 1062930883167813646) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275) (lf 9297915697060171284496)) (node (node (lf 1089973376620331187) (lf 1157540563290570778) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8117540287063797563540) (lf 134148204068878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204713140467) (lf 8043600157037493141532))) (node (node (node (lf 114361021759633) (lf 9150548923247225389096) (lf 114361021759633) (lf 114361021759633)) (node (lf 138001260109979) (lf 135250735710312) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376054815) (lf 7231889373497756303386) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 9298140910026889052236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1125993373519118378) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 90673421238059478307602444) (lf 17247289358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 945840589646282766) (lf 14027448523) (lf 14027448523)) (lf 139104933028053) (lf 6715317487938654404632)) (node (node (lf 134702322573461) (lf 1157554857613033508) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401625) (lf 738671705299648532) (lf 5973401625) (lf 5973401625)) (lf 68727732019261) (lf 9150566931048665137180))) (node (node (node (lf 116560313417877) (lf 9298276000423524368428) (lf 116560313417877) (lf 116560313417877)) (node (lf 8389107741) (lf 2550251528) (lf 8389107741) (lf 8389107741)) (node (lf 729169) (lf 9076897047244492931098) (lf 729169) (lf 729169)) (lf 3424565)) (node (node (lf 270361) (lf 9372063014101892137072) (lf 270361) (lf 270361)) (node (lf 1761481) (lf 801717702841647116) (lf 1761481) (lf 1761481)) (node (lf 132507057627309) (lf 1062964968028962898) (lf 132507057627309) (lf 132507057627309)) (lf 3539321)) (node (node (lf 8707709976289488486564) (lf 1157540562887917588) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948557) (lf 6979633166) (lf 16174948557) (lf 16174948557)) (lf 69827109511223) (lf 7379517368183718068248)) (node (node (lf 65424633159703) (lf 134151224066086) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978075) (lf 7231925398996240449556) (lf 67626206978075) (lf 67626206978075)) (lf 14093889002893308837950) (lf 6863008537417445982238)))) (node (node (node (node (lf 352283) (lf 8855419026968287068190) (lf 352283) (lf 352283)) (node (lf 12416622761) (lf 97867340251186) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855771) (lf 90162503909398) (lf 138003407855771) (lf 138003407855771)) (lf 3416479)) (node (node (lf 32437673631771) (lf 9150666024534118629430) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 882795691481792520) (lf 17114325179) (lf 17114325179)) (node (lf 16242262244) (lf 1098976173398310950) (lf 16242262244) (lf 16242262244)) (lf 3162443)) (node (node (lf 1384489) (lf 88520081457164) (lf 1384489) (lf 1384489)) (node (lf 128657491869899) (lf 1098955282677825548) (lf 128657491869899) (lf 128657491869899)) (lf 1974385) (lf 7822104113566684741648)) (node (node (lf 16174686381) (lf 141303753916438) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 1062957271447273486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641107641) (lf 9150296715071022415900))) (node (node (node (lf 5301739535) (lf 8043618178033072422952) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 111059332300874) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 1126015363751493654) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 15944730714125) (lf 9150512912042392404040) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 666609712007069708) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 7453367404769078444074) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 102816082665643) (lf 76974471839756) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 2550317070) (lf 114912724033677) (lf 114912724033677)) (lf 16309182643) (lf 9150404794865009737744)) (node (node (lf 1482805) (lf 1157554856941944858) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1108019656671526926) (lf 65426781003799) (lf 65426781003799)) (lf 140204578857179) (lf 7896044218846057807900))) (node (node (node (lf 46731190542357) (lf 9298239969427482083368) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 1157559260491448428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587355) (lf 801725403047018522) (lf 17114587355) (lf 17114587355)) (lf 3522857)) (node (node (lf 34636696870935) (lf 9372062994310682837068) (lf 34636696870935) (lf 34636696870935)) (node (lf 178125984563269) (lf 945832893064855564) (lf 178125984563269) (lf 178125984563269)) (node (lf 68727060930605) (lf 1062947375842918450) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 95119232770189) (lf 141300398063630) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1107970178647539726) (lf 14966972619) (lf 14966972619)) (lf 136905641074869) (lf 6198817661073102192664)) (node (node (lf 134702322458773) (lf 1157562554194542628) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973286937) (lf 738671709728833556) (lf 5973286937) (lf 5973286937)) (lf 114852675792886373586534460) (lf 7379454321087469649950))) (node (node (node (lf 47832447000599) (lf 8043618184630142189620) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 6979436552) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 7453250307880231714852) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 1319065) (lf 17247830049) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 76972793577484) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 3244411)) (node (node (lf 11879702699) (lf 1157559254585868308) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 137447141064718) (lf 1728595) (lf 1728595)) (lf 140204444672243) (lf 9371864807339775852568)) (node (node (lf 1107989974287311026) (lf 137449758998566) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 50033349713947) (lf 7453367392674450538516) (lf 50033349713947) (lf 50033349713947)) (lf 17114783967) (lf 9150404802561591132190))))) (node (node (node (node (node (lf 40134926016521) (lf 8855274911780210950174) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 909820588183601185) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 1062930883168501780) (lf 138003542139091) (lf 138003542139091)) (lf 1056893)) (node (node (lf 13745439023113) (lf 8855337975369133785142) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 81366410756104) (lf 16980091053) (lf 16980091053)) (node (lf 2105565) (lf 909817291662245924) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 160532187643941) (lf 90170758299656) (lf 160532187643941) (lf 160532187643941)) (node (lf 14564270277) (lf 765688909446594572) (lf 14564270277) (lf 14564270277)) (lf 9298226494919463764140) (lf 3441021)) (node (node (lf 3288702993) (lf 97867339808790) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 93465468026894) (lf 120410953392339) (lf 120410953392339)) (lf 140204310421719) (lf 6346391615862070296604))) (node (node (node (lf 42333143965709) (lf 7527046293573482151976) (lf 42333143965709) (lf 42333143965709)) (node (lf 9150418326558640242840) (lf 1125997774183022642) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9224371956933029609626) (lf 134148203528214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 3959676955) (lf 9371864826031473524794) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 111055640772616) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 945866977925742630) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 57727112241161) (lf 88520081588236) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 81366410756110) (lf 59928551661581) (lf 59928551661581)) (lf 16174948529) (lf 8043483056850111528976)) (node (node (lf 1378133375436881971) (lf 141297579245594) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 117112149942421) (lf 1107996566926999566) (lf 117112149942421) (lf 117112149942421)) (lf 69827377979483) (lf 8043537106642709839900))) (node (node (node (lf 44533509398537) (lf 7896107275837910876200) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393243) (lf 141301337882706) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832803997) (lf 9002749782979330211866) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 9298239987019668127816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 765688905285615628) (lf 1515697) (lf 1515697)) (node (lf 16846266603) (lf 9002920928561263624234) (lf 16846266603) (lf 16846266603)) (lf 3490145)) (node (node (lf 128655344124075) (lf 1125988426924900364) (lf 128655344124075) (lf 128655344124075)) (node (lf 8707854109071898132676) (lf 115454224023566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461) (lf 9150485859658302554128)) (node (node (lf 93091568025198314593222676) (lf 1157562553523453978) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038163) (lf 882786895388655636) (lf 14967038163) (lf 14967038163)) (lf 9372081034555501002938) (lf 9371783744745506291740))) (node (node (node (lf 99516339658901) (lf 8043618180232095678508) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124077) (lf 76968364179464) (lf 4094124077) (lf 4094124077)) (node (lf 14966972575) (lf 909811794104107034) (lf 14966972575) (lf 14966972575)) (lf 3522861)) (node (node (lf 52231030431767) (lf 9372026966613175435342) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377215173) (lf 7231817308207136849932) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057873069) (lf 1062957271447568452) (lf 132507057873069) (lf 132507057873069)) (lf 3309941)) (node (node (lf 97318390243469) (lf 134151224066062) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 1098968476816801806) (lf 7583965257) (lf 7583965257)) (lf 9298276040563618513076) (lf 8043492068447412797464)) (node (node (lf 9002857884217955877012) (lf 107762944606246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 909808493555662868) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345000124) (lf 7527046288075924013086)))) (node (node (node (node (lf 122893) (lf 8043681222930297585694) (lf 122893) (lf 122893)) (node (lf 3825541145) (lf 93469293740074) (lf 3825541145) (lf 3825541145)) (node (lf 122610245066955) (lf 84664945688598) (lf 122610245066955) (lf 122610245066955)) (lf 2105597)) (node (node (lf 119309428007061) (lf 7896134305132256542774) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341883) (lf 1107966880112607240) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 882798990016725030) (lf 1777825) (lf 1777825)) (lf 3260741)) (node (node (lf 125906229502117) (lf 10805379080) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486237360290627659) (lf 7748515293456293724172) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 17114685647) (lf 3359103)) (node (node (lf 7583703057) (lf 115459526115350) (lf 7583703057) (lf 7583703057)) (node (lf 133055538430163) (lf 909824986230177806) (lf 133055538430163) (lf 133055538430163)) (lf 1144050661371822262) (lf 6862900449926877265948))) (node (node (node (lf 112711552966797) (lf 9150395800859894513704) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 141300398358596) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 909834881834975254) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 120409073885339) (lf 9150566947541339553850) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056831) (lf 93465468026888) (lf 1056831) (lf 1056831)) (node (lf 860199) (lf 1126010965704917030) (lf 860199) (lf 860199)) (lf 3293523)) (node (node (lf 101166882300068) (lf 882794047046451212) (lf 101166882300068) (lf 101166882300068)) (node (lf 130306155323595) (lf 909808493555515406) (lf 130306155323595) (lf 130306155323595)) (lf 16443662547) (lf 8043492064049366286352)) (node (node (lf 102816619602099) (lf 909815645750247450) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330671253) (lf 1098993765584617486) (lf 121510330671253) (lf 121510330671253)) (lf 1702429936701104218) (lf 8043591149838238384156))) (node (node (node (lf 82209907429036952849055752) (lf 8855364989270316662824) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610971) (lf 141303082745960) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087631) (lf 1107970178647638042) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 103914386186389) (lf 9371900864724097204300) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105521) (lf 1098955282677088268) (lf 2105521) (lf 2105521)) (node (lf 1925323) (lf 1062942977796407338) (lf 1925323) (lf 1925323)) (lf 3260781)) (node (node (lf 59926403964941) (lf 88521021014030) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 84664945688590) (lf 1695823) (lf 1695823)) (lf 139104664576181) (lf 9372026932528314974224)) (node (node (lf 103915996995733) (lf 945846092506480676) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973401685) (lf 7748326146669990330388) (lf 5973401685) (lf 5973401685)) (lf 2072701) (lf 8043735265026314502172))) (node (node (node (lf 98966516727957) (lf 9298077842039919706156) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107765) (lf 1062926485121237000) (lf 8389107765) (lf 8389107765)) (node (lf 778321) (lf 1062934181703385114) (lf 778321) (lf 778321)) (lf 3309875)) (node (node (lf 122058542678175) (lf 9298276025712291807322) (lf 122058542678175) (lf 122058542678175)) (node (lf 125358554316997) (lf 738667311682322444) (lf 125358554316997) (lf 125358554316997)) (node (lf 132507057823917) (lf 1098989367538286666) (lf 132507057823917) (lf 132507057823917)) (lf 3449251)) (node (node (lf 130303739076749) (lf 725164212334313492) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 107756703236110) (lf 14027448521) (lf 14027448521)) (lf 2023543) (lf 7895963151853741735960)) (node (node (lf 30239992635415) (lf 10805379110) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 1107966880112754708) (lf 16711885001) (lf 16711885001)) (lf 14093889002893577470014) (lf 7896017198347805163550)))) (node (node (node (node (lf 221199) (lf 8043708244528061857822) (lf 221199) (lf 221199)) (node (lf 12416639145) (lf 1107978977626996778) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356763) (lf 84669374873622) (lf 138003676356763) (lf 138003676356763)) (lf 3285391)) (node (node (lf 972878685320454292) (lf 9371909859828724056118) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325111) (lf 1062934181702746120) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 1125993373518610470) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 125356406571173) (lf 141303753916424) (lf 125356406571173) (lf 125356406571173)) (node (lf 119860593524939) (lf 945832894541742092) (lf 119860593524939) (lf 119860593524939)) (lf 131957100495022) (lf 3539327)) (node (node (lf 16174686383) (lf 141303082745878) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 909834881834975246) (lf 46734814781461) (lf 46734814781461)) (lf 66528440393833) (lf 7895918118056491204636))) (node (node (node (lf 112161730035853) (lf 8855256902879259574312) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924949019) (lf 1157540566511796298) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241755165) (lf 115455700910102) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 981886983952629915) (lf 9298276008120105762874) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 1062964968028782600) (lf 1564857) (lf 1564857)) (node (lf 8121032777) (lf 129749620686886) (lf 8121032777) (lf 8121032777)) (lf 3424599)) (node (node (lf 101166882300068) (lf 1157540562351046668) (lf 101166882300068) (lf 101166882300068)) (node (lf 112713566560397) (lf 1098959680723648526) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243) (lf 7379517363785671557136)) (node (node (lf 133053122248883) (lf 88521021653018) (lf 133053122248883) (lf 133053122248883)) (node (lf 9003002018649834406036) (lf 135247849914382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204713140459) (lf 9371765730346996776988))) (node (node (node (lf 936845490254913676) (lf 9298140890235679752232) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 138001260044443) (lf 141303753916520) (lf 138001260044443) (lf 138001260044443)) (node (lf 8523603999) (lf 7748398207562563272730) (lf 8523603999) (lf 8523603999)) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 9298239989218691383372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 693631310174011404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 882803390479368242) (lf 15772246187) (lf 15772246187)) (lf 3408241)) (node (node (lf 97318390292645) (lf 93469293232142) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712335) (lf 84669374873614) (lf 1712335) (lf 1712335)) (lf 139104933028021) (lf 6862891440528599253016)) (node (node (lf 101716973625493) (lf 1157559255659610148) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901717) (lf 6567779561946705330196) (lf 8120901717) (lf 8120901717)) (lf 68727329366077) (lf 9298140883638609985564))) (node (node (node (lf 954862087519273109) (lf 8043618181331607306286) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 93461307047944) (lf 12685107381) (lf 12685107381)) (node (lf 106390194915959185433296928) (lf 801730896981180452) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 270353) (lf 9372081032898448162936) (lf 270353) (lf 270353)) (node (lf 1761487) (lf 882782497342275596) (lf 1761487) (lf 1761487)) (node (lf 139104127590605) (lf 1098993765584797778) (lf 139104127590605) (lf 139104127590605)) (lf 3162491)) (node (node (lf 8707709976289488486540) (lf 88520618999828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 129749620146190) (lf 14027432081) (lf 14027432081)) (lf 66528440148023) (lf 9150404799263056248856)) (node (node (lf 135802102669491) (lf 141303619682342) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232909840411) (lf 7748434233061047418900) (lf 52232909840411) (lf 52232909840411)) (lf 17114816759) (lf 7600878300367170224158)))) (node (node (node (node (lf 614427) (lf 9150566932148176764958) (lf 614427) (lf 614427)) (node (lf 12416622745) (lf 141299190399026) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 90166933094422) (lf 138003407790235) (lf 138003407790235)) (lf 3449251)) (node (node (lf 50029859676187) (lf 9372026953419035902006) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 90166933094408) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 909834881834975270) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 26940786663461) (lf 725164211797442572) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1107962482066784268) (lf 1679437) (lf 1679437)) (lf 13577380161132188794928) (lf 7895891089861657165840)) (node (node (lf 11879653521) (lf 137449758998550) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 1107993268392067086) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302812229816) (lf 9297870667660967264284))) (node (node (node (lf 43432789811215) (lf 9297996775047603634216) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399648923) (lf 141300801011786) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 129749620686870) (lf 16980353243) (lf 16980353243)) (lf 3408153)) (node (node (lf 33537051025429) (lf 8855392028460266979400) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 76967290454028) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 882798992432857130) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 129205167038635) (lf 141296640262156) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 93461307113486) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056519836713138) (lf 9371765723749927010320)) (node (node (lf 29140480991253) (lf 1098966830100152346) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1126034055449444366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204578660539) (lf 8043618171436002656284))) (node (node (node (lf 46732801155093) (lf 9372026945722454507560) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 1126029660020228204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070879) (lf 882790196339834906) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 52228882915351) (lf 9372081008709192351820) (lf 52228882915351) (lf 52228882915351)) (node (lf 178126521434181) (lf 76972793446412) (lf 178126521434181) (lf 178126521434181)) (node (lf 62129722466349) (lf 1098976173398753330) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 130303739125925) (lf 111061479538702) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827023) (lf 1125984577425457166) (lf 1827023) (lf 1827023)) (lf 139104664461525) (lf 6641539518842936737816)) (node (node (lf 6936804533563976614036) (lf 93469293232166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901657) (lf 9002749779680795328532) (lf 8120901657) (lf 8120901657)) (lf 139105067245805) (lf 7822176178857304195102))) (node (node (node (lf 47832447049751) (lf 9371864822732938641460) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 129749619949576) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 801730900605157412) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 1319057) (lf 88520081375240) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321028) (lf 1062926485121449996) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 9298240007368016167116) (lf 3342715)) (node (node (lf 12819226795) (lf 1107974028952256532) (lf 12819226795) (lf 12819226795)) (node (lf 1522266157846528083) (lf 801734195516096526) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775538359) (lf 7822347312344609701912)) (node (node (lf 1107989974287311026) (lf 141304022384678) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 67626072694811) (lf 882786897804951572) (lf 67626072694811) (lf 67626072694811)) (lf 17114783935) (lf 9371765731446508404766))))) (node (node (node (node (node (lf 40134926082057) (lf 9150422816960100646942) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655833) (lf 909820594022334506) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 1098959680724336660) (lf 121510733439131) (lf 121510733439131)) (lf 1056889)) (node (node (lf 84628054252200188107210772) (lf 9150485880549023481910) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 801722100888010760) (lf 4228341815) (lf 4228341815)) (node (lf 1810593) (lf 9076707901557701165092) (lf 1810593) (lf 1810593)) (lf 3178821)) (node (node (lf 160532187676709) (lf 10804838408) (lf 160532187676709) (lf 160532187676709)) (node (lf 118761216090308) (lf 801717706465624076) (lf 118761216090308) (lf 118761216090308)) (lf 9298240007367613317292) (lf 3473789)) (node (node (lf 7583703085) (lf 141299189956630) (lf 7583703085) (lf 7583703085)) (node (lf 133605092925651) (lf 1062942977795899406) (lf 133605092925651) (lf 133605092925651)) (lf 135805995245751) (lf 6420178592157042720796))) (node (node (node (lf 42334217707533) (lf 6715425583125804515368) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 945863684692525124) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 909820588183601174) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326217)) (node (node (lf 6107160603) (lf 8043735281518988918842) (lf 6107160603) (lf 6107160603)) (node (lf 516157) (lf 115454224154632) (lf 516157) (lf 516157)) (node (lf 15369543845) (lf 111057654333478) (lf 15369543845) (lf 15369543845)) (lf 3195219)) (node (node (lf 57727112224777) (lf 765700456734605324) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 765693303332175886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153054011597390000) (lf 6715326490739862650896)) (node (node (lf 168228903354419) (lf 765700457674129434) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704470319253) (lf 1126010965704917006) (lf 134704470319253) (lf 134704470319253)) (lf 69827377979451) (lf 9297915703657241051164))) (node (node (node (lf 82208726765350394861289480) (lf 9371846801737359360040) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015911276715) (lf 1157559258746617938) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 765696601867206682) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 9372026963314640552008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 882782497342078988) (lf 1515681) (lf 1515681)) (node (lf 15906726091) (lf 9076707904856236048426) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 1417261) (lf 1157562552583929868) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 6979502094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1675405039931916340) (lf 8043699229632225706000)) (node (node (lf 101716973740197) (lf 90170758316068) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650899) (lf 81370839957524) (lf 16577650899) (lf 16577650899)) (lf 9372081034554964132026) (lf 8043699236229295472668))) (node (node (node (lf 117108525703317) (lf 8043699245025388494892) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124061) (lf 909804095508938760) (lf 4094124061) (lf 4094124061)) (node (lf 17114587295) (lf 945840591123136538) (lf 17114587295) (lf 17114587295)) (lf 3162419)) (node (node (lf 122056529404058) (lf 9372062995410194464846) (lf 122056529404058) (lf 122056529404058)) (node (lf 125908377247941) (lf 693631315408535564) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127639757) (lf 1098986069003403332) (lf 139104127639757) (lf 139104127639757)) (lf 3252619)) (node (node (lf 130304007577765) (lf 135250735710222) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 1107975676205760526) (lf 5436416017) (lf 5436416017)) (lf 9298276040563618382004) (lf 6641584554839210524696)) (node (node (lf 9002857885867424645268) (lf 111061479538726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 945837291111497748) (lf 14564368585) (lf 14564368585)) (lf 9445872513899808129212) (lf 8043555122140730982430)))) (node (node (node (node (lf 221197) (lf 9150485867354883948574) (lf 221197) (lf 221197)) (node (lf 8120639529) (lf 141298653528106) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066907) (lf 765696601867108374) (lf 122610245066907) (lf 122610245066907)) (lf 2105593)) (node (node (lf 101165808427156) (lf 9150512902146787754038) (lf 101165808427156) (lf 101165808427156)) (node (lf 4228309023) (lf 115454224023560) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 909820588183601190) (lf 2105553) (lf 2105553)) (lf 3293509)) (node (node (lf 98967590600869) (lf 17247830024) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 882782499758440460) (lf 120410416455883) (lf 120410416455883)) (lf 17114456239) (lf 3383707)) (node (node (lf 11879702701) (lf 10805379094) (lf 11879702701) (lf 11879702701)) (node (lf 133055538446547) (lf 97863514603534) (lf 133055538446547) (lf 133055538446547)) (lf 1117028513516011702) (lf 7526983236581629083676))) (node (node (node (lf 94568470151309) (lf 7379517376979811090472) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624193450011) (lf 1157554859760517188) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 945863679390810134) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 120409073901723) (lf 9298140900131284402234) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 1098976173398310920) (lf 466993) (lf 466993)) (node (lf 974887) (lf 115455700910118) (lf 974887) (lf 974887)) (lf 3342675)) (node (node (lf 11812544676) (lf 1157532865769537548) (lf 11812544676) (lf 11812544676)) (node (lf 114912724082829) (lf 945837291111350286) (lf 114912724082829) (lf 114912724082829)) (lf 16443662515) (lf 6715371526736136437776)) (node (node (lf 133603213615283) (lf 1157536165243994138) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 1108000964973576206) (lf 134704470204565) (lf 134704470204565)) (lf 1702428837122097210) (lf 6863008536317934354460))) (node (node (node (lf 114359947894924) (lf 9150512894450206359592) (lf 114359947894924) (lf 114359947894924)) (node (lf 102816351084699) (lf 134151224066152) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 1125984577425555482) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 121506572230797) (lf 8855419052257054507084) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 5682263784414951669772) (lf 2105505) (lf 2105505)) (node (lf 1925291) (lf 1098971775352242218) (lf 1925291) (lf 1925291)) (lf 3309933)) (node (node (lf 59926403915789) (lf 90170758299662) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534031) (lf 801725399422943246) (lf 52232104534031) (lf 52232104534031)) (lf 134706483601589) (lf 9372080975723843518480)) (node (node (lf 99517816152213) (lf 90170758856740) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 8707556838504631844884) (lf 5973401673) (lf 5973401673)) (lf 68727732084845) (lf 8043744272225569259548))) (node (node (node (lf 116558702772373) (lf 9371864818334892130348) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094009373) (lf 1476509704) (lf 4094009373) (lf 4094009373)) (node (lf 761945) (lf 1098962979259219994) (lf 761945) (lf 761945)) (lf 3326259)) (node (node (lf 1318945) (lf 9372063002007264231514) (lf 1318945) (lf 1318945)) (node (lf 14430101705) (lf 9002749775282748817420) (lf 14430101705) (lf 14430101705)) (node (lf 139104396091597) (lf 1107996566927245386) (lf 139104396091597) (lf 139104396091597)) (lf 3473785)) (node (node (lf 130304812884109) (lf 801729254290505748) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448465) (lf 111055640772622) (lf 14027448465) (lf 14027448465)) (lf 8523817079) (lf 6715425574329711493144)) (node (node (lf 65424633258023) (lf 17247830054) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 7453250299084138692628) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186634616894) (lf 8043591150937750011934)))) (node (node (node (node (lf 352271) (lf 8043735266125826129950) (lf 352271) (lf 352271)) (node (lf 12416639129) (lf 1157560355573907498) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855819) (lf 1062934181702746134) (lf 138003407855819) (lf 138003407855819)) (lf 3318163)) (node (node (lf 1269787) (lf 9298140897932261146678) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1107970178647539720) (lf 12819325103) (lf 12819325103)) (node (lf 1990885) (lf 909824986230177830) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 3691323431) (lf 88520081391628) (lf 3691323431) (lf 3691323431)) (node (lf 128656686547147) (lf 9002956940865608237068) (lf 128656686547147) (lf 128656686547147)) (lf 139654084542638) (lf 5829855753602429288464)) (node (node (lf 11879686313) (lf 134151224066070) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 945863679390810126) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445950812216) (lf 8043492070646436053020))) (node (node (node (lf 918828892453732493) (lf 9150404808059149271080) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67623924883483) (lf 111057654333473) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369885) (lf 1062964968028782614) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 119859250954395) (lf 9372062984415078187066) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564849) (lf 134148204068872) (lf 1564849) (lf 1564849)) (node (lf 8121032745) (lf 134148204068902) (lf 8121032745) (lf 8121032745)) (lf 3539287)) (node (node (lf 3959791659) (lf 76972793536524) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1107966880112607246) (lf 121509793849485) (lf 121509793849485)) (lf 16846315731) (lf 7600878292670588829712)) (node (node (lf 133053390684339) (lf 141297579786266) (lf 133053390684339) (lf 133053390684339)) (node (lf 9003002018649834291348) (lf 137447141605390) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204713140443) (lf 7527109337371195686940))) (node (node (node (lf 1220629) (lf 9371927866530652176424) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 137449758998632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14967070935) (lf 765696606027989018) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 9372026965513663807564) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459212463857270853) (lf 76968364261388) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1941613) (lf 909824988243640370) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 97318390292621) (lf 97867339808782) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1062934181702746126) (lf 14966972619) (lf 14966972619)) (lf 136905641205973) (lf 7895909108658213191704)) (node (node (lf 134702591025301) (lf 1157560355171254308) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 7231862348601457147924) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658288700) (lf 9371927859933582409756))) (node (node (node (lf 30238650343447) (lf 7896026217641687826484) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 97859890429960) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 882795691481808932) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 1319071) (lf 88520082333708) (lf 1319071) (lf 1319071)) (node (lf 14362984648) (lf 909804095509151756) (lf 14362984648) (lf 14362984648)) (node (lf 139104127590573) (lf 1126015363751673938) (lf 139104127590573) (lf 139104127590573)) (lf 3187075)) (node (node (lf 8707709976289488437388) (lf 141297177133076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399313) (lf 134148203528206) (lf 14027399313) (lf 14027399313)) (lf 8523800631) (lf 9371765728147973521432)) (node (node (lf 135802505322675) (lf 135250735710246) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626341195803) (lf 801722104512135188) (lf 67626341195803) (lf 67626341195803)) (lf 17114816735) (lf 7896026205547059920926)))) (node (node (node (node (lf 614443) (lf 9298140884738121613342) (lf 614443) (lf 614443)) (node (lf 16711622837) (lf 1098976176418750514) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 107756703236118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 3959660571) (lf 9372062982216054931510) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 1098968476816801800) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 945863679390810150) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 31338833174565) (lf 1157509776025010188) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 1125976880844701708) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161131920359472) (lf 5829873768000938803216)) (node (node (lf 16174686377) (lf 738678859909857306) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 945866977925742606) (lf 134704738771155) (lf 134704738771155)) (lf 1153058410315055288) (lf 9371657643955939688476))) (node (node (node (lf 43433863553039) (lf 9371783751342576058408) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393267) (lf 1157560357721391178) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 134148204068886) (lf 14832853149) (lf 14832853149)) (lf 3424537)) (node (node (lf 51129237069845) (lf 9150539933640156676168) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 693631310173945868) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 7748542331546732412970) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 102266259734699) (lf 1157554856002420748) (lf 102266259734699) (lf 102266259734699)) (node (lf 121509793800333) (lf 97859890495502) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 7527109330774125920272)) (node (node (lf 64324987412517) (lf 1107974029354909722) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384979) (lf 738671705165316116) (lf 14564384979) (lf 14564384979)) (lf 138004481663163) (lf 8855274910680699322396))) (node (node (node (lf 46732801187861) (lf 9372062974519473537064) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 1157562559026380908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967038159) (lf 8707745992987516633114) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 34636696870927) (lf 9150548944137946316878) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521466949) (lf 1062926485121318924) (lf 178126521466949) (lf 178126521466949)) (node (lf 68726792233005) (lf 1107983372787712050) (lf 68726792233005) (lf 68726792233005)) (lf 3539313)) (node (node (lf 103915460059277) (lf 115459526115342) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 90162503909390) (lf 5436465169) (lf 5436465169)) (lf 139104664461493) (lf 6862900447727854010392)) (node (node (lf 9002857885867424759972) (lf 141298653020198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 9076536755975767752724) (lf 14564384981) (lf 14564384981)) (lf 139105067180221) (lf 7895963155152276619294))) (node (node (node (lf 1252047979033067543) (lf 9298140896832749518900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 135247849177096) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 7748515306650433257508) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 1351717) (lf 10804641800) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593320968) (lf 1098955282677284876) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 9298240007368016167084) (lf 3375485)) (node (node (lf 104465417232554) (lf 10804838422) (lf 104465417232554) (lf 104465417232554)) (node (lf 185823237144659) (lf 882798990016725006) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672215) (lf 9372026936926361485336)) (node (node (lf 135252279746738) (lf 801734202965245994) (lf 135252279746738) (lf 135252279746738)) (node (lf 67626072629275) (lf 9076680871163843870740) (lf 67626072629275) (lf 67626072629275)) (lf 9445881521099733975230) (lf 7600896314765679738910))))))
set_option maxRecDepth 524288 in
private def p20625 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227c30082cf0a820f54310c5990dd21bac30d861d0c8a18ac36080c7009211d404b80e11b0a1ff21dac2cd059204ca074c0650c16183c44f8611113a1834450848f09160b34164890f097a20e44888307026a136c26c84a710c2222c08482e110f215ac2a1891281cb183430588a10c0211f416782bb086e09cc23a80c70562039404b80e90ff90316010802b0e7a03d4062438780ca293217ec48b05923532157c88b09b22932062c369009901966d0890f0c161834450860f113e01946d0849d14a21504448854310f2127c2458485076e01a43bb84a1091e0b3416489d280cb130c305860f113e1844306848b090a11f427e838700ca0f441ea83d907ba225444888890eee0b841d883b300d2159429483ca80cb0e1c308860d098613f46d084d70c16183c44f88a10c02122c242847d076a015c032853f0a82150c4488879076201a403582d306660b843bb87b5111203cc21b8273055e186c3228701018a176404b842111320ff41ff8a34855f182c308889d06ca1a4c17e4065876a015c6d084d70c16183c44f8611113a18344508601091e0b3c16680650f6a03c421b82730c32176c15787010e12186c31086d50c8e148406483690042015602a873c80cb0ed4308860d098613f427f8da109ae182c307889f113a180403285990dd6187436b86b10e7a06341b4852080cb0844105877700ca21e21dac3870c22183426184fd09fe182c24282cf05860ed46d687b5005a035a6d6cda109ae182c307889f0c1a2284300848b059e0b2430c8da38422194604a8776876b182c307889f0c1a228424584850a7e15041da88908c3309cc21b85990bb61ba41cdc7030e010e1e308860d098613f427f8da109ae182c307889f113a22843008485059e0b0c30c8839041e062c1c38057073619442cc86e90dd6186c30e87010dae148423883690bb61cf4139802b1b4519461c380570c16183c44f83dd01221dda1cdc38700ae130c306860b0c1e227c45082c9058614fc2a188790ca207821c3c60b0c1e227c30c8839041e0dec308860d098613f427f8da11142180424582cf05920e6c4488dad070e16642a18879121e1ac439e80010eee01a404a46b1891e0b3c16686b0870f1804306860b1142183c44f8da106f6186441c820f0736224426183d1112a0e1c24d4dad8c16184444e818b0c1a130c27e84ff1b42135c300848f059e0b34375861d0dae14841b4873d0d6300ac02a439b8a820f54218859907361ac43744dab9ab60b7a6d4c2d71ab71a4468d81068c33130c6d38d5a82032744516861902011aee327868f8d761a3a6adc60b0c22183426184ff059236a443c8d5b0ca314ec24d46198ca2186416f4da98c16183c44f860d1b4222842a18a509b4f14b424d4da58c46190a6d1c0d70f693686305860f113e1844258889c9b3f2874507823314b1274e18381351112001c41c4149942224fc0a489d29b3b14ec0dc409189160b3c16480909b370b0c15d89c104b5366629c825303713406252852f1a01365e308860d098613f2412c4bd1049365616682bb02fd364e0e181069b230fe41c04d8f8c22182c6c6c4cf0a21362e308860d099213f26c4c6110c1612542884d87832e35da6c2c2bb08fa03aa6c1c671038936061d780709aff129c0894d79831e05d2497c4591afa35e2496c92d125e0b42293c6110a4d35f621c843b05d919ee33d82b09af705ac08a4d7986da0c14249470f8e1e0ac26bbc109026935d65f184af17fd35ce0fc82011ae314d40db4d6f846606aa6b6c6230d9135ae30e86ea9ad31c0c32f4d6781f2112401680d48d631c0c35846c58c421b1423a46a18d8e1a82387c6790e1b1c3c38646398df218e26b2c481060d358e26285009ac3129c08a49db832e09f4084817093b327644ed82d09abf03ec6a6848b05a119ce37686729abb14c424d4d5b821209f40ef4d53898a354a6acc4a1094e0d12047c0fb011d2806170830693ff03dc07d875a93bf28044ff82d093bb27744ef82d09aab01b46aa80729a3b347431c4d57844235561f58d4c9aa7127c24d4d518a72126a6a7c0fb07de024a6a6c0fb0125352e269849a9a6f14c469b4d4989aa126a6a3c4cf0935351626a831a9a87134418d4d41878e0e3a69fc5391a6934ee2668d3a8ceb1c3c33a4d3d899a0c6a69dc359063534e62678251028934de2538d358996126a699c5f50b2534c62fa84cb0a2117ce30185f29a5f181421b82b1019219ec696c7030c8934ae304851f05621b6436d867e9a531aa437dc6e70df5349e0ad802e9a4b051c0174d23894a126a690c53509351ace29a81b48d5b1c3c359461787021ab42a486170dc934360ed811493831844306860b059a0aec26589c10a72170c128817f0a2523a6308860f11d1186630c8690938327042988d0c938312bc2568a5492d3270400a89689a3f14dc24d489b8c22183c25f84c1113523a625f84c111d1347637c86a69a3718643284d1999fe1a92689c6110c1a344a319c6f70c65343e0d48d0f0701345e35d86ac9a2b1b4c3554d1382ba13fa688c3830356343e35686bb0cd93436307860b1a170b2415d81f90b1934260f6899a9a0f199c324c6f70c9134160df81a89a071b4c33548e78aea239a680c60f0c1a07442b24cff8dee1a1a67ec60f0c160f1c2c54a3f895e28fa32ac6f90ca933ee16682c90259) (ReplayFast.packedGroup 6 0x144a094c60f0c16236c30888d7076a04a2136c60f0c16236c30888d7076a212c25e860d11ba21f40898543094a2942080c60f0c16236c30888d7059a0b2408084bd0266212a080c0290c1e182c46d860d11ba184446b8a4d09b621bc08084a5021a29442a1887c82030b0c01482cd0c16184446b860d11ba293426d886f02ea040452885cf14b2352c298818794aa12bc4f741718cd61aac0d3857506fd04061618029059a182c30888d70c1a237452684db10de05d4267849b0a7e182c30688dd0052293407f860f11b6122c24282cf05920b0c295852d14b202442e9887d00ca04041d780d712ee1f2c02c80950ef504061c8820b148a18042458485076628b402b82df038a1a1c33886130c361a94374837f07a21662048c52d148a182c0ed89770a9e1c044668395145900a6307860b11b6184446b860d059a0b0c15d806700520244080849d09fa362c262817113b634044258259097a367c4524101812206ec014860d0c22019c0a3860b0c1e236c46e88d70916121416682c302021504466818702e2362c24b849f076209b42ca84bb19fa28cc6d489d684db27446d58a2c830f1834048861100ce04346cb4101812200a4306861100ce182c30788db11ae04040848129909612f4528409180521834308860b0c1e236c46e88d710fa02442a181010942365a080c60d0c22019c0a382cd058605c44ea8d8b093e294451884bb097a03a616d80c58d76040a048c6110c1e183424e8565093213f2014c60f0c16236c30688dd0052150c048887c80531834308806702da183c30588db11ae0b341648135109612f4528849d09fa12642b2860d0c22019c26b860f0c16236c46e88d70c02083c0c584bd018a00a43e5843704e618642ed84730e0e1484072c61f0db10316307860b11b6184446b84bd0316083c26b860109160b3c164874b00620da429086d70c3a1bac2cc83d507ba23343bd806b01290246306861100ce05b4010860b0c1e236c46e848f059e0b3416482c30a7e15040f388cd00ae01ac03487cb0ef603c421b827301920f7410886450c3618f4045809110960004029874a8123183416486111b0e019e28384950a0501962b584970acd0156308860f0c1a182c300848b090a228444e889f01d222241b283d909760b5408080670eee03cc108809110c2061c26d85210dae187431f869500aa022c062830080ab0194010860b00ce1ddc0748889091e0b3c166800300a901963058611113a03a444483650c1e227c25d860d1142024443084db0c02061c29086d90c3e1b0c33f86d70c3a18fc36a861b0cbe1914080806514b6150c43c827100ce1ddc10880f305aa0f6416482c302a603fc0f3805700d6021c07287b48123182c308889d0c1e227c07488890976019430688a101220aba062c2d300ae0eda048c60b0c1e227c0338777042203cc074888907b2184444e8365012204a4010802d00561ed439e818d018a18a4315862d0c36187430f86450c7e19fc36180e5011104a6048860b0c1e227c30688a104da150c43c80670eee0844308889d01d2222425d83d906ca01942478485059a0b0c1a5817705a603fc084830110721a640c581290c46196a136c60b0c1e227c033877704220404308889d01d2222425d83d906ca019430688a10c02123c2428a5b0b321364377888b0c3e1a5c04883010ca20b4c1a540918c16019c3bb80e91112000c358873c80cf0b543058611113a183c44f80e9111212ec1ec80650c1a228430082cd05861a4c3fe809100ae01a403388790f6a09b410585990c421ba40bb861b01fe360a3fec2d50c16183c44f860d1142150c43c806901211a4e3058611113a183c44f80e9111212ec032860d1142218432cc4db14991946010860b0c222274307889f01d2222425d83d906ca180410885990dd6187431080f30c561ed4014873d031a0132310c0210c16184444e860f113e03a444484bb07b2183445086010c32188426c873d0056222a080c53f05aa0e443058611113a183c44f80e9111212ec1ec80650c1a22842478485149a136c26c8861111619441a58021005600b439e87b50c42083c105883910f2042408046518c16184444e860d11420194307889f01d2222425d8a4d09b2222c26d88610a7e0b541ec848b059e0b241d78651004200ac016873d0f6a368c31046518c16184444e860f113e03a444484bb12ee18344508065149a136c430848b090a0b3c16682c9058605dc06b87b50ca203fc3058611113a183c44f80e9111212ec1ec8601042201642cc88790dde042430f88390cb2062c003812885ab182c308889d0c1e227c07488890976183445088910a820b5417584a314a10b563058891090a123c032860b0c1a2284308889d01d2222416a888b06960084307889f09760b341648a4d09b62184015802d0e7a1ed4349820f041620e46bb887885ab136416a8a2e8e03128c1764387891e0b3c166805281d3182c308889d0c1a2284074888b09b2019423e82cf059a0b2416182bb05e603b46af8995112a1ff403c877681d3182c308889d076a20e4074860d1142122c164838709b62184358873d000235343bb43878c16183c44f8611113a0ed441c84bd070d1886306860b114209cc21b8611113a0da40c680f50c1e227c30082cf0c411a4e306860b114209cc21b8611113a0da40c680f50c1e)) (q (ReplayFast.packedGroup 6 0x1e0613e818f05a11dfe49a893305a11dee4d989b105a1158629585610b911dde1c985488e9f0dcc293474d87262faa040c3bb01011c3e38785ec8e97086c099474587220fc41c0463d86ea18f239ec31f05bd080e14085e883ff080c15a81fe8e7712bc2558ca08e7312bc2558cae8e271924376470387460e2a380c537071d1be60dd80648def132c36946ef98c20e5c5e545c7816603e40678492810307cc04045c58b8e12642e246ed8242040a375c3f107051ba60df81a68dcf0dd402946e383b20452370c5b309350b5e67f82d68db70cfc17646d99a2e193a36bc1bd034e1b5668381068da714ac2ea46cb87260dfa364c6c50e25146e28d85108d8f14e412981b68d870dfc360cd1905bd15162a281a88d0b14ac6914677819602da314c0cb00e517c628e80e50d610b3e1ed82ce860303cc18042ff87ae0bfa2ccc6050c5103c63038598818f03c406345ef8c0617ba2f6c6030be103d630185ec808f03d402345978c0e165a026c0f50099012607a8048811703cc045408781e6021a044c0f30111175e30285d68bb318142ec451d8c121472332c6850cc919be33b866e8c7719dc31d46378cee18da313c6770c4d1a7e36d869e8cc31b6c33046b58dda1ad235cc7030d711afe36986e28c6b1b4c31a46bd8dce1b2a312c6f90c491aee37b86e088eb1b2423a46b18d8611d2355c6c108e91a6635f84748d031af423a42b18d020ac233fc67f0561012e07a804a8c5f1834317463d81fa18f2315c2770c55186607a8618809f03f4027405381fa014a069c0f901a5014607e805081a303e406840d581f20352076c0f701d9025607d80948bd318342f445a18c1e16822cfc60f0b3d1676307859c81cf03dc07340eb81ee03aa2ffc60b0bfd179e30685e68bcb18342f245e38c1a178a2f0c60d0bc10de607e83788d2f0a0c6b34683856211d46b686828cf319e4158465185621a14341464389a6190a2bcc5790c1e182c32846958992058c0a1462184aa183430586208d270fc418c468792a600544d2465f8cbe083a321c60d0c1614e4321467d8fee00f439c45798c1e182c2bc88e700a915e62b88579111d19c63fd803d0e751916407803d0e8912fe3088645097e130425e88b8897f184430788e3097e22ea32fc65f09bd19ae20c831a8cbf15e432346518ca22382322c6110c1e191226fc60f09be197a321c2510b85137e307864311d2137a32fc643118612f442241718c1e182c0b888ef097a215a320c6410126183402a86410b4e225a32ec6110c1a05c447585a71155196e09d84fe8ca322342b988de8c87184432141398ca2260409c81f113c5190e42888e91181083e307860b02e2083c32184bf119119662d88d290705191e308860f0c8e226c44284bd110d194609c81ef03e6261a323c6110c1e20d441b84bb105d1916426884f09762102321c60f0c16083c42f44df8976214a26ec6110c1e183426f84dd11e2216c26088c48c83183402a88810b4a220a049c5ab0b52024a281c503137518fe4a3832314bd00fe01e803f0fd1157646988cf09b6219a17fc0f100b6083404542cf81160bfc16786428a97152c2ae849a8c7b0664028437986f20684029463186e210ec249451f8c12147a317c56108861792316c60d043e15542ce40d781f2035a315c13b1af118a613985d8819303d401284350191188e078826f00460322180c21107ba11d418080868c4314c42e140c5818a0b7230fc4c90942344a30ec53319f90bf619a8030859f1a1434c418b83f214d42c5409382e21834305860f11ea0bf446584bb059e123c24582cd0592014c3a7809303161e0217ec2f10c16184417e85168c371b1c3174619831a0da40244615875e0baa309c4a51a19180636386468bb714a424d45d58946126a2a7c54f0fae1f14054879e8a9f153c405809d1161141e306860b0a0d15d624e84fe8ad71844306849d099213fa2b3c1710c1e182c45b84bd107d153e051809b10411506308860b0a2114864f78a5503de2872283c4c50b8d140e4d78323123d136625382ec88e7129c175426d81e610dc02c826c87b31bb431f43d58cfa0ac20b8c387076a05c217ec6110c160b3415d8d8d02fd05c630586110e9a0bf43bf885d02e20004308860b08fa0b3c15d82f111ca2404076803d10450f46079808b009a0ece31f86ed0c550d96363864084db09cc064420f8c22182c10784bb04d9083e308860b041e231a180c63f0dda1b0216ac61f0c590abe261851284e3127c176426d89822172115c4a50225083e25e88468317000c48741718c22183c30588f30efe217446384c1000e243a09cca231a1227e2094c09105b5040616f80918d760412014c6230c610086010860b0c1e236c30888d70052212c25e89d113de0484487402999f60086014860b0c1e236c30688dd0c22235c1da884b097a008432c886e8043183c30588db0c22235c1da884b097a04040ad80211a02024450e8a0f0c160b0c15d8a5904b208cc45240918c1e182c46d861111ae0ed442584bd004209b4048810d1a690086136810d0202056c0a381bb0c1e182c46d861111ae0ed442584bd0316083c01080290c1a237416482c3025215044668a0f149a23ec2e785d514b209c4265849b0a7214c429b81e1143a2954522805700d605c43e586151a5e1974115813884e3132c0bc860b0c22) (q (ReplayFast.packedGroup 6 0x266c48a807d024a1f6a0c5c9ef0cbe27e20b8c1ed034d053600f856a829314c469a410b89a6213a075c60f0c160b2415d818b0b21024e457809b0fa90086305883d0042125c30789e90126162c51f40938c16125430882f50a2100860498021092a182c24b860d0b8600644b54093804212e407582550291008601084b9107a12542478485012635640ad810b0285024e24a86110c16144424b860f01260bd467d810b0b16061c30584950c22144424b82c9057607ec10081b88217008425c84950c22182c289813b070e00ca049c5a3092a184430584b90a2220f424b82af0c1e123c242847d059a0b2415d834505ce212c09682f50b160e2c100841f0126061c0fd865f049e25a2049c0930c8206e42904051815a00d2010c4950c16125c30680510b86007c085814904aa24a419182bb092a182c3088511069a125c028801f05860b24166860d0b86052412a825313be170411383f1107a0abc24784850692183c010830d0d3a340c0d581e90aee163450b414993821a1a085c2af1422190c12a8d9b13e1014641e82af091e12141a486110c1e11f40a48425029a01444dd8a5f149a0ffc46884b1119d01460a6848508fa20f40a48425055e123c1a4810b01d605c402884a5094e20f4157848f090a0d240a6802108fa052421286110c1e183443e85a511aa12c446c410b80a21294253848508fa20f40a48425055e123c1a484950c22182c289810b0c5603ac049887c81d7221452c4051829a121423e883d0292109416180d5055e123c1a482cd05920aec0bb805102e20c844ec89c5128e053c3d480eb013a1f92190c2af05860b340bb80210c1a0ffc2d289a110da053c48f41718c2218342ae4051855e0b0c1668177029a121423e883d0292109406a848f069224fc4dd8a5f07fe219c3e3802300a21d1a0a6c149107a0abc00e850282930abc0a681490c7e0c84251817114b60c8c4a14171855e05c4009893e82e30abc16182cd02ee1844307860d0b9e0c8c49e817110e212c44394171892a0b341648171025a13720a4c83d055e123c242834900420b0c166814d02ee1254306814914b229344e8893d029e21b400f85a5141e219c310818682930abc16182cd029a05dc41e848f090a0d24308860f05920aec27e814914be27644a3814f10d221ac096882489fb0b34164812d1089052641e82af091e12141a48021092a18443058511069a169400f830d0d36192415782c3059a05dc41e848f090a0d24308860f09fa27240a4886910d612f408144fd8c16125424b860f0286093c685886e829b12940a6888314a1053627e83b5107a0abc24784850692129c1908845029a221625689fc829b0abc2e7814c86430b3416482c305760c84191892d063e0c82441c4ad13e921f6157860d149a294451689b70b9e0c7c1ff88d286430abc5178321127d21760a5831f01d121661fd8380909720f4157848f090a0b8c1a2484987260b72423cd03034d2116308860f0c1a235442484bd11b1210e0658034907b0d646c444b9892a184430584b88fe720043f9807b0ebd202e2d2880a8cb70cd418b44b99b2a144a259c4b50c22183c25984b9076a216230fc15b022112fe1da84be829b12b44f841498292187c4e4814d1245187e0a5814f12510abe42e82af0ad721f451e42af855e150600c89628a0f051c37642af855e184430784b5096612e442c8cfb0c3e150227fc1c3020913f6009893c855f13fc2a082af093e362c1a0893d10ba004c51e42af855e365427e84ff0a0e294227ec4c910ba1844306848f090a12742b584fd0c3b058c1a3450789fe061c29f84ff145a217451e861d148a212c32d82dd14b21a341fc8d15070113fe2a084ff0d2a132442e886f0c42141c41e80931482004c4a3483d8c3e33ea27fc5410992217443786210a0e187430f82af0c22183c306860b0916121416182bb027615ac27f8497093e16341d88cfb1106096c0d6883d1086221442388451461221616682c905860aec6af8070908b2114514839712e1210e308860f117e210c25e88bc910721bc305860f0c2218342a084c9055e04ec27f84970b1a0b2415d824f03f1188630e848508fa107c310842090fb12b44f4487989862156294885a83f70b2415d81fb05e204e4323465b898a2174247848508fa196c28383470842197612a86948acf130c24d40938cba024a2a0cd95055d05c617885408127159c0498170907b132415786110c1a123c245813b00ce13fc17183068cbb1844307860d0cba024c2d288b3116a12f441e465d8c1a197443c84bd10aa169c41d48798c1e183447685a7115921be25584ad13f11bae3758d4490c3356c16d485f8c22182c1ac851090bb0d64263854090b7127424d465b855e1844306860b00ce13f409d84970b85141e15786110c1a182c2e08507092e196a42bc39306f9214e264816302812146250849a907f0e6c34c45878b0e20fa427c25502892136187841e909729141c98a50908f2114523839512f521161c9839912e521061278144907f122c23e82c9057607f429d83ca9073131c19c8316855f184430582ae906b131c18b427f8432167a068c0d101aa09fc0384823887210923e2c5390f89203e1f383df05ed1ff618282ea8fef25644ad84928faf14dc20d838c8f9726444c782d08f8b073c0db47b588361c023cfc0530065) (ReplayFast.packedGroup 6 0x147c00680151239147e48b800f1299146e28f851b12c200544da859114360b1c16082cb057227b40fc87cb03da1c9a28dc4cd09c2123407e80f701f2124416583f1095a25440068015124a268c17e8839083a149c4fd85110bd6146c1dc8621860e0bda28dc51b0cb1162611381a88a3f133418b831d09c203f407c82c105960fc42c482fd107218840178173094a1cdc00b851f14191cde1f884e1099a0c5c18e80fd01f2162417e862105820b2c41c802f02e612944b0851f8956126c294851e8b1316244938017122d1c5e1dd8d108a3f0dec4b38015137e005c50a8591091a11fc16380fd01ee0ae407d83cb03fa2664393877f0e6e00ec28f807b0e2d1dfe07e80f701f600e403e851e8e6f03dc07d876100f6204a393c0fd01ee1c9c39b80390fe91c9e07e80f70076010439346bd872a161a310c6210f42284c00b89648c43123423f8491090e1fdc00b8a028b130044006895489c321cc270800f001a1622270c4e110e6245c00a877e8b13257c20c894c8a37089c05844e1911a21cc443862101fa03e469382fd09c213541ac851b13d6263448589cd091a0b1c24882cb024204ac29383071486144417b82fb0b121dac417451b949212bc4f544e1911a21cc44380fd01f2349c26a84e1002a253c47f8359062e0c7428d83c712ce12bc4a8451b81fa03e417b82f9005e25440a3888889c321cc20c8417111a221c31080fd01f226e443889a301fa03e46938903133e135418b831d1a4a11fc15c88890dda0be432582f70d7a0f1c27085ff0a35223643980fd01f20bf4246847f0922121c3fb8a27002a10644d54889824203a2443c889110d1dfe16382c105960ae43bf84191239222e07e80f9005d22264398015002e269c20c8a0a910f21cc4af89550832006c4a64885910a007c00c8954910b281c00b895c910703f407c80308dab1b540d4487390e6006443fc95110fb12b44b0487393ce12b451c4871861e00c2437c3d907a9188607e83390c4121ae29781b48ee7016c02c80908ed703dc07d87db00ee1daa39ac0fd01f620bc3b980010e6921a60b681148e5702c421f80d68e3b2c8c06c8bc88a3f1cac03b871c876706341b4851e809708441ee80890766012a42fc215032204ca427c46701d9212e1fe8380908b164c2c683c30b4105960b2816b03c920fe1bf883d9a320b72317c2810c5d20d62ee85c2905313446ae463780c618dc348482586ee014a3f3c33902da00ca3f2c15b02851f8e1b88d650695111e0ad84468f8708640f247a9894a176a223c141028612e432f427b888e09ea3d0c3930b0d1e2e22d85bd0bfd1e16151829b02891e0626a829d052a0512343c5c50b9614ac2f44503894e135432381150222050c13a868684f7140c2f3827b0285136626a84d9062d1d5e1f7806e8ea71444389c5190dcb065429344d9894e136418c82e907ce116421c836d04bd0f8622b83e08cbf056c30f86430cbe045236cc83f0bad1a760bc81408cfb050c0a08111022a191c13a867c8cbf09d432f469b899e0502349c255016d1a1e26a860d028219f614b865f83220792329c44901ad191e08a821b0221191617d82da8c87056c30f821b02291906220825e8c7f0f8c2d046278c4e1a42318c085001518ae267814287c30f84168457d8992126a13fc21904fe16842be885a8487090c0a1462182c600ca182c331060a097a308c2150c15183e23180ec8c1b13540a1460b832e09dc0f245c7842a07922c8c0f701f2093c058458785be15e668c83808aef1c4c329457381f203ec03745718a760e2a2b5c3df08bf117c12f455d8bea162a2a6c539036d150e1ef83850795150611185a0818f10dc1cd8d2d1ad21764063823702a1082e10585430b2d148619988348a070a1427d85e689fb1d9c414805b0f41137e2a682810936132c2f344dd882e0c6225fc34105d112e60a08297028512ce21d84410719124e01a80310332014a247c07300de08746a6448b899a0cdc18b402180421e02242c0210b8d0b46010863084c30084497425f8042124a0f2c02105a1078e12f82b304c101560f282bd03c5008602a80210932217a23ec31d0d250ed6049881e870f02743e1402180aa0084266849a869b0b7c190c68f0dc90c360dd854885eb1b641c0409181220b72173c53b071d0b361c986c285931e5403b875685871e2c03c8752857714dc6a542af8a62352a107c7c71022026c45141fb883602ca0c5c7850fce028c3f1414d837e21fa09cc4d304aa050a075c53b036d015602a814d059a0b2416182bb13ba04e407582f51b1d04e602a8953091e0b34029847d057603b430782c9040227e409c82f505e60ed44f784b3097e083c32385730c8904e602a82c9057608040a682c3059a27741da818b05e2363a02ac48f059a014c09c82f105e612b402a41878fb220cc03c876880ab0b2415d80eb040211f4076860f059a0b0c4b187cb14aa15e40f980550cfa15c433841398ad6150409c80eb05ea0b3416481330042184430582bb030e191c2c3849b0a2e133c0bf41878c22183c30581e90b1a12642884139859a0b24099848f00a60534010848b08fa0aec10081fb05ea0f2c0c384b3097e083c32381390a76126c15784cf142d0abe23e82bb01da183c0f985730c8a252a0fdc2cd059204cc23e82bb01da061c16482bb040212cc26f865f0c8e)))) (q (q (ReplayFast.packedGroup 6 0x1234145805b041a081c104883b110221ec44b82291156153c1b484550a8203ec3bc80f90f7a03dc40180ef0a7e156c2aa88a7012610cc1eb86d88527017424882cb0c12226202dc05d05260a2c1b380fb0ef203e43de80fd0e8203dc4018045091a0b1c07782b10cf60d941cd805b1076000417f88a7070e168202dc05d05260a2c1b380fd0e82011444b805b06d222aa149c0f7100603e4149828f0a9e08a4440428b81f201743de80f710060b04243826b04e621ec145809280b703ec3bc80f90f7a03dc401848d01de0ac433d8365073615041c388a708660f5c02d868301ba021a04fc3650c360f6c04f43878a7e154c04984370bad0d9e07e8741031a225c455435f891a03dc10682090fc21fbc2ad854081e3123416380f70e2a1c2c2f7856d0b3a14fc2a980f083671234163857f0b3d062607b80f9050e0a343fc82290a9d0226106818900020ac40d9861b01110a2e2aa85e8846f1234163859e8453123416385810b3d071626985c881e3175c40f409f80060d9c04580898176013202ec09f0b4a0b1c07e80f701de03e41608487059603ec3cb8725051602243ea85e90a7e03c42aa85530f5a01d43e68263041201741eb88f903661e9444b87d1031a0f5433981c501fe04d20d9c001031221bc04540f1890e0b0407c80890faa179c2f4852b01ee1e5c14585a509220b2c3e985270fa206cc2da80f104c61eb42af849a81e303e407e8725031a0f7410886070a7e03bc32886f3096203c20d9c0f901121f5424382c10bce17a429584cb0b9503d62b785ee811303dc07c87970516169413480890fa6084407c80fd0e4a03bc24882cb0a4e1f440c683691a5603e416584910a4e12c43e8408984d2181407b80f90f2e0a2c07e87250b4a011424682c701de124416580890a9e149c2cf85a10fa215b429f818d01ea1c4438a839b0ca2175c10484310f5a156c3e640898b9a123423f82c7057202242ff859d099614ac2e4408981ee03e43cb85a5008a16043d980770bea2672022c47f01f20b0424382b90b46179c1e685ff045215ec2c0857f008a022411a82370b4a0d7c04d80930f9e1ecc03e81b286bf03dc24382c10b46179c40f87f9103201ec0d9c993130a260c2e781b3099e15644cb408981ee03ec24382c10b46179c07e80ef01f2124416588030e8222bc3de877911522204302843704e60f4c2298207051e149c455818d06d21a0a022c5a308fe0ae42ff856d090e0b042f380f701de03ec1f983fd07ee0ab436483870c0a011404e87550fe620041e986ab0d6a0ef2022c60501ee03f407780f90f1a1c843d787bb00ee081c14783d3077a264c35b86ad0ba6369433c8681008a0222156c0f701f20d7a114c3cd090e0b042d185e701ee03e411482ad06bf02a405185a90f390ab62d1847f057217fc2b680fd01f21d7c15685970eaa0274390836906be1efc28487b88b2f1b241ee8211090e0b042d185e7070e18141fb83f301fa03bc07c849105961b1437885270b2e17443418729013a1c840c687be8e5303f407b8729031a2012156c4870582168c2f383870d9211fc15c85ff0ada1d64156475f81ee03e4403809d0f810e1e07b80f9070d1d6607e80f90eaa027414887210f560da428587be8eab03f407b872906d20d7c40285090ffd1b2607b80f901f61d5404e875e855b0aac15482ad07ee0fcc07b80ef01f2124416583dd0d8a1bc436e85270b2e173c28e8805013a1efa114c5a308fe0ae41e685ff0ada121c16085e701fa03dc0778491059603ec29387590452200c3a088af0ef222b4455860504e608441ee818d06d21b240148da50ca2037c06d87658c3202ec043422981fa03dc0778229045e169404d881d103e1cb43b2881a8eb303f407780f901f61ef43ea87d30e4a1d643e88229045e1d96302821107ba06341b486510d931bcc36f85970b9e1472301c7d3013620722f9c09b086e207a2d2c0f701f203ec3b2809b0eb10f3624382c10b46179c07e80f701f21244165854f101216943a083cd031a22621e6c0f90f7a121c16085a30bce22bc21b827301ee200c22a82930c0603bc24882cb079a194438a85f30ada1b2444cc52711551b2607780fb0ef203f43a0848d058e0da434183dd0b3e22b21e6c0f71006115414980fb0ef203f43a08603091a0b1c07782070422082444088ad10f6225c45583690b3e20bc2b68583114e17cc45483cd0d91225e24882cb0a4d202607b80f90b56169c1da45a581ee03e42d28387870e20220bbc0fd01f20b04165803102ed0c8e4d6891d064626e22acc559093518fe2fa858d0c7e34ca44ac2130401017e02f82de9123063c0bb471d8e3a2efa446c88d17ba0e54641488d87260e5c5eb4889847a06da443c23b036d025610e806907d60252439c43f01a921c626a83168ca700b4329482f843e156c2d046d587d60ec20a5c14b0da9204e29884c50b951fde18c836b0635171e12781cf036206dc24c84971082050c089818f053a05642e347f58d1a345439b477f849e1832380c1b7042606e233ec1bd020e06a40a382270285184626484a10cf915ae14a81150c2208aa259c36b0a6e12cc29b87010ad60e3239bc395070118d631a864c8e4f0e0469485ae8cb3148422c83188a3727dc2568a5289c313841bd848708fe146c20f842101ee03e444282550161146e1ac851a8a3f) (ReplayFast.packedGroup 6 0x1426b80fd01ee037c2d2809b0e5a011402b803f055208bc0c480bf07ba008c06085f30b321c1438383d905aa000404580bb002a011a000c09301be026c07b80fd0e5a16940228057007e0a243f4828700021fe2011c09301be169404d804500ae00fc0c480bf07ba03dc07c828d0a9e0a243f482870ff208b407e872d04ce001426b80ef0a1603741b48023031613ec4088025086a013436e861b0d421b140248327069e143c40a404d81fa03dc396836900bd008e1b4802302a2198c30d804d0003000442f87e080af03f407b809301be026c396800501f2182430280dd103e13bc2788811006e009447b404581fa03dc04980df01361cb40c0818d0fd2037428580fd01ee024c06f809b0e5a063406e800501f206140c584f31022009427885f3018213b427282670b4a135c16382c10b8a01142cc89450e121a540b686011432032413682310936015c3f78a250a5e079a01fc0f70126037c04d82670b4a03bc07c82c1090e00fc235846f07a60f5c1ee8819102e02fc0d9835f0a9e194407885a31012154c2f2403f81ee024c06f809b0b4a001426b80f9007e081c10882090ff202fc3f782290a9e022406085f31012166437f870d013e114440c8583046d027e2f7856d046d0226002848d0582121c31685551026179201fc0fd01ee024c06f809b0e5a099c2d2848d01de03e4248867f0ca219ec15886610d3e03943858d2d013e2034063808901c200fc34184350866083c5008816807f024c06f809b01ee03f43968267000a135c234851d01ba038c06085d9008a1424285803f1029038e07e80f70126037c04d872d04ce169400284d701f213c4277818b1022008c0a986230ee60ca2070c0ef01be099c33d80c70cfe039416a80fd01ee024c04d872d000a135c07c8049004600940c5820f09e6017c06e40c781fa03dc04980df01361cb4133800509ae03e41b18369041e037427784f30182062c01180c681bf024c07b80991005037607b80f90fa2026c40d40db8a52159a061c47f057221e42ff40bf812602fc45640c1812603dc07c83b4817f03dc07c8602817b17d42e540b5898a13d4370409381ee03e405a89b5095a268a03ac5331a81017e0c6851c80b706341b485f0805312742b34005805203dc07c80b5000a269c025c01712990016002809301ee03e405a802900ba016c07e82c1090e051c01b891d00be008c3e387b70096168c2d485e70f91017e07b80f9016a00a404980fd00ba016c39f8747009603f416084870b4616a42f38748809703dc07c80b50052024c07e89b9028e00dc48e814f133e012c160848700bd001607b80f9016a00a402e89ad01fa00144cf8d270026247202fc9c309a6071434285e8800b024c02580f701f202d401489b900ba016c160848701fe00142f489bd038a270c2e7817710d9001607f8093009603dc07c80b50052017402d8005038a270c0bb886710da16a44314005812603dc07c80b5005226e402e89ad00b603f4160848701f617342f384e30d9e1b443478d1b017a26ac39e82db0206041c1c881bb00ea240c4b6800500be1c8a05ec4d30da5024e243805d09220d1404984a30096351a049c0f90922121c02e834901fa00bc0a380f7016a00a44dc8d27133e012c02d82c101f617a44de81c51386173c27186d10d9a346c35f8d9312da15cc1c8830d00d9012e07b80f9016a00a402e805b135a26e416380fd0582124424382cb0572012c29885290a6a14cc2f389c3137a26a43bd85cf07f2234c1a48d27133e077c0a6404b805203dc07c80b5137e03dc07c80b50052012a02ec3591a89016e07e80f9063a0c8c01b8d2702ed012e25789a2808b01142d485a71041011640588028053123416380fd01ee03bc07c82c1090e03ec0228029009602a405187510e3e225c3cc860906d20174049854f00b60a342f385ed0f3a1c44386842f04d20e6c34085d707ba14fc2d0879a8127017407c8029009602a407e80f701461c7c44b879906d2182407782c1090e024c05e83b30dba1b14217842b0f3a1e4c2f385e90b6a152a05ec029009602a4051809300ba03e407e80f70e3e225c3cc83690c12011424682c701de0b0424382cb017a15b42fa85e714ba1e74217826909b61a64355818b073635ac2eb853f0b421e6c25e820b0f0635dc3c440bd81f203dc24682c70b3e12c43cd409381f203dc07d875107a60f743ca81b30f35017607c80290096028c05480f70582121c02e826904c61e743c485e9010f157c26f405d809600a405480a301ee03e4227854f089a1e442878787051203ec3a8844b0f2a06cc3cd821101fa1c7c44b879906d2063407784b11a55012e01480f701f2012c050878c80b70b0424384cb0d0d012e053802980ba1244165889901f601743bc805b115a0f74108829301f21ef407e874101ee200c07782c1090e0b2c0c683690052024c2f385e90a56012c043826b04de02f4060887b10ca0f442af8001107604246a58172809703ec3bc80fd0e8203dc40180df01b60a44147804b10ea2204000885f1075021e06e8369031a1a0c15880bf0186186c1b2861901b2021a06ec18d01b900a60c683dd042209cc01480dd81c6038406e82b10c360d943b2402984e610dc1b4818d07ba0844341847501be036c014861901760c0202dc29300ba03ec3bc80f901fa1d0407b8803008a)) (q (ReplayFast.packedGroup 6 0x402182c29d004109e61a28492826302b413c40f5865e04c206fc0df01e909e613c80d286030c6c3fb845e85ff17d42e042d590ee1fac03c876e81cf1174073427f892e125423c85fb0b2609fc2c542cf859e1fb403b8770859f01f403d875c85570e2c155838e85630a8407642ad8326014a155c439076d0aa60428636854f041414dc8470c990a4e21e85e082df05bc0b481e48523051c113860c851f192467f86bb020a0b742608546851b17d42c6428b8cde19f2144c3eb00d909ce21c8441063109b62e782350b5d037606e826784ce12bc2558b7284cf2de4108c4ad1769083622d8510838b1b041be4083810601c20d2c353065e0c5a0c6c25101d5045e0a3869c8143105c05084b30635037624b80e3031208a40e280dd022e12b41c8818d1751045e1c8820c81bb0714139826d0d2a058c1088227095a125406d8497175225841e380dd04ce2e3c34881bf1a3619bc0828117034909ce0e28b6f16ee2dc45b982370d221a3468d86bf04c62dcc4a88497092a036c06e8b6b037e09be08284b70a8d07160e2818504db08bc135c4ad04d3007c5c24263803e2da20e2c69510a6058c0be81c50726090e1088b76838b08c412181c5042312b45d941c5844e125406d849704c6099c348868d0cde34540e28d050702255c1fc8211172507160d982510389099e24a80db05be0b7418e82f905ee0d543cf4263892e0ee41bf86af0cde34142568b8f036600745aa4243892a036c4a88b73048608445bd83f90af208da121c3b906fe1a9467f8237808a29ca118cb6f045f12b45d0422d8c92199c682422996be12b45b14211813e00dc3e1809c841f007c5b0420d831a2dc2105c68f1a2e0b7c103c30b0701080e08b81a682e306fc0b841c58d1a34541c0801d07f22d720d9c24f036d06361e3838a831709542e5418985a612a20c2cb69003e2dba0c0c4ad171d05de18f87a0829708cc0a541538b12050a0a6c359062d00de0af803682630cdc12f412f88460002084c1bf046a0ff4687410380362d4a07acb2f07322eb2079c80f076103c66a68d4f01df0f9417b40e586b220e2071c2d306b220e425440e1862e0c6c18e83f10b0d037e1c983951669032618b80c90635037607581b5048e08ec0fa81e481b7055c0bd814081930fc418e87a0810f021c10140c781e60b3a061c4a50ad5030614b865e817f0c0c18240b58a5a1c0a055c3330cb102a62518614814f04c4162812e814b057430840a388ae150a050c4d109b9027e2988d32813b14c42ae409b849e02e2049c4d506310016250800481170a0c329408987d220ba02fc4a110d1016e152884e80af127c25f404d85361e2a024c4d50289011e25382e8808b0bec16e403f850a110c2f3403789a6090a013c2b7058a07e2012c42908ee109a011c18f02fd00160b68110800303dc07c800509ae024c0008025014602a4022854f009a00fc234846d089a1e44011879d04d2176438380e501f203f407b871f0a12017c3cc402381ee03e404980450a9e000401280a901460014026803f07ea11b4234802301f61d4410880fd0e3e181c26b80ef008e13142d980b509361e3c27b818b006e009c49883270c1a1a8c493822d0091011e1608487008d013616084870b460ab4023c0c30bc900fe07b80f9012601142a780230002009405180fb01521d441ee80fd0e3e181c00284d701de011c15382890f0e015c01f879d0bb21c2436283690a161e6201fc0050046181c0498001004a028c05480f701f603e43a883dd008e0a9c022854f00ae016c332822d055603f438f84d701de00fc35880e501121e3c045804d0315022e0138150811300fc26b80f701f2022202bc0f701f20b04243842f085a10ac3ce878f0f26139c05a854b0bc9011e07b80f90126008c0008025014603ec054875107ba03f438f8607000a135c02386df00ae062c132818500b611c4217842d0f3a1e3c044c4ef0a3a1e6202dc70b09ae03dc07780f908ea176401f879c80af03e407e80f70e3e03bc02b847506c60da43c784f30f31015e07b80f900ad011e01180930002009405180f701f603e40548751042203f438f8607000a03bc024818b008e015e217842d0f3a13ec3c74047812603e407b8001004a02a407780230c0e028c07e871f01f61d44108804903160f7400284d7008e1e74026c4f100b61e62024c265030a1942023c0230126000401280a301ee03ec07c80a90ea208441ee80fd0e3e181c00284d701de09a42ec86510e1206340c286c50f32062c1b184f30f1d011601180930002009405180f701f603e4054875104220f7407e871f0c0e001426b80ef0b56113c14680450f3a10bc13485d90e121c2c362865106c60da40c2878f0f3213cc0c54045804a0a34000844f0b56008c04980a301ee03ec07c80a90ea2084407e871f0c0e00140778045085a1e3c27784fb0f32062c0c682650e1d011600280930002009405180a9007e0a3422785ab004603dc07d80f90ea20f7430380ef0d021c3407a403f81f203f407b871f06c60da43c784ef0f31009600080930142024c01f800080470004049848d058e03dc012809d0146201c2d0802501260004051809d01ee201c002849d091a0b1c011402581260004012803f81ee03e4053878c804b000405580928047036c2cf400181f200043de809301ee02943cb40018126) (q (ReplayFast.packedGroup 6 0x14641b9845b04be03bc0388bf081df0fbc077411787720be417b41098242135408b81ab044e01240a18179028e15dc08c40c79a3619bc3768137035501fe554807f14f6005c556407f953a135404b82d302e22a4c55b807f07720eec55c852910aa35240848a8906b221c417b87e306e20c1c065880f0ead01fe26a81ed018e0e441ca8a8900fe1abc1ac86ea8973032c0248677016205f420980ec86af032c0584209843a077a041c32908160d5a03fc1ed0c7619bc03f8083034d031e227883f0d8618ec337836100fe069c10481bd018d0a2e3d48bb284db2bb40c4c4ad15d105ee0bd81e4812f025c0c4421f8a56131442d4189803a0622106ccab032b12b46774189802a08c2084c28b0971025e04b801504cd025e0848195043e025c0c4859d094212942cc83930b1a1aa437d801b04d9025e10f85b3043e0654084809706f608342ce421f832a16ac0ca809709aa352415785290b320e4c1ac8588832b04242d48195012e0dec00a82290b660836250820c832b20a46a4852909aa025c1ac821f0b11042608485af0b66062624a849706b217d46988519032a05fc15a829d052e21140c4828c8b6712541ac85f510e234c428c837309d61b922d7c1090b5e0dec04b82910b6a166424e820d892a0d646a28871087616cc10645b586f6025c24a83591a8a1624438821f0876083424e85b388460dcc2fd8368821320a408445af8b5216ae00a801b16d116a600d85a5802a160e2568b84821315cc2c185a50b52006c0848c948b5316642d2c01b0b4a04242d3c4ad19a516962568cce8b0703fc14885830b32087e1bd8015043d167600a8b5e8b3300545bb40838376020a148c3930521045e09086690cce19543248119022e1bb22cbc01514fd05c61c98170852313541484583802a160c5de44519a9a120406a4291837e0a44227c6af0d22113a0b8c45102e116361ac838107e234f22c4c37b1a8a21c41a783f1063a0bdc1c082f905af0b5c3524583846a212c00a86af0cde06ac0f68b5f02122dda2c0c00f158109b664a8c9307fa09b225cc6af0d2212e22bfc31b0b761442282c5cd028e141218cc4d106310f3626883cc847319d411c457b899e323a2bcc3f90af11146228866c8af315e439e4573899a176a2b7c5291a8d15ae0f88716841b0c3c10684228acb130c2824161899205841208142813305b43094061813201822afc19d00a5157668e837e8407080c1de455b872a0c5c18d831d07e21b0439b45598956329a2aac08500fd154e21080008aa32dc42a7c4ad1751152e0088ac88a8f00545cf4543895a2c422a0c4ad15fd04261c9810887e70e4c41e83f2825f0ae424382c104b604ba28ec3fb195912e61ca838109720b7a26dc4db1819142e2658d1e8523346c3378107052206a214dc29b077912e61f884b88a1305643714315890611ec1b88423062913fe12d800089f7007c00c8b6889eb00640098ac2819f033c24944f18f422b32276c08500861c6a273c2fb024a01143138630897f12fc22344e582b6045201fc03f0ac9138e2688d5089bf14e46a544dd97be12bc5e944db895e3062223c4cf088d130622384bf82b6222a25ec01f00322e0a22ac4d108a912e618e8092896f12b461944b584ea0782259c4ad199512c62568cd6867b0be41c882dc81c70cf4071447d895a3362031c08500c511d617d863088e3333424e8cce88df2dd424e8b7688db2ec424e8bb284ff0f2413f446b895a2ec218cc41d063111a625a854688bf003c5644285850a170a22ac329082210241ab4453895a3122194c31b06520c62228c68f1a2e113e16f847d070111362568c78886f0e5c1c042198432168221acb7709462db21dac3b50946127c67c443388f203b2218cc1d094a30fa217cc43094a31ba215cc3d093a30fa214ccb5093a32da213c01917610fde679849d19e90fd6675849d19d90fce1c9885887cb33d42528c8887bb336c24e8cdc87b712b457c43d998de127463643d79792129c5e5414f829e364a1eac6330ccd0a0e141814287a70e541c98c068337066c29343d18266043a1e6c41d06350ef60de81048517125468d828a876b339c24e8ce4876706f40a5439b8426163a1c3c5cf0eed0da624a875286cf31f40928c7481d30bec09380e8818b0e4c06243658cde1bf21a1c08503860e5c09380630c6a13fa19bc25102850a3e1ca826f824e08de04282fb008a189c0054211892a17d43898d30831315442e1416f892e221a019c02f0066112406940e38686097a06ec4591045019e24b80e300ce0e441c583c704cd0226257821080cf03740c480e3045206ec24b8237095e12b45da8961078e0e2c044858b0b1e02742fe82130c5e05bc1b18101063a019a11bcb7716e608dc348868d1a361afc13740e381ba038c19b821f895a081e5d483931765038e0c4822901c606ec10f84ad17522e841b18101020a193c68b8206843f06ec24b849512a22ddc5b88b6f16e60a3c25586f516f206140b1869501b612e4113827503ca087c109828d0b1a2dec2f583f90b610d8e091812114f50d7e065806e86af03d412f8351062d0d4e24b8495048e06e414e814484fb08ec13e8142869f0c6c18b84570876108a19bcb7707262dc2194c35701e90c9e01786e70069019e033837900650c8e17d812701210c362e785ae851b125c146430b863a) (ReplayFast.packedGroup 6 0x1334690404b81ee03e42c4804b0a3d05761fc86bc8097012c07b80f909c202cc0ae414d899a053206cc00108fe03dc07c84870a99021e043891b001a2522043c087131603f407c82fd1312012e0258882810f0c240b8404b8096222a003c0f701f21622001c48d058e168400382c7010e0ae40fc800305e60632003c51b000e0b1c04382b903f212342d0800301fa03dc07d897f13da27cc4f080d913ee07c42ca86710eea1fec447807905de224a06cc08713c225fc16382b903f20abc0c683c7064a129c4f589a3012e2792003c2c7010e0ae40fc848d0b4203dc16080fb03be0aec4bf89ed13e6271c4f081bf02fa001c19289a301b21fc42ca828d13ed0aee15d82f300050c96246847f01ee03e40fd828d07950aee1638087057207e424685a10a360636298858e82e3252400c898a82bb26ac00a8958800f123423f82af0575000e0018907095a2432001c2c70572021c00382c1059621fc00185a912fd021e269847f058e121c15c85910a7209440b880011a7e166410085b30bea10842e1818d09ee021a001c5c5061e0b1c15c81f900061dac2e082c7057207e418784d3091a0b0424882cb02ba27b44e381f113ee0bec29889e51a961b4c24f85a113e6077c29381bf105612ec416400381fa03ec001415d81fa03dc0f685af0fb21cbc01e883080071cd439780030ed1001e2e282c701fa03e424884870572349c0ae85cb000e0d2c1a48d7f0b6a137c0fc84e910fa03dc006891b12722474495812501b207b43ec4007808e001c25684e8800f03f407d8939145625845258043064a1d0c003873082bb057425c45cb81fa03e469388fd001a23fa2e2c2c7059604ca2e0ca1b095a27822dac255083a000215dc2bb079516be16380fd01ee0ae407d81a303da07e43b487d90e5e01e4001883305de1cd22d4c4ad0f95001e003871889bf137c0b8459d83e227da2ccc53904a206e226fc10d09bd0c3e2cc830f13d916660908125139d0a6e0de829a8b1b03e407d83a500dd0d1e1a38019002a26b21a3c94d003a2572097c12f055e20a41a3458989c202ca097c47f025d1476298851c8a3712bc28d458583da07cc510455388fe0b0424382b90aa515de2618850868f11fc160848705720d1a2a9c25d084a000228ec4c510a113f60e1812709f90d1e12b85528097012c270834689d3254400689248097012c1698491090e18741a2434780ba012a17fc53105fd0c3e0938125138d012e025848709220b4c1a382c1059605d427484f901ee03e415c851d061e0004059825d09c6095a2a6c0b10845012e2a684e1091a11fc07b8491090a006c025454d891a11fc07b849112aa138400a8485134d1476270831a875b0ea436d87fd04bd0ea61d483ad04bd141e1118443832e04ca202c5e30bd21014221844683bb07840ee852d094a158a11fc23f0a99100634c86b9080112e62508110889f129c088430582b604fa035c1ad088e01ac05b427d842605c41828d3882df125413e816e87ff07d40e481b485ab01b4038844501a90b3e29781b682fb0b3c16a417b82fa05ea1fec3fd1966312c1ff8ca487fb113c1fe83f91891113e28e8c4e888f14ec1c6430184e60c02217c4d5028103ae6ce889501d50a0e14180b087c30f7c64f8ca3072e2f8a1efc3df0e9a2f9a1efc399072a32c2012c0eb0a9a00921b7c0b1053e06e20e5c1590396050c24a8114866f14ec0da41d18a6a351a061c52f03a206d406181b6865314b41c584a3026d0c56018836f0925027e04e8219013d0c061ef830085ff132c17f421188720f7c22b825e826f04dc175420784b20a64059413785da0f841c6410980d600d2072c2eb05d20f7c32040c9826e12b403f837b06b203842ad831b07221384064801b002e04241038b31062a2d52064c13706b20c6c270855b01c2039425784ad00fe084400a8bb501922e3a108c39101ca0d6408480c918e233441948c0881930e4c1c883170636122c08c837b0a6a126c108836900b617ec2118337019218a40e98cce866f0ca4127877f011602c2084cc5b02122fda194c24f0971042604180cb02110c560e98628826f04dc2568011034b005c5654137826e12b458284ad001a2e1209bc4ad06b2351443880e107e20c7409b864f034a003c183c015159506961c9835910e2351421d84ad00fe0dec16984e1060e03fc05281a5094a10bc66e85c707a50c1e2568315001a29ec5b18b55060e2e3a18ac4ad14d62bb45738b07060f141c3bf428b8726113a115c1db045501fe256807e81930e545f8407f899a0c1c1ac80c900fe005c1458266860f0d64064809700fe0c1c18a84a5199d0c5604b807f060e12bc24d8cd10a52333a183c35901fe0dec1698d4510e2156c1f884e1063a10ec05287a1034a12945d9842f180e003458d815b01b60a260658326834b111c24d834b08f612241b8837305ee14442c283ca82f30db418a40a189a202820b8c4d3066d02ae26380aa823313340d2407f80fe13341ac831b09c22d8c006855b012e310c5768bdb0106032c08bc80f021303bc03740c781960a2431440838106104c194407f83da01fc08480c7099a1a44357835906360c5c1f8831d022d042626681ed0212048415381bd03760d6418d831707e20c7427081370cae04641c886c10b1904de3478d17022f0b6c08b8382823310ec08c81790a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f621d8457014501ee5a68b6b1676025c5b6400380060b0c03e807b0ea1121e5df8bc7178a04a4540447f951a2ffc604812917bd0db600d800f15b10bd61e382f6858f093c42082c702850bb620d87d70d8e094c26585608157127c199852101560bb20e1c1c30a0a0bd2176c2ed05d20db40b342f585ea364a060c4a10d2a030442943258a6a093c192435b88f613341ad4463819600ba22ac5dd0ae9114e29985668173095408580b90542183a227c121024e2fa20fec12703f9113623c848110990d6e1ad8752888f2a6c640812518ed095e544825715050a7e14f809e884b04840918aac88432fd45fc839317e510662568cea882f113464243518656028a02ec35100b90f560ed86130456141c2b4406d819601b20e1c3970386185a1e0c4a7039e03ec0da43ad899a0bdc146831685ff173468a8d03099614c42fa82ff0b860fc4113854507010ea623182b8874f0cac0b343a585920c5a108c35d042102061dd855d01010e8e0e9886a871f073c6b84295852a0a7c058427d84fa0a8405840d382b6134c0698140871b130c1c640d3827200dc0198193064e014c24180d2871b128419c816d0fce0de428043698a660f1c155436788b20dac051435582aa1e1404f40fb852a0454089821501f50d2626886d280c7069c1ea8062868f12ac580433785660afc0bf4325836e0c940dc43298a660e341c584030782028a192c213009218343c08020863717d42658d310ea614943a74315844204ca187c1710d350c061998c2e85e302cc15c80b685df032c33b82b901650b8e28a82a30a210b8615f82c503bd04a617d812702510b4620e8692827b125c20c813d071d0b2e068806e827b125c24a8419027a0e32164c0cb06290b1e0db8701004106ce29c8d99025e06ca12dc1931049078e12d81e3052e0502151c2a30bfd0b060de81c118890aee29683a707150ae614c80ec851b11041b880a280ef0a3403b876d00fa1da203bc07700f220ca146c7df0eb601ec3ec42838b42029c09981970c2509f613a8297013d04d61d1813484c30d9c09081271931097e5e9812517b5095e0918a8484372f042568bc684230d540514201911a31fc645839917b107f60fe81bd038633720fecc07037e2fda047c21d011d030e1d280c280d7106c6cc806b0d8d07e600f801115ed079612781b8833f0904141418d830e2a6454f81c11505061e0c38aaf03862a1a0c3c1bf037a2a2a05ec531099602f206ec38b01ba0e3a0bdc2bd04360b5209bc45318c9030e09b838a800300040614137800204da0b8c00102f5039600080e482cf00041d4416580020eb209ec001060104d60008328825f000413e40838002020a071c00101c504b600084548143000405040f5800203d2095c0010b8d03f60008164814b000405240fb8002182a060c001018103e6000850281ef000426c40bf800202fa010c001004103ae00082d081b3000413040a38002097a04fc00103c9021e000805d062e0c6c170821105ed0176195831680b30ccc24f852105e20ba2025c167033e113a003c4a30bb500060038000804b0f1c3da400385921ec2000c05900960b0401282b90002095c12d84d30da6000c43f405985720174163802503fa03ec025848d08fe03e416084870596036407e84250842163429b859f0da6126c0f084a7026a03dc04f80a303f2021c3d188370ed2209c02c818c810f021c2c2859c813f027c07540fd81b203f423f848d00ba105c1e5804b09220b2c1ac82f70a420c5c29382e30afe126a07ec0d90572017423f85ff06b2144402584910596148429340d9899a11fc24384cb0849009602e804b004a036416382b9094e080409540d98096009425380d909360b1c165812d0266044206cc0250a7214ec06c81af01f904b616082b9027a09742718884825711fc24380011b3a108427180d8804b0174246847f058e0b2c01283cb025604b407b809f813e021a096c47f091a0f2c16382cb0572080409580eb01ef0c3c48689050246241a075c08701ee03ec0c3409f813e01f403d89fe813f021c07b80fb0eda01dc3ef402580ba0b0415c8025013e0974075409f899e14ec025858d058e0b0404f85d503cd027e02e82c70572027a012c04b0b1a017416382c10572009422383a30259009629d804b0b1a017424682c70582105c09784950b7e16e401281e70746167c2b1412f8096163402e82c705820ae4369812d83ce027e100833680bb0174096848d00960f1c05a809e825b01740258491025a05242fa849f06b20da2096c05d08fe121c210804b0582121c0a482ff0946127c2f440fd80960b1c16581331afd017602e812f05820ae407e800103a2097207ec12f00ba11fc24381710849017602580fd01f20d1c17e805d0b1a0a3409684ad001e268a02ec34708fe0b0424382b901b2108c02e825c825b012c16384a7059604b41608487093e128c2f480f9149e292c52b89b5121a25d42e7830f01761e9a146c04b058e129c165812d09460b040f3808701f6246449c89251242250447e81c3024602143b3412f89c20b04243804b025e127c25185e90572000417f825a83f30b1c16581350582077c07c80fb1212272c50d8a1f09fa25ba097c47f0582121c15c812f0a660a346a482af03f10a360978533093613340a4855283f3109427f418d92ea25e42ca897c82e3) (ReplayFast.packedGroup 6 0x53c2ad8189982600545a2414f81be0d6405084cd029e2d14617865b001a2b6a0a7c0df00460d646a18409082202842668317030e028c1f88087079a0e0c352864903121bdc32d87fd094e12bc60d8c25029e2b5a0c4cc11002a2d0206fc02301be0d2439d80a106b20f34266818881bf008c1ac80a1099a0f3406f81898ab612bc082cb71002a312a06fc0230ada135c1ac80a1099a0c5c6a18411030e0fc43a985bb009a126c39d84a701be0e0c3538639020a155425784ab155104160f481f103e606e463a8c9919360d0c55040df81421ce2011c4d706b2350c20884cd062e01ec01180df05ee02fc18d8d7481bf0d646a18409082202842668317030e028c043807b05e60f0c26683cd01be1d4c2dd849b020a03fc23983d7002a2caa082c4a9089e196c081c00d002a2b3a06fc349165600545e5402389ae0d646a18409082202842668317030e028c18e83f1010e01ec1e6802303120bdc1dc83c307c6037c29581050935037e08180df038b005459740df838a005406f4103979a040c5e8410581fe0b4c3a98257095216dc03281bb020a11fc327868f095e0b6c54282fb17d1062607f82d3063a0be41f682db0ea6095c34885bb0b6e346c24d81050df212a2011c2d306b2350c20484cd062e135c0508411030e0d2c051807b079a080417983ed013a008c12d83790a29008e3a985f905a60a0428a818903fa034c01183370065080616983591a861024266831709ae02842088187069601ec1e682f704020de4140c74f03360afc019420186b2350c20484110142133418b818701460f0c03d83cd0a2a14442fc804d031207f43f28337031e05fa0fecbbf0e3a2f7c5ec8bd3040202020c4c68509b9061e244837306e234c41e582f681ab07f40c3407b86b2133418b8359031220e41ac83cd01aa03c40c4808700de1a5c03d83591a860464266860d0b7a1d4a03dc18906b20f3406a8d4307e2028419a831d00f5040e1c986c110ad01ee140807b03a6040c143801518aa1e8462c428797061e845c44103802e006c08187a116b101ee14380170036040c03d8b4f00fe2ce2143c287002a16ac5be8b8300fe2cf2143cc51181e315403f8c4685030a04629801516fd0a0600b801b16a1040e00b810284ff0484223425f895a32f20f7c4ad156106261ac80d501e20f340438d4308120b2a078c21d01e104b6577839315d503561ac80d5057a021c0788070810f0d6440784cd010d03561ac84cd01aa203c043c0a11a86021c18b827308220ec41d683cb043e0c6a06ac359079a1334038807301de04b406a887308920c4a0c1c35908b634f20a8c1d3059d04f65b6800d15e9048e13983e70145024600e8019157d01e612f81828017002c1ec8281092e1254428800b050e2ba2005c151027a048c005813d093e06240a8400b82a2002c2568ad68017054409e828b01220a4424f800b095a125c57c8075078e15c45328ac307220c8c0f781bb07fe00540db8d55015a2b8a005c4ad15ae09fc1c980ff092e029c53282c305f6049c02283230d961a240dd83b90c4a06dc00582b9158601e43ed87dd00320f9c1d68af685871a9467f84ad008a2992148c4ad15e5097e255825e851705441a38287895a05420f7cad115ea09bc532413d85020542048c091050e04f424f8189895a2bd2048c091050e04f4091c49d0a81024609e81890122048c0938a64812302441c8828a812306240df82a7092e02441bd81ef0715024609e818901220bec145839314d10a2e09e8189012206fc082864d0d7e11a2048c1bf054e0414327868f109202441c8849703de0e2c1ed41ef83de07b40f88af9078e2c020f7cadb03462b5c0f783c705850626143813d092e12544288188850f2bf414384ad07b10a1e5368afd050e06fc09082a703da2b7a143c3b5050312b457e423f8a72132c2e44205880a0a0411f41a5839a22220c1cafb095e2c720a8cb19093e2c3c1fa8286827b05440c1813d003e2c4209ec1831632127c58783b50cde12541458b15027a006c573418387b20ed458c849f161e2c141028b1105222c5409e830715cd05461ec83b5037e06a40a88183160a0694143cb11040b006456541a59632127c58783d9076a0a441ee41839632127c5878d1b076a125400d801f15ce2c4409e828b162905461da83d90dd206fc0d48287127624dc083810503060994102867b1ad206940a8414b837e052a1facacb07ea005c58243f595962b7457d83f507ee2c521facacb00fe2c1c16383f487ef04f41fac01515cd0f7658a813d01422b9c11a8b1e87b3125c24a8b1910a22bb21dac3b507ea006423643b5876a0f6400a846c876b134423882c707ba04f41fb83b5085610a2268c01708d9064e2318193051110ae03f842a858f125c24a8353058d057e0af862a805700ac31e4021843a0082027c375009d08b6116844c8987125c10b821d036912ee2528da68973005c5c64491969a00745b74095895a307a047c4a7012a023c0ea8d4f05d5123620180a2889b06fc226418f831e064c01940fb836e03ec359444d824e041213ec2b704f902e620d80b8875b0d641d6435582b20d52141c22305050dbe124836e86cf11341b341cb8476072a1b3c43b06cd0a361f3828c81b7133c06d444f966e12bc59242c395c207b4584425f895a2c0211cc2390cf1095e12b844f04bd)) (q (ReplayFast.packedGroup 6 0x21e1ac84cd0106203c077835f1a7a104c18b83f11072000c18e835900f60f0c17b82f9010e005c59284ad1661025610d8087872a1fd416c406186b2004469e848b1072000c1bd806080230d6469e800306f6008c1ac84cd0022013e1a7804d86b213340268521062e0104198805c8023013c1ac84cd0826102c18b805d0021020600b807796da01ce2568b9880bb0d64266805d017e028c17b83c3066601ea008c01700222b1a02cc07301e201ba027c017000613340088ac301922af2026c00306f6008c1ac84cd05ee05e469e83170876010e02a842280070d6469e805906b2133418b843b0006008c026804f195e2ea4021866d002e332c020842300ee01ec1928cd880ef2ea40f681ab044e183402482b1001a02c40168b148087010c0018ba9099a0d6418b831d0d1e0b6c17c82f708ae01dc03dc02306b213340078373014101de1e180f5001a2c52027c003009e010c266835900060c5c18e805908760b4c322868b0df612b45b88015189601ec28a85110bd601dc0068af880ef104c1588003099a0d640118cb316e20c5c1f880770b62089c058802d0c1901ee1b9874f0696036c03bc017192101661ac88390006016400183db001a12b45b84059962a00345d4405588f2115c310404f895a2a9a026cc23095a30d2007c02306b2133428a851103060a8a001c02306b213343358081001e34ec206840301ce0c5c02c8489077e03bc02783290ae20e2c1f681ff092e028441c82cb01a2000c296804d05c620e42b884cd0a4613cc277805500f60acc15a81dd026605f408a807704ae035405d826c80f717fc0bf851880ab0294053805500ee05f400a80d50b0101362b881ff010e1464288852309e613bc03d817f014a029c02a8077009a05f203dc57105660ad403d40878ae20a8c2ff851505660ad415b84f309de01ee0ee813302fa045403b804d831a095c1608260801f02041ac84cd0cd6008c69e840d00b21224194804d0ea620e403d800f095a3032007c00f002a2af203dcc15002a2d1a026c4cd054617fc026851500920adc293883906da136a02cc3591a7a10342668317004601ec075837305ea0b8a021c359099a0164021810500f902061ac880f1a7a10341c283ac80fb0254618407b881a1232027c359099a0bdc1df8d3d00fa0c5a021c359099a0c5c02c8359099a021c02182f706e230bc69e80bf08b61d4a021c08700b2008c1ac84cd18762d14617808100ba196c06f8c350ea62b6c23080e51846129c2518d3d009e2a3c0538c390526010c09285cf0e65016603d8059029a021e199808680b3040c02c84cd06b219ac41c80231a7a0c5c206840301ce0cb419480a3077e03bc17b857107160b2c1f681ff092e14b40e285190a22148c27984ef031205fc05280a700aa061a0c4c57105660ad40c441c58ae207fc15185ff0a2a0acc15a82b709e613bc0c4c1dd026604540c3c17d00ee0354223410386b213344078d3d062e09cc206832d014501ee081807a820b017469e8317081a100c05f80a3077e0bda081c359099a0c5c0118359099a040c17b83711a7a10341468329014302843a9410380460d6426683c7078a0efc69e807d06e60b8a03dc35900f634f206fc0bf08c20d6a03dc14d00460d64266843b00f6104c043805d017e028c3a982f70786028615185ff0a2a0adc3a74087993e12b4671407b829a10ec030c0230846010622d835a80470d6426683cd01420c5c011804100f6018441c8333161a00345cb4081860230da03dc04106b202841e681890082008c1ac80a100f629e455a800d107229a203dc07b0082008c1ac8d430812104405084cd062e061c05180ef079a039c04380611072087c0278081038a2f32040c085020a153c01e8399001a2c5a030cc69002a2eaa020c02306b2350c20484110142133418b8187014603bc1f883cd01ce021c06f810303e20e540f9831b008229f45ab8b75177202141dd8061010101061ca8041010a005454a41f3820607c41ca80df06b20f340508d43081210442668317030e028c077831d07e2039c0438839043e013c0f9803d010a00540068a62807b1d8c3be803d0e3507ce1ca81f316aa29c42738b4c83e7003c27841f18206037c1ac83cd00f602846a184090822133418b8187014603bc04381f11072087c199804f03e62d440078ac683e7005454886ef09da2b920f8c02306b20f340f88b9b002a317a0f8c359099a0c5c6a18409082202840c380a300460f34043865b0ffa002c006800f16ad053e2568bfc82070d641e6807b0046040c5998b211072003c55d410380f60d641e68023002a2f3c41c810281bf0d641e6802301be2d2459c8839001e2af206fc359079a008c00a8c171072003456a402386b2350c20880a1099a0c5c1e684d700460c6c06f83b905ee02fc0a781f10ab61cea0f8c1f1002a15420f8cc4b095a319a0a7c14f04b608040f8801516f207f45da84e7173907c662681f118e2139c63140df86b2133418b8d430812104405081870146135c18d802301de0fc41e680e7010e037c0a781f304b72d2c00a8c1883e70f340f982018b2e2a5a0f9c08503e62d6c0fe80610ec507f61ca8397173a1bdc5dd406186fa1a94319806083e7021400a81f100831d8c020877c83e30e541cb8c630dee31ca0a7cc6b002a2eba06fc02306b2133405083cd01be) (q (ReplayFast.packedGroup 6 0x27604e801f000602e4117409d817212bc2c184ad0006032403d813904aa134c05c809d176a02fc06e40b9802e006404e80df0006032403d800d019a000c05f80b909a6095409c80dd8da6037205ccb0301de06ec0de81bf198a2fbc1d78628813b02e4001809d003e08ba05cc09d01ca01cc00180c900f6039c2c180b90a9d039e06f8003019201ec078858301c2039a078c4ad01d7004c56540e7895a039c59840e184aa038408540e7872a06f4105864f0cda080a072c09d000608ba04ec0170006032403d80df01ca027400c8cbb04aa042c09c814701c22fec36b81ed1859027600180c900f6039406f8019013a039c25680b919d1039e07380ea813b168c0618255021612b451b8a3b013a038460040e78b462814504809d197e12bc0128cc6813b06f41ca80e70c9e19b41de8107023e047404e40eb97de32fc065841b0f6a07ec1d48676804319dc1ab80eb07e20a841c0802107220d7a073c68f1a2e0b7c16e837f01ce0e0204ec1a7035207ac04e40ef984e018455540eb8c521d1433b40e7889610b41e7836108010396001800d095a006458840b981721ed2070c67706ae105415840df81be060425680df0006006466b40df81be12b400180c900f606cc1348ba081bf000c064807b036612b400c80171981022600c808881bb132c29885f5050a02f2035c41b05da1b1c6cc825300d608fc10981e70bbe081206cc01f164d035667780d519d9020610882f480bb0e2c040805c81ab0f1c15d40bd8bea14c426580bd0b8610f42f440d1895a12bc66f40cd895e0652064c003002a007411740c3895a330205fc5311aa502ee2568ce0814f007400a845e805b0c64168802d027102860df8393064502761328238810f1cf4190854880f7021c03d8136812b0d041384093826a0f1c299807507160e74411845b00a9022e06d816f06a6027a027c3c70a6601d406e838b009e208a043c137095a021600c8b548103155c04e407780ee166203fc49f0af901f624f856680df12bc03740298a5e00a203dc019169901de29c8251025e06da037c4ad18e1019629a83c1071d018e0df8061824207b4153405d8bea02741f4805480b309d412c40558b1608642c9404f88f60152026c87101b2024a021c49505d1010621d8441071100f61ba82ac807707040f680628073358432384b4804733c467585cf19d9004619d8046801f0cc41a840098a66030a001c00306f6008c1ac800905a600444388d45063a10ec1f8803d10720cb405280550146108c40780ef0072016403880ad037618340a384f309f2003c2b983c305ee0be401d8861072604b40068b64807300f4008802306b23514438843b00060dec00482d3065a0154211803902c2028c07780a5014e010c1f8831d099a010400781ff09d613cc6a4869b0c1a14f40b882270b3608940dd804d00fe15ac687839517d901362ad8bf7150e04a45ea4041807a004401183591a8a21c421d800306f60024169832d00aa108c01c80a300860fc418e84cd10f20f0c17b805d05f201fc01d8395084100f6001835900223514438843b00121334020807b007a013402e804f0262022c306405d86f60f7c070404f90e20c7426687a90ab62c945428be917a600340748ad1028e036c193404d809e0d640268058809f000c1ac8009099a0e44070404d807a008c1ac80111a8a21c421d800306f60104211807b063a002416984cd0196033405687e30c1a012417b889107721ea41668b77001a2bfa01ec003007a010e1ac80111a8a0fc4438843b063a002416980030086013c1dc82f705f20dc401d834b0726013443c8c3f095a3092026c359009e0ee417b80111a8a21c421d8043009a104c1b880a307da03bc00482d3069600e40528003063a0fc417c803b072a0a341bd8023001e13ac27984ef1a92183429e80ad00ca01bc0dd8486809f0024008804306b235141f88871063a000c1c186a519fe013c0068a6f0c8a2d1a027c00900220d64438831d14c2191456e404380220d6426680430106351441c841310e2013c17c82f7078601ea027c00900220d6426680430106203c077835f1a8a0fc4438831d012a000a021c02300220d6443881191a8a10ec00482d300060dec021403b85ae0e02008c0090022000c1ac84cd007634f418b83f1063a013c59e855b1786161c1c8805901960054607404f80060d64266803b062e0c7469e83f1001200440278b690b0e156c1c88be100b2032c00a8c46809f000c01ec4cd0192002201dc011007600f400684ad16d100f62568af0807700445c2800d16090026001837b00460d642668009009e34ea004c359099a0c5c69e84130012102c02e813d095a2e640068b0e80730d642668317064a1dfc279800e801313341ac8d3d0826102c18b805d00fa0d642668083101e03bc1af81191072008c00180111a7a104c205831700ba01843a9807b00b60f0c17b82f907da20e408c84cd0ea617f469e83f1062e0dec00483810076323401c83e0807720e408c84cd0ea617f469e83f1062e053c21b84ad197a339c01cc27b01b6067c29480650736027a004c6a70c4a028401e814f010a002401d80390ec100f66468be301b602143188053007a02ec3d483e080c30d6469e840b099a0c5c209805d00ed00461ac84cd0022196c0308087010102ee223827f024e3282050c1ef1545) (ReplayFast.packedGroup 6 0x4c4195804d001e048c0cd83ef00e207540b883550a2505f60b4801902fa009c2568003001a2c420bec01702f712b40018cc0804f129c032861f0022130427281650e96126423c83c9004e0a0c2c740f3894e12fa066c0030199020600480f280a3120c040404180a2010206ec01701b902b600e80ac82df076c6c0416982d208a2082c477020905a60b48019000631e20a5c0cb00da085c6aa4037806e095432e80bc80af015c1a080cb0062052c4214169803205a2045c08b03a105a62568003190904d6120815e809b01341d382ea826317ec1ad411d8a6a0472045c1390115047e22e80ec8217004c5634107833a118a081c00d1605039e1af82090c5102a61d780a90c52040c1af40e3883e120c21d849281bb007c2a540d58a6218fa067c41d079a02cc23282f0819301d465f40b586ca35ba021c33501960b2417e84930cb60ddc021408983ea1aca040c33f019d01d6004807500ff00645d44075895a002400c8b7080b7005c5ca4055895a2eda028c01f00262bc2020c1f9191d002e00d81368013000c02d80410012002c04080e30419002e005807f0081013e00a81368083002402084b700e9010602a807500120224020853b023e013c066404180ea00242588009001601d402a8089099e12ec06685330aee0f1c1c583910176037402081ed00a20da440783e90b16143c0a0814502b6089c0d5866d001a1a3c53380451621014600480510191022603a80090215015603a800900aa033203ac00b001202d406a8cab078e14cc2bb804f0082002403a840f0016005c0068c8f0af62bdc044815b0fca04c401a40d5816a039a005c00301aa002c0048107190e015404040d58006035404e800b001202040664107895e035600180d50016002407380811955039e00480551955035600180b580121562005c0030012105c005805b801208c2005c00901aa02d4005853b01ce041c08f805b0217005c061405b9842329c65583c700ea15c41c88aa5064609bc0dd8be51ae204e402d4107809e0832073c0bb193902d600480d50a76042c08f84af0169038e00484ab095e329a06ac009000603542588c9681bb000c02740d581aa002400184b7184103560018009082e000c00480dd03da12bc2568ab30242018414d81bf01aa300206ec003001203741e38533071632741c88aa5194e09bc1918be5037e0aec65440dd8012000c06cccab0006156205ac017191d02260448050815b006c00a8b8080230c0c0084093833a0c9a040c04f078e14cc03a838b080e103c1ce810706060202044c533078e0e2c1d080e30081014606582c9108600c417a81571049009606580db02b60c9a004c08900aa022429980090aee009404484ad002614cc00c8009061201cc6a384a700a101ce00f806b80322e12028c3c7099e01d4027804100a22b2a02ec1130886045202dc0ad1aa901463f2815b00a100260048025013a00642578b6700ab142c29b83c700b9002e035810a80130064073853b01120c24027811f041e039c29d8089078e0c24027811f003200940058009016a05f2004c00900e5002e00c802501ba00640738089004a0d8c184853b078e15c40278075023e10e400582bb073e084406c82f501260be43448625003e18c453a400b85a60c240738089003214ec1e38571009e01d421c8055076e05bc1f4858b0a1a348425484d70015015629d83c70ae20c24027811f02720e842d08d4d00aa060c2c7805b00da06b41ab4009809e0f1c0c4800902f5039e01280e70a5a02241e382bb026a05a400c8b3f17162e3c59483c707160e442738a7682d30064114801901ce022401283c7057612b45a38b3103da0d8c14d414b82d22092073c0890a66039c26b802508a601f400c80730017019c009800a8113022401240e7830e009418481950a6606346a380e7095a310461e8c3f183a052c6144195830e006401284af1695061e0c38533061206346a38025031f0064135418d8952062629983c700ea0e2c0278407073a0b94040404180820d141b8836b05ed061e0c3802500322e445dd8a7f00c62d9a0c3c4af0049026e127812b0136072c39541838026006400f8ac4830300640bec01f16fd05ee173857102de10e41ce821082df14ec173857105ee10e4207880f01460c0c15540938ae20cf417b404f8126013a012c025024b0c240b7402589f604940124179802601e2012c129003200941848013003e124403a8ac316d2056c26780db028602b4193407f894e142a012c30900fe04a401280e482530064133407f825205e41e3853302f600645b58b6d16be2dec09a8a7316ee08b409381bf089a08cc153864b16d207a437d807f0b2601d45ba85eb07e2173c2d6417b82f214cc1e3812900322cec5af838b072205ec53982bb04de2c920bdc5330026007c5618b6900ce351a0bcc129095600645bc416f8032124201cc4a70071013602682e882c30afc0c740fb8a6a03ea0a7c2b504f90536110817a8123004c048413d898a1152098c43f026104e629a83fe825f0e5c0e1412d894a0f52043c5cf010d04a600c8b72824b14ec08fc4cf023b0b1c24d410b802a01ea083c0a3080e0e2422282f0820b11ec13c410383ae353a078c01f00262c12077c1bd072a0c8a073c4ad1855039600e807a81bf006c03d40dd895a2d1a064c00d0a8502e600c800d1615)))) (q (q (ReplayFast.packedGroup 6 0xfc33b847b083d026e29f81a3006e2db40048b71014e0e441cb8b25013613d427d80e70249026e04d84f4814f14fc01b8b6d16d629cc29f84f504862dcc0048b7104ce026c0b481bf089a193c3268d170d7e36442a482ff16f5026e2538087897e098a01bca7304ce090c01d8b7b00122dc45b982fb07e6004c5a68ac3006e13ea03fc00316dd00ee0048b7107f205dc0098b75158600ec0b480c109f500ee0048b7100262b0c1fc87a1063a14fc16980ff007601fc59281251086058c131407f87f21e8418e812f099213ea039c00b013a05a2033c01709f6323a02fc21d0442044a025c31d069900fe0b2835708ba19da01dc06716d900e600480cb0067041407182ee8047000c05a401f82d2002e00f8309019a007c00584a50ae5007e25780230016129425f801f006601fc58940338066008e256801f004605ea00fc4ad003e002c25284bf00e5007e0bc800b003e12b407840338016007e252856e8017000c004801f01ba002c01980c101e612b46018bfd01a6300460283d30af2302a019c00b003e00cc569800d165900ce009800b003e006455d401f80060024256803319d233b41cb801f095a335c559803b186500ce256800901ba002c01980eb018200e402580d3072a00fc67c404b81fe0f9425f403981ba03ac0608033001600e40698399095a109c01fc57901f100e606e80eb018200cc2568009003e002c069839919b233dc67981c1010d00ce25680dd003e002c075803919ce0374075800b003e00240198039072e12b401f8cd48073056c2538d610072190c0af81e0806712b40198ce2807f12b4558803b186100ce07980dc803f000c06e800b0066007c0058033013600fc02584cf05622102025c47708ba035c038403382b6072c0198495058e0d4c0a0805f02c2012a019c1cb02b61304321861f09320094019819d013e091c182829d0371024612781e50e020a7a038c24f016d01be6b981b080b735f420f404b838e027a012c2c7049e072c32181e5060a01bc14e809e802307dc12481b880170024005805b004a012c005849500e212b40018010804b002c25f80250006007a012c00b095a000c012407f801a2e92012c025002302ec008407182b61f9400d802503c5017624a81bb021a054a02dc1cf00be04ac02d8497036e06d411d82d5042e017202dc1cf00be04ac284805b00b901be0aa8111032204fa02fc4e502b6125424b810f0282217c0da405d80de0b5202dc1d5029a044a01fc159048218aa00fc0a7012204da005c0030015006e15f82bd03b205ac1e8400b8036013425684af007e007c0ed822b019a14a4005812d1aae01b201fc61302da076c11584a500963344294805d025a088c01f4055839e032c03684c31aa9006e00d801f003612b4011c0171741006e00d84b3009612840618023095a01546694023801e097a00dc0b90036007c03884af002e2e9200dc0b9003e006c05c8017173d006e05c801f00b602e4064804d004601fc02f81bb00960e4c25880850466006c0688d0e804702e403f80b90972016c1c984ad017203240268085009608cc00d8137014a0fc40118726819302e400f804b002e2e9a05cc0c90172016c02680c300aa05b402f81bb095a333c1fc83930f42185c18e85cd0ac901561fc805500322e2202ac17700a9034609b83f1014902e602585a6814b032c1038676810b07646bd405b812a003c02d8cba80ff005c5d1406f88a23552025c00900961f14128807e8097012c037847c809701fc02582510f89012e00184ad00fe134c037800f0096125c25084a519aa336c0688cd719ba05dc00e85f507e2062c62d404b80de012a03fc06f00fe000c0e786c701be12b42d28c5680ff12b465c8003003e335a038c1cf01f501be03784ad00fe12b40018ce880df01c405280850172038400e806e817303ac0384085817203fc28e82af01d603842568085012e0fec2188177187903ae25680bb803203aa05cc00f017203842568b99002a317205cc3090172042a052c18f00e10256007818080e3000c00780710176023c0708137012e12da038c07102f5023e256801080f303f40884011962200345d0400f801e02740088168809705240684011801e129c03c801102ca012c265835d0bee1d4a03cc08f04ce003403c404b894e0d040b680050c8e358c0258132811f34dc0074063812a0d040b6810900bd009e1af808f0c51003e004806301ba029403180ff004e11ac031800f01fe009c00c8418801f018c06e8309014a003c0664063800603740318103094615bc0664103895a05a40318ced0206335c0df812395660184619410380c603740668ba1099e0474027406381ba018c25180f78ade04a2031c063095a006453d406381ee05a42568019171e2d1c0318bb281f300645db40f781ba04a4267811d01c9039e09a80e681bb000c05a806b895a01ac0bd40b5803e01c600b8230809b0374026405580322e1a026c18302062e02013c0f702d201c4001804d095a099c118802701d5013602684bd173d013626b804d00aa12b41188b8f170a2ecc5a383f9046607b405a830c81ef05f40b48017094e12b42578cd11a8e01c429e84a70256073c6bf84e5029a0172038c613045605bc0cb8314809b129c0e781151afe01740cb821504420ad415e8175036201b412e400f899e129c28480f701f2) (ReplayFast.packedGroup 6 0x14017803102d60294006843b08f60cbc20f400d81960014018800d005e05b40008013002e05ac052843b068a032c00280310002004c00b802f02d6029420980f500120d9c08b40058036009c00b80130002004421d8375001a0d142af80048037032c01380010026005c0158613001a002405a81d9014a0c441b3838d00360adc0a7874f0a29009e00b80010012004c421802902d60294029848308f6046420f4017801a032c00b80270902122424982f1083a0d140b680050126118a013c017001a0024065848f05e210e41d881db045601b41108d54802f003400480cb08ee11e420a80b308ca123c1e683b101320412006c4a7010a005c0138479082a19dc126800d00da075407e809f020e01e2013c0cb005a059c013402d867600c41bb8046802f010c0008013094e021405280630012005c02d825908f6116422d82b7052e149c28b40018066003c0168001003200fa01ac0cb058a0c9a019c02d0012032c01a816301c200ca01ac02d0196118c4218021006a0d1401e8852806b1204220848e805b032c01686770166351414c846501d900b626a8413005a02bc1588144805b0d5c12584d5033e102c0168009006a10bc0ab809f074a010c0418367011a0d7c1d58080806b0d5c09d81928043118c1ba88428037096401240138012032c00d824f00e2004c1ab845d0562012200dc03900aa032c01a804b004206ec0e481cd03a60144000801b00460dbc63d8cbb197e331404f8aab072600a4090830a80a3013c01a4021806a0084027c4c706720e92010c03900420002025c00f0156000201ac04b006a0acc15e81cd047a01ba025c03900aa032c00180010036008c0d2836f18f6330c65d8cbf013a008466481bb0392074c04f8cc500520e1c1c9804a808b18a436a806c8083032c1938d4d056e10ca01ac03900aa032c0078001066a00d201dc0cb091d00e601c8006806b00d4014817280730c2402a80cb0046003c0048013012a006c0d2836f004206ec0e4809f00520c7401c835f072205a4212810080730c2400480cb004201a4039848f090211e420f82f08053032c018819910850086007801b029606d200dc5390a5e005c0d782490c5201b41f583b108ee120c21c80ed0909005e065867706ae117420f84810872123a009c0cb0366093c038835708ba107c21c843b06be18a4421821d039a055c048809f0932053c420401180360292006c05f1a99001e00180010032004a000c04f00ca001c63c8001193a129c26784c10051001e0038ca7154a12ac6558c9700023274093800d195208b422681bf044e193c1538d1703d200a40088cad046a08cc09b8c8f0af630840a18145068600845f2401181aa02fc15e80bc801b000403e8c9c800f000464e800718f2129c65384ab007232aa003c001193a001c03e8ca8800f329c0008c9d000e2f945528343184100060008393002232a2000cca7001a31e40008c97154a011434486910c4a19bc0098067002a00a425f815b01b604dc02e810f0512046c610847517c900060068c79194e12ac655837b154a01143468029002e34540008c8f070201dc1fe4011801a31e465384ab195600ec3d4400d994e010464b8aa5014232a40778be5095632ac43c800d191e00440fc4041994e12ac6558c2100820144552407d8946004c65384ab195615bc0334065802e323a028cc210a6a32a41c98ca706860bec093832317ca03140dd8139028e06dc009806704760c3a020caa500822f941478ca6808305440e983a300a2323c020814b01bd01461278137002a004a027c0091949001e06c80650012001c6524017802e004a003cc21154a31e40d1804f000e329c65483430052014401b404f892a00e201dc013002e15ea01cc1d1006d004600980670026003406d81630512013a006c013001a2bdc6108011193a025c09b80e100710046054804e800301545f280011952004401d84a7193a329c1cc807d00fe06ec6108aa50552011203fc10f0236308411b8aa480fb043404480fc8077004407d81c701fa01545f280011952044408d8ca7154a00ec64e8399046e3082008c5350021015606581cf00aa044c0368115044203f412482950361014664b808b17c900ee25384bf006f019c009402995ee00340094025816e047c058401380522dac00984d7004a2db40018b6f013600dc23780508053004c014800316de01f45bd802516da00ec121407d80062dbc092800316de06cc27d401380fa004c5b5800916e200945b68b7500062dbc18f84f5024a01dc5bd803902ba2c9203ec0030309004e5ba800316de01f427d800316de004c07b407d80062dbc012803716d9004e5b9801300122dc40128b6d00062dbc18f8037094a29cc0b482fb024e03a4077885d028e2c945b4801d01b60a245a640139586000c0098b6e804b000c5b784f500fa05a401284a30006021c5b7407d80fa2dd40538b7b007e2c9401284a300062dbc03f83b301ee2da203ec02504ce14a403e407f804a01fc5b540a78dee009601f8243164a099c0048b71072e000c5b780a714e62dcc29a8b3b068600740b48b4d09ea009427d40b5819618a403683eb076211dc20582f080ff01fc251852f1a8e13ea01fc003016a002401f8b6e816b2dac05a809b00fd02d61698243086a01fc028c0f709f500fe09284fb09ea0b1c0d9824f00a2)) (q (ReplayFast.packedGroup 4 0x25c5c640138002001c03d84af011600545d24009802201d400180090002151c03d40118022000c0478006802303ac003400f80020392006c00f000d0016056807a800300940028011001a008442184630002004c00d843b014611741ab8059056e014a002c00d000a004c063801706be0eac1708288802f009c1ab800d002e031a013c011001a031c000801300b20adc144401b80220004009867704ea0292008c011083a01cc00080368023032c05980250cee0934006801100360014000800d1086015c01280210026059c1d7846708ca0b840bf874f0a2d0096006802108c601b40638053058a3532008c0cb01660034008801b86be005e10e8040802319dc1268245019602cc00680211086118c00280130882004404f81df03420eac09e80a3068a11941e64011806a0036000801300220acc0068677049a0292006c0050002004415982b702e6003422e845908b60d5c14b801709e6145a00bc00d08f6032c249400d801a120421c803a801b005c002800100220acc15b8173001a09342628357054a015c00d852b1069006e15a82b3000a002400981df0089005e002800100220acc15b804f02e5004600080130196009413b8259019e004c065802504ee000412c8073006d003600080090026107c05240058002002400980cb002e) (q (ReplayFast.packedGroup 2 0x47403d801d046100160358006800300140018007095a002c0008c85180206f40914005800e12b4000800500322cc2002c01f037a00642568a7b00c22d1a000c00300120014000804c801300240018007095a00346708019001a003c085400980220004001807b003a0044000800300f6002400980151686) (ReplayFast.packedGroup 1 0x23000a001c00084ad0012002c004800319ad002e0038001095a00645c74009899e002413380070012006406640098006047403d80150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20625 : (runProg 6 (evenMask 217) (s20625,get4 s20625 0) p20625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20625 := ⟨⟨⟨⟨⟨⟨Z158,Z5262,Z158,Z158⟩,⟨(R (R Z1411 u75 75) u83 83),Z6452,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2319,(R Z7266 u116 116),Z2319,Z2319⟩,Z3264⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5658,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z6748 u68 68) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2477 112),(R Z7525 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z5960 u68 68) u71 71),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1844,(R Z6969 u83 83),Z1844,Z1844⟩,Z2783,Z3874⟩,⟨⟨(R u32 Z1209 32),(R (R Z6244 u75 75) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7110 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3032,Z5056⟩⟩,⟨⟨⟨Z247,Z5306,Z247,Z247⟩,⟨(R u96 Z1456 96),Z6526,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2343,(R (R Z7324 u75 75) u83 83),Z2343,Z2343⟩,Z3337⟩,⟨⟨(R u5 Z627 5),Z5707,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1606 96),(R (R Z6807 u68 68) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2555 113),(R (R Z7591 u83 83) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩,⟨⟨Z992,Z6046,Z992,Z992⟩,⟨Z1931,(R Z7038 u71 71),Z1931,Z1931⟩,Z2866,Z4757⟩,⟨⟨(R u96 Z1247 96),Z6296,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2166,(R (R Z7146 u71 71) u116 116),Z2166,Z2166⟩,(R Z3104 u116 116),Z5075⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5374,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1500,Z6628,Z1500,Z1500⟩,⟨(R u112 Z2385 112),(R (R Z7387 u75 75) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨Z679,Z5775,Z679,Z679⟩,⟨(R u96 Z1650 96),(R Z6887 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,(R Z7661 u116 116),Z2648,Z2648⟩,Z3760⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6090,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1969,(R (R Z7058 u71 71) u75 75),Z1969,Z1969⟩,Z2958,Z4854⟩,⟨⟨Z1317,Z6344,Z1317,Z1317⟩,⟨Z2218,(R (R Z7175 u75 75) u83 83),Z2218,Z2218⟩,Z3152,Z5145⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5453,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1518,(R (R Z6715 u68 68) u75 75),Z1518,Z1518⟩,⟨(R u112 Z2433 112),Z7450,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3531⟩,⟨⟨Z739,Z5827,Z739,Z739⟩,⟨Z1749,(R Z6930 u75 75),Z1749,Z1749⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7742 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3842⟩,⟨⟨Z1130,(R (R Z6146 u71 71) u116 116),Z1130,Z1130⟩,⟨(R u48 Z2041 48),(R Z7083 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2991,Z4929⟩,⟨⟨Z1356,(R Z6406 u83 83),Z1356,Z1356⟩,⟨(R u112 Z2273 112),(R Z7215 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3205,Z5203⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5266,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),Z6463,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,(R Z7281 u116 116),Z2329,Z2329⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z590,Z5671,Z590,Z590⟩,⟨(R u32 Z1574 32),(R (R Z6758 u68 68) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2481 112),(R Z7546 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩,⟨⟨Z920,(R Z5986 u68 68),Z920,Z920⟩,⟨Z1871,Z6990,Z1871,Z1871⟩,(R u119 Z2821 119),Z3878⟩,⟨⟨(R u32 Z1218 32),(R Z6254 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7115 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3044,Z5060⟩⟩,⟨⟨⟨Z287,Z5345,Z287,Z287⟩,⟨Z1476,Z6544,Z1476,Z1476⟩,⟨Z2347,(R (R Z7337 u75 75) u116 116),Z2347,Z2347⟩,Z3393⟩,⟨⟨Z634,Z5738,Z634,Z634⟩,⟨(R u32 Z1628 32),(R (R (R Z6812 u68 68) u83 83) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2574 u116 116),(R Z7609 u83 83),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3701⟩,⟨⟨Z1015,Z6056,Z1015,Z1015⟩,⟨Z1950,(R Z7042 u71 71),Z1950,Z1950⟩,(R u113 Z2921 113),Z4773⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6306,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2177,(R (R Z7152 u71 71) u116 116),Z2177,Z2177⟩,Z3115,Z5093⟩⟩,⟨⟨⟨Z377,Z5388,Z377,Z377⟩,⟨Z1504,Z6646,Z1504,Z1504⟩,⟨(R u112 Z2389 112),(R Z7415 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3488⟩,⟨⟨Z697,Z5787,Z697,Z697⟩,⟨(R u96 Z1654 96),(R Z6893 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2714 113),Z7666,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨Z1101,(R (R Z6106 u71 71) u75 75),Z1101,Z1101⟩,⟨Z1974,(R (R Z7063 u71 71) u75 75),Z1974,Z1974⟩,(R (R Z2971 u50 50) u57 57),Z4874⟩,⟨⟨Z1336,Z6356,Z1336,Z1336⟩,⟨(R u99 Z2232 99),Z7188,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3156,Z5163⟩⟩,⟨⟨⟨Z501,Z5477,Z501,Z501⟩,⟨(R u32 Z1523 32),(R Z6724 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2456 48),Z7469,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩,⟨⟨(R Z773 u75 75),Z5857,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6946 u83 83),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2770,(R Z7797 u116 116),Z2770,Z2770⟩,Z3859⟩,⟨⟨Z1137,(R Z6164 u71 71),Z1137,Z1137⟩,⟨(R u48 Z2050 48),(R (R Z7095 u71 71) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2996,Z4940⟩,⟨⟨Z1360,(R Z6420 u83 83),Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R (R Z7221 u83 83) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3210,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5280,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1432 32),Z6476,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2335,(R Z7297 u75 75),Z2335,Z2335⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z614 u75 75),Z5692,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1580 32),(R Z6783 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2485 112),(R Z7571 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6012 u68 68),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1905,(R Z7010 u116 116),Z1905,Z1905⟩,(R u119 (R Z2834 u115 115) 119),Z3882⟩,⟨⟨(R u96 Z1232 96),(R (R Z6272 u75 75) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z7126 u71 71),Z2136,Z2136⟩,(R Z3050 u115 115),Z5065⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5355,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1483,Z6560,Z1483,Z1483⟩,⟨(R u48 Z2360 48),(R (R Z7356 u75 75) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3399⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5746,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z6842 u68 68) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 Z2633 51),(R Z7615 u83 83),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3708⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z6070,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨Z1955,(R (R Z7047 u71 71) u116 116),Z1955,Z1955⟩,(R u113 Z2930 113),Z4790⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6322,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2183,(R (R Z7158 u71 71) u116 116),Z2183,Z2183⟩,(R (R Z3131 u53 53) u57 57),Z5132⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5404,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1510,(R Z6664 u116 116),Z1510,Z1510⟩,⟨(R u48 Z2407 48),Z7423,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3496⟩,⟨⟨Z719,Z5808,Z719,Z719⟩,⟨(R u96 Z1658 96),(R Z6904 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2724 113),(R Z7676 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3817⟩,⟨⟨Z1119,(R (R Z6118 u71 71) u83 83),Z1119,Z1119⟩,⟨(R u99 Z2004 99),(R Z7072 u71 71),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2983,Z4904⟩,⟨⟨Z1342,(R Z6380 u116 116),Z1342,Z1342⟩,⟨(R u48 Z2248 48),Z7199,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3165,Z5183⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5504,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z6733 u68 68) u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2462 48),(R Z7477 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3564⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5869,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z6959 u83 83),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨Z2775,(R Z7807 u116 116),Z2775,Z2775⟩,Z3863⟩,⟨⟨Z1142,Z6196,Z1142,Z1142⟩,⟨(R u112 Z2067 112),(R (R Z7100 u71 71) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3005,Z4985⟩,⟨⟨Z1376,(R Z6432 u83 83),Z1376,Z1376⟩,⟨Z2295,(R Z7232 u116 116),Z2295,Z2295⟩,(R Z3235 u55 55),Z5244⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5298,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1446 96),Z6490,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2339,(R Z7305 u75 75),Z2339,Z2339⟩,Z3328⟩,⟨⟨(R u5 Z620 5),Z5701,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1601 96),(R Z6795 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2515 113),(R (R Z7582 u83 83) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6034,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7022 u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u119 (R Z2839 u115 115) 119),Z4742⟩,⟨⟨(R u96 Z1241 96),(R Z6286 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R (R Z7131 u71 71) u116 116),Z2156,Z2156⟩,Z3078,Z5069⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5362,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1490,(R Z6606 u116 116),Z1490,Z1490⟩,⟨(R u112 Z2375 112),(R Z7380 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3424⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5764,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z6872 u68 68) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 Z2638 51),(R Z7637 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3735⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6078 u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1960,(R (R Z7053 u71 71) u75 75),Z1960,Z1960⟩,(R u113 Z2937 113),Z4843⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6330,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2189,(R Z7165 u71 71),Z2189,Z2189⟩,Z3139,Z5140⟩⟩,⟨⟨⟨Z471,Z5412,Z471,Z471⟩,⟨Z1514,(R Z6672 u116 116),Z1514,Z1514⟩,⟨(R u112 Z2429 112),Z7431,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩,⟨⟨Z735,Z5814,Z735,Z735⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6920 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2748,(R Z7712 u116 116),Z2748,Z2748⟩,Z3829⟩,⟨⟨Z1126,(R Z6130 u71 71),Z1126,Z1126⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z7079 u71 71),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z2987,Z4916⟩,⟨⟨Z1350,Z6398,Z1350,Z1350⟩,⟨(R u48 Z2259 48),Z7208,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3182,Z5196⟩⟩,⟨⟨⟨Z519,Z5597,Z519,Z519⟩,⟨(R u96 Z1548 96),(R (R Z6741 u68 68) u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2473 112),(R Z7493 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5887,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,(R Z6964 u83 83),Z1818,Z1818⟩,⟨Z2779,(R Z7834 u116 116),Z2779,Z2779⟩,Z3868⟩,⟨⟨Z1148,Z6222,Z1148,Z1148⟩,⟨(R u112 Z2076 112),(R (R Z7105 u71 71) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3018,Z5007⟩,⟨⟨(R (R Z1407 u75 75) u83 83),(R Z6444 u83 83),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2312,Z7245,Z2312,Z2312⟩,(R u119 Z3252 119),Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5263,Z159,Z159⟩,⟨(R (R Z1412 u75 75) u83 83),Z6454,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2326,(R Z7272 u116 116),Z2326,Z2326⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z565,Z5661,Z565,Z565⟩,⟨(R u96 Z1559 96),(R Z6750 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2478 112),Z7528,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5970 u68 68),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1845 99),Z6974,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2784,Z3875⟩,⟨⟨(R u32 Z1212 32),(R Z6246 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7111 u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3035,Z5057⟩⟩,⟨⟨⟨Z261,Z5309,Z261,Z261⟩,⟨(R u96 Z1457 96),Z6528,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,(R (R Z7325 u75 75) u83 83),Z2344,Z2344⟩,Z3339⟩,⟨⟨Z628,Z5720,Z628,Z628⟩,⟨(R u96 Z1607 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2556 113),(R Z7594 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3679⟩,⟨⟨Z993,Z6048,Z993,Z993⟩,⟨Z1934,(R Z7039 u71 71),Z1934,Z1934⟩,(R u119 Z2870 119),Z4759⟩,⟨⟨Z1254,(R Z6298 u83 83),Z1254,Z1254⟩,⟨Z2170,(R Z7149 u71 71),Z2170,Z2170⟩,Z3105,Z5076⟩⟩,⟨⟨⟨Z354,Z5375,Z354,Z354⟩,⟨Z1501,(R Z6630 u116 116),Z1501,Z1501⟩,⟨(R u112 Z2386 112),(R Z7405 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨Z680,Z5776,Z680,Z680⟩,⟨(R u96 Z1651 96),(R (R Z6888 u71 71) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7662,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3761⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6092,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1970,(R (R Z7060 u71 71) u75 75),Z1970,Z1970⟩,Z2959,Z4859⟩,⟨⟨Z1327,Z6346,Z1327,Z1327⟩,⟨(R u99 Z2223 99),(R Z7176 u75 75),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3153,Z5146⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5455,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),(R Z6716 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2434 112),Z7451,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3533⟩,⟨⟨Z740,Z5832,Z740,Z740⟩,⟨Z1750,(R Z6933 u83 83),Z1750,Z1750⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7748 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3847⟩,⟨⟨Z1131,(R (R Z6148 u71 71) u116 116),Z1131,Z1131⟩,⟨(R u48 Z2045 48),(R (R Z7089 u71 71) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2993,Z4930⟩,⟨⟨Z1357,(R Z6408 u83 83),Z1357,Z1357⟩,⟨(R u112 Z2274 112),(R Z7217 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3206,Z5211⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5267,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),Z6466,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2330,(R Z7282 u116 116),Z2330,Z2330⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z591,Z5679,Z591,Z591⟩,⟨(R u32 Z1575 32),(R Z6761 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),Z7549,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨Z922,(R Z6002 u68 68),Z922,Z922⟩,⟨(R u5 Z1880 5),Z6993,(R u5 Z1880 5),(R u5 Z1880 5)⟩,(R u119 Z2822 119),Z3879⟩,⟨⟨(R u32 Z1219 32),(R Z6262 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7118 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3046 u115 115),Z5061⟩⟩,⟨⟨⟨Z289,Z5348,Z289,Z289⟩,⟨Z1477,(R Z6546 u116 116),Z1477,Z1477⟩,⟨(R u48 Z2349 48),(R (R Z7347 u75 75) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3394⟩,⟨⟨(R u5 Z638 5),Z5743,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1629 32),(R Z6821 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7610 u83 83),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3703⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z6058,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1951,(R Z7043 u71 71),Z1951,Z1951⟩,(R u113 Z2924 113),Z4778⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6310,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2178,(R Z7153 u71 71),Z2178,Z2178⟩,Z3121,Z5104⟩⟩,⟨⟨⟨Z378,Z5389,Z378,Z378⟩,⟨Z1506,(R Z6654 u116 116),Z1506,Z1506⟩,⟨(R u48 Z2402 48),(R Z7416 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3491⟩,⟨⟨Z702,Z5788,Z702,Z702⟩,⟨(R u96 Z1655 96),(R (R Z6895 u71 71) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7667 u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3813⟩,⟨⟨Z1102,(R (R Z6108 u71 71) u75 75),Z1102,Z1102⟩,⟨Z1976,(R (R Z7066 u71 71) u75 75),Z1976,Z1976⟩,Z2978,Z4875⟩,⟨⟨Z1338,Z6358,Z1338,Z1338⟩,⟨(R Z2238 u75 75),Z7192,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3157,Z5164⟩⟩,⟨⟨⟨Z504,Z5478,Z504,Z504⟩,⟨(R u32 Z1531 32),(R (R Z6725 u68 68) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2457 48),Z7472,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3559⟩,⟨⟨(R Z774 u71 71),Z5864,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6949,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2772,(R Z7803 u116 116),Z2772,Z2772⟩,Z3860⟩,⟨⟨Z1138,(R Z6168 u71 71),Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2998,Z4942⟩,⟨⟨Z1371,(R Z6422 u83 83),Z1371,Z1371⟩,⟨(R u112 Z2281 112),(R Z7224 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5286,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1440 96),Z6482,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2336,(R Z7300 u75 75),Z2336,Z2336⟩,Z3318⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5695,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1582 32),(R (R Z6787 u68 68) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),(R Z7573 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3653⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6020 u68 68),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1918 u97 97),Z7014,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u119 (R Z2835 u115 115) 119),Z3885⟩,⟨⟨(R u96 Z1235 96),(R Z6274 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R Z7127 u71 71),Z2144,Z2144⟩,(R Z3051 u115 115),Z5066⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5357,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1484,Z6564,Z1484,Z1484⟩,⟨(R u48 Z2361 48),(R (R Z7371 u75 75) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3412⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5748,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z6857 u68 68) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 Z2634 51),(R Z7617 u83 83),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3716⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z6074,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨Z1956,(R Z7048 u71 71),Z1956,Z1956⟩,(R u113 Z2933 113),Z4797⟩,⟨⟨(R Z1302 u81 81),Z6324,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2184,(R (R Z7160 u71 71) u116 116),Z2184,Z2184⟩,Z3132,Z5133⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5405,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1511,(R Z6666 u116 116),Z1511,Z1511⟩,⟨(R u48 Z2408 48),Z7424,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩,⟨⟨Z720,Z5809,Z720,Z720⟩,⟨Z1712,Z6909,Z1712,Z1712⟩,⟨(R u113 Z2725 113),(R Z7677 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩,⟨⟨Z1121,(R (R Z6120 u71 71) u83 83),Z1121,Z1121⟩,⟨(R u119 Z2006 119),(R Z7075 u71 71),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2984,Z4909⟩,⟨⟨Z1343,Z6384,Z1343,Z1343⟩,⟨(R u48 Z2249 48),(R Z7202 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3167,Z5184⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5506,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2465 48),Z7486,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5870,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z6960 u83 83),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨Z2776,(R Z7818 u116 116),Z2776,Z2776⟩,Z3864⟩,⟨⟨Z1143,Z6208,Z1143,Z1143⟩,⟨(R u112 Z2070 112),(R (R (R Z7101 u71 71) u83 83) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3006,Z4992⟩,⟨⟨Z1380,(R Z6438 u83 83),Z1380,Z1380⟩,⟨Z2305,Z7238,Z2305,Z2305⟩,(R Z3236 u55 55),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5303,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1450 96),(R Z6510 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2340,(R (R Z7307 u75 75) u83 83),Z2340,Z2340⟩,Z3331⟩,⟨⟨Z621,Z5702,Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z6796 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7585 u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3661⟩,⟨⟨Z989,(R Z6038 u75 75),Z989,Z989⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7024 u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2840,Z4744⟩,⟨⟨(R u96 Z1242 96),(R Z6288 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,(R Z7132 u71 71),Z2159,Z2159⟩,Z3094,Z5070⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5368,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1497,(R Z6607 u116 116),Z1497,Z1497⟩,⟨(R u112 Z2376 112),(R Z7382 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3430⟩,⟨⟨Z676,Z5765,Z676,Z676⟩,⟨(R u96 Z1647 96),(R Z6884 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,Z7644,Z2645,Z2645⟩,Z3756⟩,⟨⟨Z1070,(R Z6079 u116 116),Z1070,Z1070⟩,⟨Z1963,(R (R (R Z7055 u71 71) u75 75) u83 83),Z1963,Z1963⟩,(R u113 Z2939 113),Z4846⟩,⟨⟨Z1307,Z6332,Z1307,Z1307⟩,⟨Z2205,(R Z7170 u71 71),Z2205,Z2205⟩,Z3143,Z5142⟩⟩,⟨⟨⟨Z472,Z5413,Z472,Z472⟩,⟨Z1515,Z6680,Z1515,Z1515⟩,⟨(R u112 Z2430 112),(R Z7438 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩,⟨⟨Z736,Z5815,Z736,Z736⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6925 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2749,(R Z7718 u116 116),Z2749,Z2749⟩,Z3830⟩,⟨⟨Z1127,(R Z6132 u71 71),Z1127,Z1127⟩,⟨(R u119 Z2017 119),(R Z7080 u71 71),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2988,Z4921⟩,⟨⟨Z1353,Z6400,Z1353,Z1353⟩,⟨(R u48 Z2260 48),(R Z7209 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3184,Z5198⟩⟩,⟨⟨⟨Z522,Z5603,Z522,Z522⟩,⟨(R u96 Z1549 96),(R (R (R Z6742 u68 68) u71 71) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),Z7504,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5930 u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R (R Z6965 u83 83) u116 116),Z1834,Z1834⟩,Z2780,Z3869⟩,⟨⟨(R u119 Z1178 119),Z6224,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2083,(R (R Z7106 u71 71) u83 83),Z2083,Z2083⟩,Z3026,Z5028⟩,⟨⟨(R Z1408 u83 83),(R Z6446 u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2313,Z7249,Z2313,Z2313⟩,(R u119 Z3254 119),Z5255⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5264,Z160,Z160⟩,⟨(R u32 Z1418 32),Z6461,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2327,(R Z7278 u116 116),Z2327,Z2327⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z567,Z5668,Z567,Z567⟩,⟨(R u96 Z1560 96),(R (R Z6751 u68 68) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2479 112),(R Z7540 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5974 u68 68),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1846 99),(R Z6976 u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2785,Z3876⟩,⟨⟨(R u32 Z1215 32),(R Z6250 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z7112 u71 71) u116 116),Z2110,Z2110⟩,Z3037,Z5058⟩⟩,⟨⟨⟨Z262,Z5318,Z262,Z262⟩,⟨Z1463,Z6530,Z1463,Z1463⟩,⟨Z2345,(R (R Z7329 u75 75) u83 83),Z2345,Z2345⟩,Z3352⟩,⟨⟨(R u5 Z632 5),Z5724,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1608 96),(R (R Z6810 u68 68) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2557 113),(R Z7605 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3697⟩,⟨⟨Z999,(R Z6050 u83 83),Z999,Z999⟩,⟨Z1943,(R (R Z7040 u71 71) u83 83),Z1943,Z1943⟩,(R u119 Z2876 119),Z4763⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6300 u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2171,(R Z7150 u71 71),Z2171,Z2171⟩,Z3108,Z5083⟩⟩,⟨⟨⟨Z372,Z5376,Z372,Z372⟩,⟨Z1502,(R Z6632 u116 116),Z1502,Z1502⟩,⟨(R u112 Z2387 112),Z7408,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨Z694,Z5784,Z694,Z694⟩,⟨(R u96 Z1652 96),(R Z6889 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2712 113),Z7664,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6098,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1971,(R (R Z7061 u71 71) u75 75),Z1971,Z1971⟩,Z2965,Z4865⟩,⟨⟨Z1333,Z6348,Z1333,Z1333⟩,⟨(R u99 Z2226 99),(R Z7178 u75 75),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3154,Z5147⟩⟩,⟨⟨⟨Z497,Z5459,Z497,Z497⟩,⟨(R u32 Z1521 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2436 112),(R Z7462 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3534⟩,⟨⟨Z743,Z5834,Z743,Z743⟩,⟨Z1752,Z6936,Z1752,Z1752⟩,⟨Z2764,(R Z7754 u116 116),Z2764,Z2764⟩,Z3848⟩,⟨⟨Z1133,(R Z6158 u71 71),Z1133,Z1133⟩,⟨(R u48 Z2047 48),(R Z7092 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2994,Z4932⟩,⟨⟨Z1358,(R Z6410 u83 83),Z1358,Z1358⟩,⟨(R u112 Z2275 112),(R Z7219 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3207,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5272,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1430 32),(R Z6470 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2332,(R (R Z7294 u75 75) u83 83),Z2332,Z2332⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z607,Z5681,Z607,Z607⟩,⟨(R u32 Z1576 32),(R Z6762 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),(R Z7568 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3637⟩,⟨⟨Z927,(R (R Z6006 u68 68) u116 116),Z927,Z927⟩,⟨(R (R Z1892 u33 33) u53 53),Z6994,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u119 Z2827 119),Z3880⟩,⟨⟨(R u32 Z1221 32),(R Z6266 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7120 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3047 u115 115),Z5062⟩⟩,⟨⟨⟨Z293,Z5349,Z293,Z293⟩,⟨Z1480,(R Z6548 u116 116),Z1480,Z1480⟩,⟨(R u48 Z2350 48),(R Z7354 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨Z654,Z5744,Z654,Z654⟩,⟨(R u32 Z1631 32),(R (R Z6823 u68 68) u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7611 u83 83),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3704⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6062,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1953,(R Z7045 u71 71),Z1953,Z1953⟩,(R u113 Z2927 113),Z4779⟩,⟨⟨Z1281,Z6318,Z1281,Z1281⟩,⟨Z2180,(R Z7155 u71 71),Z2180,Z2180⟩,(R (R Z3126 u53 53) u57 57),Z5122⟩⟩,⟨⟨⟨Z379,Z5393,Z379,Z379⟩,⟨Z1508,(R Z6656 u116 116),Z1508,Z1508⟩,⟨(R u48 Z2403 48),(R Z7421 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨Z703,Z5801,Z703,Z703⟩,⟨(R u96 Z1656 96),(R Z6898 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7673 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3814⟩,⟨⟨Z1105,(R Z6110 u71 71),Z1105,Z1105⟩,⟨Z1977,(R (R Z7069 u71 71) u83 83),Z1977,Z1977⟩,Z2979,Z4900⟩,⟨⟨Z1339,Z6374,Z1339,Z1339⟩,⟨(R u48 Z2243 48),Z7195,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3158,Z5173⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5479,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6726 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2458 48),(R Z7474 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3560⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5866,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6953 u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2773,(R Z7805 u116 116),Z2773,Z2773⟩,Z3861⟩,⟨⟨Z1140,Z6174,Z1140,Z1140⟩,⟨(R u112 Z2061 112),(R (R Z7097 u71 71) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2999,Z4946⟩,⟨⟨Z1374,(R (R Z6426 u83 83) u116 116),Z1374,Z1374⟩,⟨(R u112 Z2285 112),(R Z7225 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3233 u55 55),Z5241⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5287,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1444 96),Z6486,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2337,(R (R Z7301 u75 75) u116 116),Z2337,Z2337⟩,Z3324⟩,⟨⟨(R Z617 u68 68),Z5697,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1599 96),(R Z6788 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2507 113),(R Z7577 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6024 u68 68),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7016 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u119 (R Z2836 u115 115) 119),Z3886⟩,⟨⟨(R u96 Z1236 96),(R Z6276 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2145,(R Z7129 u71 71),Z2145,Z2145⟩,Z3054,Z5067⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5359,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1485,Z6604,Z1485,Z1485⟩,⟨(R u48 Z2363 48),(R (R Z7377 u75 75) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3417⟩,⟨⟨(R Z668 u69 69),Z5750,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),(R Z6864 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u51 Z2636 51),(R (R Z7618 u83 83) u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3719⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z6076,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1957,(R Z7050 u71 71),Z1957,Z1957⟩,(R u113 Z2934 113),Z4839⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6326 u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2185,(R (R Z7161 u71 71) u116 116),Z2185,Z2185⟩,Z3133,Z5137⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5410,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1512,(R Z6668 u116 116),Z1512,Z1512⟩,⟨(R u48 Z2411 48),Z7427,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩,⟨⟨Z721,Z5812,Z721,Z721⟩,⟨Z1723,(R Z6917 u75 75),Z1723,Z1723⟩,⟨(R u113 Z2726 113),(R Z7691 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3827⟩,⟨⟨Z1122,(R Z6122 u71 71),Z1122,Z1122⟩,⟨(R u119 (R u99 Z2009 99) 119),(R (R Z7076 u71 71) u116 116),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z2985,Z4910⟩,⟨⟨Z1347,Z6392,Z1347,Z1347⟩,⟨(R u48 Z2254 48),Z7204,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3176,Z5185⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5537,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1546 96),(R (R Z6736 u68 68) u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2471 48),(R Z7490 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5872,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z6961 u83 83),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨Z2777,(R Z7820 u116 116),Z2777,Z2777⟩,Z3865⟩,⟨⟨Z1145,(R Z6210 u116 116),Z1145,Z1145⟩,⟨(R u112 Z2071 112),(R (R Z7102 u71 71) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3009,Z4999⟩,⟨⟨Z1390,(R Z6440 u83 83),Z1390,Z1390⟩,⟨Z2310,Z7241,Z2310,Z2310⟩,(R u119 Z3248 119),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5304,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1451 96),(R Z6512 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2341,(R (R Z7314 u75 75) u116 116),Z2341,Z2341⟩,Z3333⟩,⟨⟨Z622,Z5704,Z622,Z622⟩,⟨(R u96 Z1603 96),(R (R Z6800 u68 68) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2553 113),(R Z7589 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3666⟩,⟨⟨Z990,Z6042,Z990,Z990⟩,⟨Z1924,(R Z7025 u116 116),Z1924,Z1924⟩,(R Z2864 u55 55),Z4745⟩,⟨⟨(R u96 Z1244 96),(R Z6290 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,(R Z7135 u71 71),Z2164,Z2164⟩,Z3101,Z5071⟩⟩,⟨⟨⟨Z309,Z5371,Z309,Z309⟩,⟨Z1498,(R Z6608 u116 116),Z1498,Z1498⟩,⟨(R u112 Z2377 112),(R (R Z7383 u75 75) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3433⟩,⟨⟨Z677,Z5770,Z677,Z677⟩,⟨(R u96 Z1648 96),(R (R Z6885 u71 71) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,(R Z7646 u116 116),Z2646,Z2646⟩,Z3758⟩,⟨⟨Z1077,(R Z6080 u116 116),Z1077,Z1077⟩,⟨Z1966,(R (R Z7056 u71 71) u75 75),Z1966,Z1966⟩,Z2942,Z4848⟩,⟨⟨Z1315,Z6338,Z1315,Z1315⟩,⟨Z2212,(R Z7171 u71 71),Z2212,Z2212⟩,Z3147,Z5143⟩⟩,⟨⟨⟨Z475,Z5414,Z475,Z475⟩,⟨Z1516,Z6686,Z1516,Z1516⟩,⟨(R u112 Z2431 112),(R Z7447 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3522⟩,⟨⟨Z737,Z5816,Z737,Z737⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6926 u75 75) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2750,(R Z7720 u116 116),Z2750,Z2750⟩,Z3831⟩,⟨⟨Z1128,(R Z6138 u71 71),Z1128,Z1128⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z7081 u71 71),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,Z2989,Z4924⟩,⟨⟨Z1354,(R Z6402 u83 83),Z1354,Z1354⟩,⟨(R u48 Z2261 48),Z7212,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3189,Z5201⟩⟩,⟨⟨⟨Z531,Z5624,Z531,Z531⟩,⟨(R u96 Z1556 96),(R (R Z6743 u68 68) u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),(R Z7516 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5954 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1839 u35 35),(R Z6966 u83 83),(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2781,Z3872⟩,⟨⟨(R u119 Z1189 119),Z6226,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7107 u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3029,Z5029⟩,⟨⟨(R Z1409 u75 75),(R Z6448 u83 83),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2314,(R Z7251 u116 116),Z2314,Z2314⟩,(R u119 Z3255 119),Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5265,Z161,Z161⟩,⟨(R u32 Z1419 32),Z6462,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,(R Z7280 u116 116),Z2328,Z2328⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z588,Z5669,Z588,Z588⟩,⟨(R u32 Z1573 32),(R Z6753 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2480 112),Z7544,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3632⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z5978 u68 68) u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z6986 u116 116),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,Z2786,Z3877⟩,⟨⟨(R u32 Z1216 32),(R Z6252 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2112,(R Z7113 u71 71),Z2112,Z2112⟩,Z3041,Z5059⟩⟩,⟨⟨⟨Z263,Z5340,Z263,Z263⟩,⟨Z1466,Z6542,Z1466,Z1466⟩,⟨Z2346,(R Z7335 u75 75),Z2346,Z2346⟩,Z3359⟩,⟨⟨(R u5 Z633 5),Z5733,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1627 32),(R (R Z6811 u68 68) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2558 113),(R (R Z7606 u83 83) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3699⟩,⟨⟨Z1005,Z6054,Z1005,Z1005⟩,⟨Z1948,(R Z7041 u71 71),Z1948,Z1948⟩,(R Z2892 u116 116),Z4772⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6302,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2172,(R Z7151 u71 71),Z2172,Z2172⟩,Z3109,Z5086⟩⟩,⟨⟨⟨Z374,Z5381,Z374,Z374⟩,⟨Z1503,Z6644,Z1503,Z1503⟩,⟨(R u112 Z2388 112),(R Z7411 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨Z695,Z5785,Z695,Z695⟩,⟨(R u96 Z1653 96),(R Z6891 u71 71),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2713 113),Z7665,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨Z1095,Z6100,Z1095,Z1095⟩,⟨Z1972,(R (R (R Z7062 u71 71) u75 75) u116 116),Z1972,Z1972⟩,(R (R Z2970 u50 50) u57 57),Z4871⟩,⟨⟨Z1335,(R Z6350 u83 83),Z1335,Z1335⟩,⟨(R u99 Z2229 99),(R (R Z7182 u75 75) u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3155,Z5160⟩⟩,⟨⟨⟨Z498,Z5476,Z498,Z498⟩,⟨(R u32 Z1522 32),(R Z6723 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2437 112),(R Z7468 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5836,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1755,(R Z6940 u116 116),Z1755,Z1755⟩,⟨Z2768,(R Z7756 u116 116),Z2768,Z2768⟩,Z3854⟩,⟨⟨Z1134,(R Z6162 u71 71),Z1134,Z1134⟩,⟨(R u48 Z2048 48),(R Z7093 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2995,Z4939⟩,⟨⟨Z1359,(R Z6418 u83 83),Z1359,Z1359⟩,⟨(R u112 Z2279 112),(R Z7220 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3208,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5274,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1431 32),(R Z6472 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2334,(R Z7295 u75 75),Z2334,Z2334⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5684,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1578 32),(R (R Z6772 u68 68) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),(R Z7570 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6008 u68 68) u116 116),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1899,(R Z6995 u116 116),Z1899,Z1899⟩,(R u119 Z2833 119),Z3881⟩,⟨⟨(R u96 Z1229 96),(R (R Z6270 u75 75) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7122 u71 71) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3049 u115 115),Z5064⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5353,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,Z6552,Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R Z7355 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨Z660,Z5745,Z660,Z660⟩,⟨(R u32 Z1636 32),(R Z6836 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7612 u83 83) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3706⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z6064,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨Z1954,(R Z7046 u71 71),Z1954,Z1954⟩,(R u113 Z2928 113),Z4787⟩,⟨⟨Z1287,Z6320,Z1287,Z1287⟩,⟨Z2182,(R Z7156 u71 71),Z2182,Z2182⟩,(R (R Z3130 u53 53) u57 57),Z5127⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5394,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1509,(R Z6662 u116 116),Z1509,Z1509⟩,⟨(R u48 Z2404 48),(R Z7422 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨Z706,Z5807,Z706,Z706⟩,⟨(R u96 Z1657 96),Z6902,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7675 u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3816⟩,⟨⟨Z1114,(R Z6114 u71 71),Z1114,Z1114⟩,⟨Z1992,(R Z7071 u71 71),Z1992,Z1992⟩,Z2982,Z4903⟩,⟨⟨Z1341,(R Z6378 u116 116),Z1341,Z1341⟩,⟨(R u48 Z2247 48),Z7197,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3163,Z5178⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5480,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2461 48),(R Z7476 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3561⟩,⟨⟨Z777,Z5867,Z777,Z777⟩,⟨(R u99 Z1796 99),Z6956,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2774,(R Z7806 u116 116),Z2774,Z2774⟩,Z3862⟩,⟨⟨Z1141,Z6190,Z1141,Z1141⟩,⟨(R u112 Z2065 112),(R (R Z7099 u71 71) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u51 Z3004 51),Z4979⟩,⟨⟨Z1375,(R (R Z6428 u83 83) u116 116),Z1375,Z1375⟩,⟨(R u112 Z2286 112),Z7230,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3234,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5293,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1445 96),Z6488,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2338,(R Z7302 u75 75),Z2338,Z2338⟩,Z3326⟩,⟨⟨Z618,Z5700,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z6791 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2508 113),(R Z7580 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨(R u51 Z945 51),(R Z6030 u71 71),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7019,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u119 (R Z2838 u115 115) 119),Z4734⟩,⟨⟨(R u96 Z1238 96),(R Z6282 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,(R Z7130 u71 71),Z2146,Z2146⟩,Z3075,Z5068⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5360,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1486,(R Z6605 u116 116),Z1486,Z1486⟩,⟨(R u48 Z2364 48),(R Z7378 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3420⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5751,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z6871 u68 68) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u51 Z2637 51),(R (R Z7620 u83 83) u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3724⟩,⟨⟨(R u5 Z1050 5),(R Z6077 u116 116),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1959,(R Z7051 u71 71),Z1959,Z1959⟩,(R u113 Z2936 113),Z4841⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6328 u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2188,(R (R Z7162 u71 71) u116 116),Z2188,Z2188⟩,Z3134,Z5139⟩⟩,⟨⟨⟨Z459,Z5411,Z459,Z459⟩,⟨Z1513,(R Z6670 u116 116),Z1513,Z1513⟩,⟨(R u112 Z2428 112),(R Z7428 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨Z723,Z5813,Z723,Z723⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6919 u75 75) u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2734,(R Z7706 u116 116),Z2734,Z2734⟩,Z3828⟩,⟨⟨Z1124,(R Z6126 u71 71),Z1124,Z1124⟩,⟨(R u99 Z2014 99),(R Z7077 u71 71),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z2986,Z4915⟩,⟨⟨Z1349,Z6396,Z1349,Z1349⟩,⟨(R u48 Z2255 48),Z7205,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3181,Z5186⟩⟩,⟨⟨⟨Z518,Z5592,Z518,Z518⟩,⟨(R u96 Z1547 96),(R (R Z6737 u68 68) u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2472 112),(R Z7491 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5879,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6963 u83 83),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2778,(R Z7822 u116 116),Z2778,Z2778⟩,Z3866⟩,⟨⟨Z1147,(R Z6212 u116 116),Z1147,Z1147⟩,⟨(R u112 Z2074 112),(R (R Z7104 u71 71) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u51 Z3017 51),Z5001⟩,⟨⟨Z1399,(R Z6442 u83 83),Z1399,Z1399⟩,⟨Z2311,(R Z7242 u116 116),Z2311,Z2311⟩,(R u119 Z3251 119),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5305,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1452 96),Z6522,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2342,(R (R Z7322 u75 75) u83 83),Z2342,Z2342⟩,Z3335⟩,⟨⟨(R u5 Z626 5),Z5706,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1604 96),(R Z6803 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2554 113),(R Z7590 u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩,⟨⟨Z991,Z6044,Z991,Z991⟩,⟨Z1930,(R Z7026 u116 116),Z1930,Z1930⟩,(R Z2865 u55 55),Z4751⟩,⟨⟨(R u96 Z1245 96),Z6294,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,(R Z7145 u71 71),Z2165,Z2165⟩,(R Z3103 u116 116),Z5072⟩⟩,⟨⟨⟨Z310,Z5372,Z310,Z310⟩,⟨Z1499,Z6624,Z1499,Z1499⟩,⟨(R u112 Z2378 112),(R (R Z7385 u75 75) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3434⟩,⟨⟨Z678,Z5771,Z678,Z678⟩,⟨(R u96 Z1649 96),(R Z6886 u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z7660,Z2647,Z2647⟩,Z3759⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6084,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1968,(R (R Z7057 u71 71) u75 75),Z1968,Z1968⟩,Z2946,Z4850⟩,⟨⟨Z1316,Z6342,Z1316,Z1316⟩,⟨(R u99 Z2217 99),(R Z7174 u75 75),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3151,Z5144⟩⟩,⟨⟨⟨Z478,Z5416,Z478,Z478⟩,⟨Z1517,Z6688,Z1517,Z1517⟩,⟨(R u112 Z2432 112),Z7448,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨Z738,Z5825,Z738,Z738⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6927 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2754,(R Z7721 u116 116),Z2754,Z2754⟩,Z3832⟩,⟨⟨Z1129,(R Z6142 u71 71),Z1129,Z1129⟩,⟨(R u48 Z2039 48),(R (R Z7082 u71 71) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2990,Z4926⟩,⟨⟨Z1355,(R Z6404 u83 83),Z1355,Z1355⟩,⟨(R u112 Z2269 112),Z7213,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3193,Z5202⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5645,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6746 u68 68) u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2476 112),Z7524,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨Z883,(R (R Z5958 u68 68) u71 71),Z883,Z883⟩,⟨(R Z1843 u35 35),(R Z6968 u83 83),(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2782,Z3873⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z6242 u75 75) u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7108 u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3031,Z5053⟩,⟨⟨(R (R Z1410 u75 75) u83 83),Z6450,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2315,Z7255,Z2315,Z2315⟩,Z3260,Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20625 ok20625)
