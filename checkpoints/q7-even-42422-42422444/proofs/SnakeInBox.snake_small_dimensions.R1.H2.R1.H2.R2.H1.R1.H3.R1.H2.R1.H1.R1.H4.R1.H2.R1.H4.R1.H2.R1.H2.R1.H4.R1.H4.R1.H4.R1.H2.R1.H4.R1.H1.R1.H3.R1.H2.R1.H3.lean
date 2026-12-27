import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38266 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3342675) (lf 7453367395972985421850) (lf 1138821)) (node (lf 11879686315) (lf 7600842279266732589100) (lf 11879686315) (lf 11879686315)) (node (lf 61028197556239) (lf 1157532866709061658) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980467917) (lf 8781388846397831544844) (lf 16980467917) (lf 16980467917))) (node (node (lf 43433863553039) (lf 1144021519950659638) (lf 9224317882944665042980) (lf 43433863553039)) (node (lf 134153036562613) (lf 9371900852629469298742) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 891820489163980868) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 7231889366900686536718) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210772) (lf 6641530511643681980440) (lf 7453376426261984362564) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 141301337702433) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 675618010907656200) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 93461844148244) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 7379508363183486566428) (lf 122606218043535) (lf 122606218043535)) (node (lf 963883583378350274) (lf 1157533965415399438) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087631) (lf 1098971775351734280) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 7748398205363540017174) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581655) (lf 3285391) (lf 9224281848650087874586) (lf 581655)) (node (lf 11879702699) (lf 7379508373079091216430) (lf 11879702699) (lf 11879702699)) (node (lf 131406606491791) (lf 90170758414372) (lf 131406606491791) (lf 131406606491791)) (node (lf 1648386740367253582) (lf 8781532961585907662860) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 26939175854089) (lf 7526956208386795044880) (lf 7748515309948968140842) (lf 26939175854089)) (node (lf 3825639449) (lf 9371873833230728282170) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 1157540566243360838) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538391) (lf 7748515294555805351950) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 87421711769747) (lf 7379481339386699038744) (lf 9224444001326417690692) (lf 87421711769747)) (node (lf 12819325111) (lf 108862456250376) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 93461307097096) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243729007) (lf 137447141163028) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3557138469) (lf 9371864809538799108124) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 141298653020180) (lf 1663051) (lf 1663051)) (node (lf 17114587295) (lf 1107993268392067080) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 8781532967083465801750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476885643) (lf 3449251) (lf 9002776810074652622884) (lf 11476885643)) (node (lf 3288670225) (lf 9150539919346505515054) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 1125990077601628196) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323012656) (lf 765690004797292558) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 7822176171160722800656) (lf 8781596028473365381162) (lf 46731190542357)) (node (lf 67624059232283) (lf 9371927886321861476428) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748119) (lf 1107996569813041226) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710125068344) (lf 9224317870850037137422) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537051025429) (lf 9371864807339775852568) (lf 9002956974950468698186) (lf 33537051025429)) (node (lf 2105535) (lf 141296639574028) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 945838390622994440) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 1098989367538040852) (lf 1056893) (lf 1056893))) (node (node (lf 10920724719606218129416) (lf 8043555122140730982430) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478159274122) (lf 137449758998548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1777825) (lf 1099009158747635720) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 9003083047152732979222) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 9076680879959936892964) (lf 95118293082253)) (node (lf 168229171806259) (lf 7896134304032744914996) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211795902611) (lf 1157562554597195818) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 7305604285601620901902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 9371783738148436525072) (lf 945864778902454322) (lf 47832447049751)) (node (lf 1126003273486385306) (lf 9372026969911710318676) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9076798002144061472918) (lf 1157560360539963508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 882790193923571732) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1302559) (lf 9150296715071022415900) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1157555955514064908) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 765702099425329160) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 9076491721079005593622) (lf 3178765) (lf 3178765))) (node (node (lf 129204361732267) (lf 9371783745845017919518) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 1071945232067444758) (lf 121509793849485) (lf 121509793849485)) (node (lf 16644964520) (lf 6272568601973985820684) (lf 16644964520) (lf 16644964520)) (node (lf 3457353) (lf 7231889373497756303386) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 9076680874462378754074) (lf 1597579)) (node (lf 103915460059277) (lf 7822230229749414133804) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 945844442769276954) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174915757) (lf 7231889365801174908940) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 981897981551394894) (lf 9076897052742051069988) (lf 113810124972175)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 945863684692525124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513849524) (lf 8781415869095107444750) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118757994471574) (lf 8043483061248158040088) (lf 9076689904751377694788) (lf 118757994471574)) (node (lf 16980091053) (lf 10804690952) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 78068681129992) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 945849385739436052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 6863008536317934354460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1157555955648282638) (lf 1646665) (lf 1646665)) (node (lf 8523604047) (lf 108856349179912) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 9224137731262988501014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751668233) (lf 3408241) (lf 9224317877447106904090) (lf 2751668233)) (node (lf 12819226795) (lf 9371756733043346669614) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297806) (lf 1157533966891794468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 7453376395475658784780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 9224254835848416624682) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9371909862027747311674) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254343) (lf 1157559257941311558) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 9224254820455253835790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120409073885339) (lf 7822230218754297856024) (lf 7748542346939895201862) (lf 120409073885339)) (node (lf 12819292335) (lf 115459526115336) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 111055640625160) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 1071964470836232212) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063557) (lf 9371909845535072895004) (lf 99517145063557) (lf 99517145063557)) (node (lf 181425459019851) (lf 108856349040660) (lf 181425459019851) (lf 181425459019851)) (node (lf 106390194915959185433296928) (lf 1071965570347876360) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 7453376400973216923670) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155085) (lf 3187075) (lf 891802890870865956) (lf 1155085)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 882798996258062378) (lf 14027432081) (lf 14027432081)) (node (lf 16175194321) (lf 909805195020632078) (lf 16175194321) (lf 16175194321))) (node (node (lf 1243039678521868309) (lf 6862999522521609830416) (lf 9003083058147849257002) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 8043744299713359953998) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631495) (lf 1071972170840522834) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114393) (lf 765694402843820052) (lf 16712114393) (lf 16712114393))) (node (node (lf 51131384569883) (lf 9372026936926361485336) (lf 51131384569883) (lf 51131384569883)) (node (lf 2105533) (lf 1157509776025010188) (lf 2105533) (lf 2105533)) (node (lf 8191345281055680184474) (lf 1125982378402168840) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 1098993765584617492) (lf 2105597) (lf 2105597))) (node (node (lf 1450153) (lf 6862999530218191224862) (lf 1450153) (lf 1450153)) (node (lf 42336231399437) (lf 1157515274254319638) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 1126034055449444360) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9224480004834669281302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552835717) (lf 3408255) (lf 8781541981979301953572) (lf 112711552835717)) (node (lf 33538661834789) (lf 9372026952319524274228) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361377491) (lf 141300532297778) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 9076491716680959082510) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782161559) (lf 9371846788543219826704) (lf 1126008766681628722) (lf 118209782161559)) (node (lf 4094124077) (lf 9371927891819419615318) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 639588113840177160) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 1098962979258581012) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915343) (lf 7379454319987958022172) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 88520215658510) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 909817289648668680) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 7231862349700968775702) (lf 3522833) (lf 3522833))) (node (node (lf 1053944579064430763) (lf 8855419026968287068190) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432077) (lf 1107974029086474262) (lf 14027432077) (lf 14027432077)) (node (lf 1958123) (lf 7453160222693544607756) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 8781415875692177211418) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221601413) (lf 3408225) (lf 8781541976481743814682) (lf 13221601413)) (node (lf 11879686285) (lf 9371783753541599313964) (lf 11879686285) (lf 11879686285)) (node (lf 131405532717255) (lf 1098966830100152346) (lf 131405532717255) (lf 131405532717255)) (node (lf 131957100478636) (lf 882782497342373900) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 113811198828687) (lf 1080983770423492698) (lf 909820588183666730) (lf 113811198828687)) (node (lf 12416639127) (lf 9371846811632964010042) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 1098986072023400516) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 891790796242960398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 9002920942854914785348) (lf 1269787)) (node (lf 4228341791) (lf 141297579147272) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 945833992576417800) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245757) (lf 1125993373518610452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7822257242551085383708) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 1157562552718147598) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070927) (lf 134148203626504) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 945838390623223830) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 9224470999834437779482) (lf 40134926082057)) (node (lf 12819226767) (lf 9150422825756193669166) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 945846090358997028) (lf 7583965263) (lf 7583965263)) (node (lf 131407411798191) (lf 9224263826554996965388) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674638256168252850316) (lf 7822122127965194256400) (lf 9002902914162754109482) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371927876426256826426) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 1126008767151816774) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371822262) (lf 9002902898769591320590) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6862900449933387776138) (lf 9371765728147973521432) (lf 9076743949046417866822) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 134151224066056) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 137447140917256) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578824383) (lf 909835981346619412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 98967322140804) (lf 9371927859933582409756) (lf 98967322140804) (lf 98967322140804)) (node (lf 129207314784459) (lf 111061479538708) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105567) (lf 945866977925742600) (lf 2105567) (lf 2105567)) (node (lf 3522863) (lf 9076689879462610255894) (lf 3522863) (lf 3522863)))) (node (node (node (lf 42334217805837) (lf 3277179) (lf 1098968476816916516) (lf 42334217805837)) (node (lf 11879686289) (lf 9372080992216517935150) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1157536166317735978) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 6051207674188580175886) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 6863008529720864587792) (lf 891820483057057842) (lf 2080579607)) (node (lf 105015911211163) (lf 9371909873022863589454) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804116164759) (lf 1157560358258262098) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 909809593067159572) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386186381) (lf 6346391615862070296604) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 1157518572118163468) (lf 1450145) (lf 1450145)) (node (lf 9224371956382669815962) (lf 882790193923571720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 6051225692985136201750) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 6863008537417445982238) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493409292) (lf 882794047717539862) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 958533) (lf 7748272099076415275020) (lf 958533) (lf 958533)) (node (lf 3473729) (lf 7305649328194964455450) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7527046280383705464964) (lf 878288799225069596) (lf 7748542328248197529636) (lf 7527046280383705464964)) (node (lf 64324987412501) (lf 9297996782744185028662) (lf 64324987412501) (lf 64324987412501)) (node (lf 8043744303020015894674) (lf 141301337702450) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 7231862345302922264590) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 8043735258429244735504) (lf 1107996566926999602) (lf 118209782210711)) (node (lf 8389107765) (lf 9298239996915272777818) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 76969169485832) (lf 5973286937) (lf 5973286937)) (node (lf 138005018534075) (lf 882795691481792532) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550798358) (lf 8043555121041219354652) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 954875284611965122) (lf 725164211931660302) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832804045) (lf 1107975676205760520) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 8781388851895389683734) (lf 3375385) (lf 3375385))) (node (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 738678859909857306) (lf 14832738445) (lf 14832738445)) (node (lf 16846282987) (lf 9224047653772882788364) (lf 16846282987) (lf 16846282987)) (node (lf 3391821) (lf 891797393312727066) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 188425) (lf 3514795) (lf 7748542322750639390746) (lf 188425)) (node (lf 6936768500368374268044) (lf 9298140892434703007788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 1125988427864424474) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 1098955282677383180) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354318991) (lf 5756068777307456864272) (lf 1107978974740758570) (lf 927837191354318991)) (node (lf 16577388695) (lf 9371864826031473524794) (lf 16577388695) (lf 16577388695)) (node (lf 9003002018649834406084) (lf 1157562556342026308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923153974) (lf 1098956382189010958) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50031738740763) (lf 6641602569237720039448) (lf 9002956971651933814852) (lf 50031738740763)) (node (lf 8523341879) (lf 10804936712) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 1125977980355592200) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980549821) (lf 115454224252948) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319065) (lf 9150422815860589019164) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 141297579147284) (lf 14564270279) (lf 14564270279)) (node (lf 17114587351) (lf 909834881834975240) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1125982378402398230) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624254603) (lf 3309943) (lf 7305676355290286866468) (lf 13624254603)) (node (lf 3288719405) (lf 7896134300734210031662) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1098968479837356068) (lf 5436416017) (lf 5436416017)) (node (lf 1080995317913600174) (lf 8781596011980690964492) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161207443) (lf 6862900443329807499280) (lf 8781559999676346351658) (lf 14161207443)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 1071967772794011722) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 8781559984283183562766) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 9371783742546483036184) (lf 9076897071433748742214) (lf 8043618171440365453450)) (node (lf 1564861) (lf 137449758998536) (lf 1564861) (lf 1564861)) (node (lf 138003676356811) (lf 82466727706632) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099197104318) (lf 1107994367903711252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1425576) (lf 7379454321087469649950) (lf 1425576) (lf 1425576)) (node (lf 8634058124478226456770) (lf 134151224066068) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105565) (lf 1071972167417741320) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 9224281846451064619030) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112711552835723) (lf 3391869) (lf 7453367401470543560740) (lf 112711552835723)) (node (lf 16174686353) (lf 7896044232040197341236) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 1098971778372239402) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 9224047654872394416142) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 7822257235954015617040) (lf 1098986069003108402) (lf 5838675991)) (node (lf 855787295844155546) (lf 9371927887421373104206) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076798002144061571270) (lf 1157559260625666158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936701104218) (lf 1125982378402168852) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 990879889489084556) (lf 7526983236581629083676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 1157533965281181708) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 1071941381091704840) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795))) (node (node (lf 163831125213227) (lf 8043618172535514284062) (lf 163831125213227) (lf 163831125213227)) (node (lf 121509793849541) (lf 909815645481811990) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081577) (lf 693631310173995020) (lf 16712081577) (lf 16712081577)) (node (lf 3293509) (lf 9002749782979330211866) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1171471) (lf 878304192522305566) (lf 9224281854147646013476) (lf 1171471)) (node (lf 134702591025317) (lf 7896125297933001785398) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 141303753916466) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 8781388847497343172622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386419859607) (lf 9372062961325334003728) (lf 1126015363751493682) (lf 963870386419859607)) (node (lf 12685107381) (lf 9372063014101892137072) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 1071933684510195720) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 1071946878649925652) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 105014032031895) (lf 7379481341585722294300) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 88520215904270) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 891806189405683720) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 765694403380854806) (lf 3522841) (lf 3522841))) (node (node (lf 24741897609229) (lf 8043618178033072422952) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534087) (lf 1157518573057687578) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250155) (lf 9224065668171392303116) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 1098962979258777626) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 7748515301152875118618) (lf 1204357)) (node (lf 103915460059301) (lf 8855220876281263800364) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 891801247240732698) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772262573) (lf 9002749775282748817420) (lf 15772262573) (lf 15772262573))) (node (node (lf 5301854223) (lf 981891933633462330) (lf 9003083054849314373668) (lf 5301854223)) (node (lf 134152768102564) (lf 8043744286519220420662) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135158293) (lf 891820487016497220) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 7305676343195658960910) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 84628054252200188107210760) (lf 6862891440528599253016) (lf 7748524331441874059332) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 88520081375240) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 693632409685573640) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 882798990016725012) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191075032088930599054) (lf 7822230220953321111580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 113263121064130) (lf 909815644944941070) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523604059) (lf 1107978974740693000) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 8781415873493153955862) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1179981586754551816) (lf 3309935) (lf 8781596019677272358938) (lf 1179981586754551816)) (node (lf 11879702671) (lf 7822230230848925761582) (lf 11879702671) (lf 11879702671)) (node (lf 8781650092566125297862) (lf 882795697723179044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740367253550) (lf 9002893890470824935436) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 26939175837705) (lf 7822104113566684741648) (lf 8781532978078582079530) (lf 26939175837705)) (node (lf 8120639541) (lf 8043735281518988918842) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716100) (lf 1071965573770756166) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672183) (lf 8781532962685419290638) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558611) (lf 6715425574329711493144) (lf 9076897070334237114436) (lf 102814874558611)) (node (lf 12819325103) (lf 141300532297736) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 3355607048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 891820483057057812) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1315079681447624741) (lf 8043708243428550230044) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360290627659) (lf 10804936724) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 778329) (lf 1126007667169984520) (lf 778329) (lf 778329)) (node (lf 3260715) (lf 9002893895968383074326) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624369291) (lf 3473785) (lf 9076563786369625047076) (lf 13624369291)) (node (lf 7583703081) (lf 8043744282121173909550) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1157562554194542628) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200477232) (lf 78068681179150) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46732801155093) (lf 6641602564839673528336) (lf 9002956957358282653738) (lf 46732801155093)) (node (lf 32439015923739) (lf 9372026965513663807564) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415303) (lf 1157560357721391178) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 9224443971639603740686) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237069845) (lf 8043735262827291246616) (lf 9224317903835385970762) (lf 51129237069845)) (node (lf 1548473) (lf 725162012774154252) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 1071939182068416520) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 1107996566926999572) (lf 1056889) (lf 1056889))) (node (node (lf 11879653541) (lf 9371720695450234617886) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 725164212468531222) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 1108016358136594440) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 9224443976037650251798) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552868493) (lf 3539325) (lf 9224254832549881741348) (lf 112711552868493)) (node (lf 1482805) (lf 8043708256622689763380) (lf 1482805) (lf 1482805)) (node (lf 133605361361107) (lf 107762944606258) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 7748326143371455447054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 7822320286348798918672) (lf 1071965570347876402) (lf 5838921751)) (node (lf 1126004372998013082) (lf 9372062998708729348180) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798001593970114710) (lf 1126034058066739316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140467) (lf 891797393312530452) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 9297870667660967264284) (lf 17044242358287) (lf 17044242358287)) (node (lf 5167980613) (lf 1098966829160628236) (lf 5167980613) (lf 5167980613)) (node (lf 8389369933) (lf 90163309215752) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 9224065673668950442006) (lf 3293453) (lf 3293453))) (node (node (lf 102815948431499) (lf 8043699237328807100446) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980237) (lf 1157555956185153558) (lf 13758980237) (lf 13758980237)) (node (lf 16107765928) (lf 675616913275142156) (lf 16107765928) (lf 16107765928)) (node (lf 3539273) (lf 7305676349792728727578) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 9224254827052323602458) (lf 1597587)) (node (lf 12684992683) (lf 9371765739143089799212) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967751) (lf 1157540563290570778) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980222125) (lf 7305676342096147333132) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198713999) (lf 1135020368882270286) (lf 9224471005331995918372) (lf 113811198713999)) (node (lf 65425170161715) (lf 9372062982216054931510) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311307530437) (lf 1157540566109143108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 9002776797980024717326) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454294) (lf 9371648634557661675544) (lf 9224263857341322543172) (lf 972878685320454294)) (node (lf 16980091037) (lf 17247141896) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 882783596853706760) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 1071950177184858132) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1318945) (lf 7896026204447548293148) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1098966829294845966) (lf 40136939708425) (lf 40136939708425)) (node (lf 6375989279) (lf 111055640870920) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 882787994900512790) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899151881) (lf 3441009) (lf 9003083049351756234778) (lf 4899151881)) (node (lf 11745452175) (lf 7600896323561772761134) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092566125265038) (lf 909817295487451172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 7748524300655548481548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849055752) (lf 6641530507245635469328) (lf 7453376411968333201450) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 8855419042361449857082) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 1107994370789785670) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805995245751) (lf 7453376396575170412558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102815008776339) (lf 8043591147639215128600) (lf 9002920943954426413126) (lf 102815008776339)) (node (lf 12819292319) (lf 141301337702408) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 115454224007176) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186097745982) (lf 1098986069003108372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 108862456250388) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827037) (lf 1098987168514752520) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 7748524306153106620438) (lf 3457325) (lf 3457325)))) (node (node (node (lf 24740957921293) (lf 3195259) (lf 909817289648783396) (lf 24740957921293)) (node (lf 11879702673) (lf 9371927869829187059758) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1157532867782803498) (lf 16174948553) (lf 16174948553)) (node (lf 1974481) (lf 945833992576466958) (lf 1974481) (lf 1974481))) (node (node (lf 1243039680132481045) (lf 7379508356586416799760) (lf 9224443987032766529578) (lf 1243039680132481045)) (node (lf 103916399583387) (lf 8855401038958056620110) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976631447) (lf 1157555960211685458) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114361) (lf 82466727706644) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280084) (lf 9372062965723380514840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 738678858970333196) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 738675003700232200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 1126015363751493652) (lf 2105593) (lf 2105593))) (node (node (lf 1515689) (lf 7379508364282998194206) (lf 1515689) (lf 1515689)) (node (lf 44535388872717) (lf 765700457405693974) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 7231763265011608305676) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 6272631660065350516762) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 9002902910864219226148) (lf 112711552966797)) (node (lf 33538661834773) (lf 9372080995515052818484) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953375891) (lf 111061479538738) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566517) (lf 9224065669270903930894) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 9371864802941729341456) (lf 945866977925742642) (lf 100615985488019)) (node (lf 4094124061) (lf 9372026971011221946454) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 675616911396012040) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 1125984577425457172) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52231030431771) (lf 7822176177757792567324) (lf 52231030431771) (lf 52231030431771)) (node (lf 112713432342661) (lf 141296773791758) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 945846087204503560) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 7305649325995941199894) (lf 3178773) (lf 3178773))) (node (node (lf 1053937981860438154) (lf 9150566932148176764958) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738501) (lf 1157560354231730198) (lf 14832738501) (lf 14832738501)) (node (lf 2056427) (lf 7748308127873434304524) (lf 2056427) (lf 2056427)) (node (lf 3260747) (lf 9002776804577094483994) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 13221798021) (lf 3440993) (lf 9002902905366661087258) (lf 13221798021)) (node (lf 12684992677) (lf 8043708252224643252268) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1157559254988521498) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554170245292) (lf 891789696731332620) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 783713206245908618) (lf 1144034165206794330) (lf 945849385739501610) (lf 783713206245908618)) (node (lf 16577405111) (lf 7822338323837052616762) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 1157559257807093828) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 909805195020877838) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 7822131139562495524888) (lf 9076707919149887209540) (lf 32437673631771)) (node (lf 8523341883) (lf 90170758299656) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 1071934784021839880) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980599005) (lf 107756703334420) (lf 16980599005) (lf 16980599005))) (node (node (lf 270353) (lf 7896044218846057807900) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 88520752545812) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587355) (lf 135247849472008) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 1071939182068645910) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597722763) (lf 3539313) (lf 9224480007033692536858) (lf 9597722763)) (node (lf 16040583343) (lf 9297996778346138517550) (lf 16040583343) (lf 16040583343)) (node (lf 5436465169) (lf 1157540563961659428) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 7748542315054057996300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 936845490254913678) (lf 8043483056850111528976) (lf 9076689890457726533674) (lf 936845490254913678)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 1157562556476244038) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117028513516011702) (lf 9076689875064563744782) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8043492070650799079562) (lf 7379535382582227583000) (lf 9224317901636362715206) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 134149076582408) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 693636807732150280) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 945864778902454292) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 98967590576260) (lf 9372026939125384740892) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410282221707) (lf 115459526115348) (lf 120410282221707) (lf 120410282221707)) (node (lf 1826977) (lf 1098989367538040840) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 9224263832052555104278) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1206988891270283277) (lf 3309947) (lf 1107975676205875236) (lf 1206988891270283277)) (node (lf 16174686381) (lf 7822239241346715402292) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 945849391041364010) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 7231799294908138962958) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 7896026197850478526480) (lf 909834881834975282) (lf 30238650343447)) (node (lf 138001528610987) (lf 8855419053356566134862) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804653068487) (lf 1126015366369067090) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 945838390622994452) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121506572230797) (lf 6641539521041959993372) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 88520081686540) (lf 2105521) (lf 2105521)) (node (lf 1810525) (lf 891797393312530440) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 6272586621870053474326) (lf 3416479) (lf 3416479))) (node (node (lf 32438747504683) (lf 7527109338470707314718) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1157532866440626198) (lf 114912724082885) (lf 114912724082885)) (node (lf 958501) (lf 9002650696090946486284) (lf 958501) (lf 958501)) (node (lf 3506497) (lf 7453223280784909303834) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7527046286980976582794) (lf 878304192388087836) (lf 8781559996377811468324) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 9371783759039157452854) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 141303216980018) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 7305649321597894688782) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 819742003801809042) (lf 9298140877041540218896) (lf 1126010965704917042) (lf 819742003801809042)) (node (lf 4094009373) (lf 9372026973210245202010) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 891789696731021320) (lf 8120901657) (lf 8120901657)) (node (lf 138004481663163) (lf 891802890870751252) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 86441664369572614550798350) (lf 9297933718055750565916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 918844288368394372) (lf 1157509776159227918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980353237) (lf 1125990074983677960) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 9002749780780306956310) (lf 3408153) (lf 3408153))) (node (node (lf 26941055131685) (lf 9372080983420424912926) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 738675009941438490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 7231817308207136849932) (lf 16040943819) (lf 16040943819)) (node (lf 3490125) (lf 909811792090644506) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 581641) (lf 3539297) (lf 8781559990880253329434) (lf 581641)) (node (lf 1433647) (lf 9371927868729675431980) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 1157562553523453978) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574767) (lf 7305793435686459179020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354310794) (lf 6346364587667236257808) (lf 1125993373518676010) (lf 927837191354310794)) (node (lf 1107989974287310998) (lf 7896134307331279798330) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990910679573217476) (lf 909835987185123398) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684412239320891446) (lf 1125977980355887118) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064574955225115) (lf 7527046284777389129752) (lf 9076743947946906239044) (lf 1270064574955225115)) (node (lf 4228243487) (lf 17247387656) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 82464848642056) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980353213) (lf 130849266090004) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319057) (lf 9297996768450533867548) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 90170758299668) (lf 14027399365) (lf 14027399365)) (node (lf 14967038111) (lf 945863679390810120) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10403045515) (lf 3375481) (lf 7453250307880231714852) (lf 10403045515)) (node (lf 3288719377) (lf 8043708253324154880046) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 1157559255659610148) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788145326) (lf 9002956940865608237068) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14161240211) (lf 7379409277394614468624) (lf 9002920928561263624234) (lf 14161240211)) (node (lf 16711622825) (lf 8043708269816829296716) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 1157555959674814538) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393817) (lf 9002920913168100835342) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043618172539877081226) (lf 7822320290746845429784) (lf 9224471024023693590598) (lf 8043618172539877081226)) (node (lf 1564857) (lf 141304022384648) (lf 1564857) (lf 1564857)) (node (lf 122610245001371) (lf 882787994900283400) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881518900173848766) (lf 1126008766681628692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1491112) (lf 8043537107742221467678) (lf 1491112) (lf 1491112)) (node (lf 8043708269824413548682) (lf 141303619682324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810593) (lf 1098993765584617480) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 9002956946363166375958) (lf 3309875) (lf 3309875)))) (node (node (node (lf 86321394720901) (lf 3416479) (lf 7748515306650433257508) (lf 86321394720901)) (node (lf 8855234388183685070992) (lf 8043618184630142189620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505596499) (lf 1157559256062263338) (lf 185823505596499) (lf 185823505596499)) (node (lf 1126035163149394130) (lf 6051225688587089690638) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 47832447000599) (lf 7896044212248988041232) (lf 1107993268392067122) (lf 47832447000599)) (node (lf 1126004373065261226) (lf 9372026966613175435342) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8191327264458147414166) (lf 1157560360137310318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936701104186) (lf 738675003700232212) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 990895282853224602) (lf 7822131141761518780444) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630403) (lf 1157536164304470028) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 1098962979258581000) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 7453178242589612261398) (lf 3547567) (lf 3547567))) (node (node (lf 163831125229611) (lf 8855274911780210950174) (lf 163831125229611) (lf 163831125229611)) (node (lf 13758980293) (lf 1157536164975558678) (lf 13758980293) (lf 13758980293)) (node (lf 16174882985) (lf 765688905285664780) (lf 16174882985) (lf 16174882985)) (node (lf 3342661) (lf 9076536759274302636058) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2080514063) (lf 927848736225869854) (lf 8781596025174830497828) (lf 2080514063)) (node (lf 134702859460773) (lf 9371864823832450269238) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 137449758998578) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 9002749776382260445198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419851410) (lf 9372080975723843518480) (lf 1099009158747635762) (lf 963870386419851410)) (node (lf 12685107373) (lf 9372081028500401651824) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 1098955282677071880) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 1098968476816801812) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076311) (lf 9371729701549977747484) (lf 122606218076311) (lf 122606218076311)) (node (lf 5839118407) (lf 882794047180668942) (lf 5839118407) (lf 5839118407)) (node (lf 16980353181) (lf 909820588183601160) (lf 16980353181) (lf 16980353181)) (node (lf 3162395) (lf 7231889371298733047830) (lf 3162395) (lf 3162395))) (node (node (lf 33538124898317) (lf 8043708250025619996712) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 88521021210650) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 7231862344203410636812) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 1107970178647736346) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1597573) (lf 3424597) (lf 8781532969282489057306) (lf 1597573)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 909815645750247450) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517069) (lf 9076536751577721241612) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863667727) (lf 954875284275494988) (lf 9076870031144286797860) (lf 43433863667727)) (node (lf 134153036538020) (lf 9150548930943806783542) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327135043605) (lf 909834887673495620) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 7453250295785603809294) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252200188107194376) (lf 7379400274593406222360) (lf 8781541999571487998020) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 141296639508488) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 738668406630367240) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619420) (lf 891806189405683732) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627843104918) (lf 8043591149838238384156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661167575234) (lf 1157536164438687758) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087583) (lf 1125993373518610440) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 9002776802378071228438) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1677860873) (lf 3342703) (lf 9002956948562189631514) (lf 1677860873)) (node (lf 16040468655) (lf 8043591159733843034158) (lf 16040468655) (lf 16040468655)) (node (lf 8191291231262545068174) (lf 1157532867380150308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648379043718479918) (lf 9076680866765797359628) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 44531361882121) (lf 8043465042451602014224) (lf 9002893906963499352106) (lf 44531361882121)) (node (lf 3825541145) (lf 8043744288718243676218) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157555959406379078) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 9002893891570336563214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603027) (lf 6862999526919656341528) (lf 9224471022924181962820) (lf 120407060603027)) (node (lf 12819325087) (lf 111061479538696) (lf 12819325087) (lf 12819325087)) (node (lf 104576584816600607743361050) (lf 107756703088648) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 69827243728959) (lf 909834881834975252) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 99517413531813) (lf 9371873816738053865500) (lf 99517413531813) (lf 99517413531813)) (node (lf 181424653697099) (lf 17247387668) (lf 181424653697099) (lf 181424653697099)) (node (lf 778321) (lf 909835981346619400) (lf 778321) (lf 778321)) (node (lf 3309867) (lf 9076680872263355498518) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624500363) (lf 3506553) (lf 9224137738959569895460) (lf 13624500363)) (node (lf 7583703057) (lf 9371909855430677545006) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 93469293297706) (lf 14027432137) (lf 14027432137)) (node (lf 1974511) (lf 882783596853755918) (lf 1974511) (lf 1974511))) (node (node (lf 46732801187861) (lf 6862963493724590800912) (lf 9076743933653255077930) (lf 46732801187861)) (node (lf 67623924949035) (lf 9372062994310682837068) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311441649815) (lf 1126010968322555978) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130777) (lf 9224470993237368012814) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537051025421) (lf 8043744270026546003992) (lf 9224471026222716846154) (lf 33537051025421)) (node (lf 1548465) (lf 1157507577001721868) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 1098960780235292680) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 1126010965704917012) (lf 1056881) (lf 1056881))) (node (node (lf 12416524453) (lf 6862972508620426952734) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1157509776696098838) (lf 44535388921925) (lf 44535388921925)) (node (lf 1712289) (lf 1126030756914511880) (lf 1712289) (lf 1712289)) (node (lf 3408183) (lf 9076897045045469675542) (lf 3408183) (lf 3408183)))) (node (node (node (lf 95118293049477) (lf 3359103) (lf 7453376408669798318116) (lf 95118293049477)) (node (lf 31339638579237) (lf 8043735278220454035508) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410819158163) (lf 141300398063666) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131061) (lf 8781343811501069385742) (lf 8121131061) (lf 8121131061))) (node (node (lf 100615582834835) (lf 7896107262643771342864) (lf 1098987168514752562) (lf 100615582834835)) (node (lf 1548349) (lf 9372081013107238862932) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1157562559563251828) (lf 1777753) (lf 1777753)) (node (lf 140204713140443) (lf 909811792090447892) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34636696870935) (lf 9371657643955939688476) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704884293) (lf 1157559254048997388) (lf 5704884293) (lf 5704884293)) (node (lf 6241755165) (lf 882795691481792520) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 6272631657866327261206) (lf 3375377) (lf 3375377))) (node (node (lf 129205167038635) (lf 8855364983772758523934) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432133) (lf 1098966829831716886) (lf 14027432133) (lf 14027432133)) (node (lf 16644636840) (lf 7231799293808627335180) (lf 16644636840) (lf 16644636840)) (node (lf 3162443) (lf 7453250302382673575962) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 106662426919044) (lf 3318163) (lf 7453376403172240179226) (lf 106662426919044)) (node (lf 11611234445) (lf 7527109346167288709164) (lf 11611234445) (lf 11611234445)) (node (lf 114912858267791) (lf 1071945232335880218) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554573144268) (lf 9002776796880513089548) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 113810124955787) (lf 1144027568137027662) (lf 882798990016790570) (lf 113810124955787)) (node (lf 65424633258007) (lf 9372080996614564446262) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 1071964474259128388) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 9224137726864941989902) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454294) (lf 6641539518842936737816) (lf 7748542345840383574084) (lf 972878685320454294)) (node (lf 1564735) (lf 88520752545800) (lf 1564735) (lf 1564735)) (node (lf 67626206978131) (lf 891790796242665480) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025498824769596) (lf 1098971775351734292) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270367) (lf 9371765730346996776988) (lf 270367) (lf 270367)) (node (lf 12101460469257547055112) (lf 1157559254183215118) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523603999) (lf 115454224252936) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 891795194289471510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 9224443978236673507354) (lf 22541666230281)) (node (lf 16040452267) (lf 8043618181331607306286) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 1157536165915082788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191861423) (lf 9002902897670079692812) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316511015053) (lf 6862891436130552741904) (lf 7748524317148222898218) (lf 97316511015053)) (node (lf 12416639145) (lf 9150566947541339553850) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 1157560357452955718) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310192311) (lf 7748524301755060109326) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194820755) (lf 7379517368183718068248) (lf 9224281872839343685702) (lf 120407194820755)) (node (lf 17114325175) (lf 130852689133576) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 130849265844232) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711701987074490430) (lf 1107993268392067092) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 98967590600869) (lf 9150566931048665137180) (lf 98967590600869) (lf 98967590600869)) (node (lf 129206509478091) (lf 108860308766740) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827033) (lf 1107994367903711240) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 8781541974282720559126) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 945846087204618276) (lf 42333143965709)) (node (lf 16174686383) (lf 9372026949020989390894) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 891806195512819754) (lf 14027399313) (lf 14027399313)) (node (lf 1974449) (lf 1098956382188765198) (lf 1974449) (lf 1974449))) (node (node (lf 1243039680132513813) (lf 7822230214356251344912) (lf 9076897056040585953322) (lf 1243039680132513813)) (node (lf 138001394393259) (lf 9150548944137946316878) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804116164807) (lf 1098993768604794962) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 882787994900283412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 9372080980121890029592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 1157515273583230988) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 765696601867108360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 1099009158747635732) (lf 2105585) (lf 2105585))) (node (node (lf 11879653541) (lf 7822230222052832739358) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 88520752775190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990851) (lf 7305550241306580729868) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 738675004639838234) (lf 3408193) (lf 3408193)))) (node (node (node (lf 6346382602072256233604) (lf 3473791) (lf 9076689887159191650340) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 7896044233139708969014) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605092909203) (lf 141300800766002) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 6272631653468280750094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 8043708236831480463376) (lf 1071967769371164722) (lf 118208171532435)) (node (lf 8389107771) (lf 9372062999808240975958) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 738667307118723080) (lf 5973385241) (lf 5973385241)) (node (lf 140204578857147) (lf 765702099425329172) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 86440483642843358226989070) (lf 8043537106642709839900) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111478853765) (lf 725162012908371982) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353243) (lf 1071946878649925640) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 7453223278585886048278) (lf 3293461) (lf 3293461))) (node (node (lf 1053944578930204810) (lf 9298140884738121613342) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793800333) (lf 1125988427595989014) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925323) (lf 8781325796003048243212) (lf 1925323) (lf 1925323)) (node (lf 3293515) (lf 9224137733462011756570) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 107763146522757) (lf 3473761) (lf 9076689881661633511450) (lf 107763146522757)) (node (lf 11611185293) (lf 8855364991469339918380) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491851) (lf 1107974029354909722) (lf 131406606491851) (lf 131406606491851)) (node (lf 138554572898476) (lf 909804095509250060) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 927828394321764490) (lf 1144046259834699888) (lf 1071950177184923690) (lf 927828394321764490)) (node (lf 12819292311) (lf 8043699252721969889338) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771141) (lf 1157560357318737988) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 945833992576712718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 9224281871739832057924) (lf 50029859676187)) (node (lf 4228309039) (lf 141298250317832) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 1098956382188716040) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980598973) (lf 108856349179924) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319071) (lf 8043618171436002656284) (lf 1319071) (lf 1319071)) (node (lf 13490512069) (lf 141297310679060) (lf 13490512069) (lf 13490512069)) (node (lf 14967070879) (lf 137447141163016) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 1098960780235522070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3211639) (lf 765702099962249252) (lf 10403029131)) (node (lf 16040452239) (lf 9371783754641110941742) (lf 16040452239) (lf 16040452239)) (node (lf 7583965261) (lf 1071946882073083940) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 9002920912068589207564) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 936845490254913676) (lf 9371648630159615164432) (lf 9224263843047671382058) (lf 936845490254913676)) (node (lf 12416622745) (lf 9372080998813587701818) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 945866983227408458) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050661371592886) (lf 9224263827654508593166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043618172539944263826) (lf 7822257240352062128152) (lf 9003083073541012045894) (lf 8043618172539944263826)) (node (lf 516145) (lf 141303619682312) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 738672804676943880) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099734106334) (lf 1071965570347876372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282355881) (lf 9372062967922403770396) (lf 12282355881) (lf 12282355881)) (node (lf 129206375243915) (lf 141301337702420) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810649) (lf 1107996566926999560) (lf 1810649) (lf 1810649)) (node (lf 3195187) (lf 9002920917566147346454) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1207006484530069517) (lf 3342715) (lf 1125990074983792676) (lf 1207006484530069517)) (node (lf 11879653521) (lf 9371765743541136310324) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 1157540564364312618) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846348531) (lf 7305586271203111387150) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 945863679390810162) (lf 47830836387863)) (node (lf 138001528610971) (lf 9150566958536455831630) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976533143) (lf 1157562557281550418) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 1071939182068416532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121508719730843) (lf 6862900449926877265948) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105505) (lf 882794047046451212) (lf 2105505) (lf 2105505)) (node (lf 6241869909) (lf 909811792090447880) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 693636809342795798) (lf 3449251) (lf 3449251))) (node (node (lf 1342104577880981547) (lf 7822257243650597011486) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432139) (lf 891801246972297238) (lf 14027432139) (lf 14027432139)) (node (lf 565285) (lf 9224011624975863758860) (lf 565285) (lf 565285)) (node (lf 3522881) (lf 7748371185964799000602) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7527046286980775231620) (lf 927848736091652124) (lf 9002920925262728740900) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 7896107283534492270646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929206032956583854226) (lf 134151224066098) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320629) (lf 7453223274187839537166) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963857191877664914) (lf 9371927853336512643088) (lf 1071972167417741362) (lf 963857191877664914)) (node (lf 8389107757) (lf 9372063002007264231514) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 909804095508938760) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134042) (lf 909817289648668692) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550765582) (lf 9371720694350722990108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 954873085387358340) (lf 738678859104550926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832803997) (lf 93461844148232) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 9076536757075279380502) (lf 3424537) (lf 3424537))) (node (node (lf 26941055131661) (lf 7379508369780556333096) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1157515274522755098) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 7305604284502109274124) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 945840589646479386) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 188431) (lf 3211631) (lf 9002920919765170602010) (lf 188431)) (node (lf 61026049810447) (lf 9372026947921477763116) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439662223) (lf 765702107411333156) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856700463) (lf 7453367388276404027404) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9346855575561) (lf 6862873421732043227152) (lf 7305793452179133595690) (lf 9346855575561)) (node (lf 3825655861) (lf 8043708259921224646714) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716114) (lf 1157536168196784198) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537855774774) (lf 7305793436785970806798) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270064576834273307) (lf 9371720692151699734552) (lf 9224317900536851087428) (lf 1270064576834273307)) (node (lf 8523341871) (lf 107762944606216) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 84664140333064) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 134148203626516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 141298250317844) (lf 14564270277) (lf 14564270277)) (node (lf 17114587343) (lf 1071964470836232200) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 7453367393773962166294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 7748398213060121411620) (lf 11476787339)) (node (lf 3288702993) (lf 9298086850338686091310) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1107975679092113444) (lf 14027448525) (lf 14027448525)) (node (lf 1144045712696787118) (lf 9003083041655174840332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 115459056910483) (lf 7526983229984559317008) (lf 9076707904856236048426) (lf 115459056910483)) (node (lf 16711622809) (lf 9371873843126332932172) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1098989370558283850) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 9224281842053018107918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 7896107267041817853976) (lf 9224480031222948347974) (lf 1286173)) (node (lf 1564849) (lf 725157614727577612) (lf 1564849) (lf 1564849)) (node (lf 138003676356763) (lf 891795194289242120) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 945866977925742612) (lf 2105473) (lf 2105473))) (node (node (lf 1491118) (lf 6862963501421172195358) (lf 1491118) (lf 1491118)) (node (lf 8634004080183119200394) (lf 135250735710228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1777873) (lf 1108000964973576200) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 9076743922658138800150) (lf 3326259) (lf 3326259)))) (node (node (node (lf 95117487743109) (lf 3441021) (lf 8781532974780047196196) (lf 95117487743109)) (node (lf 168228903354419) (lf 9371783757939645825076) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 1157560355573907498) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 6272586617472006963214) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 8043618164838932889616) (lf 1126007667169984562) (lf 3691241495)) (node (lf 1126004373065261210) (lf 9372062995410194464846) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061571222) (lf 1157562559160598638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306041455445753914) (lf 765696601867108372) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 8117414157133615939724) (lf 8043492070646436053020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 945844441829752844) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1107970178647539720) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 7748326147769501958166) (lf 3383707) (lf 3383707))) (node (node (lf 102816082665643) (lf 9150422816960100646942) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 945844442500841494) (lf 112713566560397) (lf 112713566560397)) (node (lf 16711753897) (lf 891789696731086860) (lf 16711753897) (lf 16711753897)) (node (lf 3211591) (lf 9224110711864247484442) (lf 3211591) (lf 3211591)))) (node (node (node (lf 25840603766799) (lf 981891931754414110) (lf 9002956954059747770404) (lf 25840603766799)) (node (lf 103366442524836) (lf 7896134305132256542774) (lf 103366442524836) (lf 103366442524836)) (node (lf 51132995625029) (lf 141304022384690) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 9076536752677232869390) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13745439023113) (lf 5829873772398985314328) (lf 1108019656671526962) (lf 13745439023113)) (node (lf 12685107357) (lf 9372081032898448162936) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 1125976880843948040) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 1107975676205760532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014032031887) (lf 6715425576528734748700) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 1157532865903755278) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9298154428528259072156) (lf 945849385739436040) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195163) (lf 7305676347593705472022) (lf 3195163) (lf 3195163))) (node (node (lf 11068316686594672508940) (lf 9372026945722454507560) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 43435743043599) (lf 141297579343898) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175161549) (lf 7305649320498383061004) (lf 16175161549) (lf 16175161549)) (node (lf 3277139) (lf 1125984577425653786) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1204363) (lf 3539285) (lf 9002893898167406329882) (lf 1204363)) (node (lf 11611234469) (lf 7379508371979579588652) (lf 11611234469) (lf 11611234469)) (node (lf 114912858300615) (lf 1157536165243994138) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517037) (lf 765688905822715916) (lf 16980517037) (lf 16980517037))) (node (node (lf 113809185431691) (lf 963883583041880142) (lf 9224443983734231646244) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 9298140897932261146678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 1157536168062566468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004367540) (lf 7748398200965493506062) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 101165808427158) (lf 7526974227183351070744) (lf 9002902928456405270596) (lf 101165808427158)) (node (lf 12684992669) (lf 88520215609352) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 765690004797243400) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619388) (lf 909820588183601172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8191210140627843104910) (lf 9371756723147742019612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570228418) (lf 945844441963970574) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376054815) (lf 107756703334408) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 9076563778673043652630) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751602697) (lf 3375473) (lf 9076743924857162055706) (lf 2751602697)) (node (lf 131403519221903) (lf 9150395804158429397038) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 891802896977936420) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740299874350) (lf 9224254819355742208012) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072140) (lf 9371630615761105649680) (lf 9076680883258471776298) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9298122885732774887482) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 1098987171535028294) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421719) (lf 9076680867865308987406) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102814874558603) (lf 7379508360984463310872) (lf 9224480030123436720196) (lf 102814874558603)) (node (lf 17114325179) (lf 141300800765960) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 108856348934152) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663455) (lf 945863679390810132) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 95119098552453) (lf 8043735265026314502172) (lf 95119098552453) (lf 95119098552453)) (node (lf 181425459003467) (lf 107762944606228) (lf 181425459003467) (lf 181425459003467)) (node (lf 761937) (lf 945864778902454280) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 9224254824853300346902) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7453250302387237781643) (lf 3539321) (lf 882795691481907236) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 8855419035764380090414) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 141298653085738) (lf 16174948557) (lf 16174948557)) (node (lf 16175194289) (lf 891790796242714638) (lf 16175194289) (lf 16175194289))) (node (node (lf 1243022086335823893) (lf 9371720687753653223440) (lf 9224317886243199926314) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 9372081008709192351820) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415255) (lf 1157562556744679498) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130745) (lf 738672804676943892) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129237069837) (lf 9371909843336049639448) (lf 9224471030620763357266) (lf 51129237069837)) (node (lf 1548449) (lf 725164211797442572) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 1107967979624251400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 1071972167417741332) (lf 2105599) (lf 2105599))) (node (node (lf 1384613) (lf 7600842271570151194654) (lf 1384613) (lf 1384613)) (node (lf 51132458688581) (lf 738678859641421846) (lf 51132458688581) (lf 51132458688581)) (node (lf 9445732885817342951584) (lf 1108019656671526920) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424567) (lf 9224470997635414523926) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112710479093893) (lf 3383707) (lf 7748524313849688014884) (lf 112710479093893)) (node (lf 31339638579221) (lf 9150539922645040398388) (lf 31339638579221) (lf 31339638579221)) (node (lf 133604958691475) (lf 108862456250418) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528305913909) (lf 9002704740385986658318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 8043681215233716191248) (lf 1107994367903711282) (lf 118208171548823)) (node (lf 4094124085) (lf 9298140915524447191126) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 1157562559697469558) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229403) (lf 1071941381091704852) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52228882915351) (lf 6862945485923151052828) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857270853) (lf 1125988426924900364) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369885) (lf 891802890870751240) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 738672805616582678) (lf 3490065) (lf 3490065))) (node (node (lf 129205167055019) (lf 9371873817837565493278) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 1157559254720086038) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355549610152) (lf 7305586270103599759372) (lf 136355549610152) (lf 136355549610152)) (node (lf 3195211) (lf 7748398207562563272730) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 11074117765) (lf 3375457) (lf 7748524308352129875994) (lf 11074117765)) (node (lf 11879686309) (lf 8043618180232095678508) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 1157555956453589018) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554573144236) (lf 9076563773175485513740) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 113811198697611) (lf 981901280086278228) (lf 891806189405749290) (lf 113811198697611)) (node (lf 11437512784544570728470) (lf 8043681238323460374586) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510330785989) (lf 1157555959272161348) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 882783596854001678) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118759605141657) (lf 6862900447727854010392) (lf 8781560013969997512772) (lf 118759605141657)) (node (lf 4228341815) (lf 88521021014024) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978123) (lf 909805195020582920) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599029) (lf 1107978974740693012) (lf 16980599029) (lf 16980599029))) (node (node (lf 270365) (lf 7527109337371195686940) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 1125988427059118094) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070935) (lf 130849266089992) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 909809593067388950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 9076897047244492931098) (lf 40133852274697)) (node (lf 131403384971407) (lf 8855274920576303972398) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 945846092506480676) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 9076689873965052117004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936836693155233932) (lf 7379400270195359711248) (lf 8781541985277836836906) (lf 936836693155233932)) (node (lf 12416639129) (lf 9298140900131284402234) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 1126008769299300422) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371822294) (lf 8781541969884674048014) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120409073868947) (lf 7896026202248525037592) (lf 9002956972751445442630) (lf 120409073868947)) (node (lf 12819226783) (lf 134148203487240) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 134148203380744) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578889967) (lf 1126007667169984532) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 94569275629700) (lf 9298140883638609985564) (lf 94569275629700) (lf 94569275629700)) (node (lf 113813212455051) (lf 141300532297748) (lf 113813212455051) (lf 113813212455051)) (node (lf 1827025) (lf 1126008766681628680) (lf 1827025) (lf 1827025)) (node (lf 3457327) (lf 9002902903167637831702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42334217707533) (lf 3244411) (lf 1071946878650040356) (lf 42334217707533)) (node (lf 11879686313) (lf 9372062977818008420398) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1157533967294447658) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 1125977980355641358) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 8043591143241168617488) (lf 9224471008630530801706) (lf 1237015)) (node (lf 138001394393243) (lf 9298122896727891165262) (lf 138001394393243) (lf 138001394393243)) (node (lf 118211661586583) (lf 1157559258746617938) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 891795194289242132) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 6198817663272125448220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 765700456734605324) (lf 2105529) (lf 2105529)) (node (lf 9224362949183415074970) (lf 84665750994952) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 1126034055449444372) (lf 3219847) (lf 3219847))) (node (node (lf 12416524453) (lf 8043591150937750011934) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094493458444) (lf 141297310908438) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16242262210) (lf 7453124193896525578252) (lf 16242262210) (lf 16242262210)) (node (lf 3440961) (lf 7231862351899992031258) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7526974222789667537028) (lf 3539327) (lf 9224263839749136498724) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 8043618185729653817398) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361344659) (lf 115459526115378) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852433461) (lf 738668407570071566) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 9371873810140984098832) (lf 1098989367538040882) (lf 118209782145171)) (node (lf 4094074909) (lf 9372081014206750490710) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 765688905285599240) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791643) (lf 90163309215764) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664234464075638292494) (lf 6862963500321660567580) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747289221) (lf 1157507577135939598) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 1098968476816801800) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7748371183765775745046) (lf 3326229) (lf 3326229))) (node (node (lf 1053944579064422538) (lf 9371927861033094037534) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13758931085) (lf 738675003700289562) (lf 13758931085) (lf 13758931085)) (node (lf 1925291) (lf 9002686724887965515788) (lf 1925291) (lf 1925291)) (node (lf 3342667) (lf 882790193923768346) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 122889) (lf 3490145) (lf 9224263834251578359834) (lf 122889)) (node (lf 12684992653) (lf 9371873825534146887724) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 1157560354500165658) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 945832893065084940) (lf 1957999) (lf 1957999))) (node (node (lf 927837190414786698) (lf 1144052856904466556) (lf 1098971775351799850) (lf 927837190414786698)) (node (lf 16577454263) (lf 9298077849736501100602) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 1126007669787672644) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923154006) (lf 1071934784022134798) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 8781596042767016542276) (lf 50031738724379)) (node (lf 4228309023) (lf 93469293232136) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 1107963581577674760) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549853) (lf 111055640870932) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 88521021014036) (lf 14027399367) (lf 14027399367)) (node (lf 14967038159) (lf 891820483057057800) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 1107967979624480790) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 7231889378995314442276) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 9371864819434403758126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 1157555957124677668) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 9224281840953506480140) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10403111059) (lf 6346391609265000529936) (lf 7748542331546732412970) (lf 10403111059)) (node (lf 16711622837) (lf 9372026963314640552008) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 1157540566511796298) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050111280234678) (lf 7748542316153569624078) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618172539944263818) (lf 8043618169236979400728) (lf 9224444002425929318470) (lf 8043618172539944263818)) (node (lf 96718788214909369626001440) (lf 135250735710216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066907) (lf 765694402843820040) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 1098987168514752532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12215238824) (lf 9372080982320913285148) (lf 12215238824) (lf 12215238824)) (node (lf 129207314800843) (lf 141303216979988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810641) (lf 1126010965704917000) (lf 1810641) (lf 1810641)) (node (lf 3227955) (lf 9076707893861119770646) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112710479093899) (lf 3375485) (lf 7305793448880598712356) (lf 112710479093899)) (node (lf 16174686377) (lf 7822257255745224917044) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 1157555957527330858) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 7453160223793056235534) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 7527109330774125920272) (lf 1071964470836232242) (lf 3691192343)) (node (lf 138001260044443) (lf 9298140911126400680014) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804116066455) (lf 1099009161767583854) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243499579) (lf 1098960780235292692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 846764701413228684) (lf 7379409283991684235292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 891801246301208588) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 945840589646282760) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 7231817313704694988822) (lf 3482023) (lf 3482023))) (node (node (lf 163830319906859) (lf 7896044219945569435678) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082829) (lf 1157533965952270358) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081609) (lf 675616911396077580) (lf 16712081609) (lf 16712081609)) (node (lf 3547567) (lf 8781388854094412939290) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7527046286980976582788) (lf 981891931620196380) (lf 9076707901557701165092) (lf 7527046286980976582788)) (node (lf 93091568025198314593222676) (lf 9371846809433940754486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206034056095482002) (lf 141303619682354) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 7748371179367729233934) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 9372026932528314974224) (lf 1098993765584617522) (lf 963870386017198226)) (node (lf 8389107741) (lf 9372081016405773746266) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 945832893064773640) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134010) (lf 945846087204503572) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 87421577519247) (lf 6862972507520915324956) (lf 87421577519247) (lf 87421577519247)) (node (lf 954875284410613892) (lf 765700456868823054) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16980353229) (lf 882798990016725000) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 9224110709665224228886) (lf 3490073) (lf 3490073))) (node (node (lf 33538124898341) (lf 9371765736944066543656) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806795) (lf 765700457674129434) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 9002704739286475030540) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 1071941381091901466) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 581647) (lf 3260783) (lf 9076707896060143026202) (lf 581647)) (node (lf 11142328850567662002190) (lf 9372080991117006307372) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532684431) (lf 1157518573728776228) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 7748515293456293724172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854093) (lf 7379382255796850196496) (lf 7453367404769078444074) (lf 26939175854093)) (node (lf 8120639543) (lf 9298086856935755857978) (lf 8120639543) (lf 8120639543)) (node (lf 1098997070630109380) (lf 945864784204152902) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672243) (lf 7453367389375915655182) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064576834289691) (lf 6862972505321892069400) (lf 9003083072441500418116) (lf 1270064576834289691)) (node (lf 8523341855) (lf 141300398063624) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 90162369560584) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 135247849472020) (lf 2089087) (lf 2089087))) (node (node (lf 3020234789) (lf 8043699236229295472668) (lf 3020234789) (lf 3020234789)) (node (lf 972891882211819716) (lf 93469293232148) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14966972575) (lf 1098986069003108360) (lf 14966972575) (lf 14966972575)) (node (lf 3195179) (lf 7748515298953851863062) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 8781415881189735350308) (lf 13624270987)) (node (lf 7583703085) (lf 9371873826633658515502) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 1157560355171254308) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 738668406630416398) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 8043492064049366286352) (lf 9224281857446180896810) (lf 29139004497941)) (node (lf 1531963) (lf 9371900864724097204300) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 1157559258209747018) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259286072) (lf 9002956941965119864846) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 15944730714125) (lf 8043681219631762702360) (lf 8781596046065551425610) (lf 15944730714125)) (node (lf 1564833) (lf 88520081440780) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 909809593067159560) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 1071967769371164692) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 141303753916436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105561) (lf 1126015363751493640) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 9224317875248083648534) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112709673787525) (lf 3473789) (lf 9002893903664964468772) (lf 112709673787525)) (node (lf 168229171789875) (lf 9371864822732938641460) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605092925651) (lf 1125993376136511530) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389599349) (lf 7231817309306648477710) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 9297996761853464100880) (lf 909835981346619442) (lf 5838725143)) (node (lf 9224227824150619963546) (lf 9372081009808703979598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076770979996205891734) (lf 1108019659557224564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122097210) (lf 84665750994964) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224588) (lf 8855148809891132719132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 1157540562351046668) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 1125984577425457160) (lf 8389369941) (lf 8389369941)) (node (lf 3424519) (lf 9002704744784033169430) (lf 3424519) (lf 3424519))) (node (node (lf 96218878664843) (lf 9297996769550045495326) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832738507) (lf 1157540563022135318) (lf 14832738507) (lf 14832738507)) (node (lf 16644964552) (lf 909804095509004300) (lf 16644964552) (lf 16644964552)) (node (lf 3260743) (lf 765696602404110362) (lf 3260743) (lf 3260743)))) (node (node (node (lf 43432789811215) (lf 963877534855512118) (lf 9076743930354720194596) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 9150512902146787754038) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 891820483057057825) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 9224110705267177717774) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 48929945329673) (lf 6346382606463792283672) (lf 1126034055449444402) (lf 48929945329673)) (node (lf 16980091067) (lf 88521021857818) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 78066667864072) (lf 16711885013) (lf 16711885013)) (node (lf 9372076526007534436538) (lf 1125990074983677972) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218076303) (lf 6862999529118679597084) (lf 122606218076303) (lf 122606218076303)) (node (lf 118211393167559) (lf 891801246435426318) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 1071950177184858120) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 7453250300183650320406) (lf 3244315) (lf 3244315))) (node (node (lf 11068316686594672459788) (lf 9372080988917983051816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61029271330891) (lf 882794047985975322) (lf 61029271330891) (lf 61029271330891)) (node (lf 16175161517) (lf 7748371178268217606156) (lf 16175161517) (lf 16175161517)) (node (lf 3293523) (lf 7305793443383040573466) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p38266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ce2908cb694ab091421d8642931b0bc4386493184861d343a485a70c1a183c3a385b906aa0d2452a8931131a01ac0af49318e8e1d2c5458749151a1cf42df8355069e27dc154893094ab1d1c3a58a8b0e922a342df85b90cba19848cb49f785ee159c360870d11ab20f4440c85b10b10a9e8b884a2848723543a3888113ee1d2c54582a70e7a16fc1aa834f04861b042798931821e24c246ac7490e8e1d2c545865f1519090e3a3874d1512090c3a485a70c1a183c39e85c306aa0d4c41f87551056190c21d88d500c602d23ecc80d0fb122063a687490b4e183c3a3874b15162a34440834f06920d0450585cf0cb2476452a866314f631dc5394a7b8b4e1d343a4860f041a45da505c6530b9d1de63ad87788b4f0d242d3834f0e9617243a4916f2469169e3a3874b15161d24546865f14f606743a3874d15121d24546873d00920854505823f05ea07fc3d487ab0ea61d5c414885f0e1a169c3214a7b96ca17b42e487470e961d345448749151a1cf42e185b906aa0d240af898d0ace0bdc38688590ea620a45c6868322b2483430a8a7b034a10d44fb82430c852e361a4834f05012d962e487470e962a2c3a48a8d0b720d541a48a550d0a198c91b8bbb16ca057c5c6898d247204fc6095243834a1782920c74d0bbd29ce16d8a72a47f045c91ec6d5183531de6728c5b058a31da91bc0490e8e1d2c545874d15121d24546873d0b7e16e491a819d042a282c30a823f05ea07fc1f787ab09461d5c540885f0cc2157c38652358e8e1d2c5458749151a0d3c1a4828714aa198c919cc3b24662eea8dbd1b710792e363a383490b720d540af898d16ca2eec09f8b8d182545de3a388810b720d541a78349246a48dc020800d1776057c8bb898ca46b2d943a3923b246a263291dc5b906aa0d240af5235a46a48e63a385bf06aa0d3c1a480b70502042c5dd8a55017e24c291ad235182548de6098b650e8e16e41a4835502ba263491ac13f17752e363a388810b720d541a783491776057c4c68b8d001a45de8bb8c3b050e2954919c26d18ed45de3a385bf06aa0d3c8bb8a81021e03044984b8d96ca00ec5c687470b860d541a98b350166027446a523199660fec66e522f858a45fa916c03b027548ae3a687490bd21832914c1770265489e22d81db244b1e843fd5223899e486a910c0bb243f00ec006521d8a3611624b9c74d0e9217bc3064315862a0a7419b496f92de0bb4174897292df25bc17a899aa4370d6c1c35211888a48428fcc5b10e8e47e2093c3410b62061a091c1270246003290cc19702b5200e2d488030911485e1818197024a056a35fc3370d7e1f3a90ac19705fa0c841ab52138ca2173a908c369073d04de27e849c826b04dc0038134a3fb0d6421f8591241647f42e383ab09fa0dda907c655053548361b4857107e5482e2b4856b06ed2e765ce8b9b06ad48262fa8636a40f1f3419b51fd887e47f42e3520588e211cc32c854ca4070d641ba520186b20dda8ffc64f0d6147f61c98424a3f70d6c00651f9884a10ac2f98636a3ef00d403651f5858a098240dc75b10351afe35f88178eaa20fa401c8110fe7216c40147ad8eb2205c2d443d18ac607fc1e887ad10321fca8f9c7ab105e217a432c86710c947c61d58548a3df420428e90788f7f216c3df51ed88b247ae08f88378ff61dfe41b877ea3d330946118356a3cf0b1c84651e58bd6184a8f1c5eb0c212d361278301034a2d2e5a68b4b06ad47861278301034a0862620cc4118860d5a8efc199021a16fc1ab47c190821f028eec6550b9d476e2fc85cea3b30694180827e820f066408351d78bd6173a8eacc47188a0d5a8e9c7310c6d474619082d8a39f20843d151cd87860e925d0cb9f17420d5a8afc3a522be0762086c1990219472e1ac85cea3930e9c8e3c7e90ff547163c191c3901a214a8e0c5fb0b9d46fe2fa85cea37b0d742fd83c08e9f1f743a791bb8fce0e92396c5f10b9d0e061ad83808b131cfc2c4872ca3731cfc39651b790b61e228dac337105a20bc3e851b390b620a28d8c7fb109f20dc42751af806e0814036480990ce20228d6d15f074d46ae2dc85b106aa0d04096854b017206128d4c03322f5469e0b0811e8ea31d443d351a58752468e8af81daa343133c07d519f8e9a1d1c31a47e9906e1fa28ced1991926466e2ea8c3aa333174c2e88c24a32f1274540519583ba183a8c0c74d0e9246028c9c35d00220f741bb51858e9a1d241ee860c8f3b1e5c3ce48498e9a1d248c2477b827e0474066877b0ed721243b55191827e04728c7c47904c646228c6c4af22fd462e33186612313097c8c3d17d08b11ffe40687fe8ffb20843fe5185840e183a8c1c3950bbd46061ed860ca2ff116c130917d8ffe20343dd517b802200328bcc0c3177545de2df85b90026128a8bac13f019932fe2e98cbea2e71ecc3cbc8490f2d45c63a58749069e0d248b7c27d0d0945b6137825e8ec321243b0516b90421ee28b4c033012d459e61685d5190d2b763498adca2cb1e948b1c3fb22c345741d4515f8f4a457640687eca2b71d2c3a384cd0d5d45663a6874b0bbd455e2df8355069e02e4267810f01ed291e3a68747148e292c30c83a8a2ab00cc0065153909a1f723d0c8370f4145466078cbb0a3a332a8a7cad90c362b4a8a6c5cb0b92452e2678476a2931d343a3822d0c6d) (ReplayFast.packedGroup 6 0x5d44f880e7021902863a3874d0e962be414584e915d6168c3b9812312920a8c3e687910e922bec17b818f02421cf45a280e701d227c41218317066e05d40508b0485171d1c3a6874b15f20a8c3a48afb0cc64522091c2a3031e13cc05f810082431d243a3874d15f61d2c57c804924de25240c884f3055249dc53487c3130e1f0c14587470e9a04844f8926f1292064444a85b906aa0d240ad8111006a048c93f800d1566215c09283110eba2bcc3c7858502e149fe3a487470e9a2bec3a58af924ee29a433182f10516225439e803502460034559812515e6156436a87088f871d243a3874d15f61d2c57c927714d2198c145812113e249bc4a482a909e6012444a873d069e0d0406780d501a62bac121829b0d1a1aac35e883d0ea61e2494089b324fe00d400680bb0d0a1f0a940c1910ace02fc931527f8b720d541a4815aa47b045491e479b905e1e6a93ec0ef243549e6266829aa4ef0d3c1a48abd04f947fe3a5874723fd499e3a587490926194c3415253816e48ce01a800c8eeb21043ba428b8e8e1d349378949069e0d240078011051645e613e91b285171d243a3874d15f61d2c57c85bf0b720d3c1a49276824331e43a687470e922bec44a874b15f20d3c1a483410516048414d80eb001a003c008827d14d2198c8d9923282430a2c63c87470e9a49bc4a488950b620d541a7834906820a640c48121001a46a4007827d22f2195c8ad9242a36f499c65451798e961d242df85b90f86126c34541218e8e1d341a085b106aa0a2c14c818502221a343a58af924de252415484f3032201243a48afb0e7a048405d89b30f86159c17b865d029a46dc35e428b8e8e1d3493789490e960a2c358864f0cae1f0e3a487470e9a2bec3a58af90b7e16e41a78349050212748bc428b848631e43a3874b0e9a2be49378949055213cc0c880490e922bec44a85b906aa0d3c1a487c3001a003c008827d14d2198c92980cf0516056c4c3c9b30ace02fc93188eb02010a2e06787490e8e1d3457d834918f222543e1800d069e003c13e8a6905e2261c3a58af924de252415484f303221cf42e1835506a605dc05988f724f204045d28b6b16161dd414580a10eaa1f3e3e78336a4f31d343a38c79112a1f0c0068349069e003c13e8a6924de25243a480bf136601940338614a4a746cc5f38b3501fa2eea3e1c7470e961d3457c85bf0b620d541a087c30d262bac07684dd0176061263cc3550066494a3e1c7470e9a49bc4a485bf0b621f0c05b80bb17d6137493c47c38b620d541a087c3030904862dc8355069204840ad498798f21d343a3834f0692003c13e8c3f177e09b453447c3819e1d1c3a5874d15f249bc4a482a909e61d2457d873d0b720d541a48341130e056c32e89b30d7a159c17b883b107a1d743a987c310b20a3c384830f0d9e49ee16e8ab2971b1d4c5c649878e921d1c3a68afb0e962be42df85b906aa0d3c1a480b9016e0a0424e815b14d22b844c38663177549e606d8aeaa4ef128c143917995c245e453452758bde2122904c74d0e8e4822939c5e90c6947e63a687470b8647e431d52718cba198c1408a68a4df16fc1aa834f021d48ae2dc8355069248aa936c355069e16fc085526b908a49a640c8776a4cf2cd41c58c92a4cb00fc006526385ee053a4c6c663131949863a6874b0e921a0c2e4860ea4bf1d343a4860ea4bb203c433c8670f1d496e34e92598f6a20d64268834a4af1d2c3a487470c9e1abc3588685094a0a24131925588ae45f412e5253806a049a928c51b245d493e05a88f6a49b252c3498946a497136c35752498e961d243a38afd0d262bba923c5a90d82205c4095245855227da2f3c74d0e96179a921c74d0e96170c2df9239873e177a91bc34f06920d0414d81b5016e0b740f751798cc645e291ac34f069209f28d9c74b0e9216fc2dc86850d16194c24d47a9847e0bd40ff864323661ea2915c03502b5465e19b87cf0eaa20fc36051498e7a2e3641e86c0958b17d48a44ac38b860d541a980b495831d343a585e0957b1d343a58a99838e1782030ca9900c21d243a686150e96490c51b4a9980c2465c51b8a5f838e06c251bc7490e9a2e3430a49a18e9a1d2c3a486850b921832475c78910b61dca030c74b0e8e2b143a48ac700c2198c91a8a5e80c31d243a68615041a01243a38ac30e7a170c2d883530682183491585eb0bda2a644d0806111d6064c122843b0c8620c43ac8767014e01e411b8429146e020455e4a998e8e1d24563873d0b7216c41a48341031e159c17b870d10c21d643c6814d02220b7c2a68a99022e2b023abc757105948d63a4874d0c2a08541a783490cba0a1a8cbc7490e9a18543a58747158a2b1c39e85bf06aa0d3c1a4919700ca268408792351282297c27982a913ee19740078286a46b1d2c3a38ac505461d2456386630e7a16fc1aa834f232e01944d0810f13ee13cc4a051978e961d1c5628749158e1cf42df85b906aa0d3c1a48b8d0356297c087815f0cc60a8c4a089a122ef13cc4fb4b8d86a60d244b9821896cb1d2c3a386b08fc320bc3f04987818603044c34a8b87124562544c00f00192a063a58749069e0d243458377002609f253dc1a5050d29de021800c9263016400645a78d82197425142438b4e1d1c3a58a8b0e9a1d242df85b90c1a090c49884eb09de2a0453b83690935)) (q (ReplayFast.packedGroup 6 0x22d44b7843b048a1d5442c87531052190a3aac7490e8e26dc39e85b90b621c3438385590d9e15344d84679a36a190a2f3c5c30b62148c02281df241210a42924581822e044c4f7452586b61d343a585e107060e542e185b907e628dc0d291b28a470d4c1a484b7957a086219ac747066a25ea1e5c2c903b10cd63a4874714a2292c91f8a3485171d343a5874900820a2c4d0861523c21782153c2a7116a014446342a7809a013c4ba428b8086170c000874d0e960a2c90685de81cf00bc073428b8b72170c1f9812186b60e541ba409f8e9a1d1c2dc83550692048404f815f136502862f586fa813f04843a3874d0b860d541a9834f06920d0404f80cf016a477c47b8949014201840268b0501fa2d020b2c97323c102863a3874b0e9a2be41a9834106920d3c04f80cf23be25242e18355024202d447b80a10e922bec0b2828b0cc2198c5708a69241a2adc2f3802f160a012c53d8a1c85171d1c3a5874d15f20d4c1a08349069e027c06791df12920aa4279874915f61cf44fb41658b86048405085b907e61d1c3a5874d15f20d4c1a08349069e027c06791df12920aa42798355016a23dc3a48afb05ee159c0c7873d0b7e16c432e92670e1a21643a98811107a1af434684dd15d612cc25b8b5f165602942d440e7831e0414475814a814302843a6874702ca2bcc2a2809f019e22541a9834f06920d048ef894901ce46ac4f880d301aa090c575829b0d5603a62f685ce81cf1d343a380e701d22b82073c7470e961d3457c835306820d241a7809f019e477c4a482a909e61d2457d873d0cc22e3407340e98e8e1d340508043112a00343a3874d06a60d041a4834f013e033c8ef89490b860d5409080b511ee02840b28af30a820a2c55b85e7005e2c14025804d143a01840d380e9162a175458f428b8b7e16e41b6849a82cb1d343a381650afe2bac04f80cf0b7e16c42c08adb06820d542c289f10312104c26d84510e922bec2b380a102220e842d28079011223dc0488a4d04760a2c3ae880b0a4a1b3c2708657112a142405d8475008604f409c85b906920b6c2fd81eb077e081c1ed82a68517027c06787490e8e1d3457d82f70ace063c1a9834f06920d043b287870152052c07e91df129105963a487470e9a2bec0b28ab30daa0cd20b2c28b014204441a4834105b617ec1e5809f019e04843a687470b7e0d541a7810b168205944a443cb813e033c3a68747112a16fc1aa834f0692042c4a480bf018229a457082810cf2173a19ac0a102220e843a487470e9a2bec17b85670e962be439e834f0692148c405875d10ae49c4384428b8a12027c06787490e8e1d342df85b106aa0d3c1a085f70dea195432c829b09ba090c57580db0ea9028604f80cf0e9a1d243a385b106aa0d3c1a0818513e20284579811511aa252406982430516306c2fb920f0de90a2e3a487470e9a2bec1a483410d9e1b5493d41658e8e1d2c3a68af9055213cc3a48afb05ee159c0c781210e7a170c1aa835302961e243a98773102204142d480a5249d028604f80cf0e8e1d342df8355069e1d5405087470e9a0d042d8809f019e0d540c289f10e9216fc2dc80d501a62bac121828b02ca2b8422e854b09ba17dc35586f685171d1c3a680a1066a0a2c570816581822e62050c7470e9a0d042d8809f019e0d540c289f1112a0d240b3811315660f2c3e18ae111aa252406081650d9e0b7c02280a10019235604f80cf24d91f0e3a3874d068216c404f80cf06aa06144f8811315660cd42df834f05161d56085894885171d1c3a683410b62027c0678355030a27c444a85bf01aa034c575824308ba0a2c26e443391aa1af21e5c7470e9a0d042d8809f019e0d540c289f102262acc1a482dd0a7e02f20b2c7490e8e1d3457d82f70ace063c090874b15f21cf42e1835506a61984275870910b2217443087530eaa1d6440888050f1a16a42449263079601841d58adb0866493a050c7470e9a0d042d8809f019e0d540c289f102ca1f0c4c380a115c1261e3a3874d068216c40678355030a27c43a587490b7e16e41a783490216252406a8aeb08ba152c26e849d0caa45ba3e1c09f019e1d343a385bf0b720d541a780130216252406a8aeb01422b843c7c45d093502863a3874b0e9a2be41aa834f013e033c2df810b12920aa42e18353024202d447b874915f60bdc0c7873d01ce02843a98b4116161f34051833681d31d343a3836b06de2adc57080a101d1169e1a4835304320f463a687490c290cd61a483410bf617dc16f428b8d56173a04fc09f0ea621643a487470e9a2bec17b85670e962be439e834f069226343868a690cba0a02086c045001903a63a3874d0b860d4c1aa8121016a23dc2df834f021e2c2c017894881cf1d1c3a688590e922bec17b85670e962be439e86610e1902863a687470b7e0d541a780c1021e252204fc7490e8e1d3457d82f7031e04843a58af90e7a170c2df85b906aa0d4c3b9883d013e29a4937894909e60aa40818101018202d457088f7005a00bc4fe8ab7014206740d28a1d0096169c11e836106d2018421b83d081431cf41a78349050e1974360409f8f9a1e443b987490e8e1d3457d82f7031e04843a58af90e7a170c1aa83530546048c4a4828b0b4613a4575926d01ce03a44f88243062e0cdc0ba8079016223dc050874d0e8e16fc1a78335013e) (q (ReplayFast.packedGroup 6 0x304572849b0172133c0068c7901e9015e3a487470e962bf41aa834f0b7e043c4a684f30552197439e86c1108a20643bb81910216033c0819159107e2104409883d10b61fc444b85c30b720d4c1a4836124ce052c02b8369158e08fc0af80b5136e23ec091802d14d627fc0b283d0847f027c21a87490e8e225c39e83550b7216c41a4804924a6056c4db85650b520f341d0854915ee144c28b8c0a80af1d243a3889722b2052c39e865d06aa0d3c2df810f129a1d2c57e810b019e1fd42dc834915ca0ddc06089b702b6057c02b80b7053d052e1b5836d1501042e8ac87490e8e1d2c57e865d06aa0d3c2df810f129a0aa439e84f30d8220fc420882b02960e54560810b06fe2b7c04f843123661d243a3873d069e0d2413e81a5143e08fc321410b8e8e1d241aa834f0b7e043c4a6874b0215052e8ac87490e8e0d541a785bf021e25342e1839f24ce052a1dac74b0e8e1aba0a5c5bf0b62136c3a587470217018432786ae80c31d243a3834f06820a6c030408d8ca645c2030c3b51519011e030808d008e0d6c3a68749021602dc0a5861485eb133c07a414b82960a7e3a58749069e0d24006836f002609f4345410b80c20f440858243069e0d040a5829b0c9e1d2c3a4868306d24902085c0610216499c3a4874d0c2a052e2e185b907e617b492f410b851247fc1aa834f0b7e042c1a485b902be018432e874b0e8e16c426e829f029626d44d486930a49052e14491ff0b7e16c426e865d00c20d242dc835502be0d3c085829f076a0644046811106b61d343a587490e8e1cf417a814b01822b8c24d87090c290ed63a487472492149457742f58e7a1e5214fc74b0e921d1c39e891d1216252c4a689470f0e0bd42b3829f09d210cc3864061811a011c32e835b0e961d243a3873d0b7e16e42d8835506a60d3c1a483b50432057c0d5800d016e02ec3ae810b1016242c4a5894d0ace0bdc38688590ea620f4030824323fe0a7c26e89470f0e13a435e40618e8e0d541a7835b008e02341a48353076a08642df81ab001a02dc08585b902be1d74405890b031e1d244a6856705ee044432e873d0e1a21843ac878d029a170c1a0829b0c9e173c05a8603114e0134030475d811a011c1ad834906a60ed410c81ab001a02ec05b874b0e920d3c1a08bcf17be22542df85b1051247fc26e81bb23c226843ae91b290170d241a983b504320d6c023808d0356003405b80bb101616e41aa815f0cba1d2c3a487470e7a16fc2d880fd116a090c8ff80db09ba2bbc5768795135122d63a58749069e0d0414d864f0d0611e459592571635202e3a58749069e0d045d28b95176a202c44ac2430536193c92b84790d05202e144828d23fe2efa3fac191055213cc080926b0d81052e2b382f70e1a052c3e6c8610f8720643c64795855245da3c4c64f0b9d0ed60468047040e0ed23c3c74b0e8e49323aec35b0e961d24345870986d20e120d5c1ab002646ca292c0db17d50ed61a4835b0e961d242df85b1069e28dc30185cf0ca6193c13e868b23660da41b78385001a02dc26e408d86920d0404683b505b9101644087cc876b02341ad83490682194416c876503ca173a046c5b906920d540ae80470e8e02342d385250e1217240f681ef0eba10142c08207076916062c089b1133a04644b2440586b6170c2dc85b106aa0d040c28127012210141c3838307e603b41b5800c876b1d343a58bf50bbe0e541da45818b02278408a8ab08ebb1d343a4860c8e13023437cc5ef09dd169e3a487470ca217e437b4525811a16e42d8854d0bf6152c28ac65309df0d6c2e743b58baa3002058c5d5169502362dc804706b61d2c3a485b1011a13bc2a6854b0ca60ed4342868308ca00340d580b107a113be3a487470ca217ac37b43b586920d4c10c85a701630ec492f408d811a1d243a386510df102362dc834906aa05743a385c306a602340438ab1076a02c409388e113c204545a48b73013a2c421dac747010e2ac42dc834906aa057404680470b7e16c41a78341076a306c2028c070a36302c145810b030a2f1449c89e101a603541219279155110161ad84130bda0f021dac0790e8e1d2455a82f70ace2ac432e8379013e1cf42d88355068204544f0818505160ed466a87090a3a145442b8cc70eba104c3fa8aa1086210121dac51f16be04fc5da428b86b602e4329914a810f0ed404382c70592311a046c7490e8e26dc4d8899d0daa0ed4043cc61058631f2023c65d0b720d541a4828b02ba011c01f80870a4a0d2401e834105b200fc3aa875b00f21d243a3808d011e0cd427789b712ca26c44ce86d50ee7046460d475b8e921d1c05047558e921d1c2dc85b10a9a15242f586590ded13be1a4834105b21d243a38755014213ba3aac18f0e921d1c39e8ab5156227842b382f70e1a161418d811510c605cc2f3c75b0f2913be3a38581076b2fe460d82c517f9021e023803f007a16e41a483550516057432e835b0e9a1d2c3a487470b8616c41a0925f0b921a0c30a85eb07e648342a682df24ce0e0c043808d011e0cd43aa83b509de2d6c5a88b4916be074c28e8ab089df1d2c3a487470e7a16fc1aa834f021e012c47c88fb11d2229c2779244876b1d243a38a1f1386286c91e8a10808f0a2c3a687490bce011c1e883b50c1d011e02387658e9a1d242f7860e8eab027c3a487470e7a) (ReplayFast.packedGroup 6 0x1a4653e86911599235665084b317ad231e25784b917bd22d666884b117d5229e37091b108b5225e05b817701f5225605b817702751e9e3d386e10f92215242cccc3193a1d1c2df85b110322f6c27084b9148920fe3a48747147e28f436986d1234920ae3908626903b2b4430d8aca903305dc04d480b83e2183a3fac84d10391f8e57386d315d11e563a4824314de1b44538478d8dae1b5402b47878ee62b643698ad68ee71d243a38a9d15421b4454f475394061864500412786a601e41a08237074216e42d8834905be15343a9812714562a7410e875c824f0e842dc85b10a9a0d5403c812708021d744ec808514591d4e1d085b90b6215341aa8079024e1d243a3875b043a10043a98a3f147a28ec36987728eef1b4436b8a968ee3283c3698a188ed346b40ec47678c3e187404f475d981e148466e475b981e0b2466e4759813e187452547538e9a1d1c4f389e50c36271a384c30702bd1af63128667874a457441146438b261cea320c4450ad6171a2afc7450c8113a634085730e39057e0cb815e88cf0bdc385446190ce1dc2229c65523ad10ce27b8597087e171a202c5e90c790c560c6842f010a0a7e2d4925d02e908fe18a8405026d05760c9804d0aca053a0adc18f05e6012c0a741378e82157c336870c815309bc1398f1480c300e41dd40578152015c1a783490e8e1d242df80610b72128c572874b15fa114c3a3874906aa0d3c2df810f129a015c03085b909462b9409b889706922cd45dd80c101fa26dc5f3925302b504de030800f053d02a63a48747247602a44db41258caa1bda054c06100ae1d243a385bf0b720d3c1a484a315ca02a4062843281531d243a380570b7e01842dc84a315ca1d2c57e834f0692114c5dd4061824a01e43a48747013e1cf41aa85c30b7e16e41a9834f06920e3c09b8061006600ec0ae89b7031e02d447d82450876295441888190ece02a4053804d158e08fc087894d005e030455c921115c908fe092813700c200cc5a0805717761d243a385b900760d241aa815d136e00f41c7874b15fa170c2df8353069e02d40878b0b11f62534016802f009a012c4ff8ab9158e287c90891e1047d04de02b87490e8e1d2c57e83550b8616fc2dc8353069e0d24008801302be02d4143810f136e23ec535894d017e2eec5858667005e2b941b68ab880c31d243a38897001a04dc02b87490e8e1d2c57e83550b7e0d3c1a48bbb021e253403084e8826f1d243a383550b7e16e41a7834922b2043c4a6806115ca03044db813702bd018602b85bf0b721274233846101720ed40304631845607ba292c7550eb5059610c83f30c2904960b2812522b20e5414f4517806e003214fc0570e921d1c1aa85bf0b720d3c1a48287021e0a7c2518a6b129a2eec0618ae487a306f407982370082061a1c7c39522b105963a4874706aa170c1a98165016623ea0b2c12500ae1d243a3874b15fa16fc2dc834f06920f44024800f02ca2ae41c78bbb072a128c274cae508a7199c21944318cae456a1c7c7490e8e01240b28ab906aa0d3c2df810f129a049402b85b9026e26dc0608ae5072a128a0b2c7470e920d541a785bf021e253402b874b15fa027c017838f166a059458543d18e8e1d241aa834f0b7e043c4a6819d00ae16e41a4815f086226dc06080bf15ca29ac25183d10096287c0d28ac087a30d843a487470e962bf404f834f06822c141c7802d157227fc1b48b4d07a1049602b87490e8e0d542e185bf0b720d4c1a78349016623ec092810f02be25344db8431017e10ce1408a6a88632d04585809d16d504963a48747112e0d542d88341024a27cc0c481870862494a1e6c3dd007201ba092c7490e8e04944db80490b860d4c1aa80b311f61d2c57e809f0b7e16c41a7810f129a10c42298361071e2ae4274802d13fe10cc5b58baf00fa01fc1e68a5115be2edc2128631230913a63a387490b860d4c1aa80b311f604944db84530b7e027c3a58afd00920d3c087894d06c20e3c55c84310e9a2c2c21985e0871f13cc21d8245032600bc055838f0ed21f5c3f144538e8e1d241aa834f0b7e043c4a680570b8616e41cf84a315722b9401780c1161510c602b87490e8e170c2df8011001e0e7c14f91b7157104963a48747112e0494915800d00ce01942188a1e824b1d243a384e91572170c1a98355016623ec00180570e921d1c44b83550b7e16e42d8834f0692043c0ad894d24a602ec092802f093a136c57b8b2b15ca114c57744e98b7e170c1cf8011026e1d1c3a4835306aa02cc47d88970b7216c41a783490682043c5858b6b175e056c4a6802d079a494c4ff8bb703122e548fc89f301a606d4546413780ae1d243a3889706aa16fc2dc834f0692043c0ad894d006a003405d813705022b940618a6a886b02ec919443380ae1d243a3834f069226dc06080bf15ca29ac1b48287034a01da218c7490e9a07c430a43cd8e921d1c2e185b10c2e100c2158ade82cb015c3a487470b7e16e41b0848502c90a7e02b87490e8e1d2c57e85bf0b720d3c1a48287094608fe535866715c905962518ae482472c8c04e8b58821720643b340a7848a10ec05340578cba1d243a3874b15fa1cf41aa85c30b7e0d3c1a4810f129a456408580cf0fea015c8d9839f008e048c0a5c00f04f9048e3a38749129a225c1aa85bf0b720d24929815b136e)))) (q (q (ReplayFast.packedGroup 6 0x9fc66c804104de15343ae8a62833f04941af80b9048504ae2d88ac500ba0d542df8353069e0d04095819f0b4e043c1e845a7824a0d7c0958243801a1d343a585df13e625ca0cfc05d143904ae2d885c3158a017421581250b7e0d241a080b90176252c27082dd033e280c121812a833f33744e1879480bb04941af8ac50b8616e42d8834f068200f4115888d053602e4006805d0bf6067c21188190a990176446822b007a2254078805c833f00f43a5874d0bbe1724092835f0b8616fc23a800d06da0e7a095cce719860fec3b941258e921d1c2dc85b1025617e40cf8655024a1bd416b89ef0a91067e095819f0bf221249218ca909530d64909419f825617e456285c30b62067c1ae8045096a067c022835d025617e431889b306ba28fc1df419f957a16fc2d884d9025617e43678ac50e9a1d2c2e185b9084624740cf8a030952152402082d70b4e07bc2f081b50a1f090c28744a9958a04ac36785f9123a067c50185c30b62108c55e85bf09b21d343a587490e8e0d541a086fb0dea0b5c3288187128e178425481b5103a231c257850f99c2174c61f44a986aa16fc1a7810f01f1067e4c3812b958a170c2d8812b033e10ac1ae80450bf612a20cfc19f02562e04650850f18d232cc5628ca50e9a1d2c3a485c30b7216c42118c9d0a8e146c3ac89a9146e1dcc5698ad515ae0afc30d918b147632a40f387888257143c3a587470b7e16c4446812b0532172492547598e9a1d1c44588930c322242287cac50b8616fc2d884d90a1e0d7402285fb112a12d2287c19f19662b146528cad0e4232843a385c30b7216c42118c9d0a8e28dc28d8b8115b208ac3ac419f8e961d1c2df85b10a1e17240cf86af0d620a6426d419f8f0e143c2fd819e8f0f170c56285b10a1e17ec211874b0e9a177c2e585c90e8e16fc01e87870d5e1ac426d80f101de0254006839f00222b0a3c3c03d0b862b142d8850f0bf6108c2e5834f068208ac4468a1f2486025c5618a1b2351143e56285c30b62143c095842b0f0e0d7402284a88f0f143c09587871676005c5c847878e9a143c3f18299157a06f48ff85b90b62151c2e18ac5025610ac3a488b5232a1e1a463cc330ba6333a45ac349069e09fc6398ccb19762e2466c8c370a360ff41378a628fc7143c50e812b958a1d2c3a385c30b7e16c41a48341111a18c414c82dd09b61abc2e6924302564604211412b845600f450f8097025646a4561405d86aa170c1a981eb00ba024a39ec28904c1143e51e819f158a01141ae85b10b8612d621584a9947e0ef20cfc19f003e2e420cfcac51362280c2dc85b10a8e2af42e1842b0b7e13641a483410fc61dcc45a8a3905ba02dc4f28a450952334461f88c70a3607740da8a13033e27ea254c7470e7a1c8425784b50952027c56c88ef1602143c416c43b0b522054417882d14a9291693780f6947f1d343a585c30b7e0f6c91c49b18b7216c42a385bf09b2336c4d88b88947b16fc2d884d9007a22524f9c5c30b7e27ca51cccc3095e32da51bccb319421d1c2dc85b1193a151c4d4851b15b1287e01e822b01352876010801f16dd18c601e863093671bc42e74895845607bc1a48341112a0b724bdc5f90d21251e2d885b90a9216fc26c834f06820a6c45a824315923344661851d182d24762e18ac50b62108c3a4874706aa16e41a9834f068200f4115888d13fa025c4bd829b01d6152448e85f90dea07ac2e68946923b170c2d88423198e48c42d885b90a9216fc26c8cc719aa26cc48e8c1a930f2b142fc8987003e2e224c3c5c3158a16c4211803d045622344bd81ef0512454415f89868d2319642e7424384861d2c3a38690943703ac14d47ed8dc2470c3f64a198bde08340f64a0393520fec5c24a0188d2173a4ffc9d7153601fc46d497b869e0d0444688590535251e006805d80ba02d244ac34f068208ac44681b9053648dc0bb897a90b3010411588188fc7170c56285b108461b3c1a48341128e1f8c4d4876707f60b745c28cc3008208ac3908858911b08ac0de41258e921d1c092478d857e45fa3c3c5b90b621b3c2a385c3158a108c3b989a907f631b45c2803d112a16e42d886cf0a8e1d1c4ba8c0712920b1c30c8ab08ee71dcc3c6878691171d243a3888911161b4444647878e921d1c3c349fd807a026a4f9c36b073d21262e98849185127c628f845893df0d742e749e78a3e116a34ac9e700fa23ba121c74b0e8e1a5456e82428d2b1a3c34a8a7e93cb0d542e183530165271e61485d31951214641088509387336c639828d17c51a463488ad0936732cc4d98ce6935326d44d48ca4936f043c07a49b58802100c64e49b3895e33524d8c5b10b8601e42158cdd194a32ec4d883fd128d26c665284af199526a61fe8cba930f336c6528c73231a332a4bdd26f01e925d64ba8a73181525d628f851b180d252e2dc85b10a9a02ec2a347958f2a1e344a54965858e2536390851f1561252e3a482430f2a1b4c54349498e9a1d2404f8af10da62aaa4a3c7490e8e2b3c56886d115911f8e3a487470fc61e3455486d1154d247628e8ac8921730fc2ea8c94918f1d343a38cdb198633441fd851b118d23e639086e091ef30dc2ea8c8e91d70f0c30648d58a420ea2463d14f14751f8e3a487470fc62a9245ac8b511aa32b245ac8c7116920763a68747103a28e2474c1f903b1) (ReplayFast.packedGroup 6 0xf8c1de4c0f9036490a605c2c50f71301e3a687470bd218da5fec5ed07792fe62b4854c97eb004c1b94beb846e09240dd4be7865e061a5becb7b16fa171a5f1c6590a8602ec23a49b7936e026a5efc24b01692f6e10d8a0297af071c5a881bb03620aac194829a979f06bc0d881f104c62bba5e2c59d08452efe8ae83a483a7074c12f4bbb8a8602ec5714bb7851a09825dac8c703b12ebe17c82d8886b0d7c21a4ba586be48825ccc18501352e56180824706ad2d7e5af8b5d06ad2e366058c0906ad2e162f8823323a52dae5b581d696e7136407a4b6f81e613ec26c4817902e1b025b5c1f1035d2d6e220838281db03b426e4b51838e06e25a6c47908b1292e0098a4b16931e943dd891c968b003c8aa4b418786480254fca9f0fdd1cf639e81bc967700646b74b3580363592595c2c30df52c8e00d8d6a904b1d444124b11899e488c1c2843f16212ad600d8ab49637086c0ed4b11870a2b8c1cc852880ef01dc00080729617102c54b4b01865208da57ec6fd0dee0cb42744afb85621b3257cc40b15e30e5c1c14aef83b22bb625a825e95d714241e183a68fc3124c90045a98fc216a229acae508e914a629485350b8d2ba6008837295cf124c2398ae580064802571c65908ed2b860e581b895bf072c14881ba95bb05440984ab5802e39ca0bdc0b7156a0a4408780f502ee05ec2144adb8036352a56ac0191ed52b4e1d48ad1a38e1162567c01b1add2b3600d8d6c959717c42544ac9844a2b1e0e481b8958b005c7294ac1a00e120c7704ab98266065c0a985c6956f120c22b4ab5837603dc554c1cb021d279628e89e4954f471c1d44a9f8ea2075a54dc39512e52a5e1c88382951b0e541b84a87872a0e0a540c21d03ad29fe1fd837c825704ac1d34a7d87ea0f4253dc3f514e7058404d4a718a120ea2535c395070929a6008920306e613d42b885c694c713e43664a558ffe203a526c8811051292e00987ff22ba0dde28e8376948b06fc0dd4711946e1c4251fc1bd037205f451ec2ad053528de1678a368e2319442f886ff0dfa1cc43888356947709e40e281b0947311240594a3785aa0d5a2bdc6e30b9d0c2e2bd830b02bd28760e181b887db0fb49004a1b8656062202ac09d00a9286625784b31ed5280e14481bc93f70ea44fbc4a507ea486a4f9c51d07060e141fa84a513cb0ea48e3880e938700ec0bb83d1136f025411180b4936700d48bd49b1846a06e24c6c48304e249524c3c51d101e0b0c3fd917f0f420a240ed821b037925ce1fa8382929708d41e84947806a00441ac800c923b0b0c12f81d904c6231e0f881b2916b17c444ac35b24250c5618d83149127004c900481186b6204242dc3f50749210601d80b7001920be1d2838907860dca410c35b24a5205628e82c307520984409c7bd0fdd20460079252901f147422d480d8abe1d5c2d4412783a2049a3ebc74113ed1f261af920482471b3c09147a98e821ea2233c74108cd1cae3a1898c8d831d0c360414d831e05320a7c18f029d1ca639f87288e0f1cfc39541918e821c1a055c193015504160c881048203064408041038322040a386c7410e191c163a087048e171d0438547b18fae1ec23dec7c90f791e163e487848edf1f243b74783901a1e0a3b6c80d0ed91d8e40687628f5f20bc3d747ab905e1eaa011c8410045201642088048f8f21043e347f190b61fc23c0c8210f0116a640a85a88fa7204c2d447d1902216a23afc80f0b510cde3e983368e131f4419b40238ebe008a321c359235105be0c6816e82e306340b84173831a05ca0b6c18d02d905d60c6817480cb019438444e98e8e190a1e6c74909d10dd600883cc85e3004c1ba406186ba018209bc2f1026d029e0c980a691231d1452a488b86b2482a426c4fd2421212600791ae903b0acc8ec40b5833602d2057c19b015d02ce0cd80b286e70d641b94159832e05620abc19702ad0ef61ae83bc831306540c44185832a0612239c35f08e511c61af847086e30d641b8438586b60e121c1c35b070511d61af847488ef0d7c23b43b986ba0ee21e0c35d0781043e0cc810e8213066408443bb86ba0eea1dfc35d077d206e2f691808e771d1c39d46cd8e961b3240cc0b92299060e0ca8182830f06540c347398e8e1ce239bc7470e6d1cd63a387348e3b1d2438e47e3806e28623eec56f242d1f5602291bc8f97017462747b984c212d40ec4795866e16a440d87d48f0f1f2c19b4759866e1f5c3ea46fb84c2169e0ed84b5a39e1ee2216c17701290e1e1ad8386884f02dc0bb922c870f107c1c3437786b20e9c22c83c308f20dda1e8c03b10310d5625782438a36067e1d4812ba38e116a092c42d0b5e109a02ec5ef00b9048e2dc85b106920d042a682dd0ee50176092805d0cae02361af85ce80bb04941af897b158a1d343a4874706aa170c2d8835300ba10ac0468b81194a32cc6568721248602cc2f7860d23020fbc4d4812311dd02362f7808d008a04941af85b10b862b1402e84b4811b16c42e18ac500ba10ac1a7834102560a6c0468a0304861294092835f0e9a1d2c1a483410bbe173c921819f071211a422f800100820df41bb82dd0fba0f0c3b9884d2376331a121c12501720d542df85b1069e0d040cf8041030e26da046c5b10b862b142158b8913522b1455e8c37197631cc09285b90b620d3c1a4808d033e)) (q (ReplayFast.packedGroup 6 0xb2460985410eb61372355c7a703b510c662d843118ee489c66741ab8d9e206c2f6835d008e1d343a485b90b620d4c1a783490682497c1da860d0ca6193c1f18755233e1aac02e8219046e00fc1e0854b236606ac0d288410ebb0a6c0dd46ab8bda1d543a4874d0c1a0f8c1da864f0ca61b3c2df85b124361374355875b8b8616e42d88353007e0f042a58177016a0252355c5ed233e206c023835306821aac11b475590361aac02383530682303c2088413046d01ae2f6874d0e920d4c1a4806b24be18341f184b710361aae93a884c876b17b44f7406b99ca17b43a68747076a316c0358cd90c6a104460743b59036324c093d275233501ae30b804706a60d040e88237181e00fc2f6804704361d343a484130782486c284853f094a333c22d87fb0f42202c0eb4047808e17b41da404780d6049c1ad80470cc317bc2e7446d8bde083401b81ea808f011c2f583b580d613bc0934047808e26d464c8abd0baa310a0bdc0eb0309059655e8164808f301c02389b5191e301c3ae408791021f42023c6cf136a01ac0938c07069e0d241a082db02f60ed43558047037a316c55e827f010d0ed61a08349069e0d4c0bd91d518a21b3c16d806b024e1d2c3a487470b7216c42188b650d5e151c62a8289094a146c4a4917f08b620043de825d04c60ed43ad846c876b186c4d4417b8d9e26d409385b90b6205ec55e83b5157a242a1dac4310a8e0ed48b3417b8d9e0d241a082db136a01ac0938c07069e1a343908047103a2af413f81bd010f1b3c2e185bf0b7216c41a783410536021c91180b9099e11dc0bd854c810f015c367834906820b6c3a587470b8616fc2dc85b10932151c33087670ee610a4213808712ea2ac2023c74b00d61d243418127069e0d040de8047053621342df85b910221d54145849a903b26d464985d5157a30ea236c68518ed0ed6035812716ca1d1c3a586af094a0a242188c070e9a1d241da8ccb18e20b1437d87b904c21d9c0f887bb0c2a45748e643b58a3648bc639845b0ff61fa41d48767148d0cd614484a524a101ae093838f066a11b43a687490b92183c30685c30b7201ac1f982150a4501ae093833500d611b41da874d0e921724307860d0b8616fc2dc85b107c623dc5be821d1896081c2914335903a193c1da806b0ece11b4093834f068206f4144829b071e194c3a687490b92183c306833518ca322c023820d07c601a44108c4b190e2054600481d88da049c1c78c9280d7049c1c7806a8cc3198441f8a408cc3198450a406b88da0ed440e806a942b19b4513481d866a324c55e85238ba6309219ac6510c9e32643908c9480d7049c0dc81bd08da1d343a485c90c1e18343a587470b7216c41a783490682015c5278523103a324c3288653008e0a6c10683e300d201ac41082db0a8e0cd240ec65d0cc6207451445238e961d1c52780570c9e20742918c92936b0e3c09349b380820b5c0f749a98da629223e5c3ab0a8d148e3318a2888db1d243a685c90c1a11b41f187cb0c1e148c10385d1233523de01f84131586025a41fc66314451aae630872118b911b6603812706c21d243a685c90c1a170c2dc83f30c1e018c10a820d0f9607c41e185b108da20fc214921b0d5606f241fc65522d20fd429288f722be20fa47bc5d118ed149665f8c2c88db301c09383610e921d342e4860d0b8616e41f9860f00c601a402c846d06b6003410687cb06920d0432d88f7016e0b6429248f7869e0d0414d81bc88db0d6c00685c30b620d0421a846d017223da3e5c3610e9a1d242e4860f0c1a170c2dc87cb07e6085442648f7830a486c0498428909b0d3c1a491788f971d243a685c90c1a0f8c3278651076a049c2ea8353069e0d241a087cb157a31023e5cabd187e1c8402343b58e9a1d242e4860f03e2049c1ad8c07076a32ec40d8c8f140631cc2ea85d1186e336493a921318ae302c66e475d8baa2af461b475b8e961d1c02b8af50cc619848c3825c876b301c3a4874d0b92183430783b507de085447b43b587421d343a485c90c1a049c2e185b9071e0fca095c51b0255049e6038c0f076a32ec02e8c570e9a170c2d884230e9216e41a9834906822af461b812713522e243e58b61158608640fc80970c1e00ec2f5875d0eb6153416f8a0e8f970ed46038c0f024e26a45c49243157a170c2d8842307de004450b9200824f301c1da8abd186e490c6078cbb0e961d342ef85c30b62108c02e874906a60d243e5821907de004430692010b92285c05985eb024d1f2e3a687490c2a213493087538ba633621dac74d0e96177c60785c3180e16c4211805d0e920d4c1a483b5157a086430a8753109a49844d987cb185207e45ac49b3907e006c58281f9162920fe60f85d318b50ed650a874d0b86301c2d88c0f08461d241a98abd24860fbc008860d240217242f58a1701660ed43e58b81196626d410e883e876b170c2d8842300ba0fec093c12700220d640de83b51365049e2d8834906822fe416f877318c2049c5c843b58b7e16e42d8834f06920d04003806f243202dc05d829b09b60ed250bc3ef002216fc2dc85b1068200cc32181bd013603ac91a818513422e9424e4a15981e327400d8b268ea71d343a38752940b17ac90941658e9a1d242e185b906a60d240b24753942a1d4c5024a158ece1d343a38a150c36285a60bc5ed0072) (q (ReplayFast.packedGroup 6 0x26e4069891698f300040cd819518f11e3e2e085bb0f1d31e610d807d01262cf25a5c0030002066c0ca81970332004459f8b03169622bc4ab890501fa00b45a1896901e606d40498c7d12f12d2e0088b03169606fc63c4b4b80222c0c59f8013000600041a6819b032a0d1c0cc8b4b01fa02fc5a180f304fa232c4e589f5036a024c5108c7d80fa2cf25a5c01100262d2a63cc011002631e463e8b4b967e0cfc1a8834d068e2d2c0cc827d16a609b44934c7d967e0d340cd8347017e00b413e88ca98f32cfc1a683470332245c05f827d13e931de15781ba98e70acc15581ba98e3172418083050c2531b60078215036521ee01d8177084e02dc3e9c1310ade057a33ac5e1056e19d414044e3855606c226fc4e30b5a137a2aec4370aba1f4a43ac87b1112045443a4c698cfe177a632c4fd09ea0e12630c4c9243531762d585b70851316e109820f05c5315e18283cc98ab00fc20983bc98a3486c31c863b0be21ab2627c5f308320ef2625c2950379310e2588456985b1134059404783760ca4155804683c307840d641df9886077c200840321bd077e87683fd21c506a60d481b883bb077c11081dd1859311e11482e298873a5c74883fb1d25077e0e38001035e077c5a84c3f838e0ac40dd4c2d838e07ac0f68bc9035a08a41558c2c9877081c0d74c378b3a30ce1968736984b17ec5c887d518270e0c90d8b1f8b1e2c7a102c2070c25027e0078205013e304c61281b2985b0be41714ad38a362b4a614c1ed03d606bc0d98c1b05f230a2612c2f9184930a61918c2584920b8a60fc57902bd306e0d982b3035d304e102800f013e0acc0d94c0f8f0a1fba603c235037930062b8835697a706bc18081b09793071c0dd42038bde080c0f68001172b071c0d74b91808a0ef25c4c51b08b52e0621e842896fb167439c4b65857203ca5b0c4af13c92d660f782fb03d52c9e2fa863c963f13dc3204b1584160b340f64ae98ad60fca094c1b915d207ba039c20d0fc601cc17e812924312c461ec839306ad2c1602285fb024606e4574c1eb06420ab41274ac383de093c0f54abd865603c42cd818895730cac2cf81250852062421f80f107092a7e2cf85a10c79049e2fd8126849f093c17d82e2951714843704a69838e1792527c4590edf1dbc4004a4983360654523c22b0125290616d8130946f17546104a35845a06f2519c59b030528a627a8a278b2e0d5a511c53f077d0d2605a80af04960d22352c6a515f5285e27a845d09b928562f8921293af02e4268865708e51ab62cc832d0d5a1cda4e8c3db17f90af628382bd021d096612c80b4938f135c90d49c1873a17924dac53f0cb20efc003847493670fbc57449a98c8a268419886349343191431c499b8ad615c423a497580ea01bc12880b292931914308490b839623de14981ba808f011c5ca484d808e2c42388c0470e2120fe0238a689043011c55c4529808e14a240ec047146d190602386408867011c219481b808e47f22e3c04724290d5e02385c685c7011c1ab42e1858a0b2476f428585c20ce41714283850a0d0c141480b895e0df2100c20103d51e9e02381eb037206f410082ad06ad0e3e1c789ec8ee704544cd4767946628d43688a2c8ecb104c1e04755851212944c647538caa476a3a6c99f13c6044c54a474b850206ca3a4c0bb0a8604ca3a3c9511382045c4de473d8bf20b5c0f64697857e1bea2e1c21b0e7916fe10d86fa8b73148452d45b1802606ba292c2c903b5143e07e8936885b00ec21644b78bf226ca1c7caaf022626ba1b4c2c50df50d4e2678476869f148416491a480e300dc0384349807a07aa1a0c51d08b106ae39088a682cb010c2a083be81b7275c4e880db121d049e02281ec824701140f740ed80720f741de409f840a003c0d7406b8caa137202ec7210d2d015e8d183a4808f2a2c3a6874906a60d2402b838f00ba011c307860d07de12da023c09f00d62af42928057071e17a455e809f008e271c1fd8753186d011e3a587470b921d3402b85e1008e0d4c1c7805d068217a40da86b101da2af403585c30b62108c11b809f0a1e1d2c3a386b10b8616fc2d884e109b202e432189c3024503b655e85eb013e33942e98c42813f015c3a6874b0bbe17840d58369034a48d202bd243157a466402b85d5109a324a02bc765157a46642dc874b0e9a178402381b502ca0124035821b0e920d4c1a783490682307c61691e9187647fc61f80ed0f4a208c0eb81f10c1e17a42f58c371882049c39083f7013e1ea402b40ed8786011c1ad874b0e9216fc2d8835306821f648ae8367074a11e41fa92610d061d5490d806300b201a43298237012a03b400645b9957a467402387490e9a18342e4874b0bc206d455e85bf0b721a0c24d91570ece17545e4801916291d9e5e98019163d059603581648ecb17bc035874d0e92170c2dc87650c1a1d6e10683f28eab1d343a392728a4717a42e74431953e0e921b4c74b0e9226841b4868a83571d343a4861506d24982035cabd035601ac40d8522835717440354127986e30fc4158c4280d7206c03581ab1926011c1a983410862303c2088413024d10c603581ab0bda467c40d8c93008e0d4c1a08431024f049c11b443180d606ac2f6881b1926305c0238c0f024e486c252803f078214248cf8cd90d9e086c2df85b118b610c467087210d56) (ReplayFast.packedGroup 6 0x189a47ac2450abd22760cb8995113a283c3038609155e2a542b382f7009a23d244ec197132a065409a889d05e6012c3028aaf0ace23d638687cd029918660b48167032a065c09a88f5110618642e785fd0bfe227450748f5832a065c09a9159183118660ca8197026a2ac455588830b9e17b42f48c05181a186c30c91a482d70d341a38351067e0d741af816a901b28bc51884f3101923ce0048094901b091421d880c91bf1c8434e4169832a065c09a8c1902ce05a41a6834706a20cfc1da8c050a362e34587801900362f0c1458c02919317b4452c03907c60efa44ec1f10336065c03b8b47009e0f36025898e82d306540cb8135069a066c1a38351067e1724327865317f62e34162851b180a05a40f883cd00ee184c1df8b47000207e45f8867703650f3619f8347069a0d445c685c1032e16ec1f183db168e2ffc025849b172e12044c84169867e06540cb8135058a30540e885c10b66066c0cc81690782302c144828d178603e40de84d911ca10445f54169832a066400387b905120a340798bc282cf06540cb8135183205a45fd819b032a065c09a8199058a22744568167119105a61a38195032e04d460c819b114a1b440cc83cd17f60b1444e88ad02d22362452c195032e04d460c819b068e066445988a511ba23d436988f311be0f340b488f091bf06640cd88a5032e22cc0ca813502ce233a368c8df0daa1b4447048df91be1b5c47d5159858a2fea8abc07b16e10e2e5ff85c10b8a0e2c058c39f0161058e01f819b032a058a8a8c395161e006c6014a6f8a362e324f5c6c30bc11e562ea8bfe8d7f100410e8430866f0aa427986be82d72e3428d8c048103086c0cd819507ea02020b4c0c1172d020604c808082cf02fc5cb41638436024a040c08116e104062fb85ce814f059c21d82450f2a0cdc0a18147021649a405381630201059e122816b02d2059c19b810b24d227aa351c883032a27640cb831f062e16043518a6e8f9f0a94120802d066e1f3c08591508d4717042d9833f0d46335457d51558cba1b028a8c13f01551f3e01682410f9e04128a7c195032e046408b86d512c527760ca819713ba04544cc4773832a065c3b9490f832a065c0cc8903022a243a4f5c0a7027e04024d6c9ad022627aa4f6c1130ace27b248ac195032e066448a8113121145360ca81970dae1b4c1c749df832a065c36887738ee6277a3bbc195032e1ddc3a6514b8b66171401e8045085145261ca89f29d2f0f7400880ed077e315440d837299cf12bc55b4ce5858e148446a87210fd91d3e1fd920324020e241e1874f14fd3386632835699bb337477d848120bd337623f84831de1046e3bf811a80a7063c0c98052856b0ad4280810e99b708ac0dc4cd9843a189266ac737142a1cea2cdc0f10b3606125c8c5fb1721094612880b4892f125424b835699a30f6c1df4ccf8532301a665c385087e486a663c30104f9330e1848247043132fe32a85eb0dfd32ee4f3851f23d532de1df843d078132ce2f586510e1e1bf2505c35f141532b60018001245132a62d08736994b172423b43ed80220fb2650c3dd077528a621e8659133619645718a2908e932762408458993317cc1e042f186b20bc264ac51b192711648d886de991f27442c883be991719448ed4c87872a178a63ec1c70bc531e6001806e973b0afc8c44b4b8336065c007806e948b086c4154a218e5e18d24fac22d0c7126e6259917e92af129407a493b9276324249fcc750ba2318a49ec5d11277175461c4933832a066405b892d853203ca493c5d117a124862e085bb093a0dc248bc19b032a2396209809491c72e1c2a08b708717300c1c58b0e9197175461548bb84da097a17ac195033202e417a48af8d861a1244fc6570b9d1e3e626838b162d118e2ea8c2e8163066c0ca8197033200040018b4b0162003c23188af113e22ec46580c111c623943c7813311ce045448b8bfe91cb066c0ca88bb0332227c07a88e501aa24465e389058baa2f423e7c7750f9d05ce2c6831f02e5232e058800f16962e9c1a3834d06a20cfc46544638162003c5a5834d068e0d4419f8463174e232e2ea8b9c88c702c45a588cb033206544888197120a003c0018001125a118c09889330226245a231c0010006003c4968199032a24440cb8905000a118c099893f022a245e2ea8bf088c706640ca8911032e24142e085bb12ae249c062893b09361e3c231893d1242245c06f8027161924860cc81951222066c2e786f3137206d4049892100fa272e583801916d926e61a3833f037a079c16d4927869a0d1c0cc892692f317545e3492d963a24b44ab896980322f424abc199032e24141a68195068e03d43c7893b018a249e13e8926925b06640ca8911032e2414099893f022a2ffa465cb4b1196009458e48cb8002000c058800f0baa066c0ca819703322c4c07e802d178e03cc465895712d206d4049892d12f1232e0cc8195162603f45e380f3005a066c05f88cb13ea272c0da8093144224b603e8b7491970d341a3827c81632cfc0588197033626e44578b4b0b820d341a385bb018202fc47188cb094619fc49649b981620094581492d94d209f2058c19b032a066444f8911016231e44968921036a245c0138b0281630a2452280030332065414480f3168626e40e38b4b16aa0d341a38351067e02c24dcc1950332))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc39d80a1038e178430382810359036e1a685c101321b341a3828101b5059e10381e881b701f40ca819701b6059c08b811912a619944b04167832a065c0b18665139e044c4c24163832a065c4d640db80fa036c556866514b5036e0ca819713ba19944e4811512fd026665f872f0caa01f40ca81970b8a036c66b91d706ba0d6c5e28cbd0132329a091c5b30b8a048a06dc5d101b5048e66883db007e10ac1dc40db997e1cbc32a85eb00fa06540cb85c52396475c646835d06b632145e28c8101330fec43a407d80fa32cc0ca8197026a02645a38c110336036c091807681b706540cb813500fa32cc04c8b4718220fbc06d4123842a1b52073c1950332000c07a40d380720efa04cc195032e04d403e8cb3182217042d9834d068e17142dd8351067e0664024812301320fcc1ac80d30cb219545fd8b8d182a058c0b380e709ba05ac901800301e62e5c144898c82d717042dd849c81cf06540cb8135024601f404c85c50b7601241f9835901a6196465985c102ce06640738bc301ea000c24e920281cf06540cb813500fa32cc6088049024602642e285bb07e60d640698bfb067e0d1c1a683510cb22e3432a8c150b821b340b1816703360664067828d053626345428a6d1316234c4978a8314ea0aa435d82eb0ab6039a0b3c5c50b7645441f941638b8a16ec1f984a5095e29ac6014099832a065c09a8123180a01f4659809902c619640b391511241059e03e8cb3032a065c09a80db1821026660885c10b760d641af8bff09320f2404c888482c7475c03e4123832a065c09a807d196617ac09183bf000e058c1ae91d682c717042d9834d033606540cb834706a20cfc0cc86590caa2fec5c68c1502c603cc5e184dd051a12cc53c898b009a234a0b1c33f068e0d341a88b8d17f630440ca819905120a6c07a84a5131a2e5a091c195032e04d403e8cb318220f6c06dc5d117fd034e2f586fd0dfe17ac2bd4099890a2e5a03fc5eb0c8a173c19b86e30c1901f60ca8197026a306403e8c150b660cfc39b807f17ee17bc0cd85c50c622dc404c821b02460cdc60684290e42034c34a4099832a065c09a807f17ee17bc31885b3067e01f439b8099045a0cda04cc195032e04d45b885b3067e01f439b8c1500fe2fdc3f18b471832066c2e28c0d0e42034c415882322ba02646028429074a23bc02689a481a70fd420087d5180902660ca8197026a01fc5fb85ef008a034a03ec195032e04d403f8bf700fa08b40ca8197026a01fc5fb85ef0b660cfc60687390132036c8a581ed040e058c602835d19a206540cb813517fe2fc42f785c1069a0d1c2dd8351067e1e242e78c110cae2e3424c8bfb04fe11fc1378a6482c706540cb813500fe2fdc2f78c0d0b660cfc39c809901b6452c0f6820717e217141d0842306b61e242e98c1081b706540cb813500fe2fdc3f18b471832066c3ea8c0501b610045b8803d0129036e0cd819711da2b6454e89a30da6012c0268ad71426182c55d4099832a065c09a807f17ee17bc04c863116e1034e0f6820717e233443ca4099832a065c09a8c1902d616cc19f873900fe2fdc3f18b470bde066c1a385bb0f121c74368809d161d02060108c0280fb06540cb8135183201fc5fb85ef03de00243c481e9040e00f45b88123180a0d341a38351067e01f428d889f171901f60ca8197026a30445f8834d03360d1c5fd827f04de273c467807d144901fe0698195032e04d403f8c1902e217a404c823b032a065c09a819b0e3e2fec16289d90dc2237403e885301022dc48ae8a9d08320ea46024099832a065c09a9159145901fe0ca8197026a30640b580d30bd216cc0cd833f033201fc0b3873717f60b1445c85cf0d4e1aa407c88db11a203845e1407f81a605c40ca8197026a30642d9834d03360d1c1a8833f066e1cdc06d807f16e2026420c862f180a195c537407f95fe058c34f8bfb058a01fa36ac5d317e101fe30b81950316065c0cc89c5123e25dc2c2807f0ab628ac315880c81b706540cb813501b618be0ca8197026a058e0b5852281b70d340ca834706a20cfc0cc86570d4e1aa45c68bfb01f2146c1628bc3180a036c0b1807d16e10cde2f4823b8c8a18da069c171032a065c09a8c190b660d1c2dd833f0e72059c069871d04760cdc36a87670dae18ba36acc0d0b660d340cd8195068e17141a8833f043a2dc404c8163180a108c049851b000e2e3432b84cd08ed0cde0ca8197026a303460a8721066e18be3b386d514a10cde0ca8197026a30342d9834d03360d1c2e28351067e08745b8809902c6301421181bd0a362e3417a829a847706540cb8135182230342e0834d04763054366872115ea197c57b423b832a065c09a8c11181a2bfc0c581990d1a2fec1628767126e2abc558831d0476186c3818aab03720cdc2ec8aac8c33106464c4171832a065c09a8c1917f60b140b880d3032a065c09a8bfb1822086c2d3825f04e22e5a0b8c21b032a065c09a8c190b660d340cd834706a20cfc0cc871f0e721cdc317863302e22dc45fd82c50d5605ac2e786570d4e1aa45c6921b01f227fc60184b1178505c62d9833f046a1ce20b4c19b032a23ca069c167032a065c09a8c19033219740b486190b92193c5fd8c15058a276449b8ab1113a0c7c2c687211556303421d88f50c6e209c10d886702e2034c37d4627904a) (ReplayFast.packedGroup 6 0x1c12082c195032e25542c2819b115a243c15484f30e86062c21b8557248d02ae0ca8197014a25542c2819b115a01f4487802d13ba0aa42798743013219740c585110156263c21b9246815701f42888195032e02944aa8585033622b4487802d13ba13cc3a180990cba062c055883d108a22043d6843b132e1814304877312de1c32055c07d121e00b44ee82a909e6455404c40a580fa243c01689dd055213cc3a1819b032a062c08a855b117202943b980ab0a42146408289d30c0a20b44ed4105886e01343e887f1079d02ae0ca819b11720264659865d00fa065c36088430eae22444ed86050c0e01dc4e98747009e2d9a052c07d121e00b44ee82a909e6026432e87d6805b0264659807d032a065c01680ab121e041408a887902d6160405289df021627540608bc08217065433f89c9017e2f02052c195032e01f465980ab020a045443c816b0b02160c39f819b1172156c487865d031619ec33e89d5139213b406082a10149041603e80ab121e32cc32e819b032a062c0cb8873115a25540b585850b021cfc085867b0cfa26444bf855509da0a8406180a59782148428f8bb1090e17b445288070fe62cfc3bc87d1014a0412085c195032e255418f8585033622b4487877313be1564382885710be21943ab87290e0e1a3430b8891132e17640e08966815732cc32e807d033606540cb8199022e0464454887111fa05ac2c086d70b060c4c055896305da064442b885f10ca1d5c39487070d1a185c448895f0bb207044a740ab832a06640cb88fd0cf619f44ad895301862f02016c099196601f42d9819b032a065c19f80ab122a00b4018874502461cdc2c08313034a22cc1228891021620cc4148881028e0bb41738145135d06963a2807d122a19740cd81950316044c17588bf048a224441988290eb2220415089cf0cfa07a44f6870c828f19740c5819703221d644d782a1028b19f44c2410b832a065c03e8cb310ee05ac2c0895d0622245432e818b05824534163867b0cfa269c4c282a10186481c3df8274805b02ac04c8cb30d8600b2018c195032e26ac08989e8805b06540cb807d0b660cfc39b8581122a066c32285d90bae042c0d2802d0062239a085c195032e25b408989ba81570264659807d032a065c441816b0b0202ac55586c3047502ae0ca89d9032e01f404c8cb3110605ac2c0858d0e7e1a8c0cd88dd033224dc4ca818b048a10ec44888311066042c0a289f90bba2a3c01784f10156051c3d64145805a0a9405581450eb108ee0cd88dd033224dc32285d913f2070601681a596722cdc3908b2c82d716cc19f815d8e721cdc0adc5e90f11048e3618099869a0d1c2dd8351067e026438e81230ba6056c0f4865f0cd6058c0ae8c4102d60a1c52d416b80fa0b1c610416380fa058c556415d82460d1c2dd80990e3a056c0f486690cd61d042e9807d033606540c58197033205ac2c0815d132a24dc46e86a314b60bdc0e089f90bba0694547802f16710706120802d054a1c243cd81c0834b066c46e8197132a07a42ee85d9034a2a3c55587710872012c3d4415d832a065c03e809902b6048c1a385bb0e3a07a4334816b0b0245340ae416b869a170436685b30b760cfc39c869f0bd2173c8e5835f0932223a0aec34d0b821b3434683470b76026438e815b03d21d0409185d100fa16cc0ca8197067e325c0b580130e7205742c041e980fa06540cb838e82bb0c4c03e8915033606540c582ed02ba044c4f68467117e215c42f88650eae1ca444885a30b4a27a43e785d91375057603e819b032a065c459895d0b1a1ca4434886d11021d5c38588910ac626ac3a685d90c1206ba0adc1230ba2174c1a385bb01321c7403e85c10b660d340ca819706a20cfc0ad914f022e04646208c9712c60bb42ac865f0e16258442b86cd10ca1a340b587390b02160c189872882b7048c2e885d3068e16ec04c871d00fa17041a68351067e1dcc32f89dd0d9a056c6208c97002605742ec85d7035e18245fa415d868e16ec38e834d0b821b340ae81e917ea0e5459c801b195d07a60098603172905761ac815c82d70d642f4864502bb173c307860d0cae081c1ed8c7b19a6317c5258cc482b701f42d9834d032a065c1a38351067e14844ef85810e721a7c2f486450c1e18340ad8c2b07b647a20adc5c50b76173c10a91cb06ba0fca091c09919c60d1c2dd871d00fa16cc0cd8195032e0cfc09185ed0bde17a465e8c590e7214841648581132a237455782f70ace1c3442f875711222aac2ff85fd0ee201dc0258b628247026467183470b761c7403e85b3032a065c19f8c75058e048c30b864502b6148428f89df197a33342c0873706ba227a0adc19b032e265446e8aaf15560bdc2b3870d048a10ec526855e8247338c03e8c75058e0d1c2dd871d0b66066c0ca8197067e066439c8cd70b021c844ef8cdf1106265449b88dd155e173c17b85670e1a195c42f88610eae1f0c4488aab0246056c0ae8a0f0c121dda091c5c1069a0d1c2dd80c1017e0a0424e8a5681b7147465e4099813202362f586590119026606d816b1872036c2ea8c9101320d342e086cd024619142ef83951662006c653412381b6333404c8cdf0bd601f466b8123197a4524653817187f62d82091c3db02460e54490416b81320d342e086cd02d6191454c416b869a170436685b3068e)) (q (ReplayFast.packedGroup 6 0x236e7bc80b71fbd234e46980bb01723d42469cfd5016e3dba468c0b71fb1233e7b480b71f9d22fe7b680b71fa522e605d80b71f3d22ce76480b91e1122b676680b91e4d229676480b71db9227e05b8ecc913b02dc8034891a00602e47ab488f843629ea25ac2c3100e12d48b64885858a076a43ecf3d01723b4243cc37b101d21de76380b91ded21d677280b71da121ce28e91c9068311fc1a048718eda45d2436cf95016e3fe23d9c76b0f652116240884490d345cc12f48619bae02dc6ec485f84de09b4786484588fe3c32421c22d014d20f608f88338f061eea418c01b004234ea34fc2710d3d20b600d80211a8920a62a283c0904f0aac13e47a980361ea21f0c21b014d034e001800707c2034c2b78074904742a480582c321b920861638cba901b3b2c05b8ede900f0b0c0ec4805837606e42dfc2890b7d1fce76380b71db51fc6284917e8fbb02dc77447d7852606f23e7c7cf1f991f5605b8ee68fa33fdc05b8f928f9f02dc7b347c3896248ba3dfc22b014d1eb67b880b71fad1eae115846c8f53008469c47a7851a496a3cdc27101951e563de885489f713ec08447798b5616dc2114777803600846a04773865e06123b8c4f509351d9e1f883568ebb16445fc4757899e0e123a6c03907ae0d5c20383bc8e8f2efc3cc474387820ef42c7856b0a951cf620783d68e5301b451c80748e17065c0cd806c8e1313d4251470586020be40934703a2fa115a37fc7dd00e913a627486f68daf0cf41a581c90eb91b4e19886b08da308a40de44ed86420b8a1ebc3d709d91aee2078c608d4b06f451e81b88cf70c8433d46a385b2474433d42ff8dd60bfc38e469f8586097a34ac3c1196e289a340c29116ca06ea33dc323037919e62d585ad094519ae2db85bd094519a652c89c901aa2492332c1091251197e19781888c5f092c05945838b0639341368e988c1712f41cc83848c0b0cc439c45a5826215322d1c22d16b1166e10b821105c5161638f86b08b0709bc1398e428b03147416191888af714741d34563845a06e22afc4110abb0f0460983bc8ab71c8434c45598732155e26283848aab15a42b883be8aa314fc12c8a290781128626b8384893f12842da849e8a9f098437082890e3e1ada28cc4b109e30b1c28f917e89db0f841ab44e38a9600b2244c2c70a3e4622243cb1f0781119e2d6854a889f04f40f88074832717bc3d341058326041221dc321053510de01a8820879f00e474b41dd83ce0772039c03700e5027e191809e871f0e445884129825206f2091c43d024504663298118810f0bec0434353855a138a1a4c3db191d0c4e2f891dc862309441a442f3960a06f2177c2211439059e2f7816685db17b466842eb8bea27d2174c5f114410b9e01f88e4858302e41a942a580723282150c5e913410a1e2c78a1684ff17a44d442758bf22c5212cc5f71445091601e8a48848300f4523423d8bee26d211dc22d164d05262fd814883fb0cac2cd41e9807e245a0e0c3331951069627c86a48323113c12c418b80821cf20b5c505155101962ba806482c70d748e0415d835e00040f64149808a0efa0a3c6450bc1051613d81ac824710fc1b94119892611cc08bc0032405042e2a885ab0a9d02ae11281bc814f0a640de40a58ada1c7204cc00f042a06ba043c6f303ca0b6a03ed1d70e3900c62b3870c805b01f40cd81950316065c0cc80990cba32cc01680a502c61d0c05580311106276449b88dd02d613cc2c0858d010e0bcc177814902820bdc5078a5b155e1a043058aa3152a0d942ae88050911021e0528195006227640cb807d013232cc441816b0b020c7c0168163033224dc15484f3033623743a1865d0316021c507823d232d021e0528031031601f40ca89d9033623740558199126e00b40b187430552065c04c8cb3110605ac2c0831f09e6029c555858d0cba181c30481e9152a159c3868437010d00c6055802d014a058c04c865d00fa245427982a900621f5c0f4403180fa02940c5802d02c602ac17589150552066c0ca8113117e065c04c8cb310fa05ac2c08313021600c43a186050c0e278c3a38077009a08f45b3870905921eac0fe410b8e860416122843b0cf102ae01680a502c61d0c04c8cb30cba01f40cd81950316065c0cc8877132a22cc484895d09e60aa40b585810b1a02ac17482ed05ce25c44d789850c161a044cf89a7102e1572055c105032a065c052895d00fa0264659887702d616042c68995062200b40b1819912120aa4279819b11661d0c32e818b021608f412280ab12e200c40f486090322267c44084370ac61f42085c7430316465a082c195032e01f404c8cb3014a21dc0b58581132a2574188802d02c6066448482a909e61d0c32e818b058245348cb80ab832e066c459899500fa08f412289710c0e00c2052c099196601f42d98195032e0cfc0528117023221c405586d702ba1602055c07d014a045c0ca8199032e046447e802d12c20aa42798743033622a404c8cb30cba16cc0c5833f0156256421b85570d82210c42287570f5a22442c1895f0b02191439c40ab832a06640cb88fd12c20aa4279865d0d82065c0cd8195115220f442188810eae042c4b186051122257a052c02d0132197403e819b032e243c4ee84f30552029445680ab020a263c360883d108622043ab8891132e18143b9810b8ab2) (q (ReplayFast.packedGroup 6 0x17b490989971dfe21547fdc51f11f13f962ea8efc9427185c2ea8a129dcf32fc74b8ee71dd317547764ee7933e175477a4e978baa1fca41bc837232126be38789af1965335e3878688997f32fc66b8e971dbf02dc0058b15040e1d2c19f8347024e322c16e4e9781962f5a66bccd7197d3936240800710021f6c64e84570a1212941df838507860e241b34e43803236d26ecc51b11be20e422d467786c2002c00180070bde2c5410386770e951c5e1cb8357042a026438b8dd78bb6185233bc5cf0b7617140d9870b07e619dc3094d418a3a339469cc9f7035532fe0018cbf038e30ea671c6770c1d32fe0658bd7016e000c02386a38b760d1c2d985490d4600b25ebc00317ad2efe2a4802c952b000c4dd4641867e0d1c16e81ec81971904065800b197e17542e8907d127b17b43c44809800e24f42af4641977e175424080cb1012033c05e8361001617b43c4849f0c8217b43d7800b0b9e000c3a58a948c830a0c4798641162630e4138866499af17b43d7800b0b9e000c54aca4d1495035e3278a948197035c06588090baa276e00c8d6a8e97000c3a540d781962024001801913b5032e06b8cbf15462efc2408809019e0d842ea8cd711e604246b480fd0196127c141907504e224a266bc00b02b62ec62e8907481af2a8c65f85d511e62efc240880906c22ec46b9851b193a17443fb88011ade1dac3de864f152a098c06b4c8da07e323473c4665819e03f43324cd18ba239ea664c5d121152ed6240851b058a32748c487fb04c61e845da474b962a081c1a3834d0e951dbe131827118da3832065c8f3177e12041b0864f0d862a5447e8263094a032c3b78456997f20240058cbf198b1e2400181c7035e17fc4f54a4d800619145264cbf8032000c2e88b31008d32ee07e825d0f671ecc0654cb58ba636ea654c56d0c1932860e38804993335ac00b8e76991f175481e4b158bde2c52646c5ef135531862e890c298ab1ef46094ad18a3a2b442bd4a39947231b2628c7ff13e130ae00c8dc88b871eec3d282c30b8530a60fe80949827098406e811e981b08740ed4641800e30141c1921b07820ef42698640980b101c207835707be2f1629783be977f2ec42ea80031a3e2c240234bb1803220225c6c10b050a2dae016804696cb187c3704aad8a360b148d248098baa2ab225dc80909752cde136848109112cb62e88fea964f174480e4b158006001c1038c28962317447e34b058ba23e12497c51b125d2ab657f8aad022202f2271c33f0b760d1c16e84e295ff02dc2504aad80062ab44698bdd008d2ab60058003155a1e242e88be5008e3dca57bc281040e06ca57ac003008e2b6669a80171ca12b5e162898e95772fb456b4aad8bda2a8c00185ef155a2aec56b8ad9058a263c4008c9d0a36011c7b64ad98006011c7b24ad78006011c7bb4abb8006011c3f94aad867e16ec1a38197032a16cc5e182db0a8e04d2554c27109112a8e0058452953b13fc24d4a99853202f24e2c28913892a563618a170d0a15cc24d4a8f81be047a4c2c9851e8d2a1685f86512175273e0038a2f139e28d2541c0b7172d29ee2ae812907ea29123eec7dd1dad29e614480f894eb0e6436485de921324243574a6f9ff602dc7cb4a6d9fb602dc7ba49758aea25d252cc5f7078129463d081f1100d01ae0058003000e011c5a881c7067e0d440f481bb046e104493e806a949b011c0e383470cea06c2525c04716a20cfc1a882369493346c05b8d1c948f3dfc05b8fe49473098c244470389661c0c5db4a3185ba00b2517c22d0bea04a2515cfcb016e3d92514cf77016e3f72513c64f142d28967f480b71f05179e8dc81750bce21ba511cf99016e3ff23eac7d51da928862fb91dc942f1b0c343406b882217cc2af921b0b9e1d0c2d985c100d524763fd891d1001284e1d089b493ff1b0c35749f98bf207ba4face51016e396a4f6c0031766011a4f4c521074d27564ea907093c741ec664804693bf314c02349dd9812011a4edcb29008d275665a804693a714bc1dd49cf867e0d3414d49c983622f4c14049c5894a237a023cb51038e06c402381ae93772d440e3821b16d523f635986af11fa486a4dac00717363bd42af8ef8935f1bd4193c3270e7526b620f823518a2301a4d5c007048a268611581288943128405389a1138e167c5f3455f8be6157a48ec7a10f7a24724d2c701134926a616182c720891a462fb8690934b098c34449a384e241aa4d0c9c7094202440534633866218cc5be48d191a23dca4cfc2c30a3a261c252921b07ea20545ed91a4932f0b0c4c7c7510f7a170e2e181da9317005c69a498581723b52250c29909ae12840dd897782d603e23b3c27104b90fa61f4876692e312148ba496f890a3c224b6c0fd01951c163828c7304f9259e266921a92c71074206835692c3134c4afc41d243525762a288c8907b20f413049538a3a20043f789fb101d253e28e892f8752471c64e40d78196035c12e49218a8a0efa48fc0191a091ebe00384868f171ebc3c548398ffe20e239ec3c10e7a0efa243c1e9090d245e20981e9184924560038387046a301c20f81fd0135243e16390b492131acc47ec32d16f923ee1d58c1291eb0a3446f48f3873223be2618384890f31542098383090e486a476cf8b01724352473c48308b123967c780b71fe523767c580b71fdd) (ReplayFast.packedGroup 6 0x2c547e841ff97ca2c547b941418a3e27c416487fb19261dfc3d09191023a14940ec8143028208e438691f303fd218e386821f0f62218a655ccab22a92a3e3fd877f151d456628f851d2259455658a906ca2a30fec4a7514f8a3e44b2035c45100d539ee2b6854a980b1c3c3064a7b8e421b6233bc5d11fb109fe1e48ad080d7301403580cb0cee033c5eb827e935717bc53d427f8bde17544d5827e8cef01ac065914f022202f433b85ef135639ec33b80170baa358a33bcedf0ced453e0358c050196453c47285d50f9e3b7c5eb514f819601ac1d086770baa1f3a73dc5d51cdd331606780bc997f17448284c318bde082c16581ec980b002c03585ef0f12032c3a58b8d8ba217548284a4b8ba23c723cec79d0345277e33e861491b70f0c30947af8bd617b487947178a3a0ea237fc8c907c6085437f8c6c80d7277c38b806b01961eba059c25501651ebe2ea88db0bda1ebc0018a4b157700646b14a4d8b321cd2511c5ed1809277e06589df188a000c2ea89ed808e40d24efc0cb00d617542e889df144629344c589ec949b033c5eb9050944717542e889df154627b247ec64f0d8623f24f6c9ed0a3632743fd87a100322a546b149ed8006278e82a8c7b008d277e0678eef1e3a2f5c0058cc51ddd26b638f83368e2f01ac06585d50c8a002c2918a4d135a09fe00e8e6e80d71c5c13f85d50222032c46d85ed0f5e01ac4eece6f002e358a46dc00318d6011c825427f819609fc38b800311ca17b43d785d514961f3a3ecc51f05921aae39086aa8e2f032c3ec848111b6044428e894f0ba22b444f980bd193a0fd41e183c90ff6486c3d084f709aa03bc2ea89dd206a311484b87171c0d277654a9051131606f482a89d58436149246dc5d50006236c3e785d110da262c511851b193a26ee3fd87a113751f6606587d901962e8c3a1c003008d09fe2ea80cb000e09fc73d8c210abe412a13fc7430196245408880bd122a17a400585d1129e0fd490d89c709aa39ec828864504fe335431a4915801617a42e78a4d0f9d1d0e06587430fb31754777474381962034088874300d63c5a3a1c0cb101a044400183a10ba23c744c58b8c878f19142f140ff8f2a1b82065c5d5019617543a180ff078e17bc4d58c98878f1d0c65f80fe862b1c3c3ec40ff8baa03fc065c0cf0e86032c5eb89da81ff27b44ee8111017a1d0c06580030ab22b7c087891513c6277c81e907f186235ac2e185d10f06457483e8017131639dc840828515761c841618111000627540858ce50a4224dc1ff86ab074e047c07f83c70629277e00189df1f6f071c773c2c3100939ee0058e7a922b04443a1800b0a4624545268c989d2f005c6b549dd8e86032c00188d313ba02dc5eb4e7b949a148a6a0c3e30c2534e610687e311920f8c375861293db175469c874313da276a69cc74313da175443b49ed8e8627b265fcb150cee3b7c5ee4c8d9f6e02dc80f4a9d9cfe322c73d49f587862b42199c3330e75273e0059045140a41023ecc6890d0a155454e47438e86074465f80cb0fb2033c4e789f5090217542f789ab1a720a34259898d08ae1fe441a801d1cf6262c64688df1cfd311e2598dd893eb1d0c3ec85d513e929ee10683e30c2127d665f85ef1356007471f47d98e8632fc06587d90902175453d89f5188e0b1c28f89f10ff6200442787bd04c20a2451a888d1a8223e4736ce79002e35b26a0c5d51cfa005c6b84c478baa17bc4d58af59cfe005c6b949f58baa32fc2f789ab13ea3b9c65f85d50bde26ac5e38af494f7175465f800b000e17e48ed865114f6044405e82750ba230e40948adf0442311a53dc5d514f3174446847d98e8617543ec48098e321a2a3ecc0cb197e3a5c0038efd0bde202477c87d91dfe0b1c28f8d410e4206ac3708ef5094a212c42a87f50f7a29ec1308199032a29e45e347d9997e262c3ec4809800e2e6c5174743997e032c3a18e6d1011453614684b324a939b624085d5229a410c14684b3131a115c82087f9131620d482288df207e263c00e8e6ca29b17542408e4d0966115c40087bd176e0b148a680191ae545362ea828d096626344c58b3a9fcb002c50a4e4d8baa00646b84d39803a39f256bc21d0a492aee2f687ae936b17448204997a0f2262c83a48098e8632fc06585d51011263e32289ac90133bf4776828d0966202477c87d913163bfc16288df24b22eda404c4b3051a002c30b85e90b9e26d49288eff0ca21f662e88efa8e871d0c4cb8cbf0196263c40485d50fb2170c2f687af22951f6624080070fb21ffc64e84570a1212941c2838906ce0f0c2f683be931f20242ea8a2b0baa17b4726800b131e174416288d1242628a2404c8090baa2aec821903b207e1744820898b208a26a46a04abb8baa12044cf85d120ea170c3ff898b13e241e2404c5d50f5a29b451585d5117e174440480b71fb2262c7ee851b125e0b1469c498b80162812404c8bf00163dcc4048a051575202628d8ad7100232723a1ccbf0196002c003898b0be6157c20888090b9e16cc2e0921b0ca2137405b87429317265c65f898b0222175448a8fe5229739b400b8d609fcb1754240800b133e17442f490750b9e194483c89f11dd31ffc2e1498b8baa19144d689f513163b9e05b8a13802e352a4cbccbf1dce3a5c65f80cb1fca3ba41618a13001617542e88ef91df6)))) (q (q (ReplayFast.packedGroup 6 0x62e103818a83ff484c1334159801647720a0c14102b207fc3c880030baa011c5144791983202dc5f642eba02e02dc7d941ff804205640358003195e1754023906e82b30504035815909020bac0ff87710baa174443687910bda17a447287d107f624ba3c8c7cf00161e2453784af08ae1fe441a8791122a1f423c8c4af0f17237c1448bc88ee33fc405b8f8c83ff0bac0ac814103fe1dc43c582c50baa17b465088bf125e17a41fd87ac8f171dc40ff82eb02b212040a087c50baa1f1c3c583fb15a51e2e3c585e914491e2e2fa878b016e1e423e3c5ef148d1f162f681fe8ee307fc17581590902050403585ef0e960b142f687710a361f148c4826d0c811f160018bb483ff1f1c0ff82c502b212040a085d50ba21f1405b8adb0016000c3ea87890fba12bc22b88010f7a097c1318a5e8fbb305402347d59822011a3e2c2eb0f8e17443e2800b00061f543c48bd68fab2f9402347c780d6050417585d50c82000c3e380b71806011a3e3c06b0baa1904001876f97aa011a320cfd1016e3daa0ffc76f05d6050400185d503fe28ac32080b717ee011a320c0031796011a0ffc14103fe02dc32085d515b507fe2e885d505d6002c0ff878917ae1f162ea801b1a691e4632087ac8f171eb45f08b148edf0bac0a0806b0ede1d2a3b8cfa9016e40323b7c5d522aa02dc7b58bd516291d2e7f180b71ef91d0e7d680b720210bae01082eb00d61754824872398ce1d0a175c02105d516262f785ed20750bae17581590baa1c8c2c44741852e08c40de472380d6000c39185ed176a000c64d80468e4701ac386c0191acd162603580030b1217bc62680468d1f17bc2f690aa8b1317bc81c42eb8042175417580cf00d641245eb806b001617443c490e485d700842e885d5019e0564240806b0016000c17582c50e0616245eb906c8b131e2413342eb819e002c2c4868f0f1212cc22b87f9106a23d45eb903905d641a2347c00b0b121e2465590b28b1342c43a5906a84cf41ac653804682b305040ac82670baa17442c4880d0fe61f74162868f0bd217b43ea88750a360fec8d2869384362d42347c00b00061e245eb8a83008d181639f87410db5162601081588aa706f435886b30b321812133c15902821754010826686331d2c77d42eb800e168c51a822d03de06e41688a3c84cf22943f98641162a02dc5c9415980d6349c03581410032050e77180b71d9d05062ea81410006278c2ea81590222050c0e882850282000c133828f123a32742848b6a851f006c6b9426780062f040238efe82b304440a181d1050a0504035800b0006001c228836121d20b0c79d84810baa1744837913b123a327422b850922b223242f68e310f120efc09f913d07be05644c8849b0b5a1b244cc868f0d2626744c4832d19a9050e0a0814304ce09ae00d8d8484cf17bc08881410baa050c003801f0c8228e473f41438282044403590b50baa19048374141800605040a185d504ce3bbc5d1804684cf17442ea8722828717540a08003028631144f641438baa05041758111000e007c2f78641147239ba0a0c2eb0baa050c1338481091209c40a04267858e147c1338ee908b2279c1b284af001620142e1915d074e071c77e893d1de9099e16385d119423bea0a1ccc50baa0b1c175851f08a20d843b7865d0f22120464e848919261fec400826304ce09ac3bf884f0f7a007c8c886e104c21c7c18c858902860a24380865d051e38143e2864f11021adc344870d0aa61dc22c4c2c70a3e327440087bd04c21fec42786e106320bac00f877f090212241358c930cba33140a182c70a3e327440087bd04c21fec42786e106321dfc8c8848119261c042448267198a175417581110f160a3c4a787c707f621ac2c447918ede175417580030f223bb451d81c716a206bc5e981bb0652083c5d04791858e147c08885a322b61e44410c4af03551e46088916e8edf17544108481091209c43b782c70a3e32743fd877f232212046498701091209c413185d505d604442d1879122a23b7a410c5d10baa04448b48f0c8f23000c52f8e028e4712040a04143895e1c8c163851f104204740ba81430f22220438648af8c9e22ba702d04318da383a3c5c5ef22e2190483b878b1c0945c60058788a2df002c2f787890c823bf23b7c2c70a3e41047868481193a12243fd877f23221dba8b4c6411df5456e3208ef89dbf19048414e03a0ea1e2c7014cc582221144662478b8bf608346a042eb80d60bac00185d51756011c779414f8f16053a4d5c64f0d861a0a2d1c5f5000e168c11681ef135606f25acc4790c9e26968b5885104be269436f4193800e064a51cc22b16b228e259bd16b1825064e625819294cb41b450c828d09e126e614689b8947318c444689ab86420b72175c2eb0a3e32743fd877f00d626ac8c884810baa17440a0908f207228e470549ab858e0b2484742eb8a3e32743fd884f0fd20444035800b08a217bc32089ab021629943c485d520ca32ac46a8edf07ea19141754a658902147c2288361093e0a0c5328b371346412259bcb37015243924d5c1110c8217bc28f8c9d0ff6213c035800b0baa17444d5906b1dbe1e2465546418bde001c58a82070c813b7e8249069058e23e24d5c51f193a1fec3bf811108a202f403586451dbe26ac824915b22cf0b1c8c8515b9c262cdc6fe51559806) (q (ReplayFast.packedGroup 6 0x47bc290851f20e1286650c84b120d92dae670842a96b7004c0d846958aaa1a52102c5ef04092d262b583ab0a992cee02285fb03d52b9e2b5854c903f1b84428881e90df21bc0854ac38fce1fd44154aa39fb61c847eb44678ad2119c24e4a9d89be137427b838290df152c2b58b9083df17bc0f747b18f6221ba54ac65308e92a3e194824d05c51c760e385ff03591316262810f01e515ce308860d061215cc38e4a838ca6124c239469589ea1a5253cc56909ea163c1ab46878d0e29e43414a3d947a480a53fc3c9074d29e6182827c8db3146c36c4a6585f2209a52fc2ab05621a12524c2f904f928f69008b1f08e928e62cb84289457480c1b984f51801288e1cb8b5b0bbd28861ee837292df11fc4b74a17858a46224fcc5d11ab5273e20987c69343019c60f499d808601147e5473d806a1cf23a2c043144504163a281048fe700f43f948b98bda34e2348c35d0d21224645c88908aa317dc2a84341807a0d024bdc35f12f50d262f683489333194c57347cf80861f3a3e3c0430f8d1d360208c3080e70f8c03988c88e7b1d3429d873c8e9b1cf4297874c821b0d7408649898f062d2243fc35d144121b632887d78bd613ba3c8c245007a268236ec2fb05b1161638786f4868308ac12287d70db9099e208921a82830084133814110da0d6c50285d5068216144cf801d0f210d061a085d510fe273c28f82c71372390a43fc0cf125e267400e8e7490db050413383410baa033c22884df10da19444cc851d003236b42f5870f23ae12cc14689b90012261c43f82bf1af22bf411689f890db05041a09159003236b46d782c713710506133864f02820d6c8eb886d068217544c489cf0032267c6c249cfa17e3edc83c414184ce0d042ea8141139e266400c870f135622bc23c82630b0235e24ccc9991409273e0a0875300121fcc3e24999a0ca326c3ca414184ce21b41a08141225926261ad85c38c9e1982133c3410ba2175413385c313120d6c067892f13321b3c515899d838e2d440dd8329053631cc10381ac93330d6c228865b0cc1170e2e887ac84cf0d042e885d504ce170c1a085d1131300644cc45c386b61d4c2e189cf0b0a30aa2e1d08b0b0a41d2133c3410ba21754895826702810d060108a170b860d044cb899d13110d062e18921142e175406783610682071c5a881bb06520a6c6398c3f035a29a42f0844b0c0e0e7c27e868a9457007454e4a178042285a512c1c70131285e1ae893d0b8717443d685ed0ba205642e149ed8ba2175459d45c3803a170a436c51f10d9278e490906a939f071c66d801d1d7526ee22584f7073d2676259828d09e200744908997003234624cccd81133e36ca4cbc5ed02b1262600e80191a2d24be1158245007a17bc094492186ba24562fb92128fe717e43f947d587ea0a821a0c0cf14ca41ba133c0190caa14748eb8915000a099c6bc834105861f5248ac65523ae242c00485eb16421b743e24791803235cc68c8d85038e336a2c2c51d058e254c3c28c54828314740a087ad0b0a11e424087911e7516162c288d1803236ba0a0c51d06821fec40080190efe1ef40a08dae90db161423c87908fab2a3c4c347c5803a006468647ad803236aa3c8c2c70f211e5600280468dbb336c115874115851616361864f058e147c4f884890ff62004131884f0f7a22bc13087010512161436e47918c9e285c4d582630e02097c3ca86de8b87006468a448786ba49920c9c4132435056601f848682830b1c609406b8ba217543c887c503261f540a0800302b201ac24085c3095e115c3fc87fb22a61fa400d83630f5a2f5c02380b7161d1eb600588d1142a1eb22e1c98b0b850d8e1fd8a7f06c60e922e1d02f016e3f120acc5d50f2205640c987d50282002c00188bf0bd6170a391c70f23c905660a0872302b21eba435cfaf016e404a3d7c5f70016000c2e1c5c317ad1c8e0a085f703261f5400585d5242629e20ffc6450bbd01ae0c987d500d6050c00d8a48832721b4240886d10d61c8c48a819303fe1ebc28e8c9d0ff61e8454a47af8282000c3d784af1376115a3d7c6cf001643c43d791dc90db07fc0a085d113163c72391c86d00d607fc3914915801605042fb886b0222000c48a46ff8006001c37f491d8baa3dc2435c14103fe262c5c641938faa07fc48e81410bd63de44358192923b05040c985f900060444005891588a2170c05e419383fe064c44048f5841a184a440c5d5206921d62e98fae90db01ac0ff85d5209107fe0a085eb03fe114408880bd028221ae00580030b87011c0e38adf068e06c418cd21305010c562fb8651062907fe0a086cf032617542e889cf00d60c640ff85c3132e253c414c37b130d170e4c5906a83ff064c2ea83190902050436785f703fe174441484af08ae1ffc2e189ce9053002c8ee898b21112036257904283ff05042fb81fe832720340a085d50ba2007c2288111017a001c13a86cf0016322c54e8c3903251eae73c87ab1c01064e1158192901b05042fc81ff80d6002c00185d50ba207fa18cc1410bd6203418c8fb700062e7c023480d8baa050400585d124263bea18cc5d50282002c2e88c8b06311fce122822b0c62336c0f582d30396093a3eec65119ad1f5601087c48f9f17dc49047c78bee20a23e2c14100d617542e880031316099a3c8caa3028105660a085f702b1) (ReplayFast.packedGroup 6 0xd341a385bb199a1274140827102d203bc5354169832e06645298923018225f2043c003000216cc0ca81970b7600b4098854880d3021c034816905d23bfc8ad915485d301a42d985c5084a05a4043915b22aa454432282e882d30d4419f85b30b8a01a42118169046e32e20b4c0870336065404a81690076023e22980da80d301a4043915b06b6148a034c08722d2133490d915b00d216cc2e2842916a2023c3eb9150a2d3021c1ad915b23ae2efa8adc6570caa2efa097c19503322bfc26b80f4810f04bc04380db00764542043c08d025e01a41a6833f0d4600ec0439170994700ec09948b588020874415446380322f52097c8b522a2328c0f28a01010f45440ca8197067e118c35181310266021c0974ca380d20d3419f9170916b01a45a8916f06a20cfc11b8ca3000e17041a68195033222d464d8bd905ea03cc5df81b522b522d645a8b77002e2c5a45ad16f06a20cfc11b91691946001c0ca819922ee2dfc5b682f501e603d45c38289094a22d45b4517786a20cfc11b8ca3000e00040349177036a06c41a68347050245543288653177d45de0ca819901e645ce00b8b0ca2e30a6c5e4516f803e006c58351699946001c0ca8351067e06645e68b7901e632e411b81b5186a17041a682f5177e456e43686cd028d32e65a8806899470d3419f80cf05362f240344a71a2ba29c2498c3c30ed1100e2018c9b1262328a201c3fd080632e28aac0090a45454606d8a41177d453e05b813298f302e42314bbf8b660d1c2dd833f05b6151c01648b5a4a226345c788b517152dd601d8092948306540cb8347067e02ec3a48a40940319648eb44638b660d1c2dd833f016e118a034c34706a2086403485a508dd272e2f591ca92d3272c5ba45a58336065c0038c7888df0d441a3821900d2066c0cb85a500de002401a80db0bd611bc2e7493187f610045bf446f81b616cc2dd86590a9211ba2d2c00506a20d1c10c80010b4a06540cb833f23ae290406d48e3800a173a3adc45d0059036e2d985bb0a9a232a034c3b306a20d1c10c83ef163a0ecc1a8834704320fbc611806901b5180e2d98195032e16ec099813105ae151a06dc3b3068e0d4410c83ef12d101a62d983470b760d4419f80db043201a41f181e511c6494c05c846385b22efa0f2c5c10b6606540cc835b00160d7c07980f503c70a6426c40db81b60d741ac875a81b706640ca85a301ea180c06d81e3008a00b4500893081b7168c0cc819501ea03cc144829901b6238c30486030336090400681e506d627bc2e0834d0b9e118c2ef41e58b8a16ec0f283f2986b007c63340db894a1984228819b032a09040cb81e501b624c461a8133002e2dc2498c5b30b76078c0208bbe91c701a449840db83360654120914f0ba6036a0f2c3b307b6238a06dc11108a216cc1a385bb067e152401682bf03ca0b748bf921301b5453e00b8b788b470ecc0cd8195048202dc47185d30336065412085b30b8a005c00d8b8b16fe2a1c4c583db0b4610a2471c01716f50ece1d982070336065412085d511c62c4a4e5c5d31715238e00b8b748eb717142dd875a87670d840ca8197068e17142dd833f00b20fcc1d983ab075e00b4471813305b1238e03588e3016e02ec5ee80191651238e0168347067e0b621d9c0590c0616ec2e2836107e6066c0ca83b3000e01ac1e0809511c6272c29f8c1d965227be00b8b86939716cc2dd854b0172272c00b801d1619238e08880bb11c61a8600b8b2887670d1c02c86030b7617141b083f30b6606540cb833f0d420ecc00083c113de194c32882db18391a868a78351068e016410c81a70b7617141b083f306ba182430185c1069a173c2f185e1073e1b34350921aa29f16ec2e2836100b20fcc1d9c35d068e0cfc006885d07663ba260ec1310a95232e01686bf868e0cfc16d4639967200645f64059842a0162231c6530d9910c616d802c80b301641f188ca80b30d840f883c30b6617142dd83a107e6085410686030c1201a402c84630baa30746138eff0d7e2dd421283fd0862086c31c4eff8b66066c0ca85c50126025411a84229df7142415f802c8b4b16cc0ca8197068e16ec19f846f186a196416d85a4986b16cc0ca81970b7615242a386f1026111be2e085b3032a0d1c2e2833f005a10dc16c446386b613bc006806b08c60d1c19f846e8d7f307461a86bf16e911be05d846f1dd30b64016412f8de217042d98195032e0d1c19f819909de0b64097874912662dca4fdc7ff22ba27ec22d4edf8b2e1372737ce05037a0cbc1714e438a062bea707c03f013538160dd824903792bf62f58afc9c070c8c6254e0184aa02d26d6c2c9058a3f3269cc03500721532670c32b01ee060a2bbc3f30aee183a66bccd7201a453c8944cd794ee44cc290900e94ef147428d901690bb0d7453b47c1807200322e5c35d0b960d6430786130af2111c1f9427790ba1f0413b4817902e21720f7c329064207ba08dc11b0ff5335625984568923124454a44ed855613b2662c2c315da201a3d9c48304e21ecc3b34a1d84462872527c483149e45d2657c70f0bd632cc37b85930ad21522655c2c30f4a1eec40381a104bd2aa62418aa8903f20ac390881e98ab08cc6254c31853206ea600cc011827304c28e851f2229304e88e85212219300680590030a3640025dacb911fba3f5428d8fd29723))) (q (ReplayFast.packedGroup 6 0xd1c19f8b7f048231340f38c0305b20b0c01682610a121eec3db87830f421a84613880703e207e45ab803300ee0f8c77f46a1968a2d5c8c88baa83cf00ec5204169832a065c1a3833f0cb211a4016813305b904060f385ce81cf00bc17a81010d42039c23486d5000205a236ac53f00020d7c36a85ce8d43040401780b906be16cc1a385bb067e1a840068d390dda0b6c8b785b3068e16ec43d84870a991bb62d985bb008204342a646d58bda19848a846a1811a00ba201c06900ed0406080802f01720d1c19f802d08060b6416e86590bf211d4017835f0b8216ec90984a28807065401780b9032e04cc01d916e86db0d1c19f8043008a0b62080c10122dd07960ca8197008204ca080c02f017204041af85b3033606541a385bb033203d4120864306da100c23491cb09c621ec0f2803f23ae1532271c347067e1bcc16d4403868e0cfc01684750cb20b6a1b6c19b032a00bc0cc80b901ea0cfc120835f068e0db422e88411dd1040601780b9032a066408080f522de00040cd8195068e0cfc01d824105b21d6c901423b87b60dca080c10103cb00bc17a80b906be06541a3833f033203cc0068289002600440b481e50f7608ec01682d905ba052432c837d86de11d211dc7830a1214fc00d8b0f16122c0c8b38b3883cb097413082bf005a14fc0f2826d17820b1c5cb41e5869a0d1c1a8833f18820b1c5f841699dfe45ba080c02f06be2904080812f8ca61982080c02f14820654080819b0482007c4b44101869a0d1c00982f109262bda017c02f0202002c05b811585d21d4c43f86a28203045401740f98bf219548e5402f820200bc1bc85c10b6606542dd819909b2039c07c82890e5202dc24e81e507ea08ec035816919be3244257920307120df43ef916b0ffa098477d812e82d308ec2dd85c1093a16cc0b482610ece0afc5d3802d23e248020b4c3790b66066c0ca83470b8a0cfc3dd87ff025e142401682d9048210ac1168b5102d108ee1a3834d050216ec2e0849d033606546668bb304e21a84120823a83cb00bc1bc81950e52001c0cd809503ca08ee00f8b8683cb00bc1bc8199032a17042d984d901f21ca405b82e9000e0a24080806b03ca1ebc2fb83bd0782142409788010f7a09741ed875483cb00bc1bc8199032a17042d984d901f21ca4035819b000e02542dd8101093a02dc174828903ca039c63c854923b600b437682bf047609843da87bb22a61ffc09786d524060e242718403182a1474660440386f2202c673840316d1138e66f8c11197a12bc40741698ba62e6c6738c3c825f116c22c84af19be120c5de4101805e0de408080b70e5224cc080c2e9005e0de4080872905d2040408ac195033224b2080c00b1242322c63c402f822a040405b802f00160ba43288c8b09c613ba08ac101016e04bc035800b005e01ec6404101832a0664079810106ba0454017812f032a066414480f5094a05a448a82e88e5317042d9819503322dca080c72905120402394c195033203ca080c101022a04bc0ca819912ae326c2d985bb02d2300c2a4851d0f1a00b208ac101005e17042d981950332002434b80f509b217ac3c44101805e04bc0ca819901e603d4252811505120d6c006816905d219443948101010d1d565d3826d18451ca61a3833f19160b6236acbff0a3a32120b4c195032e04c409982bf0fe10456436869680f7248c174402f8b8216ec24e802f17562ee403d81150ba22e9a03dcbb90ba62e6a017c12f032a0d1c0cc802f016e01ec13682711872329c408835b16c603cc07a8289094a2cc40b4845710021ef413082bf10f61b520b4c19b032e066424080c3018a324444c8013013a21045c5407b816e04bc0ca8197033201ec65380f301ea0a24252825d0f761ffc22d8509026605a459886d5802e2e2a03dc0b7032a0664079875501e900be1a3834d050216ec2e0849d025e066c0ca802f180630441388483119a273403d86d5033623340cb898310922d1c0258207141101ee35181e922ad00be2dd85c1093a04bc0cd8195032e0d1c19f8199005e09b41388c39194e01ec05f80c5027e244c5b1811310920b6449a407b84e209b461c85bb0b8212740cd8197068e0cfc39488b100f6142428e802d197a0b640f4884917162d8c04e8b3080f7065c0ca895b033622c42d985bb134e15240f4807b17151ca62dd85c1093a12046488115872a0bc2017c347069a0a042dd85c1093a066c0cb81990b4612042418c91194e2cc408a8901115600bc1ca8980822b16cc0cd8195032e16ec0cc80c1027e24345b1811506ea152449545a3832a065c4c189cd022a044c8c4412f8b820d340cd8195032e0d1c2dd83510332327c097828901e6001c00180b718120ba45d9886d199a12741408b2904e21a841208b8712fa2d7439488490b4a168c617497d8336065c04e813f11551a866048197068e0cfc0cc8c5305b20b0c4928a57018225fa34bc2e90082294a097c12f033606544be80010d422e1c0f482410126021c629821b0d2d25f664480cb06b6003460e8169833606540f4803b04821a8a097cbb303362ca4097819502d225f44368a53048227ba529c2e9032a065c1a3833f177e0b6c021813092fb17041a68ccd0d9a0e5453485d3185d248e2548c8b09c717dc351416986b602dc0b482e90952322c2fb8c7885d316cc27141698b82) (q (ReplayFast.packedGroup 6 0x1ac6668cd318a62ecc2bfc2c5090a07961388a568227044c5298bbf00f607940f4857f0d2f0084640457f805e01ac3bb8c9e88c3008464f41e580f6079400e8b7a83cb01ec035801d170d015602a8c6282270d1c19f82db005a01ec2d98195032e16ec08981e5026205bc0f38d3905e20f3400e8b78879b01a403d83cd003a2dda1e6c07b079a00745c743cd8336065c162843116f62e0c1e48a0d079a235a218c01d00f50bc603d801d16790b7e38088ae82db01ec016850902d90a9e2f6861283cb035406d416d87961e943d18783166d044e003915101ab194c1af80e8817f0b0c1628c18813b066c0cb88d9009a2642043c07b069a06540cb834706a20cfc0cc8c5f17422fdc163813f1206255406a899280f700bc0cb8347067e021c1e1807b000e16945a18b93017e2f2c04e8bd1079201ac5ec8bdd04b205b42f68bed05be2f0c1df82c9027e11941b28990813b00bc05f811316da079404e40bf805e066c0ca82a680f700bc03d82f10afd01ee017807b17b2021c1e1819b032e2f441e48b4300ee085405f42f180f6091404ec02f013a2f941ac8087078616cc0cd81950b8a01a439180db177e00ec249899906e202541bf84230207194c291407b820600bc2188b43010e0f0c04e8be5069a0d1c19f8bcd00f6124c0b6823d1726224c5e182dd178e09f409f826d0dd501ee01782f1013a2f94081835d02c605bc03d42f1805e02745f2819b032a194c3288a53054f044c1208b6c820700bc04e8be502060ed432986510d2d040e01784311686021c5e885ed06ba0f0c178810316da106415385ce820700bc0818087078600bc2188b4317a217b4178841109de0a9e0178be1010e02745f285b30336065c19f864f0ca619445f4873b14a62fb439082a7040e25e2218c087078600bc0cd819700722d2c1ba891082db02ec0b64087805e021c2bf420583f2075a043c02f010e2f640f2c1e908c1021e017809d17ca0e84043806903ca081450283a3801200143854205805e079404383a100d202745f285c50b7617ac387861309520fca0f2c087068e0cfc21880870742036c01785b30b76151c05d86bf061e15fa043c02f02262db4043803d040a2fb40f2809d17ca066c0ca809501260fd410d822f07462f843f387f51056170c5f44087807a0d6c04346d58a9a28c20f2c02f0a12148428d8bc317ba02ec0f24205805e08145e38905005e02745f2865108df17bc8e54205805e02745f2870f0bde0e84254819b032e17142dd884907e60812230c02f17aa006c58642f1805e0f245fe8bd882df06540cb80430daa04ca04ec09d0cba0d341a3828082db06540cb816c817f0834237409d805e249c017819b032e044c5b6809d1686004401983ef00dd0276017811316da02fc23c809d17ba2e4c0b782f1005a1424232830f178611843bd430f832a065c18742f1805e044c5b6809d05e22f72375c02f032e00b44bf853f179a0b1c5f645a380860bb205fc02f017e15fe5b68113805e45ca05fc0bf005e02745ee8b93032a065c0cc8bcd04e20bc42bf80c1121a044c492457f832e25fc230c245005e2f345e581e705862f0a178c02f05e2004c37540bf805e2e4c0cc80bf02de24a40128b0c8227044c5e180bb061f00ec09842f1868e0cfc5d2824505b105be0178b9304e22f320b6c541008604ca081c01f17a902760178b930cba17042dd84510906127408180bf161a120c017819b032e02745a18375002205b45e191f700d2174c4248bc6817f066c0cb8199119a22c405f88a2820700bc0818bcc82db0444228802f0b66066c2dd819917b2152428e88f1004a250a081c02f0dd600bc5c984830b7619742e08451093a066413889290b46066c4668195139a2d6c17885dd14ce13cc1548271090605bc40087bd0ece097c012830f020611840b6416f89e60aa422b84590afe05bc3c98775004a040a376c6550d651bae2e98bc68d4700bc5bd801d17a1138e1ad85f9005e17042d98a6b23ba25ec26e408786ba021a231c02f08c5021e2d9819b032a1714043809488ab16cc2dd835d06be1522058c0490b82171400880b0863317d48e5405580d631ba017c02f0e52091402a4087812608bc2114055810e31e402a802d068e0cfc18c82d906db06540cb8ca2863300bc5bc802f0de50bd60fc915e810f01540168195032e0d1c19f82d906da453a02ac02f0d4601540f382f516f1015601786a3016e1b5422a8c6300d22efc02a8013036617ac1ac834d068e0c6202ac6a3016e1b545df802f08aa318c6358069188a142461080550022021c5a982bf0dd6138c0fc88db0ed101560178c210b82066c0cb85bb23ee2d4c0fc8055078617ac90086130e1e127202ac509005e066c0ca83a70fde1d440eb821b16ea14241d387e50ec22de402a8b188dab15042a28a5288ab00bc35180b70daa2d4c2848195033231ac1e483a70fd61ff4376803b01ea2de4252845505eb00bc17a8c3488ab31bc5d1848108a91bb62dd85c50daa0d841f98069032a065c09891510dd6138c30946d5806a01640078a3680b3066c0cb870b00b201ba351c02f0daa00bc37686a303d21ca65bc86f3802e2c62376c02f05ea1b56633801b16311a861a3833f0a7e00b416c836d1481039e1369174805f039c01782f5017206540cc80f305121a8400b8b208d430d7c0cd8195032e) (ReplayFast.packedGroup 6 0x28aa1e7c02d151d0f360168694876700b453c43a3805a13b21c7c02d16d50e2e0168e6e86fb00b439e4375805a1e521b6c02d07d1011e016804686af00b45174351805a1d121a6c02d16290d1e01688fa867f00b42ae430f805a258a179c02d0aa10bc601683d685d300b42af42e7805a166a171c02d092d0b7601683ce855f00b462d4287805a2c7a0eec02d03b9093e016824e813f00b404f4251805a0e3a122c02d184907a601682f2825300b409441e7805a21320cdc02d0e210666016883e832f00b42944195805a20720b7c02d086505b6016881a82d300b41ab4135805a0b8a080c3d30202044e00083bc82030e441e9837281b70f6c54640b1807e1862031c06304a101ee01f834880db315c6eb4069807605fc4db405582ee225c025c0f5005f0abc087402d8096065c0cd802d06ea00bc01a801100da015403440578786216a016c02f005a00ec1c5404d86b21e22016c04d078600bc03d819b032a065c0168509026a0afc00c838b012a024c1fa821b00ae0b9c089405783360654120805716490136058838b00f6006458c807b003200bc01d819b032a065c0268093043604d415f80db00d22c0c58b816f01ba1bea06dc02f0f9e232c026c509005b00b4252804b14d6044a016c113009a00b40178195032e0e2c01d8749005e00ec03d819b032a006404a83f51652067c592402d871600bc01d8eff005a012c535802f03ce00bc01d819b032a012c05d836d08d2024c1878359020100b62d985bb0a8e00b41a3833f01620b6a043c3db13a200041b9402f8226021c025802f0b8216cc1a3833f02d20b6401680db14d6137423489ca81b705a402580db033210445434169809605b4001800106b207a4174866102d229aa0f4c4e3009505b60258347067e05b401682d909c60b720b6c08702d9066619f808703d200bc1a6829b06a208dc0de416d809600bc5358287024104561fd88d481870f6c2f6860c817f146c1d3408f80060df2043c04b06b216cc1a385bb067e045432b808702c61d4c36a408780960d6408a86570b9e17b40258359011d020632b91d680b3000c2329200809f1334535404b8096044c026c1e90715012e02685d1009e16ec2e2804b07e6066c0cb804d076647dc007807b0baa0064589404f8162013a02ac19504820e2a027c5c50b76012c1f980db0bd601341d983a3009e484c2dd85c500960fcc007893a809f01342dd85c500960fcc02c80330715013603d80191639012e02a86a300aa021c02a807b0336065c0cc843116f60914034807701022d54068804b009e0134028889a809f066c0cb8199009623fc0278898810301540cd819700ee05bc5aa405580f6007402a80bf0f9e01ec0618b7103d20202061c16d00aa02fc03d82f1007e1a840618b8685e301ec02a80bf04b20bc45c381e908c10bc605f807b0282044c0f48b7882db015405f87cf00f60524122853f08622e1c5b880c382822de205fc19b032e05b417880bf168e01dc1068068817f0bc402a834d032a065c1a38351067e02fc02083cd0e92169406140bf85e201540cd819700d201dc39180be879b06540cb80410e92180a178c3cd07920bc21e6c07b07160914034804b01a205be1e6816e8097065c0cc89070336066448d804b11410f360cd8195032e0f344ac804b11790f360cd8195032e014402788a882db044402a85b30b760bc40b682bf005a152415f8111005a115450042f180f60064592416d83360e2c1228111032a0d1c19f816d0126025410d83f5079a0f2417891a50a123ba21e6c21b00f6006402bc057162d05b61c5824500d200045ca819b032e0e2c122806900ee01ec00c8b03162e2c4c1e481f902d90e2e03d8019003a2c1a178c19b032e100c5a741e5807e313a0b7c19b032a065c4df8951009a22da0b6c07b032a066448d80d1137d044e03d802108c62c82061c06b16bd02fe2e88b6280ab0154058c07b003a066c0ca824100f60064583408780f607a434b40558b820d340cb83470b760d4419f82db0226021c14084a300aa02c40b680bf18be2fdc5d08c59058e05ba05fc197033202fc2e88c11177204fc4c88903018625fa0b7c13f090a26420b6c197192231245ff8ba704e202fc09f897e8163015406d80870226066c0cb80b119222d546248bff007201dc5a581f1096a308a058c05501b6044c2e085bb09460d1c1a68281010e0cfc16d82f102de00fc0f480b103ca2d8a058c02f0336065c03b806f016207c41c5878f017e05b431c42f18336065c5cb8b3f17822e7c03b82c503e205b20b7c34700f60cfc16d802f0336065c178807703e2006431c8b17161e0b140b64055822617042dd84a3068e0d34140808700aa294c19f82db005a16cc0ca8197026205bc0f38d39079a2cfc5b18b5503cb2d9c2bf8b4e813b07e425a4087822624fa02ac113068e0cfc16d802d069a000c2d28055017611ac232828103ca021c63a8c7b188a2d4c5fd8ba3090a0b2404e8a92810f01ec0ca8199010e02fc24c866917722e5c5e0826f02da231c5cd4087810e2d3a24cc02d0a1201ec0ca8199017e19a4138826d18222d8c61c8989232107961a3834d00aa0a0419f82db005a11ac05d807b032a06646318c9118922e9c05f82710cd101561a3833f05b617041a685bb0932015414086bf1922312464b8c89174e0b1424181e48d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f6220842892f70c2c309497989ee11340b449738ba642c24b7c5d32255130e2618168890b2434241848521a925a62e88d908153254487280a92091258e38a86f692bf17547c5495b8baa440a4acc44b0bc1255e23c82b692ab3f8c2578fe692a32544136826f1e6d25464d18ef2832f065c571494389023c1249fc6450c3d12ee25d875e9277174c88f47dd86620c8c37b43278b320c9a399c6fd0b261bda364c5d51a750fa62da85bd07e50ade3ee83e90ca21c3c34182b7198e19442ecc5eb10350fa639185eb0e1e183c22386510d060fa44d586450d9226bc2b5816887d3281400285eb0e1e183c32886830fba0adc2ec864d035e0fa42c98a490ded0fa62c28cb30e660fa249ac8f10a6e05a2149c297052604d207fc0ff176d14fe2fb853f077124ce1ed823b09fa48021ebc00307ae0e12496c65708ed20de28f883713e1245e1e582c90abd092648b80450bda0404176834913a2036c1248569071d1bfe01c800f0dfe003204fc7e3013e11b2169c2d3026924ae1ad80cb001908261a18209059513d62a0804302ca0eec2e4840f080e11d423b832509ea15d40b446c5872a177c53a86c5057511162228503073d125e1ca84968ee702543b98096924f0d7c32b8522924b001c000802c924741f4138904c922b245476b8fa309023eea48ac9151da612147cf491b9ee63d9c1388ec6922b120c23f8ecc8f9716b42da87ca922740047ff8fef2016400c72f8fe107fa2ab22f3c31b0bcd244638c81348b4b17547d045498a9206b22cdc5a50b36430a486cf191e3a11fc789490786062682313c4f70c4d136e2d785bd09b524161e981689207000c14c80f692031c643418c710d15161632885eb0b0923fe2498a948203101c08048fb80f600fc171840913a10bce01f82f291e311dc23a88db8992123c0b448d9858e14841d487eb0f022cda46bc3c30e45232e21f844d0129231e20483bc892f0e1424b8382917b0e1476f83828cbf167c048865e916f0044510419980220662047c4930ca60dc404792028d671d24213841b85fa057a15ec013008d03de07b82bd0d65102e20d840a831f15c40b4411b831e063428e811b101d22ae2098a868c5f110c31748a9895e115a451c51b142d22862e88d6e913708c4625432186420cac09848998e560cbc09844c781e6131c087472d8cb20d7c396489385360ce414042a5a4362a5c152487f8b2a21fc2a5810b007e02442b583bc90ff16545f34765807e1d92113c03302ee02dc1138135032a2b72113c033044e02b4049485b80062136266884988ee20fe239866da436332c2c8856918ca05a2100c5ef04010e8e17c83a284ef164421e8168826f19b409b80c504ed207628186cc87af165c1eb481b86ea173a40bc5f7095120463fd87e912e60ea23f8c65708ea11cc29384bf02d11f9609d813305fa307a317c08b0c5d1f7e4648c170b220f8c008823b0246480427e888b02d10926208824483db01040f5c5ef040e30ec0f681eb0366306c124872a8f6317dc44a47af81261bb404d47a798960a5419780f2864b04cc192813885a3019409c42cb808207b40f582d10596088409a424b849630b212bc257055a04d230fc72f0be218da2f3c58d010a187c2f34775a3721ec410f414d8ace0bdc0a647378b7a13e41c2842a8a6b0ce41a28236884b164421443ed86621cda117c48f06e21dd444985b70b560dfc1f692010a6a00042e486590cae0efc3bc84250f4e08bc316860d198618423d3c5b706fe16ac3bc84250f4e064405a8637067a1cda3d3c09303820cda3cad0490f1f174c872477595ca11c2280c3bb0002480215dd183190e0aec5318a6a85d31404174476789ee05a2127c321049d00c617b80308ec3442c162909c8ebb1b240b4475b92be0e7a3aac169061e135490d4325864a06223a4ccad10811d162b8873d888a05a2031c44900c501f603e86e701491cae17c832302691ca68b587fd10a2097c22c866d0dbd1c4602083568e17191493946f395f2182c0b484c90836486a0b6c9d105da05b411d42a5a3260ecc15246ed88863802375ccb7099e0ba4209840f08e215541c746d58f4e2eda202c6e103b61c7c10d84048d7f146c1628ad308b21fec3d0884f16ca076a351c5030d4310fc0b4469789a6486a2e2c5c520a11a562ea8d868cc7117434446038c063dd231cc5d5208518ce2e990cc8c4f13e40ff440b881605a230cc3ef2401180e2ea8fa4830f33840c345c58ba2411a2e0ccdd20b641f42428ef68b7718ac5be45b38baa42322d2c96f2142120c781459b908a42922bfcf4104da43ba2afc7a50f060472151c2a30e56198c40b455d8f7a254a2a8d0410ba240da2a4c34506960a02294c59124351406004872c805f03d407d8501005d13b60bb80f489c704cc17e82da83cf488c16084cf03ce15642c88461199614ac0b444d78532135c25ad21b070a06f40dd85dd0dda18cc35a449988022b0c1d4427384e6358c6b782711a3d09ce24c8d9104e6348a24cc26f04da34ba01bc4991a0e00dc6744499806600f467744978b2e0dcc21e83d688d70a248fa4465843a1c8431381da88c7007472f446188e61d7423b43e7858a3fba016c653092600b20ccc37307ce066222ad03d086717548504431a0520b147fa44038bee0562016c02d08e50fa617c8134805b00b451e43d7805a) (ReplayFast.packedGroup 6 0xd6443690211fe609b413b901b0bd219140ff86270b620fac2054277950e0fd45358597094a0e5413b8d550c2e291423c853f06e210a41f58a67167d291622b92550ff20a243fa8a4503792d265438a6b0b2e0e5464385e508821d7417189eb87d60dc2369c293026a1b4c0de49af83e21f02496c3c71c86051a377c48124a9085610a89af026a19344f546b7969240022c9c65706be02e44eb8299125a1adc2c98bf90dde173a4ddc1c70bc226ec5344b4f8036403213bc2771697403400d8d54944f1b2c13e8a26969317547e94b478ca602e441f828a963b2c741c14b438ba6407213bc2771fa62d0c8008013092d2d0e80c85d1203a194c0f38d55167f00647ad4277a0322cfc25e85d30baa40748008991092623fc1ca8a8704ee0dc259fc5d3203240742ea900113222a0a426c65710992cf61ae893c831f10f40c747cd899e02e4238414d829a1f3401849898b1e262259cc5d521b11d9e2c78766966f174487e4b318b5a043a594c5d51d39138e271813a867b0cf41a282da964b19142154b218baa342a3e9c7d302752c7e3e9922c963b12f41874b1983f2302a58bd0490e6b1754868459d8b3a1cd258ad015227a147c8984b1384da3b72587c2c520592c362ea90d2830f146c2908ff481eb061c07a4b098baa4372583c88b02d90f3632b8475079a24b2354c59d0d512c0e2c2859d13252a368e3921c946729ac54384a507ea090a4cdc4cf0172012a1c8c391080e0e0a0b2c99b02c91fc632b87f10a6611d24ccc0bb194a0592225c4410896021a0b7c493133205bc1b84555858e097a052c5ed01860bb405286108a030e6c1b844f5881228ca184c5550c85029618480a48777010c2a081650776206427a44618172468201cc011007205b21dfc527045e14021c0c48f07be05a41df8a8d000e11da0cbc48f11b6065c49a846107012bde24580fb87260dc2025c04b01f52b961f78e2895bb1c84889456b8ad615c42384ac382d213e427f87c888930954224805f01692a9e39080fe9527122c1ef490f9526423c4878fe295272a9c54982c921d12a9e7f882c5202d245e09f89168cf311dc23886530cf12a4e16382c32169266e2e4847492f725ec26484bd120a101c1bf88db06e125ee54b84c9097a241446d83df0a010a96152897980220f72178c03f07be05a41dd82f1133602ec4bd44f5882613d23b9c03f0ee625e41c146a18af20c920ccc395033112762db85bd093a14fe1c88371087a2a5a261c4d309850dce482848f0a7e1a841b94a8f872a023a4bdc773016a2f7c19e8b98920b0f6448243b987aa17b451b83bd080e0f7a11dd0dd0e42435a032c06512f504062f680db07b604041d982ed077200041bf823a951b163c2cb83b8918f00fc463411386e2480421f811294f30194185861494cf2a1c2ac830e94af0b2452b46a799961a9c1c24a578a3e229a231c4631ead1aa63548c328c7b147c31e49d58baa3dda31ec2c913ce229c3fd871f0f42275431e49cd8432175c48043df8a6627321eac3df07aa05a2411c82307cf295c16483e694af479c7f0473d9cbe005c6a846e39d02166600b8d768823005c74342e98706486c26a873c84cf10442f982a10e1619142cc826707da0ba4371860d07aa0f7c1c186a7873205a2133c4110e160d7413386a70a4516662f9859904cd24ce2ea911c883f0e5420f488b807e0f6c49982ed2402222c47d849c834b0694158881d0709294e8258fd320e205047b64a498e42188a520c4d50a510f461fa821b07a1241e4838138947b1f941b846ad8d5a30dc90d4975861604e24a4c3fd06a924c601d809a916f113405a40578542015c3e0c5e912910f761ae87c0876f07c449842dd880208748d242a58006001c1ee9193116e0a940308c650722104c207897502d10a9616e83b7054928de65b83bf07be05a22aac007232622dc076855509fa28ce20b8168946300847b34a2f91a600848334a2b8042234a34bc8ef0006001c1c1869704a205a444583ba85730e4c25e8384820f0ae408349fb8a3627ec3d287bb144322145ed91f491df0e4c47741839466060c2cf921a85730ae463b4a19942e43e429090ea942f147428f90f2941b3e9405b900893df1a7c16189ef0f6d282600c8f9a94072a9c4734a01940647d24ffc229026927be3d08c0c939b149c0b449bf88f20adc2cd44c5898a03ea4d7c215039b073c0e6813493571ce432a873a82f70cac0bd49a7853203ea3bac31d0ee9226619e88988eb716bc3ad407d8ada01f2375c0b90dd5224e65782b6890b197424244f5817613d239bc5030e6d0bde1558892826f0bdc09b4055816e0152034c5af00d1268e0678a18932717ac4c941e78172079a18fc323055d05d618f81748dff0d7437f47cb8f9609da4d0c64f13fd13b605b84ec90b7002c2e742ad8b222d22127c2ad049d107e20f83828e8b195c42d42778ad609da2d0c4fd0e890bfe2b682fe8667168419949938ca226ba365c6c30c9e1a0c1828a26842b09ec38c88ae80db26cc1f78215013231b42ed91e300d9080611082008ce3072c36585e08b63173c338860c80db16c4009920100da2fd24c8c003092d136e26d83b2931313e40b44983919626da4c0c007046a026a4bfc003008d157e161855f03b51f7615a86848c6b1c3c3ee45998b2e166431a458d8ba634520bac58d02e9)) (q (ReplayFast.packedGroup 6 0x72c34346d1a02e00847b1447f8f523fc21e2c15b050e02145358395150e165c1b282ad05720aec22088db13d605a21b2cf5d0032355a1aac15b050e02147f38f5316ba3f2c1568b5a850f0d94143901500363572143c36506aa056c1b2828504ee0f141438451021611fc56f865d0e7a1b4428d82c50ebe296c1368ee3003634723afc27d198e0c0c1828a0f132a2abc0fc814c8e7b353c393c01b1fe11b46218901688ff11444aa8fe31fda11fc5aa81bd1fd22e2414487f9106a26b434e428786ca0a1c342d00f0036355a143cadf010a056c32980b91506124c0478a9507361d9c143856d0d061a242eb8cc70c2910c600d8d5e878b2da41b2c27702b602141b28fdb169e40cc1568a33204d0d9613b815b010a10c434283c502b60d92342c277010a056c21886850da228cc7758ffd04da29ac1ca8b49150e26cc25281bf07ea37e40fc81a30f3245743ff83a508ae0f0c23c83708da328cc7f64685810a056c218845102160a1413b8fcb1fba2ed46a58dad0da2107c33bc0171cb510c60ad808508621a1433b8b468d0b02147ea8677899e29aa218c285055a3f9c81484311aae005c731841f20461c8453583950ab22b7c5268a91021e00ac49c45938c8a183a23fcfe31fda25245aa8e5d046a3fa223ec02108f700646a944639ec200646ae43c594d62a1c25283f50ba6090c818436588a209dc0428bb51fb20e5476d881111cd056e042815b06b228141aacb6903ff174c809801b1ab5056e436815b167e05ce2e98aa082b70214436815b08a212742f5886d139629ac2ac8adf072a264426a8a63021e07fc0b487a70e260fac4d5861306e21b742b480a082b702141ac811916963f5208cc6591395021608c845106aa02147e7815b02e6042c60083651ffe2dd47ff82770532210c4469005024a0fec44485d30b86401a1b2c4d7125e118a0b9c47b02b702141aa811902b63ffc0b98b7520163ffc7f78fe108a209dc14c80a70436244c5568c0707f640120b9c355010a04647e784510b2620fa0adc119010a3fbc13b8fe106aa1144342810b1802402c142882309ae118c26b8f570e8225840c2817313b102162ea808502320d542288277078a042c5da815b125e1cf20adcfcb1fba0a146d688830cee3f34327815b15ee3f5c1b286be878b0f1423dc63706a90f1633b8355023211442c941838ba23fe20b9c0dd01be4942042c5d502320d5422882771fa2135c342810b176a0d6c04285c30ced02167e68fdd06b63f2c1428dad02e6396c0c182dd13b23f5c0ad8fd908fe1ca456987a3010a076a0b9cfdd1f9636b41428fcd17e62fbc03c874112c2263c0c287391fae276455886bf02e61c9c23f847b08fa219c7ec875f0c9e0f1457b46858d6e0d5608c82770d0a2b6c2ea900916e2402c4a48b5506aa397c5b3900496e304643428adb0baa40247f784af08a2174c803865111260adc15f847908ae1fec40087a10f7a007c12f8e5f03421fcc0ec8fe096db007c7344b6b86f62e22563c223158d2b6e56d868496cf0fd411a82a08e7b007c72d46858d0a1cf42ea8ffe8e7b046422885d516ce042c6008b6b125e1cf25b5cfe120122d9c805828510462dac802898f0e792dae39086ab1562086c35681bc85d30fc41744b6790da20fa551c9f717112a866ad80191ebd1a1608c8fcf1fa21a144978a128d0b3f3413b8fcb08a21a1408582851fba2ed416286d1131e284e5098e5a8da33f7455187ed15620fd4526921a8d0b0d6c502867683cf0a24623411983ce046231bc65523ae002413a8201121604d414986d08b27195436188930e1e1a1433d8bae83cf164c0f3848d16e5164e0f3848d0baa2cfa246c4d10b2502061af8080887f1ab431b41e796ce2dac0f38b6d16ce09dc5b88fff06be10fc3308653107d10fe1af843f020620fa21fd00920160a144118fef200a1c841fd87ed004214247ab8891107e402480590050e42194c54a849108ee123477084cb149a09b40b48aa114ba192c21f8c6896eb00847ab41e796ce079c5b542e988160ba20f3cb6716e220fc32981e716e73d5c00c8d5096e317545b34b6d96ce02345b5c5d520052d9e7e78b670ced1aa63548a348ad72b242f4864515be315405c84cf026a15ac38d860c96cf3f545b38b6995b63f423f6c7ed07512d9e32981e7167f2cfc7a84b6382d20e5c5224b5f899a23f25aec0211fc52d365a68fd096b7174c7f54b578caa272a5a6c0211ea12bde6d683a70fd61ff45a689a495cf09b412e4a8f86be195c33046b78caa1f5a08cc6b72005023e249808f02320dc42c78ae6832f472c4c883950bfa192c57b819706e10ab61ca8493151e2a1c156837096ab0fec1aa4b5386b2148a5a7c5d3205d2d2e5028b478ba640925a1c2a1186e0cda33fc67f0bc107060e0809a967f00646a54b2783e2015a58ec4cf168d291658e8384907f174c80342c1899e0b0405c883e8d6f17547ea46a9845a156e19b86a9054109de13b82bd20022c9c2ad82770c4f2f2448582970429156e5938b4b203e09dc6aa8bc90ab60a4459f455b838e2f245a883291fe60d6c502902105120abc0d6814504c60f3c09a825d0bc22b243da86b9203620d42ad42779fa62d0c13b86b71aaa2d3c269c6c30c9e29ac5a48a231216134c0e486d305c61b2a13bcfd316862d2c35b8fd31dca2a1c1ca8a6b203e) (q (ReplayFast.packedGroup 6 0x1fac8b588510a9d26665e69062886b003c21a42b3856631c4140440b8742102c316c1c70c162f240dc80470e8a25f456f9223163a266c3668ab90c5a17824becbc9038e06e419486d705360aac15881ad028e081c11b497b87ea2352205c08d08150dce24583728703122c1c048db92f625f2242c3610909233e2ea89ac814b0f6c0524899867622623adc5ad0eb51bae375922287a7233c469411387a6044a39bc48b11b514a62f68a3689b716b439b445d8b1e14a21ecc54113310a9e1ed82a682070d7c08143bf87b20efa14fc45d09b506360c6829e8ad702ec2b54b638ca6124442484bd16c525f60278bbc8d8b25f454345639322013c36282bb055a194c57c856a887f08b42b18a350bb610fa5eac0171ac92a9e2908aa697a3174c7e04bcd8ba64492590cce521452b662e990ce8aa31e642a84a9b8ba2425a212c4cf084a486a540cf7b126b00646bb48f1953623520cbc2ad032e0aea2b5c9350a5623c2205c40b0ad5280646a834f0fd6086c8b58a00884b332c2124679a0ba1194830440b8172133c90d8ccb074229ac2058425884a19e4214456b8ad62b641d08b2117962a02590c3a116422f2e156804f177e2f1e32282ba8ad715ac56ccad9123f007448f456b81760e84426856b0c2e2efc5408b21803a00645904bc38d9a2bec0e581ba952f175475446a1851a2c622b5c0bb109a0e84305856b14d62a1c3508a96958b174c7e3456b8ad62a062ea86f3958a34ea2b5c01d0032344c379858d092302ec29584908817182c2b5840a916b22d44128a80978329ac5438493099214fc2144bbf94d62ef65438a97899231745c08429088205bc15d46a1961602ec1ca8a6b150e125c26488db081600041b8852b0d4120e641c880e881b103454b4ba3974636625dcd10d0c8638ca5d9c5430aea2f8a447c51d05862cac40a888f10792e7623c8b9c975f469c04d4bab83f233125d3c9c315392e8e3218cf49743438405c8f8c973f36ac00c8fae97370e545cb82bb117a18246328370921b2e5c00c8f94890b2434242848121ed2d8e2648b62973300647c645758e9215d435941d384da074a5cbc947072a0d6401d817714ce14c43f287490aea0dc20e9c1d303452e4e50290a48ae300ec29e817f0265126e2b8849a971f14c421b4b8ba20a21b488f46f58ba638b2193c6f5064e1bf249dc5d512751e662ea8798970f175486b4b838022125a5bfc4af09623e9259ccf230c863772575c5d51a491cee31f86bc8e6732cc57587228def174c59c46358e1e19442f582d7096e1ccc37b86350e75161665983270b0918d62f586510c692df61fd871693cb12944f24b7b8ba617548884b798baa36625bbc02f08e52dd62e98f0c96e7174c7d14b718baa3e725b6c5d51e492da62ea8ea096cf17548864b5d8ba642ea5adc5d322812d3e2ea8e9e969b17548804b4b8ba63aea5a3c5eb09512cfe2e98eb09627174c87748938ca2224a4d6c35b0bd626b257bc5d322210bce17986590bee216a56dc5d120b52a960108f8a80cf21040338748919f01ac4674aa199a239c254ac5d121052a462ea8dca951f17547474a77802e35e2531c001092d283e2ac8904935b174c9098ea481db17dc076499580423d924aac5d120d5244e0108e5291db3eec3c48fbc8613174487b412381723632076c01101da048c18448898baa4352441c5d511d920fe2ea883e9087174c71d483f8ba64462402c5d321851e662e990a48ebf148c6c7473d8ba6388a394c5d50ba63a92393c47909060adc88346d183f209b4662468791f60ada342c5d31b5519de3de825c8aa709b4791447d8baa441223dc5d3226911be2ea85d3220d118e2ea8d9687fb174c87b43198ba644ba0b9c0b90c85056e0088618810b0ff4042815b0632118c0b98359125e2d342e1846e88c7134c5358497150e1274000801109860d5c2318c5c87fb0c64547815a82e7021418c817302b60d6414c8843111a0ff41b2846f8ba611bc00b8d5a86cb193c1b2446f8b86399a1fec15b06320a644468a12863305cc0ad808504ee154c23d83fd08de11f4354831888fb11f400f8e6b1cca2d54731446f96da40521fec55308f619dc042815b0ba60ff4329846e8cef11ec2a98ab51a95154e042815b14d6125c54380010022165c1ab846308520a1c29f8a2308ff19cc237447d9aa6005c730447b925e056a231ccdb111a103470081fd048105ce07c8173010a056c2fc84a90fe6174c1fed013003e399a07cc08502b603e4042815b0bf212a43c88287857629ac24b8a87088200042cb8357085105ce0ad8d4b0fe619da0adc17302b60a1a1b2c6c30aa50a1e23e8f59003634ca0adc277050e05cc0ad8085009e1a1c1b243558032353a143c15b16ae02120b9c15b010a09dc053848d043612840b98b57050e1a141aa801b014e086c6af8aad07f60ff46ac8ccf1a050d5680b890f14ee22143d287a30ffe1ca490e8b5920250a1e6a784a10e4d05ce0ad8d4d0942006c7f1415b850e118c143815b04ee05cc228810b06aa1b4426f873d050a11ec257847f058a146c55246d182b60a1c0b98277010a1a1e519847f9ec60f1600c8d5e86ab3f2c7f68fdf1ea612cc1468b8910021ef4589825c82e70f140ad828706aa2cfc23f86d10d0e05ca23dc47b1eb11b463bb900e8d0f02143298493011e1b4416288050bba) (ReplayFast.packedGroup 6 0xd5614d817d027506c65828f7a83433d4c7b183c50109063e04681a1031e182c1178bc30362117c1aa81c717922d442f082f7043618fc0d681f103ae2cdc3cf87f50c46174439090fe86ab06840c7822f0b8906c654d908c831f02340d081b10c1608bc5e18109031e10d40e38bc90bc21ab417b81ad0c120d541d685d1078a30aa1d6c3ad078b0b1465043ad8032368a1aac9350c52174486790bb1c1a36047868721079203f44a0418f8aa227b404180bb17820a344cc8721058a47d421280ff0f6a129428487f524360e14424875b08e20fd40c785c916161882117c0bb16c6020a0d8c0bb010605642e483ac8343065c1aa81970106265c042808d038e2f245a8828904620a6c61f8c730bc206b438e81f1141606845968ca1058a0f120d0d00b18163f820cbc111036202340cb81b1011a044414281a1045e11a47c78f971f163e6429082c90d56175410d8b511ecd11a61618ca10c060b0c650840b08d212ae5ee8f6c88d30ab4773440b93aa3e9a156c2c30c2e1c84500852107ea1aac90d83830c3a29342ed8ab2845f3dfc7bc8f871f123dec163872119ca14841fa86e12436175442584a51eca20d43c541b18222020c20981590326172425e84c90ee616dc17841a182220684046819781060e545358a87032e291423483eb045d06860d082ad03623edc25541b1855a06840d8840b09de00646c544ef8592148434986aa881705ac0d082ad036200646ca42ad855a00646c142ad834205ac156840b003235d2205cbd708160b1c390842501fe12942e885211092194c85d440b803236120d0c1a1081512ae00c8d92880f086c1fa8bae8583086c1a741a1810605ac160840702220a140d08abb02d6020c160840702220a140d084758baa117a0d0c007051a0b0c37d87b904c2086c3da87bb0f6e06f45708835109e1ab414d83390656209c04d83f50342175400c8d730e42109407f86990db629742558511054506868ae81a120c6235482c41a18342006452e87211b45101e20382ad110217544d49045154e40ea160c2c1081739345e042c1858205ac08882850816117c30b85c50baa194c30590551ac63bbc424810905921c8407e8a4d1271117e00c8d8688170b040b58111050a0a3416186fb0f72086c0de8ae10d5a0a6c19c827d0816175400c8d69154e35ca205c0191aca368c0d0872114b90b0616084078c72429a160c2c10b6640d2160c16b055a0ad43298849094a17544d4842520890ad62e885d520810ab6088882321524234553909e83630a3416186930df505ae32c87d68107101c156840b0172133c04185590582332c3ab86bb07be03d43e682b502d606c2212c7210da9101e041840712f9102e2a0804310321baa203c745008e020a1eecbbb0a861612192c1b117a61b1c14042b38ba243ba156c62d0105048663682b30131020e04182ad0242020c2058e75169602345de42b9802e35a2090c083055a0484041840b009e005c6da412181060484156c26711b50486090899101050486346808307ba02341ca8bbf055a1d5c09082b914d6158c00084bd099211a422f8649064a05a42bc837087bb020c0468bca8777101c57840838106099c467408381060eec1ee840b1cea2a8432985ed11c50f761ee83bb17bd0f761dd840b169d0eee04183bb003a0f7421244618bda13ba212c01d0006102c2128f6c8777020c1dd801d07bb0b041ee86f68583000c00084cf0582332c3ab92230b92103c3758541135a0f7a1ddc01d08162f721d6c3bb0a822124277847509920eb42d0838287bb17b428a426f8f7a098204ec26f04da3caa041c8cf0d22020c04e90470bda13bc3298cbe813b02745c343b9903a178204ec09d151e114400e8882813b2134086885d151e007458485b30baa3e2c4118bcd21b5020e5f080830772027472843b981062f842ea8e53013b2c74550408397c20274041905d1ee22c7454a41638f7a1a7a041c8cf0106001c2f6833f081e182c1dc4083813a2f84467869106b62134086885d001a0a140b183dd010626747a88bd91fb5020e16385a5043a1bec14481bd17d60cbc19884611eea1c8404184648b4b3d9458e89b487bb3da481b882324460fd433c41639eee418c58e8cc8813b2f844678163013a02e42d2409d821a21741ee85d51f42428c8028e21163a027488f416397c2233c34889e1158a175405c8451115a224413682c704be1edc3d08c0d1ef6058c32986f6958b02e42f684ef0ca62b124f0c84d021a21741ee8be50baa2f9a041c08313c12f9e4118be71f4a40248538e25163a02748914bcd979a488a5f3c5d317ce11941fa8017244634ea5f3cf7b163a42925f2c5d51f4e402c8548e27163a02748924be1919e00745efc5ed09de194c55048cf8816233c82c840b1cea00747b68b1d1761233e20588cf17bb17545edcf9d163a2bda5ecd223058a2f361fa8464919f102c00e8b4e8d231a442058bcd119e39d25e6c6590582102c00e8f9d0baa3db25e0c0191b412ef61568bc096e70b1c290883c961718fc2b94ab98ba24322156c653055918a62e890cc8ad70d6c8df42b98576472c1ca862907050ab615682b90ad51bde37b85d516e51bde7b985d11ed1171637b85c495431ca455048db91b629aa51bc5d321f9048615d812114d6192439b456b961615aa4d6c50501e9153e29088d5058e)))) (q (q (ReplayFast.packedGroup 6 0x647d18559016e05dc5e1804b144613542d943558076109c1aa40cf8af20e846d083b7019e36742fa8711010a174c4f9856b1b3e194421f40cf8af20e841ad85d31b3e322c6d1851b125e17bc68580cf093218b404243b79b4215e46bb85d31b3e21b46d182c50a3619244dc8d9d1a762b2432285e918aa2b7c09a87190c1e0edc30646498a361c840d589f70fd918e66e9886d1ba900f666d822b111a00f407887ae8c5b086c02081288af3107c2a785790c53298c1ab45798a9e107c1d0892f14d62a1c2cb8395009e15e2143c35b0bf21fcc3a98895050d15de32285770f81180e2a3856f0261153e20f81d10a9d1676027849700020d5c5358a870b2e0e542bcc35b17021b142148371230612743398660883f1674027841f207a35ac07385791322125c0008017003239dc7b7817715be2e5c2d084c52102177610d828906d1172600a88408b431ebc0dc459d970615e6027841f1ad6039c81e905b0196174483e857910da3dbc84084d715be156483f80171cee263c0bb805520f61314252872105121a7492c91f48af3013c20f89da898700ec261441f8b42107c07385c90ba62e0c54383f514d6165c4c88395009e005c2ee81f90c0609b457782c50b3a10343059147172e00642bc460b950e0fd45358597072a2d2417181bf06e2068c1e187468c07013c7a48e4b10da10347a582e3058a0dc41e182f48bbb2a1c5358597072a013c71d8dd1081a0b8c00c83711bd60fac53345c98b42107c073804f0baa174c88c886d223a00647cf84d715be156488d804f00323e7c0888891058a3c9c136801704be3a843da898f02ee015441a9117138a13122d9cb8f0ea9168620f804f0baa366c24b8d2b002209b467b81f90ba636ec5a48563037e0b1443481a2883f153c0278d7d14d62a1c2cb85d3218610441ca804f081a0b8c1b883eb14ce0e9600c8f80855b457465540e7855a039c027903d074202146b580171cee2a1c1fa8ef71402420443685eb124600646628f6f03e2299c1f585a481cf0e8404282ad083e013c2d080170ba632ac3b6915d072a29ac54388f113660fd42cb859d074a10341e1837108f20b8c7a480e71c75169638986128b43174c655856322ba23c220fc2ad07420214027835b0b423a1c20f90c10ba6430c5438a0509a60fd48638ce52189168602780171af91676027835b1d7e28147604579809e3efc4368fba8ac7013c1ad8dbb140a36fa156c3a1010a153c027835b1dce158c6b5905b002e39dc4c7907b0ba241f45029081050a00647b784a1055a41fa2b1c5d5074202142a7804f0ac63a844c791171e4e013c6cd82c306b609b412f87b70032213c7cf85d30942446488d8a05075a44722b1c04f002e366a261c1770f5d035e479890b009e193c47e86c301ae1ac4511827d0606299426186cb0ad204e22a7c54f0ac6013c2ea8579125e39da2bcc04f1d2d158e0278c8e8a9f013c6cd90a1002e24bc75044cf912a2a82266c4a50f1912ae322842888d3372c4208de4870f120477e417f88022b4a04ac03b009e10b490d809502fe2a720b5c89502d50c9624082e9858e20da145c481106d064e09a82291895063e15b8b9d112505664f2854e82130b9c1748612819f100467240838282267c7b2404f809e133c041819302b2063c1458109019e05ae2e885d520e9033e084804f019e2f6c82c41098212013c58e8159171a0e840ac8083009e133c2ac921b00aa02141fa8b1d08d205ac2e885d5056a2804845410982b20422145c16b009e02e426780830ca60a2c239845d17f205dc0174159809e133c041921b0ab22d44048899a821311a4027818f163a15642e283a10106013c267922300aa02141fa8b1d02d60e1c084899914022c82084c16b009e02e442690a71402449a027c08302b2133432b89670e8a0e1c1c285791212013c5af8324809f056432b835b0cc2020c0ac84cd0326158c0278109095515e60ac86570fad0c962ee83248ac7056432b86f9010605642668385070e1d144b38657011a24245af86c70bba27240418159099a0e144b38657070e023448485dd0e8a2e941fa8193010a04240dc821b0ac63e641a78f788ac7153c7738f888213020c0ac84cd03261d145d28085009e0e1c0468b5f0c1604244b08741030a171414182850ac619a441185d51351158e00c82728aa3175c30a45159f3a00646cc45118a420b248c844ef80323d92264c0190ded12f600c8fb883df055409c408980323e9a03bc08900ed00f601e822b111a2b840f7829a88e32ec482c415982b211a6497808287db0a841f6870a831f063c0414435949a167490d43278cb22eec2a18be30bd61c243898326875b1c8454541a18a12161457141598106063c041898f02b206847c980191b1d08be0b08033013506860ac81a11f063e840468fc3058a328448e41a182b206840468197157200646e282c5194217546b641a182b2065c11781a110da0eb42ea80191ad90eb60e38ca11dce2c3a0d0c0191afd065e00c8d9c82b3020c0ac818f881a0e545358a450e6e27aa0acc197031e05640d08f8b1eaa08bc178c5d11f2905663058083082605640c983bb0b92132417841a1831e02343058197034208bc5e181b10dee071c5e48b510bc20a2410d82f70c7e06b40f883ad086a302c7e4443596221c841628623104a07521d6cc0b1f4d) (q (ReplayFast.packedGroup 6 0x10c3e785450fc9096656683b7087a17241d08259010a0fec00d8d6b1ac614745b082c31ae20f848d242598b921a4c2728177003635ac6b185d11ade096414c85b10c9e1b0c07982b70e1e1f7212cc3fb074209646b88d73095e28140cf850916061614443469382322cd22e4c5c90232142c5918b350036358c6a585d11ade0b0c4908d730a3e208459e8d708b93142c2e4843c8d230b14212467982ee2dbc44b45c989ca04642e4801b1aca35ac6b18d1f0cf212044ae88c91ae61424649918910421c041318273115e35c22e4c35d0b9119e615f82c5084e15146b9466980323dc22d1c01f1cf1046608c8acc8a87251c03440f78cae0a6426880f686e70b243f6411989560edc08c843c847b007c0108e508233168c1b9823d09ca0fec2a18085091a006c6b88ce5023235ca2a1c0b90c860fec1bc801b0cd209cc2a1825f0f7629c42d94543857e0b1421385431ae519a605c849311fe2f8c4eb85091ae619666b88639858a1c843f6460b80423db21b9c3b7164608f42d1860b06e518861fd84af0e9e11e445487f90ff6454c3f4882f1015182e1ac8453087e0fec1ac8379095e2d840cf80850a12007c00d8d05087a210400885b386b21acc2db877913850dce2d1823d06e6006c2d8c3fb1ae62ab4010821b014e34d22d1c23d0a17006c6b4438196460dce147801b04b335a45aa8d70847b2b34255850b0b460f6c2f6865904b208f41c080010b5e0dca2d1c5b302df05bc1ed82ed014a112c1ef8a930abb0e741b8450b876e0f6c2ae85a30f9e2c8c3ef850b159e16c42d9c03f09cb007c27245b185da142400d8d1f1a9609cc24185a985861dea2d1c55d16460a3c00d82c51ade09cc68f8483155246246a585090b4515764908b2306b217b43c4801b1ae635c4162801f095e34140d5803f0881144e01f84f514b1142e00d8cec89cb006c68241e382ee043c02581e3082e13620f1c17700aa01a40f180f289bb0a641b244ab8036358a24cc4af11bd110628482ec887f006c6b8443d8036008469a44378006001c58343b780363582171c7210c4229ec31f8701018505be1ed8493124a0efc0b789d085a317b401f84f507aa0ef2094cd0b003a1bca01ecb41074d00ae1db80cf025200ac00b8579074245242e980851466033c24b801114d62a1c2cb83f5094a298c2bc82d1007a1034136801114c626441ca8019033e14241718437195a299c2138155087319ec16d44379be23f1c0fc860a85c7433c7c482e302ee28f2168c26d00220fd453189911d8a18e45a481cb039200640cf8e590a12156408787a7026a1d3438c8e8d03f2182c5778441087a14fc15f82d10c290ede06781290056005c24b801114d62a1c2cb83f5094a15e41d084372292174c1db8084886f28cc2bc43b794c626441ca8f4f1c9e1034171819f06e2142400c87e502ee3b621c6c1f915dd0aee2ae855480570e342e9826d0252033c2bc83a1009e00641db899f010a0e544c88a6b150e251c252859707ea067c28481e70506127415d8437172e37bc27d81f9173624640158a06886f0e8425543b78ba6033c2bc83a1009e26441438a6b150e125c8a484a50b2e0fd40088085033e14240f3849d05763e143228b9708510e3609485d30742033c24b801114d62a1c2cb83f5094a26442bc9149010a067c28481e7057619143628b9700323b5a094c0cf0ba604a41c6826d0af20e841db8a3314d62a1c2cb862906b6372449785ef08522e0436285b114450ede2bc83a11322298c5358a87092e452425283f500220214519819f1b92361467e850903f22bbc30582bf088210f429f8a7902710e362bc8a331a6104a62e980cf0af20e84094826d050e0e841ca8a6b150e125c8a484a50b2e0044042838d1022116a1c6c5d313220e541b083a1009e0de4284850b0a26079c6c08cfb05062ccc59782bb03f2064432286c5172e2e6c26e88c3140e13941c684390b51079e531899106b62d2450a81cb0392065409c813b032f0c2c19980a0825321b469740cf8baa033a084c42702ee290430140cf8212033c2bc83a10ba6065c09485f50e2210fc4f98084825315e406781090ba6065c1db8041002e24bc2f7874d04023aa47518ea7025208a409a81cb15be06ec0f38e52876f15e41d0804f010a300400b892f1d523a8c75383358e420b1c67289f7114d065e2fc87f3112a0cd2084c0cf032e2b24027835b0ba60edc21b8019002e148c322898f0bd2196c53a86711ca631544888108886f15e421b8af915920e84027835b002e148c322898f0bd2196c7548dcb0aee0b1428d81f904321da438c88ea886f263c00b8e80876f0d6c50a898f066b005c7524197819e15e41d083790ba60edc8518b8b133e44840cb8085002e3e84751855915be02dc19a43b7819e15e42e983a1076e429c891899f10da02148938bc1002e28347d28ea70ab22b7c19ac17700960cd426243b7819e15e41ad83b7086a12642d9862d1e5e09b400b8ea90032102c2ac8adf016e21040bb804b098a129426a828904ba1ed43dd88350ffe1a6c22d86b90a12288c21b80148c5b0b1432445b3a152005c7408a810ad7156456f80b702ee012c26284a50512376224cc5790742013c0428823050a3004085899f15621c8485443b78af2174c1d0835b1726267c042886d076e005400b8729108213221dbc0170e52) (ReplayFast.packedGroup 6 0x1040e8858904120802039c0c90bf601043c881e9067e18bc039801504a20434826806b208d01ce2fd837d0b6a01ca128c01512561a5a07dc2d70572032407d814a829316442a340fb87220a940f48245081e0b7432f81490a5e0d1c0b4838f01f505262078391008205243f2825107ad0b76122840f0722283c0a4852f02d20e4c2ab42d7925e032215cc5a320ca359c55a823d0191040616282b881930f4408080c913ba15e41c38af52296146c34b82c50d7e0b7416b43878af228cc57a40c987a2040435380c9209a3bbc82a8d63208e1204569801907ea3d9c4e3856b20a50326353803b07a204041d081110a9e0e1c77690451ac240dc193851b1256120464e80150ff61fdc024884f0ed613347b280fd01921e6c0a690410db229ec38f80d720850e1e2a783a10c0618b435f84790b8210941c390608c07418c6b980cb0c06133601d835b02ee1ac456f85590a1211742a3856f098a0154098828909991a9e1e881010d4e413451990548d4f0f4408085790d4e28cc82246a782020f442bc83a109de28cc336cd730c0700647bb44ef881a00ec05b864302ee16844e1868104361074262828905321bec15f84418c060d521e8c1010b463bcc82490390b46419c83786bf090641ac6b38ad50b4641bc16290670a360b7473984dd20da0ae631c83d10d550406220810102970ae473a410193ba010c08085a30b7e2bd40a58d61206e24ac00a8c1706a21564277414b82220d74021866d002a0b1446483e3182e11841a885090a5e14ec1fa8c650732136c47986a70bca177c32d84a5039618fc480814b0d161c0436f884b10a61fd43ff8cd908b639da34bcbd51ce119b6006891f07a504062d185bf0086036e08082ed0cda036a349c10114d516fe73980171acd12d68fd8c1700291106220803b0b4616fc832903b20e2412c77a907920b20b1406584811ad21a4c7b6870301fa41dc4b087410e721a5c22b84a5096a0a243d989a120e91a5e77a904b0b4641943fb876b0f36035c83a4693a0f2412c81d82c506b6416426b86b120ee142447c91b1193916fe4cb85a320ae419c03584870a86412481c82c51de612041ae80150bda23242848c9d23121fec4a8884f0f1223e483642dfa0da098c16f89508a87265c83744418b461104832903b209641e44c88d69058a00ec32180191eda05dc34085a10b7e1312220c1110b46110405b869308260a942a146938e1a19022a1c391243601a434b8a9c888300ec2d186b90d5e110420983830a8609444e9869288833bcc8249067207241ac05482c5090611048c446b98076168c45582ed13a20f6c47d8d670a5e102427a837100321d9c28284ed1ed51abe321906f1ae6104c1c8801913863dda349c41307220e0c1c981688cd319a46b6463189fe1aba02dc04100b609060bb824088870d7c05c926483fb08ac49280b90c86090454181fd0379090611585a080b705dc1af8841143e0904221805b084614dc3a445a389ca24bc033451786be04ba26fc0110a2d0e0605c849311fe2a0c1df81130a6613040b4424b80323db209bc24b026e421403383810682168a1c0c5ef00cd04de09b824b00ce007c3f98e78826f092c83d84af070241cc09b8067210e252428d8b890ff61fa453f87aa8703092c033823d0b450b5e2408e3e8497092c272429d88560a3e2d685970b3e012a125c69304961fcc033424b84960e0213ac7890ded092e033823d8bf61e4209bcacd0956019c1258137047a418c010800704ea3da211ed05b047a41641fd80210a362d541e99061058e2df43f58ad316b2337211ed05b00420f4c28f82c710423bc48308aa9167a417a09bc24b051e04dc11e80211ede001c033827584ea0806100819395be064a11ec02100ce04dc2fc800b0a1647741fd823d16fa14745b087eb1dfa1ff4501845912ae422211ec0670bf20de40428a6d05ae02dc31a84af09be246c1418a610c62049209bc02100ce17bc09b908110ee234c8388b91058e04543f5878110a2464436f8dff0e020fbc47a413780ce17bc1c0801f0d7208f45c882c70d760fec5be8ad30fd61e048b58851023a155413086df053a04da35dcf6d0f7e39d211ec085016e0d0411e46b99eee1efc73f415987f60562147c43704970a3c34984e480e300441f789b3041a11b412580708d2710f43df80668cb316d42d68546851f019c14787f309c90a3e59a828f1646006c6b98d710973147c1638820851f0a3c1c043118b1e151c2da84d8851f019c02285fb003625e46a5843d09ca08ac42c817701261024188406780ce0a3c05c843c851f019c1478692884b242c5134327a06e01ac81e428f80d62c8a12cc4b9084905961ee832680cf019c566406186be4994030816480cf0edc272843d00ce096404683fb07420a3c32c808506e6006c2468d708d6321041ec80148cb30d7c420828f07f6054c34c8509003619646b1469986be1a621b9c7210a420dca34cc4270e920bf470182da8b9312e4348457591920052268c35f1765059601f835f0a8205dc3f2857502c9019e033850a87b305dc01984270e920bf402d82db0646024a033c69300ce0962030c35f0a82018465641538cae1344481406780360d7c2e88d6f0ca603a2030c06702a60f6403084c109e916c63e3809107c116163878afc86c712bc22b87f90ff6454c3f4836287c3))) (q (ReplayFast.packedGroup 6 0x477443681770d02156426286cd00aa0a5451184d505ce1d541b685a481f701cc02d8403049603ec4c8805b1a3e2e5c69a8b5710da35c41398d6f0906453207dc073132203ec02d807300322e5c76340fb80e6264402d80730806092c5ab886d01db00641418643081a0e545358b970dae22f427d8f73123602d463284831252009446640738b46359c0398ab4819317444f1407380b61fcc2d190671de6016c03980c920ae12047e890670ba241ac490906511262b4433d82d905f6235a064c5a320723f44824906700b603240769065002217ac1f7920108f216042548950819340e46fe82c31de603ec832851d019103ee6fe82c31de600fc1768509019346443bf87b70ff61a7c22c895720d501ce2d190671ace032482b806b00e62b54056c1770532269c34084c680e7168c06490571ace00647b5807315be03ec2e6816f0cf6065417382230c9a02b40e4825a82df168c833806b084e14f42e886790b0a41aa07dca0512a901ce0bb85a320ce415c03580730d022b1c0ca40c98222168c6b382090b46359c56a864300e6190c0bb83e10bd616cc37891ca80e705dc1f0803b026204ec43d830b0a7a0c1c2f5860f0c26064422384230859018629080fa80b7168c039804f1ace2ad403085a300e6013c83790491de608ac02d9057047a41940648fd1058e148407d846d1bf903ee53f8c0f232103261158ba508da005202dc0610b4601cc0278d672092016c11e80fb009e41bc7e890650a420b1c77991910efe00643db8f6b0aaa07f44a8405b809e168c6b3823d00b62b52030c5a300e6013c6b3906f209240e455a806101923f4400c8f6b017203dc836816f0a1214848328575088505be16286ab11f2086c42a81bd0f7a11aa064c073009e168c030904920de359c81c8ab5174a0054064906500323dac0a9869920da04362848100819301cc2a088c880c3168c039804f209241bc7798d6720722ad40308fd10106419406480fb9bfa05cc56a40c98a420b1409f91910abe1e043c187eb10a62d9446a4083807e05ba030c0bb009e40e46b3904920de018483280830a12032483680f715a903260808ad48107013c34c8ad480c302ec027806115a901ce04189dd010603ec03980c9176a092c57a8085021a005c6b48335080223640bf410d810a39d419a891f05be39f2064c0831932020c07d807301922bd408682d7058e147c2fd804503d20cfc10d83f5103e0b8c00e81aa85c739c473e814105bf128472842d78d2603ea0d5c01702ff35c42508d34821b01cc0418a128193020c07d807315ea284c28f82c702fe1a4c0868017123e39c47288c9d09421fec0648e7c82ff358468f80c51a09043600b8e3e810703ec039810d010641346b1817f209606ac4979034835736b4324801920a612847b3417fa09a3f3428f8d63082605fc81a8dad243612940d590530032271c7b34083821a03ec039808302fe021412582c703a21e44446828904c21ef44a98588849715e483842418e32184a0bfc5fb08261d9422e886e810703ec1258083083e41c2041c10d00e6092c0bf80fb010a2ed408582850482020c52990588107267c0419036849705fc07d803f08260b5c125905a85af03ec209817f021a01cc16b851f182e0b1c209803f002a47ec05e80cb138e3bc46fd906105bb46448e288f885af104c01f8fcf0497032c25a417f81f605fc20f88ab20e105fe039810d01f622ac5da817e8483021416384a1086a2ac43909077133e410a0bfc08502fe3bb44cf8ef482ff02141638aa914d6452425290750356134c83b410d925e415484080731fba03ec2d19045133e150c83c40c58a3e2b5c10e87a50f46157c3ff916b08b203142aa40fb8b464124779906f20ce01cc7e88d67021a415c07d8ab4821b2aa4835851f058e120464e848919261fec1318701109e23e4457906c81f7168c8248ef320de01cc7e880fb045605fc832810d1bfa190c05e87bf20da33940de83f501d627f20bfc23d01f7168c6b38ab50b46419c0398fd120de412416390391de62aa4835851f01f6415c2408c9d0d7e1fec832884f11f22cf483640fb8b464124779906f20ce01cc7e8903901f6419435f8479021a056c6fe410d8b4641bc8338aa920d6359c28f82c7232200643c18f6b10a613741d6906c81f7168c8248ef320de419c0398fd1155241ac28f82c7007e03ec6fe91910bda27443be8783009a0fd43fa885305c641b207dc5a320923bcc837906700e63f44554906b0a3e0b1c3219193017a11e426e89f120da1fec064c84f11f101ce086835b00e60324020817f209a3bbc82a89dd0a3603ec823806b193a47ec3fd8015109e1f8c15f88f90ba2414c2e1905081f7358c5c180fb041b00647b3417f821a01cc06482410222010416b8579049624bc1068d1f1aca3414240817e841b146c00b8e711c7e32743fd884f0bde1f8c10682bf059623e44858e7c849735cc497824a85af00541ad892b001a359415cc01907a50906039810d01922e0c2bc8a331ae60904125c0171cfd090607d866c821b01cc06485a31de6412483790670a36043482b8481193a1fec40087e9109e1ef453f8dfd0fc60afc64a88f905be097a086c5a31ace005c7398111021a190c104c0190c8104366b380171ce62b5407dc041048101ce06482b901f601cc82590591ad2010449580150496) (q (ReplayFast.packedGroup 6 0x2b407984218042107e00d8d3687a303cc02f813307a20e961d28d7c87a300841c3cf7f1f0e3e245aa8f8281e703cc02f8387199e0f443bb441ba28643ac58c8e3288130e3c1bd895e87a30f44603438784b603ca15cc01b0d91096e11a8ae1180e00ec02f81330d4a0e1c15c40f384b603cc3bb43e19c660f4e3218b6684b702b4099420982ee00ec12d8426826705dc01d805f03ce082421381fd0266054421c43938042257a079c0f300be02b41e9821b07260f82200c02108150e4e3d48393071d0f8605683bc87af0b145b8826d04be1eec3ff8c4308f210945bd43d3815a06f41e8c289071e0ef43d4837b8a3647d492887bb06f645821dec02107210eae0108f9881e7017c0a480f307550ee60108fa68757086c1d54393955a00841c943ab8f520e3c0108391155a0e4e1fd801b1a850e4600d8d3e811302246d1438f8042006c6a44355803636da079cac715be05dc1c78679166203ca0a4cac7037a2b841c782b908761de40a48354871f00ec0bb81e7041209421b6c36d026d0e1e21d8421065611021b6c29f05fb333c21e429f846a2d0c60340b58ab6148a02fc0b50e822b1c4858135090e021c14f805b00be174c17e836d167a42c21b6c5d306da2cf4872436d8ba62cf40548e2d1756404a1a3c01b1b1d0cd659e90a48623006c6c042fd8bda232460b82e71a82105c38d854a853f02d424380870b46174c2ea829f167a0bee00d8d9e85af2cf44cc429f890e021c2d185d3016a017c01f82ed07b6008459e80a508ce0dc42ed8c3100363512106c1f9122d04ee00d8dc8818709b42aa40b580be121c043813b00b602d406182fb15be226c2f688c9182e0f8c17384171cf6184a061c487002a02d609d80b5018607967d580191b4d030e05a8643090e021c09d805b158e017c01f82ed06920f6c4e885090a960fd42b6856901860a9c1b8863f03e2086418085d70bb6079440481b910ea086c259845b0ff21fec3fa87a10c4a44dc85783cb2021079680a8b15216644f479c89171c5d04ee02f813b090e021c0f280150b460a7c17f41e5958e00fc32185ed05da0d241ed91cb0a96196c2b6856901860a9c4e68370827702d444d8adf090e0b5c2f683e3027502d602f8643007e17b4176834907b6152c106856d0ad221fc0618371012f176c0dc407d9f5a00646d4405b80b641a203bc3b90bc5017e02f848700fa021c03b9069167a11ea03bc487010e01f4485874100be17b459e8077016a168c0108bd0810f00fc20c8235012e079203ec05f090e01f417e90690bda238c32d808708f90bf603e805f090e168c2f688e30cb6021c16b8c1707c6105c17e82ff8baa00847d042fd95be19e414a813a85af005424340878bda190c1ed82d711f6157203ec419046a252c15c405f80be1d04043890b00ef00fc1ae85ed182e0f8c4648b3d05ce184c17f807d02a201dc09842df88f2109202fc05f010e190c0e482df05f71754171ca091b2d0b7e321829f839217544648509050e00847cf428780420a1c7d2405f810e0d7424383d90a76017c33c41d38036364a02fc29505220d741ec85ed00be0eac09dc2e70c261844471864d1222196a02fc03f085a017c1de40878bda04ec0e48487007e0d7405a801505ae472c1ce808705da0f6c284837108f2125427f829f0152196c052868d0e8216ec35a828905be116440085d30f7a0974872413b8bda04ec0e48487002a0b5c01f835d23960e741ed808706e20fd423c84950ae613fc32d863f13821a340df81d305bf174c47680191b75074e1768509004211643fc87f710021fd43cb87bd0ba618947ca8ed703a63e1216bc03f05ae105c27a890517890b5e01f8069120a0ef20f1c17d01221a9202ec4af00b904ee2f680b5807e05dc09d852f0a76121c00a80ad0cf20a4414a82d703c608ac2048345016a024c0da91cb13821d7432d42d7815a270c2de81e2857328fc498428780361ea46a48d37058a208204bc097089206e209dc13b04b704cc17e843884a304ec2e3813284570b6c58f420d83ce152c01f85af082e26da104c3110a8e16b402a41fd82ee00ec213841b0265079e2d585b509b2012a0e4c61700b506ae333882a82e7471c53f41658a0a043a064c0c920ad03de28f82dc81b7114c0b24073817203da02dc073011a016a039c17313ba05cc039805b01b606ac2fc8895039222846b241c98bf2005c267416b81b605cc039805b035605ac02288b904a106ae06d807300b6092414340db81b601cc0b9805b02fe066600b81aa82ff21b455040db80e6036c0b9805b0af20e841ca8a6b150e4524252859703320fd404286c50852067c2ef849d0a121b0c0f340db80e6036c0b9805b039224840bf81fd1a96347c6b08d0513de35ba0fec017154105fe021895d04a1036e0b9807314c6036c0a5417380b61fcc0b9416ba0b217e40b5417381f601cc02d817302fe21b42e2417fa09a100c07c9149209505ce02d8073080603ec07c824b02e640ec8a4817e82e701cc02d8403049603ec07c899f02e60726436847082e7100c125899f1dea29ac252886d20ea1a7c8be8ab681f701cc02d80fb209a05cc01d904700d647ec00a8d6302de08320b9c07300b6358c4c88b97041903ee039805b01f605cc0d5cd6510da22820bfd03710da0ad20b9c111057200ec8fd801510da13240b7c5eb06b6) (ReplayFast.packedGroup 6 0x131412887cb07660dc2071c04d018e017c2ea802b01c6366400c84cd1f39038e02f826d009a00ac06380e3058a097c3dd87ff072a190c01d83850706129422d84570a1211e41b883eb0fca07f40f140e39b6e13bc25e40c7932e013202fc04d131e072481f904f132e41cc6b6899f010a00647b884ef099901360268133009a017c0e980c7216a3c14855908f0a36175484e86431c16038c042890f0203030c419919081c701340638101015a3df406fc0191af1031e02f804d0202074c34680c7010a042c66b8285121e038c06f8f3b1e2a2eb45d48cab130e1e0c8ae87ff023a047c46a89e9243a15942c5842f09ce12ec0a080e116322ce206fc0df21d209b42c08cc5090207e488586431c61038e8968f310062437a063c05f009a04040e980ad018e301c144814901c6301c14486170d1a01e411c85d3040a096c28d826d058a0534573925115de1edc25681f3109e1dd437042059f5e193c2ea8b531f35031e06380e39d9e036600c8d26818f031c0de81bb043606fc06c830501c60ab417286430e6a053613682c515da2212071c27d040a05343d2826d0ffe3e340718b88860b06ec0df81bd043643a4136814d1c62190c2ea910a829b07e43ce820481b3174c1b2912a818f04441448149047209f415682e50c86175428d90d1220a09b41628ae724a21afc3dd87b701b2120c3b6884f018e053436f42e5803233ca156cf8d1f5a379c35f864309023e6a13ecb191f1a096e00c8d88847323447d94149a25a437c58c814883a741bc0e990388203013408081339e66419c89990ad21c209b41628aef03f238ac321895a8203013408090b500be42ac28d8f052072423c1368133010a243c06184890f7612043c1909d2322190c7054133820201346bc813300323df2080c04d00be096c0428101180e0a2411c890f04fa3c54798888f0f7200cc0fc8ddc84fb013412d890f050a017c0428cd70216040411a8239055a08340188e1321be00cc32190d1129e12041fa8a7323d9096e12d8100829338a43218b4c8203017c0268239055a052479a8f391e2a2eb45d48f310d7e1c84162851b01fe1fb445386e10ba63b3c1ff83f70baa129c429810110061e0c042856102390526156805f009a08e40a480850216335c142890f01bf08340188e130c861cd2018c07904da32ac55480c314b61e0c3ff87b718e609f4182811d023e116c4278aaf0062037c370885710ce05d20a4c05f009a08e415681491b1204cc5cc414984da0b1412f87b70f422c6c0a442ad809a3cec02f823921d209b42ea910b0c8638c46d781f9003233147d98133202d08e683781d380b6419428d8c0705124124079c2c523ea1eec3db915d0f42213c1d483f50809013602f80f303a602140268239207a42dc78490c72126030c3dd915d004204547c08ccf218108e602f804d01e6074c042868d02162c8c11c8c07199e0a2415682e507563b4c00c8d2a875714841648285069e3e44083850f1b190b961e9841a855b00847df42398d1a0b9411c8f3d1e8e3c641568114847308e41a7801b1b190d3e29082c9018632ac01087b70f0645743d0884f023e235429285e70dc10b962e99147004213747df404d81e6017c0e9808505ca0d1c0268159869e0eac2248f0b1e0205643278b748893008420487bb01863de42e984dd212d10268ae87ff10f223521d5c51f1e0e4244163826d1552462416f90ba869f174c01090cf09ba3e221a3c137208a40d46038ccf051214647b242e583a603cc02f808505ca0d1c6038ccf05120d3c1d5843f0812008476544098a3e08340108de30c8610221d5c51f07563c5c3e18ed08757147c106802116e2190c6f4434f869e10fc1d5434f80423ee21a3c05f01e6074c17280850892117421f834685830b040534347868e0d3c10d80a70f51117622e8f171956174c3ff8f4105be27c222ec51f041a117470a86431619117613684890902006c5d14449885a10fc21ec01b1b2910b601085d31f7213748a242e5810a04dc6038ccf05120b94305802106f63d9a172d05520f23ddc258898683a703cc02f81d3010a0b9485b90c5218e10b414f90c0885b0fec672909285cb017c07981d3010a2c8c172829f063a10b400d8dbc885b14841fc8f47041a175471c8643222d0fe61fd8372863b006c6df42e59e7a08e68758b6704da0d8466281f91771074e02f80f303a6021411c829f05530aa400d8d8285532d841fd801b1afd08e600d8d7a83a7017c07981d30859046e28e82890c2e12bc5b0811b101e290c4a283f507f21fe43fd88350f421a7434d85d30e3e1cfc18e84f3055218ec36082571076211c17288650eb21c1c11c83ca86ab14742578b61101e0fec3fd877f0f42213c2e983550592295c29283cb0dbe047439281f703e6159c4314355803637120e9c43d010a0d5421f81d3095e2d8400d83f51b2a11062f4863c887f32ac8ae87ff10f21c5a21ec43b010a10fc21e81d2887f10fc655915d16fa006c6e1443f895e2954655443d96c20d1e1fd8346887709dc1aac43b06aa006c6da4355895e32ac3ff89e706a910ee00d8d8a885b03cc02f8137180e0a24042842d07a110e64148814885b10fc257898709550f46825907920ee12bc278436da12a2d5484c40f381e60db41e8842d009b333c01085d30baa3e147bd85e9009910b612d83d187a2))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc10882170c1a01bc04581b9037a095c1448293052a2dfc91741d380d604440e990d104eb008446e41d3816e01ac00582c503a63c8c7cd826d04be23242f687bb0a121ffc4dc88e722121e2488341d3816e02c4035800b119217b428482ff050e008413a417b93e248941e540d198a232aa04ec05d025a0134035800b04fa4374885809d2016174c65591250ffe23242f685090f12116c2579126813b01ac05b83b880bb04b402680b100d6034402e82bb04fa428c8468fe1213a12e42e98335214d0176068812d009a02c4035817b04fa01747f78e110a3e0834789405d80d6017459e873d03f2027202ec06b07ce01746f98e1b1c4a12e4710405d80d623a43d1885100ba44248828ffb1ffd017647487a310a21e943ff879f106a0e34136806b1e5a3ca4410805d11521c8428684eb05461b6a0bdc04d00d609f40e940d1825a013403580d102f609f42e98334857701ac001888b215105ee068804d016e04b4035817b04fa0aec2e98b3d1c450aee15d81f9167a027215dcaa521a10276162809d15dd05ee026806b02f60b5a068c04d016e01ac068817b213a07ce0108f7a81a3013405881f3025a01ac005800300f209f40688e1108d2386c71285c91c41034603580d121b63cb4156c2c501f9034605b806b01a2435c3508fa081a302dc03582ad1f36034486842ad816e01ac55280b700d60b14010838d04da3b3213ec17b0099092e0108f8883e7013405b806b03e605ee001888a825b013404b80b1846a301c05884190be6383c0968a9f02f508ae8498579216d02d61ac80b4843f43d408a90ea840b0b1447441f788f203020f9c3b92215053e164851f00f232ac41e87b916321e0c3ff831b03ee07cc08e89f1043e15840a741fda15642e425c90bc83c7437c878882121d9074e88581b58036368a02fc1b5086a2ac40e9899f20a6017c82741d3a0ee1c8483941b5a0aa267c83c418796c212bc1fa8440830b0f448324155810e121a0a4c3c902550506125904c826704dc833410988be3e2a083d0dd21b62d5486940d7846a031e06b8177018d039e2c8806881af06f4352832b018d03462598690818f00ec49880930dda06e2060c741158e242c3658134812f04dc02d404d925e013202fc52105921c841b986ab07ea187410d8383012e2bca026c04d00be03040638f1901ce035a063c04d131e017c06080c7020e424c07380d0818f43d407380c6820f0724060804d00be265c083864316ce15e44444107810a041c2bc90f91c2e061c1064107a28643ac71982c901fb09b41c640c1809a017c0608f190af2035e4cb8f3c8183013402f80c1212615e4068c997216d030602f804d018215e406880ad1f2200646c640d181820e84026805f0af2413409988888183017c026898f0182031e4cb913e8183017c0e480c7228643ac13682c5071a0f8202fc05f009a031c06b8085021607f425080c103c6074c4cf810881831d044b084a1030a041c1428085131e03f40da8a170e82258439c868d028205541648953156224dc4ec87850ea2034408e85250bce0304569414182822c3207ec0850baa09b407e8149213e0aec85440fd8baa0a14042899f01f907f606b8285018e042c026808500be263c21a81fd040a3c0478d8f1f1e2e3c841708648840b00ac7838f431e7e3d14161894c83fb0a14042898f03fa081484885d522924232102ca17086a08144f989530ea2452458482c90a4a2ac410d81b90bb62aac2ea861b21ad081687690f121e61c841648ab083fb263c21a8285010a175401580fd217242f44b290be81fb09b466281f901c644543218e3681c70b0c28f803081af038c05680fd01ae078e69180191d95035e07e80e3015a035c0e9cd2100323b2206bc0fd009a00ec4c780e3015a1d044b08739018e017c0e98b6d01ae078c00c8aea83c73b6476a89150d7d074e08484d31466174c7a741099a52006476840fd81c602b408480fd036b35d400c8f7881fb042402680c70076263c07180ad020e1d044b0873900be175413681491ef635dc07e80d70506127c2cd8928829305242698a3315b105262698b5c8213013407180ad018e017c084814908ea257a0aacd9500323e620a4c1411466174c26990fe8283174c26990ee821301344c780c70076038c056874112c21ce402f85d504da04240a08149058a146c8c48479090610946cf8019122905262ea80d7133105061368d991f3a4454162825f0f761db44b6848301ae4442084c961081a23bc0b4810904da0b1412f87bb0ffe0e541c284a508ae11e44f54109881a258447781690c8609b43a0803b021229ac5438ac7121612941fa8135033e05542848139057e2bbc0fc8cfd003237c2084c4bd1b6d038e063805f009a038c0848f0700563c02084c0e3009a031c01d805f131e050478d8f1f1e2e3c8469187210a3600647658109057e1fb42ea83f5150e3c4a0a0c04d018e038c02f802b1e862db47a286431bbe07e460584ef051a3b42071c04d018e017c07181412122426c2ea8a332119050601d85d50056427c6bd86430032174c7bf90bb02ee16843408b49036a1312071c04d018e017c4c780e302662c2458685d51b0e436c86b80190ad63e2a099c04d072a190c01d804d0706107409988bd0b6a31942a3837103c61f92099c383070a1034321803b02ee226c1158681068a) (ReplayFast.packedGroup 6 0x121c0438031026e0322026c05f0742121c043804d0062205c01f85f706ba174c2e782ed07b60d24284852d0dce0b4415381f100ea439405ec01b1b2101d61ce837108f213fc22c89c10fee1ffc0df87971956217c0d1405f806217dc1ae91dd0742121c043804d0062017c40b81fe80bf190c2d880c6809b0464834816b209100c6497804d006201d402f80bd132e22242bc80cb221902f682680cb20b5017e03a803108aa02f402680750062017c49980b1180e0a2411a888923ea1eec3db915d0f421754162910d164e076202fc04d017a02c402f80cf010902f603a80310266256c018808b8266006c2ea8d9a80eb01344c88031009a022c03a90e1017a006c0914075809a00c4045827d010a033c03a8c070512034486390b7058e030413040d1809a00c4045827d010a033c03a80d101c232aa069c52113d20f0c06940e1a2ba301c05e80eb13020fd446a80e12251034601880d080eb000c00380e3212643e4870821f14320b243f587ef0f021d4408e83cb11d204f40f88e1707de01d2071c0e31e12431c85690c1216e030c409811481c7001c16180d119561e0c8ae80e322523ccc66b88d5080e0532071ccab22ba038408a801b1b71038600d8db081a30c7489940cf806201348408133209a40f48388c07051247d4060cb730f7605848ae897b1301022e0268031016e079405b877680bf01340888031145d01764a982c704dd00c6497805d0062263c02680c10116017a066c1c920b9017e0358c01010a042c411828500be2bfc54080850212267c28a405f80d610d4558805f019a03440678add221d034611d90da80bf017c19340c180ba00c44c7804d00d6044404580c101c201ac05b811101a20224540806b058a27ec7928f9d1b3209b412f87bb0eda25b423c8483084a4442068c06b01a2038622f88dc81a3033c28a40cda22a033c86e40c181f64172045c997006101760188991009900f605b80fb0cd100c6497805d009a01ac0038079007a03cc018910b213a320c86887612202146c04580851956223c068878322ba1ffc08f811d074e0ea440780b58b0e0c5c2b0842f01c1022e03580b705c500c6026806b0062427c84690a90116208c0c38f028063013403580b50222304c08582851046030430b8235180e26c451682890062434c088806b017a2a6462a80e501de046c86d4031887e4454018814e818301ac06090d321ae437455283fb0582041a060c06b087e44540188f24816b013403580b5046a301c04280b704ea0a24060837b0771030688a8f2507ae2d0a05ac04d00d609d4026806b016a030416281871dc2008444f40c180d6402c05b8400816b01ac13b9115221e02dc1628f251f3a174c13684b104b2444412f91130f761ffc0fb8456807b00f46038235016900f6079805d009a04b406080cd2156423c28d80e3058e00f41368f0481c7037c3a540cd818204b407980cd02220a14026805d22b2044408580e321c6437c00380bd022e174c26e90e4822f0b2487387210d560dcc558821b07ea0702071c00301a232ac23c915d24020f0c4f48f31041a2b92066c0c1025a0174079804d019a096c3b840cd810a02dc16280cd0a36038c01e826d01b100f6001825f23121eec23c915d0079038e16280030e86050c35f826d08f20e3490083ef1bcd033616280031e623ea4136838d04be38a43dd83ef0eda480423c896d1b49030609680f300ba033406080e321220db42248f0081c7056415481fc81830334096805d01e6013404280b701c600847bc88a5070e174c7c280c106ca11e4144921d22fa2b9a071c021148d0336096805d01e60334088828501c6044402680bd022e01e420487a50036149410d80a706aa364a08bc04d022202f4164851f00ba078c2e984dd21dd038e02680d108f2045c65587ff13ce12bc252851f009a0b243c1811f02c210fc088810b017a038c7a18a9912ee30c2066c12d00ba03cc02680cd004223943e88b55010a0fec2e98a6f016e2b4c16f8f94819b008402e804d019a02dc04240cd858a000c066851b030a061c76a86bf08f218620c3c51b04da097c3dd915d0ffe2dac1d44185830a09b44308ed522ca23a20c2c38d04be37b48b187ba819b0b1400180071da209b41c6825f1bd21eec1f7876d0ffe480423c80cd115204f464680750e82242c173412d80ba03cc026800700f204b489b90e9216a32c4896818522b20b0c655888f0f0645743ff811f023a1c5c22d84590b0e0c5c2b083f701c30384273818c830b2344175412d84d60174079804d025a10f421f8111085a10ea096c085016e0e3a079c05d009a025c6038289025a0614824903920ca146c0794185809a017404b8c07051204b40e98185206a0d1c40684f0830b044402e8c070512013454c81850872061c82941d3980e0a2404280b7132a021405b8a3100420dec45f412d800e415483c904520de223c0108a2881a7000c00382c90796113c08e409d80423e0a02ec23d025a0134058806b0016017413e90a3211a42a484e808b1fc2174c25c90a5127a429a045c06b00df02dc0f9405d80ba04b402680b100d6002c04e827d03a6208c03790d11fde435c28f882121b617b43c485c480df01ac001800700de3ffc28f8cab0f06047409e83e300ea07c42a98cc480df01ac00180071192305c2f683e30a12105c2a580d30ada)) (q (ReplayFast.packedGroup 6 0x17c064804d0062018c037408b856e4392037c5d313164392031c05f01920134035800b0062114c031806f21a604f404280b7154901be01880630016114c2e9806f0116024c4c590fa812717ac254812c8117262c877406f8ba6022a031c4370195017e026803100c6024c02f806f0ba6262c858406f80d6002c01880972146427c1fd8453214e2d840378fe0812f00c400584530bd61b3c2e98097016a033c78581711e1d033e28e811104da063c18840b5950a472a04bc5d3010a008405b800b08a6048c7c24093826e40e2031c04d00d6001c0188079012e017c0318093190644040678085058614744478cab0f0645743ff811d023e15ec38b880f016a1162067c06b001602dc7918f9b04da114c88487272299024e2e98093195645743ff80ad131644aa056c00306ed024e2e9808501261eb400584530245024e0058453024621aa031c05f009a025c049802100d600c4031843f022d018e2e9800b08a602140918062812700c42e980930117008404540938ba617ac21f81068117002c2298003010a02dc04581231f8a18847e0408b816e002c22981231f69017e02680970062017c21b80e280bf017c04b407582c6200202fc031086e248402f4063913a3e8a02fc06b0ba6017c0108fa280bf2b1c2e985f7001602dc44d8adf00ea04d40678715042e3502026c05f01160134826803111122b2c1fe404d8116017c026903d086640f40188acb10090136026808b031a00c2026c0ad0116017c026809300c620fa049cc07051200c43218acb0126021416187b903f2210a056c08b006208d402f804d127e018c83e8adb20e2301c14482350126021402bc2c30f7209840f887bb22ba015a045c05f0266022c4ad813300622d1c18c408b815a017c04540ad80be04cc0688065803632d202fc04d00620194056805f00c606343c780630b8a024c0428c07051208d458980c18ba643f419b871f01e5024e32180d680c708d457089b1180e00c432885230236002407580c101260954031819a80bf02b4032804d0062412408c85c5006208d457089b1180e1944291870f0236002407580c10126008412a8f67032a315402f8131026a0c1c2e54119a096301c144823506b2190c1899053066e1c7c084c0d701e60212056c065019202b43c78065015a03240688734815b013403280c9021202b408c412d87f62d8451b41198ba602f2056c0d1006204b43a08119015a0e4a096c0d1025a02142ea813da1ae05c486d410980ca03240268b13161a03465a38030819304dc8244065809a00c40688065010a032411a8c0713620a24084811b028625cc6038289046a04f20a1d039027b1f5440a4109806241944b78acb16990326018804d00ca021406480d100b604240b58972821314741618cab01de1e0c8ae87ff023e15ec38b845902c20f0c1fa847908de190c90083710002260a077c51d056e11e4568845907861fec528872281930134032808501a2419485582c30baa44043218e2901fa3cc2032c03100ca0324075c23515c226c460385eb0caa1d0430f872f01dd0326603823515c226c401d80c1029d0196068804d0062019406486551396016c2378741158e242c0ca81590269032601880d100b603240918972819300c4068804d00b6048c23780a90c860d642f585d31c5a36ac1c68019158e475c15f8faf01921b9c29e813c80cb4194032865513962d32032d065169a4194032896e81a30134075810901a2050a0c6c235127d061619b871f01e618ca0a1c031010a10fc0a1816b91260adc33d84790dba27d439140ef8c8e095c0ca896281a300c4077810901d619544e58741158e242c0ca813501a2056632a85eb0e2a1bf428482b7115e11e41808459238e1cca077c03b006203bc11a8c0713620304570814f8126095412880638bd60cdc32286e50c1e018c30641438ba60c42077c10901d60134018812d158e03bc2e985d51276448c1fd84af0042067c7d18509019103be32189cb0ba603bc37885b3105903be2f580ef0a7a1b9c416813d807605dc43d8131060e184c1f28423138504b6091803080cb1c3c15b8651007617ac1ac8643001a0dbc0328723180a15c4129821913260ce416784e882471c3c32885eb158e048c0de81bb0462072c0ca84e91965048e387865114be065457e408784c21ed441a801b066e1c7c0438db4823717ac449870f049e164a08cc89305b21c5444982f9115d0426026810901d5045e00d8b788213175400d8d990ba600c42f584a91b65041e25480fb803636ca079c4af10721a72064c1770192109a077c03b0272065c91640eb809a0382060c2350181038609b8c07051208d457080310be22b1c19b82a10c8a1cbc39883f5026a1c543078217018e02142858815076d021e257869c80bf08d45708c55044d01360188487010e0134099805f12420ff202fc04d00be00c424380870266248418c405f890e021c026813300be0382072c5390a2503860188921107d017e0268487010e190c02f801b1af9017e01f834900620bb429682d10d0e04cc2a2850907b60e741b884790ba63d2471d902504da16a2026c05f009a00c407080e386ba281423740cb86ba032a070c05f009a00c41ae8a0501a3174c2ea82fa819f174c2ea8f2b17261b4471140cb940a1712064c681032903060bb8a3e80eb1754803405f809a) (q (ReplayFast.packedGroup 6 0xc405d808501060084655915d01721a34228808f069e0ef2047c87d022a2612041c0310176021405c800300420b0c7e18fb907f6174c7e387e107860fbc17a8df080ff00540188657009a17b442d404d809a00c4493801480c7054c2218062809b0054026803300fe00c400a892f0742018c210407f80620e84031807f0106008415c4083858a00c41d080630c86008400d8ceb01fa346a03fc0310742018c1c7404d80420054018804d0722018e24681531749013601886570e8200fc2f683cd0a4e14cc16887390b7a12fc31887f08067168c17e8015806202340188033002a013c228804d04b62e82026c031006602e400a87a8806701fc1d080150062013c0199049009e174c2ea90e501264342019c29f0062168c00a807f0742174c2ea801b1b22024c6c34015925e00cc03f83a10062005405d80850172013c02690b3216a243c7be852111b20a3441e80ff07ea05843908981215d0136019807f074200c400a80bb010a02e40268451053e092c03e87bb00c6030c787407da2ba045404e403380fe0e8401880150176021402680b9000e0a7c655915d0f060b0c027803300fa08e429088d5023e0fd40b0809b04361aac0a68f388067008400d838f1a860fe46a34015853e01fc02683a100620054019804f0ba617548588093213900ce03f8015009a0e84018804f0ba617540198085121e32ac3c1915d011e442c88291090a42235404186ab023e0fd470d821b045d023e1d0804f0c86024c89c91352276020c71640338baa174c0278033220a4424791804f0ec2442c5d2835f04da0e3470d82e3021a0f62019c3a1009e190c04980c722763cdc10d814c802b005403f804d074200c42e985d5011e0fec0198085012e024c8548ce5214d025e8678ce52199023e8648093214500ce01d804d0baa174c563807f00620fec04787992152429c0108f7b02ee2b7c44d84e3026a142438c803307521f9c3fa882b0436031a047c3a101260c4200ac07f009a0e8401885d30baa00540428cab22ba006c04780931b8204546e4408f9b4636741fc8da0802b00c402685d50ba601fc00a813b058a0bec321808f1e9a03f471e408f87f60b1432180c7043622148d2879f0a121fd40108699012e3f1200ac04d0baa01fc1d08031141602c41628015011e3ca413680c1071a3882047c653009e023c541849311fe163c27084f709f20dc43008682802b00c4026807f07f602d400a80c11a4a3cb400c86391d9a142410440c1958e053410d8021003606f45708d3b052a04d438c8032802b00c400a8ba4816b0fec1d0808f11fe008400d85090c72351a058c031009a175403f81b50742023c1c7409787f620aa026c29f0099020e16283ad0a42214c42a878322ba1d4408e89e900a2201a03fc031011a020c018807f0172013c1de8fa90032369203fc29f00fd00ce01880330ca605dc34c8151010e2ddc17c866280ff020c04b8031009e01fc2ea8d990036440204bc031009e020c03f85d30062020c0498031009e03ec8954093809e194c47f84931506163c04784e109ee13e41b886830c02472a047c493124a00b43298ac715be226c09a87190d121a0c18082f90606021c047836b0aa1021e0bb8130810700c404680930ba6024c2ea80310106013c04382fb08dd024e037804c810f0354018407f8b464192037c0b102a9018e06182c7176e22ca02fc3b10a020f7a026c031009e00f62d1805a806300c40268403007a05044368b5b0af20ff201ec03d0baa00c4026835b08a6017c018804d007a00ac43685c500be00c4026803d10da00ac20185d31b2226448a4890d01f1017e01e8031009a100c43687f316ba013401e8031080621b4589804d007a018c4c8805e80c70134018886d08062bda02fc031009a100c01e886d00be174c6d980191f69017e3218031009a00f443684030ba638d42bf8b9703f23314042403d806201343f9886d007a0ad4018804d10da00f45c68031009a100c436803d1762267c07c804d007624ac03583610062263c0e480151ada00640b78f70807b0134018835b08a601344c7805f007a018a02fc031009a1fcc4c781c9207d00f60268031080621b402f899f01f2263c01e80cd03923be40768d6c80bf01340188403131e017a032c531032a07ba031c1c9209d017e0e4907280af04f4869404d80621fcc02f8057009a413403183fc80af017c026803100ca3f9402b831920cd015e026803100ca3f9402f8057100a013402f806500ae00c47f28c07051202c411a806f058609843dd915d0ba61ee4593914080df00c40058313016208d4037808480af301c14480b1046a40f483880571455019602f804d0266019401885d3131644ba032c06500c7262c018405f809a00c402f8fe500c61e54603828900160c4c7f280b1046a01ac03f808701823f940588b12810f02c404280b70f5101fe6038289046a412c8299047066e01fc38f83ef0211018e026803100be3f94031808712e640e2043cc070512002c1898fe50162001c0438093010a223c4b74087800e4194835888f0c823bcc4d1898c80c700c400583131fca301c14480b1046a018c0438093010a174c0c290ba810f410482184af131a3bb2031c03100160c4c6038289016208d40318093010a0b0c21f80868127002c189823500df02dc35286451709018e05880e080bf) (ReplayFast.packedGroup 6 0x29600d8d0681470044011809780361632041c35d0be6173a02ec5d11bed011600d8d00806f00dc008802300e100de041805d002209b40e8809706ae28d40228289010a0974163801f00361eec01b8d0f0f0602762909190812f0de400f801b1a06344c06185d30f7634548ae85d5022a342c68780938bde025a041c01100ba01fe00f801b1a3101c600d8cfe80bb008c2fc80110036175468584a90b19008e00f8011804600442df405395f215da011c01113ba00440e480230af239b4029805d00e21e943dd8a21229501c628d915d0ffe2a8c1d4405d8af20e8451a871105120174042405380fe004457a40238022008c133814a80470724736401d8ba24392008c011003a3a4400b8d88803b004400e8d0d002201fc00e8eb500a63a0c1628e4704da0e346e680230032395405c85d30baa3ac40588e9c80a70074008802306be174c0978eb08047004400e8ead00fe3ad40118e8300a63aac28d8e47058a09b41c691891b9a11e424080b480a7004403f801d1d6a008c7238e83058a09b41c68dcd00722ca2011c011003a01fc0298eab1a1a3ab475a8e4700460214020874d0402006472a402384da030c01184890f763734240915d0ffe3a74056835909bd014e008801d00fe17ec2ea8e9d0ba6025c75840238a3e0b1c080401d803a004403f80710ba6008c00b8d791a4e36ac0298103013901c600e80110ba6005c28b8daa803b004403f801d0146008c2ea807d00e2027413680171af2020c16283ef135e2bba041cd7919e60b141c64071802e35e4029c21d0299007600e80110145007600e80110baa01c403e401d80a6020c008807f012601043a680170402007469e4093810a335c16380c30f761e0c00b919119e5020e04180110fbe024a051c0171a4d020e029801101060b14051838d002e09b469340a3802e33ca041c01107421a3c53b85d5002201f4022801100fe020c04bc35d008a173c354834913a210ac089839b089619cc2ef4083814a0d244e8844b1649014e008807f0047005c6d7401180fe00440118e9b01063a4c0278e950baa28cc74740238baa0044011807f009e014c00b8d8c80a7005c6ca80531b0d020e3498a8e80a728cc6c5402b802e361a011c0110d26005c34a4011809e020c04b80b3002215e475b8023054a2da2011c04f0af23adc13383bb1ba202bc01140118106025c059805300222e0c2ea8e9f1a1600ac00c84d71ca500462ea82c500220064051838d04da031c74f8e5309ae00aa063ca331c91028e6e78a331b95014e03f8083012e02cc02985d5054a342c162804f0032394c2ac8e4504da2bbc2f68c17119207c41be8d41081e39ea029c3bb04ce02bc01186931521008e16281d103f22c64102838d05121e943d1826504d206f47028beb0ec6214429a8219061a19ec198832f00a618144de8a11118a03740ba879310ce008c05187868167025c03f80b31d7a346401584d700323962059c693152d025e02780b3018e15e404b40c7802e020c03f80b301921754008c011005628cc0674011858a366424b80c7002209b41c68cf48193005c6db802b09ae00746a440c7946634a2059c08300fe02cc2ea80c9058a099c0638289037a086c0ed87a3002e45ac45d8d2c8193099c3499120818f2c6400b8d9d007233e2059c5d5018e0b1460687a322d61e7c3fa83bb043a099c0e8825f04c2005c8b6826504d20a240de81bb1c0a2fac29a81cb01660c3433d83310192032c6cf86c30c9e1b4a065c4d304e503263498da10e42188c08288e0818f1a4c047c0171b45020e03f808f018e175406480cd0196020c7408a331d09020e1ad80d10056020c2fa86290f122a82041c02b1d46134c04140d19d3e18a475c40cb9d523a343148ec28193175430b80cb1d023a140648082819b013c2bc8eb68197185c1ad80830b86185c0158e9f14d62a1c2cb86c50852460c23f853e8107020c55040c989a600aa063c5d504ce031c74482491d45031e02780c71d0e092475040c7809e0d6c06486931d023aa42fd80c71d4e135c47987891ca639143828ea5093e160c06540c7848a0fd40f4821b019a031c72f40c99a160924683408f8baa023c06480171b3200ac067c68d0181032604785d5019103360f482210452091413380cc819303242cc40cd86a21d341cc84db026a072c2f240cb89061992064c245081e07a411085fb002e174c6cf81290ab2064c1ea820b0481031e163851f103d030609484d71b41023e027807f0d2629ac54384a507ea1674115808f0056090c2698ad8811f005c6bd407f811e16fc047807f018219444e58b288183023c03f8b3e816b056c74e40b1802200b204ec0171b51026e22983dc80ff023c03f80938baa01f203fcb4700fe023e049809b011e05fa04dc0930d262484550409381260664049886d0ba6005c2ea8d9e812f005c6d840938d26023e0478acb06b60c4c5e3408f90da020e0278a6b150e127451c408199aa3dea03fc5d3002e36aa03ec0171b2d018e00b8d3c809b148410640338062005401980630f5100ce0188015010200540188927125e00c402680bb00fe02140478083006602e401082c71d923dfc45d807d0f75023e018804d010602e4497824a81070054018804d017202ec019845100fe02140418093004232ac8ae868d011e0d3c5b84093804200c405c840a8107)))) (q (q (ReplayFast.packedGroup 6 0x128a09dc5eb0082194440d803082571144093c0310237003c5ca410f821a0e8405785eb011a00c4715806b172a206c0e38bc90202000432881ad0a920e8c04d8906821b17ac0598613011a00c4715806b02032e5440d80010dd21b9c4ba40b3816603d6046803081671c8c2f5800f18da184c60d8715050102be1ac82bd014b114c00a409f86661f9204dc6130c1e111c5744097987e178203dc2bd092601ea03fc2c503b626943d1407b884a005201cc25f21a100de2f683db0166231c03d8169073a046a016cafb0bc1008e09c8023026100460e38bc902ba2d42004c07f0022011c00881c700222d440088159015e023401684910176000400780370012074401c805f035a05140af8653113208dc16d824d0262025c55e867f08e5025e5e4801080bf084c157815f064206dc197831f0fa500e6008800f000202ec248833b06960d0c0e28279046e0b6c0af81ad036e04c409c81330135002604b8159015e002428b80a48013025c0ac80af006e004401c805f1d5e3a0c51d809f0bde04ec09381eb03da050c6e68e471d6a335c0048e61057e0b743c48eb2812f013c03fc011008e017e0ac80af006e004400080030026003c02f807f038e052c5e48b510c4e055414483290a6a06b4086829b05b6098c1e7855918fa178433a810f072e19f4230861507860fcc60f8ae90b5604e407a8141094a025c74d8e4f0dde3aa204bc12b1d3e3a4c7248dcf064a09da049c2070bde053c165407f80be00e47488eb50022052c5a88bc90bba3a0a02fc159015e21b402f403986f2017c0088159015e189c03f8037007101fe0498011012e0014001800102b202bc01b85ed024e1e241bc801b00fe01140528d131a2e342416288210a120f0465b829c812f056405780111476025c0e38215052e06ea04bc379006e017c04b8039003601fc02281011a26344468b84b91a0500e600d807f1a26344401c8d1682bb0f3c03b41598cba00dc0a841558022083c0d381b9160206ea0a8c011038e052c058c0b10375047e1c584c4816300440dc8329046e083c2a440378022071c08f80371862011201bc151016217a4008881b006e051c1e38c3f103a0abc0a2813482a302c411981b7052e2d0a08fc11f0021053e0e28c73035905060278e871d2a3b9c731411f84ce071c15e8af916a2051c04c811f046630fc15740b18bd204dc008405f8162017c0a08e9c816302c402fc01106ea281402f40b180220af4058414d8ca2206a038c48106c5017e2e880ae805b25fc016804f008900b6027802d012e3a42016c02d009e017c730402d811a00b4038804f1416011c5a88bc9001e086c144814d029e01fc16382610f6e1e8429280a4829f2d440e382ef03c209ec0c9414d9d3a3ad46e682c700c23aac37d85fb1d0501c602780711c8d02be0578eb10022053c0a68bc9038e2d4419481a5125a08dc32685e0829f02bc758801106b63a640a68bc916a2114c745828904360da4762414d8022052e0e382ef040e17bc0ae8bc9074606b2052c0a51d05011606380451ca904ee177813b028500d601a8a8882870bbc0b3820313fd050615e801082670a440994127840e2cec0ee812682370f6c08d413d80220d0400a413b859a0b4a06ec1c701b904de40d8655025d04ce14a82ae825f206c0e3865101bb051c61f80dc825b14248c74123833a02d2073c0b701cd047e2f4857681cf05dc0f386b301ce151a08dc48b06e1046633a81ac821b09e408641178ba2386208ac5d12205044e28e8a4e821b073c0d641099a4a367c6cb8ce71b41041e6bd80191efd04162408ad081e703cc3914101816e2172016c013005903fe28d8173243903f61e4848101f32a3405f40f387d2126a076c1f101d7098c0d640e58bda010c1e0853b07d9038e00e90d081c3174485840dd878e20740a340d7a20203462e8912a819f16ac2d680e4819b00ec27140cb86520aba032c34300c9021e05b80868193013c49540c780421f1205ac92f002100ce0198010802b005400840b3891e0efa018c031002102b62c785468157105432285f3028e0f1c28186a307aa32a4294405b8cae013c1af852300b5028e7b7804f1ed5026e29b8a1a80732d5468740238b2a0622008c02309ca0042011c023015900de112855b0155008e00880230baa02c401c8023014600dc0088359013602ec24988ff17c6142400d810300223464689842507f604bc68b86391a0d026e01c80230146004400d83591a22281468c809b1a0e0b140c38cfe8137281468c86610b86345c3548b551a2501061af8103013500e601180a3006e004402085d5007202c600d8d0a807300e400d8d0e8127006c68840398036020c01c8d1919d20ab467f40418046028c2ea80370022010474f8e8100861d341008912808300440528037008202c40498d0f0e9a080400c8e56812700441bc8092810719441ae85450f8e020c2298b02816312dc11686370c6902be00d8d14806f00dc056c0110046025e00d8d08806f0044011803700bf006c6814037804600dc008805f014a025c056802100363404687848d017232ac8ae81031a260fec08a83a9034201fa056c0a50036344421f8d0e80bf008c00880a3015a1754010801b1a02342c05c838109262a0c47f84c100bd02b60518023006e00440528921003601fc6888cab0ffe279c2578b3d1a2d) (q (ReplayFast.packedGroup 6 0x13f4534402f809600bc2da85ad012d028e01d8bc9052a011c0078001057a2b7c059817709a202a429580a309da012c0b2850714d1028e02789bb012a2622022c08500ed00ee01d8021008901e61e28e3080c7088c1188134809300447ff4045811a013c059804501be00ea022c0450076013c02483c50e19012602788d100750116022803b009e0064231404580f600ec02780190d0900ee024803b0722013c02280d5009200cc04d80131062012417980330136004c03185d1078a3f1a031c0b303610126027803b1f52018c024804f01663df41e28fb28093013c0248faf00f63e6c22880788093114402480a280c70bcc022403b80c600ec05c83c5011a0e3a05cc0b3083d018e019803a8093013c0598f7d078a012201dc04f007601260468fb2807700ec3468015009e02cc1e28f7c8077114401d8049009e02e201dc04f00c639547d880bb0f06013c1af809f1bce1d040598f7d08a63ecc76785111eb200ec0068f9b0ba23ebc48582148177013c1af8fb101663df43d287bb08a628847d94063809e018a051c5d3014502e62e985d51f5e01ec7cd40b585220a5409a40b3829602d2041d21b199602cc214400d86b2004c00640038006020a05bc003243d02ce001828e806b000c01a40238006008a02fc00300bd02c600187d2815f000c06640a98006138a052c0030b61012e001804a8143000c561402f800600ba04fc0031689026e0018486812f000c3e4408b800611da043c00302610036001800c810b071404b40718f8e0392036c5f1026d01a601d808680ab000c8fd403d87ea010201bc3b50bda338a003c2c303b5000e02a80070005002e23c808a8007000c023804f00d200f2003c5d5033a00cc02a804f006e0364035806d00e201f403d826d0176013c0ce80370016048c00a80a50cae243c00380850b9e097c3dd876d0f06026c37a815b08f2174c4b68daa813709b45d591910d1e148485a407184da02ec027819d001601c47ff8015014a048c32b910b213a173c0618bab0bda1eec3db8e1b22021e0c8ae87a101a501b6035806d009e434403ec19d006501b60ce803300f6013c3c7406b833a00c202cc21b0b4e097a026cff115a2437a01bc0370172015201bc97f006600dc026803300d601e2026cf9b009e00c2024c033014500de01b85ef069a04f201bc0710092002c01b83ef00da0294018804f00f602ec141808500b23ea40548fb3121e0a142dc403780e20124005807d033a0294018804f0176021401b8fa91d9e379c0268fb280fb01c400180470062016e02d801480d3005449380308093001c03440458092011201bc04f00663df2003c003000e10dc01b816c80f31754051406980e2000c03c8f9b009e01a203cc0710006001c0358079019201f43b7801480fb01ac003800300f203247d5800b0cae03a203ccf91009e3e32038c003008e00ca034c047006101564bf8030809301e400f80c700c500b600f807c802300b402a801106f202bc2f580f500920dd409b921323ba01a417d80710036371a038c0fb003637040388d2e80d31744034801b1b4101a62e884af17920a244c6801b1a49015600880af0bd603d41ba9213017a174400d8d868023004405785eb01ea28940c581c706ea04dc8ee921300aa1f1c0248413016101560e3806921a2361c5e480b1034a0104534837f0732006402a8f8a80d3045c15983c9038e174487290fb179206e405881a5043601042f083f50e7500b605785eb01ea00b4008881b011a194418490d4805b0de407a818b015e17ac1ba881b011a04dc8ee8a250ca2012403481c706f22d4404d8bc9013e16f4325802c813f2f24194823713861dda04dc125007602445e48095084616b42cb875b15f629a204ac64b119631f2024c5eb103619440348a25038e02bc2a287c70f9e0ebc04d8609035e06b40018c7303521cac0244093831216ac0af40818ba220b2034c20f00cb070c2a44041809e02540348383243611345d340118082013c018808112fe013c01886b710da0d6c05785eb006a071c09b8bc902a2069401d89cf143a178451183f30c1201940a780108103013c01886b710da17ac040814f0c261c540084081809e00c41ad91d710da048435b8093015e17ac0f8820f0426027c5eb81c7026e2f240a88b510512069401d821b14d2178445b863f012a0fd404887d3057e020413087b50f6e1fd43d081d50ba21894864408184c21eec3db87ff0f420754850859b0102429a04fc0b70107013c0188213026606ec0e2811e808302bc020813b013e020c30480f5015e026e0e38c7d088a1782041c0f50166026c06b80430f8e15143e78083172a071c5e48003035a15241d180498bd61f9409c859f0616183c02480a10c5626aa06bc5d901e9026e04d80b381ea036c02086ff025644a204fc7cf01ad012616a80a1065a0cc40de40418bd603d40a6804101ea02bc5e4813305c617445cf404187420104024809b815e17ac06d8031016603cc04f865511c606cc60d82810e2a026c37e409f81b600c405780b301e617ac09780db00622e5406d8031015e17ac00080030202026c050809f0c2503ce16782d5039a06b42a483a31791036e057835f0e5a036a059c0f3056d0106057810d1c3602cc1f88127015e2f8c5dd80410e110436057810d021e0fc409d811b006200545f18bbb097e) (ReplayFast.packedGroup 6 0xdc1b08845093e011400585d11e1a433c7069097009a196c866892d0d5a069440d83b5219217842fe90bb0e420f2455f404d9b022f245a883290512071c26b890b1f0a0abc0758cba808b00dc2e883108067001c01b8c61000e35f42088007006640f4045804480930a5456f8b51011a018a022c007074900e6133804f17922d4436b8329132e08da01bc01d211a2a040038031038e2b7c0dc86e300c6084c0038031038e06e456f8063008e003c7048f0317920a240d6814504c60be4181859b04ba01a43dd88711fc100ce003806a8027006c005400d803e002e0038031144a002c6ee8a250016384c00980331c5a01e40038a250016384c715800d1c52004c07780111be900ce0038a250016384c715800d1c52004c13884830b02228c6fa80111c61002e005800d007200cc15e9100806700cc01b4039806e004c0068375078a00cc8968a0501a100de0038037225e0af408a4037800e004c1ba8a05078a44ca019c0330bd60534019801100160af4022803707923ffc00982c3038e2f3c017800117920a2444740378066004400582bd002600dc8838fff058615ec56887eb0cde45ac01c40378ba2404c0828f368067002c15e8013006e00cc2e88070806700cc009403780160af400980b3006e0f243b0910b0a36012490e8ad30d7e1fec1fa91050f42213c2024049857a0f2488580b300161d84022801308f201241b4807f0512193c0178019180e06f48848f9b012a4412024c2bd0792442c059800b0ec20114009821b0092302c8fa8051005e00643dd8f9b0f06457408e83a914fa3ffa024c3c90512086c15e910b0166002c3b08045144a3c8c00c802f1f3606dc2618c07014e3ffc88282dd221100de00582bd002602cc0248c7f19061d84885851b017e1da43f587ef03ea07ec8b587fd10a21d448fa803708b21b7c11f88848093001c0058045002600345128375078a013c79d81050032405c7d980e7005d002e00382bd001a438486f90d10792002c87480fd1e29002e003800d21be43840088ff1009a21cc00540459b12011400e8d96808b004c2e88dab06ea0f145028dae806f02cc86887610071004e05980490166038400380b3215a250c00380b3215a003485581c706ea281404c90b501fe382a006c0b3002600346bc81c700323df40dc8adf179204cc0d68145079e00da006c00d002636240e380171d2228745e4801900f63e32006c01312420f140068dae80270af407180130ba20112009c013016642c4809801100e30f1489d40458166365c84e800d801a00ba009c013057a038c00382bd0026044405990d121c2248437f890f21d2384c1458f148027001c1ae80b3002642b40228071013e42747058f050ba2120417490b1124242d2022c0b300260112024c2bd2139004e0068013005e01f2009c2c30026071c5e7400d807e01cc006807d0032012204ac0072216440c059821b04621f643558fff0a1205dc0574049807e003437f8ac717920f145a88289043608c437d82c3012a025c2e880492215025e80980a5227502560e389211f662b7c05a808d855e051203ecd970ba236ac1e289211b5d01ce003803080e3001c01880130135019e0038031038e30fc0a34065815601c2030c0070062091c032405f842606b202dc7510f7a075c076825c809f001c3138030807704a400c86f2803b001c15e8030802b29a41cf81c712b229a2003c00700b6013c00e801500e600ec58b401d800e016c04680b3009e007484e908f00be243c7f1803b011a013c05990b5038e2f2404c82890266382c7828261035a01843dd82630d1e1db450589712161017e0598007009e007484780a3008b35e4017c01700110076003808d009e0d7c02290e900ce0074873807d0206035487190df00be003c017405f809e016c003804521a2023403e806701aa437c00e810321c6124487390e906be384c1e481c7141600bc0008b51043606ac0ef805f029e0514031405f838e017c2ff8670805f02dc0178b9480fb0114003804f00b6038a00ec04f000e011402d90d10c4e0072033c0670bda013c003804500b64344505801c80cf013c022800700ce28947094067809e011400390df1fe20234059890f21d2016c86880611e290116003808d0166013c022890f19410116003804f011a028c0048017078a36ba019c3c52215001e0228033007601cc003810301b9011602d8067006601f486b8103008901f603380330ba201f487d8045838e1914493804480fb019c1af865300361d7a033c07d0166185c033805b0036007c0048d870ba21ea46c8808b95be071c5a88bc9012e018a03dc133028a02d202dc05b033a01ec0278015006601cc01d878e80b7016c15e803280b70af402d402f83e222d40044007806600ec023815315be02cc15e8b5104362f24144801f0012028c0278063014200bc003808d10461bec00d8d76805f011c0008bc909961304078809502d1001e019801f0012028c01d8bc905122d4410d804702a6071c56f80b3005e0bcc1da81330ca606b403b82630c7e09743db87a10116001c01983c50861022e12e87b50fea174486690c91492433a017c0330076011c00f80090146013c0a98adf16a2018c05082bd005e0604046808a8143071c5e482bd15be16d42db839f14d21b3404bc1330289022e04b854d0116194c33584a30142))) (q (ReplayFast.packedGroup 5 0x1cc0018d99001e0014006800900260f146d140138062001c037803f06ba114c00880cf1aa20b0c0098315056e04b44c94013806234946cf80750211003e0188005001e36642f68267132e36740048d25002635440218011067e368c1fa8d87058a119406040139b0e00c41338d9d018a27bc6d187b11b3d003e018803d21a6003c00883c52229003e0188005007a004c02a800f1c3a3c9486982770586005c00c80091f3a263c250910f222603dc88a886d222209c402c8b50802700040234005800e44346cd803d000e004c6cd400380e6011c00380310042007c2f5800508a600ac00781c716a22f24036821b24260a2424f8061006e000c161805b1aa23b8456090071002006c22b87b3001612940148025070a22dc4604003803e00142f5921300da071c0108453001e00ac1d08d871c223fbc789805721b2006400581131f16000c075403780620e840ed86fb0ea23fbc02b89530015008600380310056400c7db90d4803f02cc018802b001e208c01b803900420f1400f81c716a23fbc7c58009136230c410d90d70fb2436a01cc007006243548018f271c3e02743bf87810f6e1e8c5104037800e00c488e90dd2016368c4cf801280570044015802d81660cf40e38b5117920c8c1d1805f05b500ae01880470022000451283a1006e00b4004802b011200e41e280211f1500ae0bb803a803f00c400f800b13f600aa01dc0b3000e02a404386590ade02b402540218062008400589fb08bd00e60038d9b00323e7a01bc339016205f40bc803a804702c40498022805b00b404780070062005c6cd89fb1b0d00c60598031008e01ca019c3b5132e099c11b85350c9a083c08c4031800e00c40038bc916a20ca401c800f000a00cc01b8361140a00444df806d00c2011411b800b132e174485d8e0d04fe3faa01cc04d009e2f2414481c7001e00e4005801b00920004019803719de34846c28d831aea35ec2408325115235343fc8065106a12646bf4049806600dc00d8cef1b0a360c2578148807301345e481c7006600dc01c84811a42005c00c8e4100923b2201cc00f006600dc02880391aea426c703803d01fe4242028c033006e34846ed8f11007a03fc783403d932e00ba01cc04d17922d4419481c7001e00dc01e83c300a2093401c807b079233bc00c8de080a3071c04285e1055e277c0d64039838e093403d8039020d00f6026804f17922d441948289038e003c01b8051049a191411b803d00f6265c083403d806600dc082803c80a3071c63e808507120abc1b381ad0fb6098c33b403d843618fc1268645046e00cc07c90cb1fda00f435e404d800e2f240e3800f0066) (q (ReplayFast.packedGroup 4 0x5400083290a6a008c0588abd010500562f48b5100ce032c029400f8062003c00a8013002e34a44cf8d1c802b005c691400f8902003c00981c70132005c6c58d4f04fe33c2009c0b3038e2d441948032801f00c4144801716a20f142e8821b003e357c4368d5a80172f24039400580e6000c5e48007001e00145a8806304f60dd45128263158e1cac181849f002a002c17b8453002600c41e280191621004e00c82f080172d4410d80470002071c4d88289053201a403b863f03220084012818304ba1ed400d85d10fea002c815862507ea004a012c007003e1214525813f12d6009c458402196a2086c02e8117003f2cac018401596a2086c144801500d200c44b486fb058627e200ac37505ee114c4b48031078a17446e4400f838e06b40028b5104620aba002c1c5013202cc0e288f706860cec5e4835300022d44002800f0022010416d80910161003e1588a690732071415581ad06a602143038609032207c400082910686055c00985d1001d004e614921a801f001c0188b510436075c3cf87f5132e021431f81c513620fd41878625001e042c2be847900260f147fb817b21e9004e6e280191f85003e4368dc100323f02002c1c517920aac0d68085056229a430382910016005427e868b0101000e0398003001e002c00d8d870062) (ReplayFast.packedGroup 1 0x740028001001a0022000c00b000a01cc0018001005e0a24003803116a2363410d85d106d2158a000c0090166003c1ad80350022004c0238b51005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38266 : (runProg 6 (evenMask 217) (s38266,get4 s38266 0) p38266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h68 h74 h83 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38266 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7445,(R u65 Z20 65)⟩,⟨(R u118 Z1125 118),Z5423,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1993,Z6312,Z1993,Z1993⟩,⟨(R u118 Z2768 118),Z6955,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z310,Z4512,Z7551,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),Z5692,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2145,Z6534,Z2145,Z2145⟩,⟨Z2991,Z7108,Z2991,Z2991⟩⟩,⟨⟨Z588,Z4908,Z7733,Z588⟩,⟨(R u96 Z1556 96),Z5926,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),(R Z6732 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R (R Z7227 u74 74) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z768,Z5117,Z768,Z768⟩,⟨(R Z1812 u115 115),Z6136,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2403 48),(R Z6826 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7336,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3823,Z7467,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u83 Z1175 83),Z5511,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z2023,(R Z6358 u89 89),Z2023,Z2023⟩,⟨(R (R Z2808 u51 51) u53 53),Z6997,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4742,Z7645,Z359⟩,⟨(R u32 Z1425 32),Z5731,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2187 u74 74),Z6576,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3028,Z7130,Z3028,Z3028⟩⟩,⟨⟨Z645,Z4969,Z7765,Z645⟩,⟨(R u96 Z1599 96),(R Z5994 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R (R Z6752 u68 68) u74 74),Z2315,Z2315⟩,⟨Z3222,(R (R Z7247 u74 74) u89 89),Z3222,Z3222⟩⟩,⟨⟨(R u50 Z901 50),Z5164,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1871,(R Z6188 u74 74),Z1871,Z1871⟩,⟨(R u112 Z2437 112),(R Z6846 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,Z7358,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,Z7509,(R u65 Z237 65)⟩,⟨(R u32 Z1218 32),Z5569,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z6398,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u52 52),(R Z7041 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z472,Z4792,Z7669,Z472⟩,⟨Z1476,Z5810,Z1476,Z1476⟩,⟨Z2219,Z6622,Z2219,Z2219⟩,⟨(R Z3078 u52 52),Z7157,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z677,Z5028,Z7800,Z677⟩,⟨(R u96 Z1647 96),(R Z6036 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,(R Z6772 u68 68),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7269 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1015 u52 52),Z5217,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1923,(R Z6230 u74 74),Z1923,Z1923⟩,⟨(R u112 Z2483 112),(R Z6878 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7392,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z287,Z3878,Z7529,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5626,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2113,Z6492,Z2113,Z2113⟩,⟨Z2958,Z7073,Z2958,Z2958⟩⟩,⟨⟨Z531,Z4858,(R Z7698 u89 89),Z531⟩,⟨(R Z1517 u89 89),Z5849,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2240,Z6704,Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7192 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z5070,Z724,Z724⟩,⟨Z1712,Z6088,Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R Z6794 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,Z7305,Z3372,Z3372⟩⟩,⟨⟨Z1072,Z5267,Z1072,Z1072⟩,⟨Z1959,Z6278,Z1959,Z1959⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6920,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3656,Z7424,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,Z7451,(R u65 Z30 65)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨Z2007,Z6322,Z2007,Z2007⟩,⟨(R u118 Z2776 118),Z6972,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z4632,Z7564,Z335⟩,⟨Z1360,Z5704,Z1360,Z1360⟩,⟨Z2162,Z6542,Z2162,Z2162⟩,⟨(R Z2997 u114 114),Z7114,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4916,Z7739,(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1560 96),(R (R Z5962 u68 68) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R (R Z6737 u68 68) u89 89),Z2295,Z2295⟩,⟨Z3181,(R Z7231 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z775,Z5127,Z775,Z775⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨(R u48 Z2409 48),(R (R Z6830 u68 68) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7342,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3827,Z7473,(R u3 Z149 3)⟩,⟨(R u83 Z1185 83),Z5520,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2027,Z6368,Z2027,Z2027⟩,⟨Z2816,Z7001,Z2816,Z2816⟩⟩,⟨⟨Z378,Z4751,Z7651,Z378⟩,⟨(R u32 Z1432 32),Z5742,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2197,Z6592,Z2197,Z2197⟩,⟨Z3038,Z7136,Z3038,Z3038⟩⟩,⟨⟨Z654,Z4984,Z7769,Z654⟩,⟨(R u96 Z1603 96),(R Z6002 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R (R Z6756 u68 68) u74 74),Z2327,Z2327⟩,⟨Z3234,(R Z7253 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z923,Z5182,Z923,Z923⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6197 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R Z6852 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7362,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z247,Z3866,(R Z7513 u89 89),Z247⟩,⟨(R u96 Z1232 96),Z5579,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6454,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2872 116),(R Z7045 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4827,Z7682,(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,Z5823,Z1486,Z1486⟩,⟨Z2226,Z6638,Z2226,Z2226⟩,⟨(R u116 Z3092 116),(R Z7176 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z681,Z5053,Z681,Z681⟩,⟨(R u96 Z1651 96),Z6044,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2343,(R Z6778 u68 68),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7275 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5236,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1931,Z6240,Z1931,Z1931⟩,⟨(R u113 Z2515 113),(R Z6882 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7397,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z292,Z3882,Z7535,Z292⟩,⟨Z1312,Z5649,Z1312,Z1312⟩,⟨Z2121,(R Z6500 u89 89),Z2121,Z2121⟩,⟨(R u50 Z2963 50),Z7080,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z548,Z4867,(R Z7704 u89 89),Z548⟩,⟨(R u32 Z1521 32),Z5856,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R Z6713 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,(R Z7199 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z739,Z5078,Z739,Z739⟩,⟨Z1749,(R Z6102 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2375 112),(R Z6798 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z7310,Z3399,Z3399⟩⟩,⟨⟨(R Z1090 u81 81),Z5303,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u118 Z1966 118),Z6286,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6924,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3665,Z7430,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3759,Z7457,(R u65 Z68 65)⟩,⟨(R u118 Z1137 118),Z5463,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2015,Z6338,Z2015,Z2015⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6982 u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z346,Z4696,(R Z7635 u89 89),Z346⟩,⟨(R u83 Z1394 83),Z5716,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2168,Z6558,Z2168,Z2168⟩,⟨Z3006,(R Z7119 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z618,Z4927,Z7745,Z618⟩,⟨(R u32 Z1575 32),(R Z5972 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,(R Z6741 u68 68),Z2305,Z2305⟩,⟨Z3191,(R Z7237 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5141,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z6168,Z1845,Z1845⟩,⟨(R u112 Z2429 112),(R (R Z6836 u68 68) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R Z7346 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z7487,Z161⟩,⟨(R u83 Z1191 83),Z5539,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2038 48),Z6375,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2829,Z7008,Z2829,Z2829⟩⟩,⟨⟨Z403,Z4761,Z7657,Z403⟩,⟨(R u96 Z1446 96),Z5746,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,Z6599,Z2204,Z2204⟩,⟨(R Z3047 u115 115),Z7142,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z665,Z5001,Z7780,Z665⟩,⟨(R u96 Z1607 96),(R Z6018 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,(R (R Z6763 u68 68) u74 74),Z2331,Z2331⟩,⟨Z3252,(R Z7257 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5186,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1905,(R Z6202 u74 74),Z1905,Z1905⟩,⟨(R u112 Z2475 112),(R Z6856 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3543,Z7368,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z267,Z3870,(R Z7519 u89 89),Z267⟩,⟨(R u96 Z1241 96),Z5586,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z6464,Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7054,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u3 Z517 3),Z4838,(R Z7688 u89 89),(R u3 Z517 3)⟩,⟨Z1506,Z5827,Z1506,Z1506⟩,⟨Z2231,Z6648,Z2231,Z2231⟩,⟨Z3108,(R Z7180 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z705,Z5058,Z705,Z705⟩,⟨(R u96 Z1655 96),Z6056,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2347,(R Z6783 u68 68),Z2347,Z2347⟩,⟨Z3328,Z7293,Z3328,Z3328⟩⟩,⟨⟨Z1042,Z5247,Z1042,Z1042⟩,⟨(R Z1950 u54 54),Z6254,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6894,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3617,Z7402,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z296,Z4124,Z7539,Z296⟩,⟨Z1317,Z5661,Z1317,Z1317⟩,⟨Z2131,(R Z6508 u89 89),Z2131,Z2131⟩,⟨Z2973,Z7085,Z2973,Z2973⟩⟩,⟨⟨Z557,Z4884,(R Z7710 u89 89),Z557⟩,⟨(R u32 Z1532 32),Z5864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),(R (R Z6720 u68 68) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3150,(R Z7205 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z747,Z5097,Z747,Z747⟩,⟨(R Z1759 u114 114),Z6110,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2385 112),(R Z6804 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3432,Z7316,Z3432,Z3432⟩⟩,⟨⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u118 Z1970 118),Z6294,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2718 113),Z6931,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3672,(R Z7435 u89 89),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3763,Z7461,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1142,Z5501,Z1142,Z1142⟩,⟨Z2019,Z6346,Z2019,Z2019⟩,⟨Z2795,(R Z6989 u89 89),Z2795,Z2795⟩⟩,⟨⟨(R Z351 u67 67),Z4733,(R Z7641 u89 89),(R Z351 u67 67)⟩,⟨(R u83 Z1406 83),Z5724,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2183,Z6568,Z2183,Z2183⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7125 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4953,Z7751,Z634⟩,⟨(R u32 Z1579 32),(R (R Z5986 u68 68) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,(R Z6747 u68 68),Z2311,Z2311⟩,⟨(R u118 Z3202 118),(R (R Z7241 u74 74) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5145,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),(R Z6176 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2433 112),(R Z6840 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,(R Z7352 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3856,Z7503,(R u65 Z227 65)⟩,⟨(R u32 Z1203 32),Z5560,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6390,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2836 u115 115),Z7018,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z4773,Z7663,(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z6614,Z2209,Z2209⟩,⟨Z3052,Z7148,Z3052,Z3052⟩⟩,⟨⟨Z669,Z5011,Z7794,Z669⟩,⟨(R u96 Z1643 96),(R Z6026 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2335,(R (R Z6768 u68 68) u89 89),Z2335,Z2335⟩,⟨Z3261,(R Z7263 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5198,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1918,(R Z6222 u74 74),Z1918,Z1918⟩,⟨(R u112 Z2479 112),(R Z6865 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,Z7376,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z283,Z3874,Z7523,Z283⟩,⟨(R u96 Z1247 96),Z5602,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6482,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),Z7067,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u3 Z521 3),Z4852,(R Z7694 u89 89),(R u3 Z521 3)⟩,⟨(R Z1513 u89 89),Z5831,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2236,Z6692,Z2236,Z2236⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7187 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z5064,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6068,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),(R Z6789 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5263,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1955,Z6262,Z1955,Z1955⟩,⟨(R u116 Z2672 116),(R Z6902 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3639,Z7408,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z300,Z4212,Z7545,Z300⟩,⟨Z1348,Z5674,Z1348,Z1348⟩,⟨Z2136,(R Z6528 u89 89),Z2136,Z2136⟩,⟨Z2982,Z7091,Z2982,Z2982⟩⟩,⟨⟨(R Z563 u67 67),Z4902,(R Z7717 u89 89),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z5870,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),(R Z6727 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,(R Z7211 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z762,Z5105,Z762,Z762⟩,⟨Z1765,(R Z6126 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2389 112),(R Z6820 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,(R Z7332 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1101,Z5368,Z1101,Z1101⟩,⟨Z1988,Z6304,Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z6945,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3699,(R Z7441 u89 89),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7446,(R u65 Z21 65)⟩,⟨Z1126,Z5427,Z1126,Z1126⟩,⟨Z1996,Z6314,Z1996,Z1996⟩,⟨(R u118 Z2770 118),Z6956,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u3 Z318 3),Z4536,Z7561,(R u3 Z318 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5693,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨(R Z2993 u114 114),Z7109,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z590,Z4910,Z7734,Z590⟩,⟨(R u96 Z1557 96),(R Z5954 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),(R Z6733 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R Z7228 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z772,Z5120,Z772,Z772⟩,⟨(R (R Z1814 u67 67) u115 115),Z6138,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),(R Z6827 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7339,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u19 19),Z3824,Z7470,(R (R u3 Z113 3) u19 19)⟩,⟨(R u83 Z1180 83),Z5514,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2024,Z6362,Z2024,Z2024⟩,⟨(R (R Z2809 u51 51) u53 53),Z6998,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z365,Z4744,Z7648,Z365⟩,⟨(R u32 Z1426 32),Z5733,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2188 u74 74),Z6586,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3032,Z7133,Z3032,Z3032⟩⟩,⟨⟨Z650,Z4979,Z7766,Z650⟩,⟨(R u96 Z1600 96),(R Z5996 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,(R (R (R Z6753 u68 68) u74 74) u89 89),Z2319,Z2319⟩,⟨Z3223,(R Z7248 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5167,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6190 u74 74) u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2457 48),(R Z6847 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3522,Z7359,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3862,Z7510,(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5572,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6400,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7042 u74 74) u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z475,Z4800,Z7670,Z475⟩,⟨Z1483,Z5813,Z1483,Z1483⟩,⟨Z2223,Z6624,Z2223,Z2223⟩,⟨(R u116 Z3080 116),Z7169,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z678,Z5037,Z7802,Z678⟩,⟨(R u96 Z1648 96),Z6038,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,(R Z6775 u68 68),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7270 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u83 Z1016 83),Z5221,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1924,Z6234,Z1924,Z1924⟩,⟨(R u112 Z2484 112),(R Z6879 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,Z7394,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z289,Z3879,Z7530,Z289⟩,⟨Z1307,Z5627,Z1307,Z1307⟩,⟨Z2115,(R Z6494 u89 89),Z2115,Z2115⟩,⟨Z2959,Z7075,Z2959,Z2959⟩⟩,⟨⟨(R u3 Z532 3),Z4861,(R Z7701 u89 89),(R u3 Z532 3)⟩,⟨(R Z1518 u89 89),Z5851,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2241,Z6706,Z2241,Z2241⟩,⟨Z3132,(R Z7193 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z735,Z5071,Z735,Z735⟩,⟨(R u50 Z1724 50),Z6090,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2362 48),(R (R Z6795 u68 68) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7306,Z3378,Z3378⟩⟩,⟨⟨Z1076,Z5280,Z1076,Z1076⟩,⟨(R u118 Z1960 118),Z6280,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6921 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3660,Z7425,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,Z7452,(R u65 Z32 65)⟩,⟨(R u118 Z1130 118),Z5453,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2009,Z6324,Z2009,Z2009⟩,⟨(R u118 Z2780 118),Z6973,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z336,Z4644,Z7565,Z336⟩,⟨Z1373,Z5706,Z1373,Z1373⟩,⟨Z2164,Z6544,Z2164,Z2164⟩,⟨(R Z2998 u114 114),Z7115,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4920,Z7740,(R Z614 u74 74)⟩,⟨(R u96 Z1561 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,(R Z6738 u68 68),Z2300,Z2300⟩,⟨(R Z3182 u54 54),(R Z7234 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z777,Z5132,Z777,Z777⟩,⟨Z1822,Z6158,Z1822,Z1822⟩,⟨(R u48 Z2410 48),(R (R Z6831 u68 68) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,(R Z7343 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3828,Z7483,(R u3 Z150 3)⟩,⟨(R u83 Z1186 83),Z5534,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2028,Z6370,Z2028,Z2028⟩,⟨Z2821,Z7002,Z2821,Z2821⟩⟩,⟨⟨Z379,Z4755,Z7652,Z379⟩,⟨(R u96 Z1440 96),Z5743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2199,Z6594,Z2199,Z2199⟩,⟨Z3041,Z7137,Z3041,Z3041⟩⟩,⟨⟨Z656,Z4986,Z7773,Z656⟩,⟨(R u96 Z1604 96),(R Z6004 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,(R (R Z6757 u68 68) u74 74),Z2328,Z2328⟩,⟨Z3235,(R Z7254 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z926,Z5183,Z926,Z926⟩,⟨Z1899,(R Z6198 u74 74),Z1899,Z1899⟩,⟨(R u112 Z2472 112),(R Z6853 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3531,Z7363,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z261,Z3867,(R Z7514 u89 89),Z261⟩,⟨(R u96 Z1235 96),Z5580,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6456,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7046 u74 74),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4828,Z7684,(R (R Z483 u2 2) u9 9)⟩,⟨Z1500,Z5824,Z1500,Z1500⟩,⟨Z2228,Z6640,Z2228,Z2228⟩,⟨(R u116 Z3093 116),(R (R Z7177 u74 74) u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z694,Z5055,Z694,Z694⟩,⟨(R u96 Z1652 96),Z6046,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,(R Z6779 u68 68),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7277 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5237,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1937,Z6246,Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z6891,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,Z7399,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z293,Z3883,Z7536,Z293⟩,⟨Z1313,Z5652,Z1313,Z1313⟩,⟨Z2122,(R Z6502 u89 89),Z2122,Z2122⟩,⟨(R u50 Z2964 50),Z7081,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z550,Z4875,(R Z7705 u89 89),Z550⟩,⟨(R u32 Z1522 32),Z5859,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R Z6715 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R Z7201 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z740,Z5081,Z740,Z740⟩,⟨Z1751,(R Z6104 u74 74),Z1751,Z1751⟩,⟨(R u112 Z2376 112),(R Z6799 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,Z7311,Z3412,Z3412⟩⟩,⟨⟨(R Z1091 u81 81),Z5304,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1967 118),Z6288,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6925,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3666,Z7431,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3760,Z7458,(R u65 Z71 65)⟩,⟨(R u118 Z1139 118),Z5483,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2016,Z6340,Z2016,Z2016⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6983 u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4708,(R Z7636 u89 89),(R Z347 u67 67)⟩,⟨(R u83 Z1395 83),Z5718,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2170,Z6560,Z2170,Z2170⟩,⟨Z3009,(R Z7120 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z621,Z4930,Z7746,Z621⟩,⟨(R u32 Z1576 32),(R Z5974 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,(R Z6744 u68 68),Z2306,Z2306⟩,⟨(R u118 Z3192 118),(R (R Z7238 u74 74) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5142,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,(R Z6170 u74 74),Z1846,Z1846⟩,⟨(R u112 Z2430 112),(R (R Z6837 u68 68) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,(R Z7349 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3832,Z7488,(R u65 Z221 65)⟩,⟨(R u83 Z1192 83),Z5540,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2039 48),Z6376,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,Z7009,Z2833,Z2833⟩⟩,⟨⟨(R Z404 u68 68),Z4763,Z7658,(R Z404 u68 68)⟩,⟨(R u96 Z1450 96),Z5749,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,Z6600,Z2205,Z2205⟩,⟨(R Z3049 u115 115),Z7143,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z666,Z5002,Z7781,Z666⟩,⟨(R u96 Z1608 96),(R Z6019 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,(R Z6764 u68 68),Z2332,Z2332⟩,⟨Z3253,(R Z7258 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5189,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1906,(R Z6206 u74 74),Z1906,Z1906⟩,⟨(R u112 Z2476 112),(R Z6860 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,Z7369,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3871,(R Z7520 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5591,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z6466,Z2084,Z2084⟩,⟨(R u113 Z2927 113),Z7058,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z4843,(R Z7689 u89 89),Z518⟩,⟨Z1507,Z5828,Z1507,Z1507⟩,⟨Z2232,Z6650,Z2232,Z2232⟩,⟨Z3109,(R Z7181 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z706,Z5060,Z706,Z706⟩,⟨(R u96 Z1656 96),(R Z6058 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2348,(R Z6784 u68 68),Z2348,Z2348⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩,⟨⟨Z1044,Z5259,Z1044,Z1044⟩,⟨Z1951,Z6256,Z1951,Z1951⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6898,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3618,Z7403,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z297,Z4148,Z7542,Z297⟩,⟨Z1327,Z5662,Z1327,Z1327⟩,⟨Z2133,(R Z6520 u89 89),Z2133,Z2133⟩,⟨Z2975,Z7086,Z2975,Z2975⟩⟩,⟨⟨(R Z559 u67 67),Z4896,(R Z7711 u89 89),(R Z559 u67 67)⟩,⟨(R u32 Z1533 32),Z5865,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),(R Z6722 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3151,(R Z7206 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z748,Z5100,Z748,Z748⟩,⟨(R Z1761 u114 114),Z6112,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2386 112),(R Z6805 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7317,Z3433,Z3433⟩⟩,⟨⟨Z1096,Z5312,Z1096,Z1096⟩,⟨Z1972,Z6295,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6936,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3677,(R Z7436 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3764,Z7464,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1148,Z5502,Z1148,Z1148⟩,⟨Z2020,Z6348,Z2020,Z2020⟩,⟨Z2796,Z6992,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u67 67),Z4736,(R Z7642 u89 89),(R Z352 u67 67)⟩,⟨(R Z1409 u89 89),Z5726,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2184 u74 74),Z6570,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7127 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4957,Z7752,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z5988 u68 68) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R (R Z6748 u68 68) u74 74),Z2312,Z2312⟩,⟨(R u118 Z3204 118),(R (R Z7244 u74 74) u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5146,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1856 116),(R Z6178 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2434 112),(R Z6841 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3512,Z7353,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3858,Z7504,(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5561,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6392,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2838 u115 115),Z7019,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4774,Z7664,(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),Z5791,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2214,Z6616,Z2214,Z2214⟩,⟨Z3055,Z7149,Z3055,Z3055⟩⟩,⟨⟨Z670,Z5014,Z7795,Z670⟩,⟨(R u96 Z1644 96),(R Z6028 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2336,(R Z6769 u68 68),Z2336,Z2336⟩,⟨Z3262,(R Z7264 u74 74),Z3262,Z3262⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5203,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1919,(R Z6224 u74 74),Z1919,Z1919⟩,⟨(R u112 Z2480 112),(R Z6866 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,Z7380,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z284,Z3875,Z7524,Z284⟩,⟨Z1250,Z5603,Z1250,Z1250⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6484,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2942 u89 89),Z7068,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z522,Z4853,(R Z7695 u89 89),Z522⟩,⟨(R Z1514 u89 89),Z5834,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2237,Z6696,Z2237,Z2237⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7188 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z5066,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6072,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),(R Z6790 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7299,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5264,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1956 118),Z6264,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u116 Z2673 116),(R Z6905 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3641,Z7409,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4224,Z7548,(R u3 Z305 3)⟩,⟨Z1351,Z5679,Z1351,Z1351⟩,⟨Z2138,(R Z6530 u89 89),Z2138,Z2138⟩,⟨Z2984,Z7092,Z2984,Z2984⟩⟩,⟨⟨(R Z564 u67 67),Z4903,(R Z7727 u89 89),(R Z564 u67 67)⟩,⟨(R u96 Z1547 96),Z5871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),(R Z6728 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,(R Z7212 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z763,Z5114,Z763,Z763⟩,⟨(R u3 Z1783 3),Z6130,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2390 112),(R Z6821 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3441,Z7333,Z3441,Z3441⟩⟩,⟨⟨Z1103,Z5392,Z1103,Z1103⟩,⟨Z1989,(R Z6306 u89 89),Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z6949,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3701,(R Z7442 u89 89),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7449,(R u65 Z23 65)⟩,⟨Z1127,Z5430,Z1127,Z1127⟩,⟨Z1999,Z6318,Z1999,Z1999⟩,⟨(R u118 Z2774 118),Z6957,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z320,Z4596,Z7562,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z5695,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2156,Z6538,Z2156,Z2156⟩,⟨(R Z2994 u114 114),Z7110,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z591,Z4911,Z7737,Z591⟩,⟨(R u96 Z1558 96),(R Z5956 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),(R Z6734 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3179 u54 54),(R Z7229 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z773,Z5122,Z773,Z773⟩,⟨(R (R Z1815 u67 67) u115 115),Z6140,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R Z6828 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3449,Z7340,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3825,Z7471,(R u3 Z146 3)⟩,⟨(R u83 Z1181 83),Z5516,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2025,Z6364,Z2025,Z2025⟩,⟨(R (R Z2810 u51 51) u53 53),Z6999,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z366,Z4746,Z7649,Z366⟩,⟨(R u32 Z1430 32),Z5738,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨Z3035,Z7134,Z3035,Z3035⟩⟩,⟨⟨Z651,Z4980,Z7767,Z651⟩,⟨(R u96 Z1601 96),(R Z5998 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2320,(R (R Z6754 u68 68) u74 74),Z2320,Z2320⟩,⟨Z3224,(R Z7249 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z920,Z5171,Z920,Z920⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6192 u74 74) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2458 48),(R Z6848 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3524,Z7360,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3863,Z7511,(R u65 Z239 65)⟩,⟨(R u32 Z1221 32),Z5576,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6450 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7043 u74 74),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z478,Z4802,Z7671,Z478⟩,⟨Z1484,Z5815,Z1484,Z1484⟩,⟨Z2224,Z6626,Z2224,Z2224⟩,⟨(R u116 Z3086 116),Z7171,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z679,Z5042,Z7816,Z679⟩,⟨(R u96 Z1649 96),Z6040,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,(R Z6776 u68 68),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7271 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u83 Z1017 83),Z5224,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1925,Z6236,Z1925,Z1925⟩,⟨(R u112 Z2485 112),(R Z6880 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3574,Z7395,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z290,Z3880,Z7531,Z290⟩,⟨Z1309,Z5633,Z1309,Z1309⟩,⟨Z2116,(R Z6496 u89 89),Z2116,Z2116⟩,⟨(R u50 Z2961 50),Z7078,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z541,Z4862,(R Z7702 u89 89),Z541⟩,⟨Z1519,Z5852,Z1519,Z1519⟩,⟨Z2242,Z6708,Z2242,Z2242⟩,⟨Z3134,(R Z7194 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z736,Z5072,Z736,Z736⟩,⟨(R u50 Z1729 50),Z6092,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2363 48),(R Z6796 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3392,Z7308,Z3392,Z3392⟩⟩,⟨⟨Z1077,Z5288,Z1077,Z1077⟩,⟨(R u118 Z1962 118),Z6282,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6922,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3661,Z7426,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3756,Z7453,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u118 Z1131 118),Z5455,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2010,Z6334,Z2010,Z2010⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6979,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z341,Z4648,(R Z7633 u89 89),Z341⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨Z2165,Z6554,Z2165,Z2165⟩,⟨Z2999,Z7117,Z2999,Z2999⟩⟩,⟨⟨(R Z616 u68 68),Z4924,Z7741,(R Z616 u68 68)⟩,⟨Z1572,(R Z5966 u68 68),Z1572,Z1572⟩,⟨Z2301,(R Z6739 u68 68),Z2301,Z2301⟩,⟨(R Z3184 u54 54),(R Z7235 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5137,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1842 u52 52),Z6160,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u48 Z2411 48),(R (R Z6832 u68 68) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,(R Z7344 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z7485,Z158⟩,⟨(R u83 Z1187 83),Z5537,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2029,Z6372,Z2029,Z2029⟩,⟨Z2823,Z7006,Z2823,Z2823⟩⟩,⟨⟨Z382,Z4757,Z7653,Z382⟩,⟨(R u96 Z1444 96),Z5744,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z6596,Z2202,Z2202⟩,⟨Z3044,Z7138,Z3044,Z3044⟩⟩,⟨⟨Z657,Z4992,Z7775,Z657⟩,⟨(R u96 Z1605 96),(R Z6014 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,(R (R Z6760 u68 68) u74 74),Z2329,Z2329⟩,⟨Z3236,(R Z7255 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5184,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1900,(R Z6199 u74 74),Z1900,Z1900⟩,⟨(R u112 Z2473 112),(R Z6854 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,Z7366,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3868,(R Z7515 u89 89),Z262⟩,⟨(R u96 Z1236 96),Z5583,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6458,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7050 u74 74),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4831,Z7685,(R (R Z484 u2 2) u9 9)⟩,⟨Z1501,Z5825,Z1501,Z1501⟩,⟨Z2229,Z6642,Z2229,Z2229⟩,⟨Z3101,(R Z7178 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨(R u96 Z1653 96),Z6048,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,(R Z6781 u68 68),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7287 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1028 116),Z5240,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1946,(R Z6250 u89 89),Z1946,Z1946⟩,⟨(R u113 Z2518 113),Z6892,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R Z7400 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z294,Z3884,Z7537,Z294⟩,⟨Z1315,Z5657,Z1315,Z1315⟩,⟨Z2125,(R Z6504 u89 89),Z2125,Z2125⟩,⟨Z2965,Z7083,Z2965,Z2965⟩⟩,⟨⟨Z551,Z4878,(R Z7708 u89 89),Z551⟩,⟨(R u32 Z1523 32),Z5861,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R Z6717 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3144,(R Z7203 u74 74),Z3144,Z3144⟩⟩,⟨⟨Z745,Z5083,Z745,Z745⟩,⟨Z1753,Z6106,Z1753,Z1753⟩,⟨(R u112 Z2377 112),(R Z6802 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3418,Z7312,Z3418,Z3418⟩⟩,⟨⟨(R Z1093 u81 81),Z5305,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1968,Z6290,Z1968,Z1968⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6928,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3668,Z7433,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3761,Z7459,(R (R Z87 u68 68) u74 74)⟩,⟨(R u118 Z1140 118),Z5484,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2017,Z6342,Z2017,Z2017⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6984 u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z4720,(R Z7639 u89 89),(R Z348 u67 67)⟩,⟨(R u83 Z1403 83),Z5720,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2176,Z6564,Z2176,Z2176⟩,⟨Z3018,(R Z7121 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z622,Z4932,Z7747,Z622⟩,⟨(R u32 Z1577 32),(R Z5976 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,(R Z6745 u68 68),Z2308,Z2308⟩,⟨(R u118 Z3193 118),(R (R Z7239 u74 74) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5143,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1847 116),(R Z6172 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2431 112),(R (R Z6838 u68 68) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,(R Z7350 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3852,(R Z7501 u89 89),(R u65 Z225 65)⟩,⟨(R u83 Z1193 83),Z5541,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2044 48),Z6386,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),Z7013,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z405 u68 68),Z4767,Z7659,(R Z405 u68 68)⟩,⟨(R u96 Z1451 96),Z5752,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2206,Z6602,Z2206,Z2206⟩,⟨(R Z3050 u115 115),Z7144,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z667,Z5005,Z7791,Z667⟩,⟨(R u32 Z1629 32),(R Z6020 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,(R Z6765 u68 68),Z2333,Z2333⟩,⟨Z3258,(R Z7261 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u83 Z967 83),Z5191,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1907,(R Z6208 u74 74),Z1907,Z1907⟩,⟨(R u112 Z2477 112),(R Z6861 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3555,Z7374,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3872,(R Z7521 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5597,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6468,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2930 113),Z7059,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4848,(R Z7690 u89 89),Z519⟩,⟨Z1508,Z5829,Z1508,Z1508⟩,⟨Z2233,Z6652,Z2233,Z2233⟩,⟨Z3115,(R Z7184 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z707,Z5062,Z707,Z707⟩,⟨(R u96 Z1657 96),Z6062,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2349 48),(R Z6785 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R Z7296 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5261,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u118 Z1953 118),Z6258,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6900,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3619,Z7404,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z298,Z4160,Z7543,Z298⟩,⟨Z1330,Z5666,Z1330,Z1330⟩,⟨Z2134,(R Z6522 u89 89),Z2134,Z2134⟩,⟨Z2976,Z7087,Z2976,Z2976⟩⟩,⟨⟨(R Z560 u67 67),Z4897,(R Z7714 u89 89),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),Z5867,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),(R Z6723 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3152,(R Z7207 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z749,Z5101,Z749,Z749⟩,⟨(R Z1762 u114 114),Z6114,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2387 112),(R (R Z6818 u68 68) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,Z7318,Z3434,Z3434⟩⟩,⟨⟨Z1098,Z5342,Z1098,Z1098⟩,⟨Z1977,Z6296,Z1977,Z1977⟩,⟨(R u113 Z2720 113),Z6937,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3680,(R Z7437 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3820,Z7465,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1164,Z5505,Z1164,Z1164⟩,⟨Z2021,Z6354,Z2021,Z2021⟩,⟨Z2797,Z6993,Z2797,Z2797⟩⟩,⟨⟨Z354,Z4740,Z7643,Z354⟩,⟨(R u32 Z1414 32),Z5727,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u74 74),Z6572,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7128,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4965,Z7753,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),(R Z5990 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,(R (R Z6749 u68 68) u74 74),Z2313,Z2313⟩,⟨Z3207,(R (R Z7245 u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z883,Z5147,Z883,Z883⟩,⟨(R u116 Z1858 116),(R Z6180 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2435 112),(R Z6844 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3517,Z7354,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,Z7505,(R u65 Z232 65)⟩,⟨(R u32 Z1215 32),Z5564,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6394,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2839 u115 115),Z7031,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4775,Z7665,(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1458 96),Z5795,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,Z6618,Z2217,Z2217⟩,⟨Z3075,Z7151,Z3075,Z3075⟩⟩,⟨⟨Z671,Z5015,Z7796,Z671⟩,⟨(R u96 Z1645 96),Z6030,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2337,(R Z6770 u68 68),Z2337,Z2337⟩,⟨Z3264,(R Z7265 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5211,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1920,(R Z6226 u74 74),Z1920,Z1920⟩,⟨(R u112 Z2481 112),(R Z6867 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,Z7381,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z285,Z3876,Z7527,Z285⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5607,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z6488,Z2110,Z2110⟩,⟨Z2946,Z7070,Z2946,Z2946⟩⟩,⟨⟨(R u3 Z529 3),Z4854,(R Z7696 u89 89),(R u3 Z529 3)⟩,⟨(R Z1515 u89 89),Z5836,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2238,Z6700,Z2238,Z2238⟩,⟨(R Z3128 u57 57),(R Z7190 u74 74),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z721,Z5068,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6074,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),(R Z6791 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,Z7300,Z3341,Z3341⟩⟩,⟨⟨Z1070,Z5265,Z1070,Z1070⟩,⟨Z1957,Z6266,Z1957,Z1957⟩,⟨(R u116 Z2674 116),(R Z6908 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3644,Z7410,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z308,Z4236,Z7549,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5681,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2141,(R Z6532 u89 89),Z2141,Z2141⟩,⟨Z2985,Z7093,Z2985,Z2985⟩⟩,⟨⟨Z567,Z4904,(R Z7730 u89 89),Z567⟩,⟨(R u96 Z1548 96),Z5872,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),(R Z6730 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,(R Z7213 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z764,Z5115,Z764,Z764⟩,⟨(R (R Z1786 u33 33) u51 51),Z6132,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2399,(R Z6822 u68 68),Z2399,Z2399⟩,⟨Z3443,Z7334,Z3443,Z3443⟩⟩,⟨⟨(R Z1119 u54 54),Z5414,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1990,(R Z6308 u89 89),Z1990,Z1990⟩,⟨(R u118 Z2763 118),Z6950,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3703,(R Z7443 u89 89),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7450,(R u65 Z28 65)⟩,⟨(R u118 Z1128 118),Z5433,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2004,Z6320,Z2004,Z2004⟩,⟨(R u118 Z2775 118),(R Z6971 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z330,Z4628,Z7563,Z330⟩,⟨(R Z1359 u74 74),Z5700,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2159,Z6540,Z2159,Z2159⟩,⟨(R Z2996 u114 114),Z7111,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4912,Z7738,(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1559 96),(R Z5958 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),(R Z6736 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u54 54),(R Z7230 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z774,Z5126,Z774,Z774⟩,⟨(R (R Z1817 u67 67) u115 115),Z6142,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R (R Z6829 u68 68) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7341,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3826,Z7472,(R u3 Z147 3)⟩,⟨Z1184,Z5518,Z1184,Z1184⟩,⟨Z2026,Z6366,Z2026,Z2026⟩,⟨(R (R Z2813 u51 51) u53 53),Z7000,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4750,Z7650,Z377⟩,⟨(R u32 Z1431 32),Z5741,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,Z6590,Z2192,Z2192⟩,⟨Z3037,Z7135,Z3037,Z3037⟩⟩,⟨⟨Z652,Z4981,Z7768,Z652⟩,⟨(R u96 Z1602 96),(R Z6000 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,(R (R Z6755 u68 68) u74 74),Z2326,Z2326⟩,⟨Z3225,(R Z7250 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z921,Z5173,Z921,Z921⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6194 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2462 48),(R Z6849 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,Z7361,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z244,Z3864,(R Z7512 u89 89),Z244⟩,⟨(R u96 Z1229 96),Z5577,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6452 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2870 118),(R Z7044 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4812,Z7672,(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5816,Z1485,Z1485⟩,⟨Z2225,Z6628,Z2225,Z2225⟩,⟨(R u116 Z3087 116),(R Z7174 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z680,Z5046,Z7831,Z680⟩,⟨(R u96 Z1650 96),Z6042,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R Z6777 u68 68),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7274 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5227,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1929,Z6238,Z1929,Z1929⟩,⟨(R u112 Z2487 112),(R Z6881 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3575,Z7396,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z291,Z3881,Z7532,Z291⟩,⟨Z1310,Z5635,Z1310,Z1310⟩,⟨Z2119,(R Z6498 u89 89),Z2119,Z2119⟩,⟨Z2962,Z7079,Z2962,Z2962⟩⟩,⟨⟨Z545,Z4863,(R Z7703 u89 89),Z545⟩,⟨(R u32 Z1520 32),Z5855,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z6712,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3137,(R Z7198 u74 74),Z3137,Z3137⟩⟩,⟨⟨Z737,Z5077,Z737,Z737⟩,⟨(R (R Z1734 u2 2) u33 33),Z6098,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2364 48),(R Z6797 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7309 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1083,Z5291,Z1083,Z1083⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6923,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3663,Z7427,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3758,Z7454,(R u65 Z67 65)⟩,⟨(R u118 Z1134 118),Z5459,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2014,Z6336,Z2014,Z2014⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6980,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z342,Z4656,(R Z7634 u89 89),Z342⟩,⟨(R Z1385 u19 19),Z5712,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2167,Z6556,Z2167,Z2167⟩,⟨Z3005,(R Z7118 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4926,Z7744,(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1573 32),(R Z5970 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2303,(R Z6740 u68 68),Z2303,Z2303⟩,⟨(R u118 Z3189 118),(R Z7236 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5139,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u52 52),Z6166,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2428 112),(R (R Z6835 u68 68) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R Z7345 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3830,Z7486,Z159⟩,⟨Z1190,Z5538,Z1190,Z1190⟩,⟨(R u48 Z2032 48),Z6374,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,Z7007,Z2828,Z2828⟩⟩,⟨⟨(R Z401 u68 68),Z4758,Z7656,(R Z401 u68 68)⟩,⟨(R u96 Z1445 96),Z5745,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z6598,Z2203,Z2203⟩,⟨(R Z3046 u115 115),Z7141,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z663,Z4996,Z7779,Z663⟩,⟨(R u96 Z1606 96),(R Z6017 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,(R (R Z6761 u68 68) u74 74),Z2330,Z2330⟩,⟨Z3248,(R Z7256 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5185,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1901,(R Z6200 u74 74),Z1901,Z1901⟩,⟨(R u112 Z2474 112),(R Z6855 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3540,Z7367,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z263,Z3869,(R Z7518 u89 89),Z263⟩,⟨(R u96 Z1238 96),Z5585,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6460,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),(R Z7052 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4833,Z7686,Z512⟩,⟨Z1502,Z5826,Z1502,Z1502⟩,⟨Z2230,Z6644,Z2230,Z2230⟩,⟨Z3105,(R Z7179 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z697,Z5057,Z697,Z697⟩,⟨(R u96 Z1654 96),Z6054,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2346,(R (R Z6782 u68 68) u89 89),Z2346,Z2346⟩,⟨Z3320,(R Z7291 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u116 Z1030 116),Z5242,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1948 u54 54),(R Z6252 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6893,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3616,Z7401,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z295,Z3886,Z7538,Z295⟩,⟨Z1316,Z5658,Z1316,Z1316⟩,⟨Z2128,(R Z6506 u89 89),Z2128,Z2128⟩,⟨(R u50 Z2966 50),(R Z7084 u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z554,Z4882,(R Z7709 u89 89),Z554⟩,⟨(R u32 Z1531 32),Z5862,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),(R Z6719 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3145,(R (R Z7204 u74 74) u89 89),Z3145,Z3145⟩⟩,⟨⟨Z746,Z5091,Z746,Z746⟩,⟨Z1756,Z6108,Z1756,Z1756⟩,⟨(R u112 Z2378 112),(R Z6803 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3420,Z7313,Z3420,Z3420⟩⟩,⟨⟨(R Z1094 u81 81),Z5306,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 Z1969 118),Z6293,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6929,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3670,(R Z7434 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3762,Z7460,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u118 Z1141 118),Z5487,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2018,Z6344,Z2018,Z2018⟩,⟨Z2787,(R Z6985 u89 89),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u67 67),Z4732,(R Z7640 u89 89),(R Z349 u67 67)⟩,⟨(R u83 Z1404 83),Z5723,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2179,Z6566,Z2179,Z2179⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7124 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4942,Z7750,Z628⟩,⟨(R u32 Z1578 32),(R Z5982 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,(R Z6746 u68 68),Z2310,Z2310⟩,⟨(R u118 Z3201 118),(R (R Z7240 u74 74) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5144,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1850 116),(R Z6174 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2432 112),(R Z6839 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,(R Z7351 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3854,Z7502,(R u65 Z226 65)⟩,⟨Z1198,Z5558,Z1198,Z1198⟩,⟨(R u48 Z2045 48),Z6388,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),Z7015,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u65 Z443 65),Z4769,Z7660,(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),Z5785,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,Z6604,Z2208,Z2208⟩,⟨(R Z3051 u115 115),Z7145,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z668,Z5007,Z7793,Z668⟩,⟨(R u32 Z1642 32),(R Z6022 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2334,(R Z6767 u68 68),Z2334,Z2334⟩,⟨Z3260,(R Z7262 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5192,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1911,(R Z6220 u74 74),Z1911,Z1911⟩,⟨(R u112 Z2478 112),(R Z6862 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3557,Z7375,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z282,Z3873,Z7522,Z282⟩,⟨(R u96 Z1245 96),Z5601,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6480,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z7060,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u3 Z520 3),Z4850,(R Z7693 u89 89),(R u3 Z520 3)⟩,⟨Z1512,Z5830,Z1512,Z1512⟩,⟨Z2235,Z6690,Z2235,Z2235⟩,⟨Z3121,(R Z7185 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z718 u74 74),Z5063,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1658 96),Z6066,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),(R Z6786 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7297,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5262,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z6260,Z1954,Z1954⟩,⟨(R u116 Z2671 116),(R Z6901 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3620,Z7407,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z299,Z4172,Z7544,Z299⟩,⟨Z1333,Z5671,Z1333,Z1333⟩,⟨Z2135,(R Z6524 u89 89),Z2135,Z2135⟩,⟨Z2979,Z7088,Z2979,Z2979⟩⟩,⟨⟨(R Z562 u67 67),Z4900,(R Z7715 u89 89),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z5868,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),(R Z6724 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3153,(R Z7208 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z761,Z5104,Z761,Z761⟩,⟨(R Z1763 u114 114),Z6122,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2388 112),(R Z6819 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,Z7319,Z3437,Z3437⟩⟩,⟨⟨Z1100,Z5362,Z1100,Z1100⟩,⟨Z1980,Z6302,Z1980,Z1980⟩,⟨(R u113 Z2724 113),Z6943,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3697,(R Z7440 u89 89),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3822,Z7466,(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1173 u19 19),Z5508,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2022,Z6356,Z2022,Z2022⟩,⟨Z2807,Z6994,Z2807,Z2807⟩⟩,⟨⟨Z356,Z4741,Z7644,Z356⟩,⟨(R u32 Z1420 32),Z5730,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2186 u74 74),Z6574,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3026,Z7129,Z3026,Z3026⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4968,Z7763,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),(R Z5992 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R (R Z6750 u68 68) u74 74),Z2314,Z2314⟩,⟨Z3211,(R (R Z7246 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u50 Z896 50),Z5160,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1866 u68 68),(R Z6186 u74 74),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2436 112),(R Z6845 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3519,Z7355,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,Z7508,(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5565,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z6396,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R Z7039 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z471,Z4779,Z7666,Z471⟩,⟨Z1466,Z5801,Z1466,Z1466⟩,⟨Z2218,Z6620,Z2218,Z2218⟩,⟨(R Z3077 u52 52),Z7155,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z676,Z5016,Z7799,Z676⟩,⟨(R u96 Z1646 96),(R Z6034 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R Z6771 u68 68),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7268 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z5213,Z989,Z989⟩,⟨Z1922,(R Z6228 u74 74),Z1922,Z1922⟩,⟨(R u112 Z2482 112),(R Z6868 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7382,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z286,Z3877,Z7528,Z286⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5624,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z6490,Z2112,Z2112⟩,⟨(R u50 Z2957 50),Z7072,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u3 Z530 3),Z4857,(R Z7697 u89 89),(R u3 Z530 3)⟩,⟨Z1516,Z5837,Z1516,Z1516⟩,⟨Z2239,Z6702,Z2239,Z2239⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7191 u74 74) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z5069,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6076,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),(R Z6792 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3343,Z7304,Z3343,Z3343⟩⟩,⟨⟨Z1071,Z5266,Z1071,Z1071⟩,⟨(R u118 Z1958 118),Z6268,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6909 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3647,(R Z7423 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z309,Z4492,Z7550,Z309⟩,⟨(R Z1355 u89 89),Z5684,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2144,Z6533,Z2144,Z2144⟩,⟨Z2988,Z7094,Z2988,Z2988⟩⟩,⟨⟨Z580,Z4906,(R Z7731 u89 89),Z580⟩,⟨(R u96 Z1549 96),Z5895,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),(R (R Z6731 u68 68) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3157,(R Z7214 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z765,Z5116,Z765,Z765⟩,⟨Z1796,Z6134,Z1796,Z1796⟩,⟨(R u48 Z2402 48),(R Z6825 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7335,Z3445,Z3445⟩⟩,⟨⟨(R Z1121 u54 54),Z5417,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1991,Z6310,Z1991,Z1991⟩,⟨(R u118 Z2764 118),Z6952,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3704,Z7444,Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38266 ok38266)
