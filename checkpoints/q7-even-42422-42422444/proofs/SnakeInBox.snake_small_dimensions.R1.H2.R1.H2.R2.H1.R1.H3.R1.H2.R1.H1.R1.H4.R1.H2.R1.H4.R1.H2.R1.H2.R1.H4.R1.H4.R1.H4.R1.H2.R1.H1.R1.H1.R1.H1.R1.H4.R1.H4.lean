import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s39719 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3440941) (lf 801717707270930444) (lf 1138823)) (node (lf 1319069) (lf 9372026936926361485336) (lf 1071947978161569828) (lf 1319069)) (node (lf 1056829) (lf 9150422830154240180278) (lf 1056829) (lf 1056829)) (node (lf 16980353237) (lf 909818394999078950) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743115) (lf 3285391) (lf 801718806782558222) (lf 95117487743115)) (node (lf 61026049777679) (lf 8855193846986918133790) (lf 7748434242956652068902) (lf 61026049777679)) (node (lf 12249124504285802504266) (lf 9372062995410194464846) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1007659) (lf 115459526328402) (lf 1007659) (lf 1007659))) (node (node (lf 10403111059) (lf 7895981161854204739600) (lf 909820588183601172) (lf 10403111059)) (node (lf 103366442524850) (lf 7600842277067709333544) (lf 909835983628353606) (lf 103366442524850)) (node (lf 1522266157846528083) (lf 1157536164304470028) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654554370230) (lf 675614717875765256) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1270064576834289691) (lf 7895963151853741735960) (lf 7748380190965030502422) (lf 1270064576834289691)) (node (lf 103916399648939) (lf 7527109346167288709164) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 137449758998548) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 9224443968341068857352) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 945832894810177548) (lf 13355835527)) (node (lf 100067236446375) (lf 9297870667660967264284) (lf 945853783786012708) (lf 100067236446375)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 891806195512819754) (lf 8523603999) (lf 8523603999))) (node (node (lf 43433863553039) (lf 3449251) (lf 1107963581578510350) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 6862999530218191224862) (lf 7305712387385840779306) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 9372081016405773746266) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735119) (lf 137449758998636) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447000599) (lf 8855247882485865283600) (lf 1125997771565187092) (lf 47832447000599)) (node (lf 135802102669479) (lf 8855274917277769089064) (lf 111057923014730) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 88520215789582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 74773770305544) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043492070650799079562) (lf 7600842268271616311320) (lf 8781541974282720559126) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 8855401020266358947884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626341195859) (lf 1157560354231730198) (lf 67626341195859) (lf 67626341195859)) (node (lf 3260687) (lf 76972793430028) (lf 3260687) (lf 3260687)))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 1071934784021889038) (lf 84122371432583)) (node (lf 101166412513416) (lf 7822230220953321111580) (lf 111057922768932) (lf 101166412513416)) (node (lf 113812943986823) (lf 9372026955618059157562) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056861) (lf 1157540564901183538) (lf 1056861) (lf 1056861))) (node (node (lf 113811198697607) (lf 3441023) (lf 801725399422943252) (lf 113811198697607)) (node (lf 11879702673) (lf 8855274911780210950174) (lf 9076707904856236048426) (lf 11879702673)) (node (lf 131406606491847) (lf 725164211529007112) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 7453115184498247565320) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782145171) (lf 6346382606463792283672) (lf 115455700910100) (lf 118209782145171)) (node (lf 1515577) (lf 9298086847040151207976) (lf 1126030756914511980) (lf 1515577)) (node (lf 65426780905495) (lf 141296774512654) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732019261) (lf 765686710691774472) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 846764701413228684) (lf 9371756720948718764056) (lf 9224443976037650251798) (lf 846764701413228684)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 1071945232335880218) (lf 138003542139035) (lf 138003542139035)) (node (lf 3473689) (lf 693631315676971020) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403029131) (lf 3424599) (lf 78072573624334) (lf 10403029131)) (node (lf 59926403964941) (lf 8043699236229295472668) (lf 7785512996) (lf 59926403964941)) (node (lf 14027399305) (lf 9298239987019668127816) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 108862456627270) (lf 1712289) (lf 1712289))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 130849265975316) (lf 44533509398537)) (node (lf 102816485367955) (lf 9371873817837565493278) (lf 909824988512075826) (lf 102816485367955)) (node (lf 7583965257) (lf 1157560353292206088) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 74769206771720) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 7822131139562495524888) (lf 135247850012692) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 8855220876281263800364) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 97867339808788) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711701987074490430) (lf 7748542312855034740744) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550798350) (lf 7600959361861928157208) (lf 7305712378589747757082) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 115459526115364) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 8781397853597086302220) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 106505) (lf 3162419) (lf 891789699013197836) (lf 106505)) (node (lf 3557105701) (lf 6346391615862070296604) (lf 801734195516096548) (lf 3557105701)) (node (lf 1564861) (lf 9371864823832450269238) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 91270270484518) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293082253) (lf 3539313) (lf 891790799330131982) (lf 95118293082253)) (node (lf 97318524477583) (lf 7600833264370896437278) (lf 909818391173873702) (lf 97318524477583)) (node (lf 14027432139) (lf 9298140915524447191126) (lf 14027432139) (lf 14027432139)) (node (lf 8389501005) (lf 1157560358258262098) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 9297933711458680799248) (lf 1071950177184858132) (lf 14161240211)) (node (lf 1499191) (lf 7600869298665473605672) (lf 9224281872839343685702) (lf 1499191)) (node (lf 120410953392339) (lf 1071945231396356108) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445145505848) (lf 693629111821877256) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 9297915701458217795608) (lf 765694407273168918) (lf 120407194837147)) (node (lf 138001394393243) (lf 8855274919476792344620) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 141297310793750) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 6272532573176966791180) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 1125976880844734476) (lf 7305658333200028598407)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1107983372787269668) (lf 1384489)) (node (lf 14295867593) (lf 9371864826031473524794) (lf 14295867593) (lf 14295867593)) (node (lf 14967070879) (lf 945849391041364010) (lf 14967070879) (lf 14967070879))) (node (node (lf 1216014783430656015) (lf 3187075) (lf 765694402843820052) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 8043591150937750011934) (lf 7453376411968333201450) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 9372081032898448162936) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 1126030759531855982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033067543) (lf 7896044212248988041232) (lf 108858899480596) (lf 1252047979033067543)) (node (lf 135801968418983) (lf 7600959370658021179432) (lf 111058459918410) (lf 135801968418983)) (node (lf 14832804051) (lf 765700456868823054) (lf 14832804051) (lf 14832804051)) (node (lf 69827243499579) (lf 1107960283042971656) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043618172539877081226) (lf 8855220865286147522584) (lf 909809595080851478) (lf 8043618172539877081226)) (node (lf 1548349) (lf 8855419034664868462636) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 747686059164614682) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408145) (lf 1107962482066096140) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 675618011847245838) (lf 110511187370119)) (node (lf 3154485291) (lf 6863008536317934354460) (lf 1126010965704917028) (lf 3154485291)) (node (lf 113263121064070) (lf 8855355999663247949896) (lf 113263121064070) (lf 113263121064070)) (node (lf 1827033) (lf 141299190497330) (lf 1827033) (lf 1827033))) (node (node (lf 7600842263877932630150) (lf 6420151563962208682000) (lf 84669374873620) (lf 7600842263877932630150)) (node (lf 16174686381) (lf 7600959365160463040542) (lf 9224317886243199926314) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 765700456466169864) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731607728) (lf 8781280757807751200776) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782145159) (lf 7600761203478323494936) (lf 1108000964973576212) (lf 118209782145159)) (node (lf 3825639465) (lf 9150566937645734903848) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 1107974028549603342) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 7453286321284087955464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 7600878297068635340824) (lf 891797393312612378) (lf 1302559)) (node (lf 16980091061) (lf 8855364992568851546158) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 1157560354500165658) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244315) (lf 891789696731217932) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 1125977980355772430) (lf 11476787339)) (node (lf 97318390292621) (lf 8043744272225569259548) (lf 1108016358136594468) (lf 97318390292621)) (node (lf 50033081294923) (lf 9371927886321861476428) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 945866983227408458) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072136) (lf 7895918111459421437968) (lf 801731996492808212) (lf 82209907429036952849072136)) (node (lf 100067639189650) (lf 8855419026968287068190) (lf 945853785531105330) (lf 100067639189650)) (node (lf 14027448521) (lf 88520081440780) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923153974) (lf 891787497707831304) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 828750302635278472) (lf 9150296712871999160344) (lf 765694402843934742) (lf 828750302635278472)) (node (lf 9150418326558640242840) (lf 7527082324569524437036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571222) (lf 111061479538708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824383) (lf 909801899304763400) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218043535) (lf 9298059816646293913624) (lf 945840591391571994) (lf 122606218043535)) (node (lf 12819325087) (lf 9298113875234985246772) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 17247862820) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 303117) (lf 3309875) (lf 9224263826554996965388) (lf 303117)) (node (lf 161631296618535) (lf 6862900449926877265948) (lf 93465468026916) (lf 161631296618535)) (node (lf 2105535) (lf 8043744286519220420662) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 1157555957258895398) (lf 6376087631) (lf 6376087631))) (node (node (lf 774704907479523466) (lf 3211639) (lf 9224281842053018107918) (lf 774704907479523466)) (node (lf 96218744414351) (lf 9150359766565317345310) (lf 9076707902657212792870) (lf 96218744414351)) (node (lf 121509793849485) (lf 9298276023513268551766) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 10805477480) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 7527055287578597376016) (lf 891810587452260372) (lf 29139004497941)) (node (lf 65424633258007) (lf 7379517376979811090472) (lf 1071965570348154950) (lf 65424633258007)) (node (lf 119861130461395) (lf 1107974028415385612) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153058410315055288) (lf 693629116653715464) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407060603019) (lf 7600833261072361553944) (lf 7453286328980669349910) (lf 120407060603019)) (node (lf 138001528610987) (lf 7527172396562072010796) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 1157533965952270358) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 693631310173995020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899086345) (lf 3227975) (lf 78067741655054) (lf 4899086345)) (node (lf 57727112241161) (lf 9371720694350722990108) (lf 108858631045156) (lf 57727112241161)) (node (lf 14228750536) (lf 9298122885732774887482) (lf 14228750536) (lf 14228750536)) (node (lf 17114587343) (lf 1071950180607967274) (lf 17114587343) (lf 17114587343))) (node (node (lf 113809185431691) (lf 3416479) (lf 945838390622994452) (lf 113809185431691)) (node (lf 7583703087) (lf 6863008537417445982238) (lf 8781541985277836836906) (lf 7583703087)) (node (lf 114912858300559) (lf 725156514947497992) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654084812974) (lf 5239505895649074839560) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 118207768879251) (lf 7896125277042280857616) (lf 1126008766681628692) (lf 118207768879251)) (node (lf 135802505322647) (lf 8855337967672552390696) (lf 9076870052035007725642) (lf 135802505322647)) (node (lf 48934106587159) (lf 1157533965415399438) (lf 48934106587159) (lf 48934106587159)) (node (lf 139654890217690) (lf 7748380183268449107976) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 85835946946058649289785356) (lf 6715425574329711493144) (lf 9076707893861119770646) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 104575551798932480008470554) (lf 891801247240732698) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3522833) (lf 7453160222693544607756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 9224047654872394416142) (lf 110512261177481)) (node (lf 837765199746654346) (lf 7600896313666168111132) (lf 115456506216484) (lf 837765199746654346)) (node (lf 57729259986953) (lf 9150512912042392404040) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1157536168196784198) (lf 1810649) (lf 1810649))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 91262015537172) (lf 1187857)) (node (lf 1466419) (lf 8043699237328807100446) (lf 9224443987032766529578) (lf 1466419)) (node (lf 1712209) (lf 909815644542287880) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 639585915219591176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026202252887867526) (lf 6346391613663047041048) (lf 135247849914388) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 9298239969427482083368) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 88521021014036) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754468946108) (lf 9224173752363426136072) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 34636696870927) (lf 9150404799263056248856) (lf 84669643391002) (lf 34636696870927)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 93469293232164) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391773) (lf 76973061996556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624500363) (lf 3440993) (lf 7305676343195658960910) (lf 13624500363)) (node (lf 96768634470540) (lf 9371927859933582409756) (lf 1126035154961088548) (lf 96768634470540)) (node (lf 113813212455051) (lf 9372081008709192351820) (lf 113813212455051) (lf 113813212455051)) (node (lf 909421) (lf 1071967772794011722) (lf 909421) (lf 909421))) (node (node (lf 97316510998665) (lf 6420223621556246741008) (lf 91266444738580) (lf 97316510998665)) (node (lf 29140480991253) (lf 9298239963929923944478) (lf 97863783481394) (lf 29140480991253)) (node (lf 16174948557) (lf 1157509776025010188) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 74774038609928) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 6420223625954293252120) (lf 945838390623109142) (lf 972878685320454280)) (node (lf 32439015923739) (lf 8043591158634331406380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 115457378631700) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 8781596009781667708936) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 7896134288639582126104) (lf 9224317877447106904090) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 9150666023434607001652) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 135250735710244) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 9076563773175485513740) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 11208302727) (lf 3359031) (lf 8781559983183671934988) (lf 11208302727)) (node (lf 96218610196615) (lf 7895918118056491204636) (lf 1107978974740693028) (lf 96218610196615)) (node (lf 2105533) (lf 9150666024534118629430) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 1157560355305472038) (lf 8523604055) (lf 8523604055))) (node (node (lf 918828892453732493) (lf 3342711) (lf 78073111085070) (lf 918828892453732493)) (node (lf 105015105872015) (lf 8043564129339985739806) (lf 8781596026274342125606) (lf 105015105872015)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 141304022384744) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 9297942718657935556624) (lf 97863783038996) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9371765736944066543656) (lf 9076870049835984470086) (lf 93696104730989123407757334)) (node (lf 119861130453138) (lf 141296773791758) (lf 119861130453138) (lf 119861130453138)) (node (lf 8523849851) (lf 801715503818375176) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008776331) (lf 6715398552731947221016) (lf 801723204829069334) (lf 102815008776331)) (node (lf 138001260109979) (lf 9150485875051465343020) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711884953) (lf 141297311383574) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 801717702841499660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 909805195020632078) (lf 22541666230281)) (node (lf 101716168335497) (lf 7895990175650529263644) (lf 1107994367903711268) (lf 101716168335497)) (node (lf 179225630408775) (lf 9298140900131284402234) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 1157562554597195818) (lf 778329) (lf 778329))) (node (node (lf 113811198713999) (lf 3539325) (lf 1107967979624251412) (lf 113811198713999)) (node (lf 7583703081) (lf 8043600158137004769310) (lf 909820590197129258) (lf 7583703081)) (node (lf 113813078204559) (lf 88519813005320) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 630578717038575624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834823) (lf 9372026932528314974224) (lf 1071967769371164692) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 9371864816135868874792) (lf 1071972167417954386) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1157540562485264398) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654822838458) (lf 6567806576947399835656) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 85837127663781805736230924) (lf 7822230218754297856024) (lf 945838392905187350) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 945844442769276954) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293463) (lf 693631310845132812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 900812294115631238) (lf 3342675) (lf 801718802353258510) (lf 900812294115631238)) (node (lf 102266259726474) (lf 9150422815860589019164) (lf 130849266532388) (lf 102266259726474)) (node (lf 14027399367) (lf 9150548940839411433544) (lf 14027399367) (lf 14027399367)) (node (lf 1777873) (lf 108862456561734) (lf 1777873) (lf 1777873))) (node (node (lf 26939175854089) (lf 7600761199080276983824) (lf 111055640756244) (lf 26939175854089)) (node (lf 168229171789875) (lf 7896134291938117009438) (lf 8781541989675883348018) (lf 168229171789875)) (node (lf 5436465169) (lf 141296371826696) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039931916340) (lf 639585921125171208) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 13745439023113) (lf 6862900447727854010392) (lf 135247849947156) (lf 13745439023113)) (node (lf 12416639129) (lf 6641611587432091074604) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 17247272980) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 891787500258377736) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 7600896311467144855576) (lf 1125984577425539098) (lf 52228882882575)) (node (lf 8523341883) (lf 7822338320538517733428) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 141300532297764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 1125976880844144652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 8781415869095107444750) (lf 24740957921293)) (node (lf 1433647) (lf 6862945487022662680606) (lf 765703203366191142) (lf 1433647)) (node (lf 113263389532298) (lf 9298122896727891165262) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007727) (lf 1126010968322555978) (lf 1007727) (lf 1007727))) (node (node (lf 7674566190327676371080) (lf 6641602564839673528336) (lf 1107976775717404692) (lf 7674566190327676371080)) (node (lf 93089501971846011145191444) (lf 7895981175048344272936) (lf 97864320385074) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 765700456734605324) (lf 16174948497) (lf 16174948497)) (node (lf 139654621749430) (lf 1125974681820758024) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 1125982378402283542) (lf 50031738724379)) (node (lf 94902964506261946789871642) (lf 9371756731943835041836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973401625) (lf 17247862804) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 1125974681821446152) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 7896161310237346398232) (lf 891803990382395428) (lf 270365)) (node (lf 9371806279240076607646) (lf 9372080995515052818484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 765703206922960934) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 7748434228663000907788) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1204359) (lf 3457325) (lf 9076599801972504543244) (lf 1204359)) (node (lf 1319065) (lf 9372062965723380514840) (lf 91267250044964) (lf 1319065)) (node (lf 466993) (lf 8855337975369133785142) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 1157536166049300518) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787531) (lf 3457393) (lf 7453376396575170412558) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 6420241643651337650206) (lf 801732000385220646) (lf 91277957943850287122137102)) (node (lf 12249052440094493458444) (lf 9372081009808703979598) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 614443) (lf 141301337915474) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 8043555114444149587984) (lf 945849385739436052) (lf 12013723795)) (node (lf 12349513906) (lf 6715425583125804515368) (lf 8781560015069509140550) (lf 12349513906)) (node (lf 185823237144659) (lf 945844441829752844) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 675614718144200712) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 8043537104443686584344) (lf 747680008763654166) (lf 87421711769747)) (node (lf 103916399648923) (lf 7600896322462261133356) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 141304022384660) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 1125974681821544456) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 945832895347048460) (lf 11208417415)) (node (lf 95668787273862) (lf 9371657643955939688476) (lf 97863783039012) (lf 95668787273862)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 1157533967294447658) (lf 14967070935) (lf 14967070935))) (node (node (lf 43433863667727) (lf 3473785) (lf 693636807732150292) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 7379508364282998194206) (lf 7453286339975785627690) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 9298276037806919712880) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735087) (lf 141304022384748) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 9297969740255699828752) (lf 909835981346619412) (lf 47832447049751)) (node (lf 135802102669463) (lf 9150422822457658785832) (lf 1071967769371410506) (lf 135802102669463)) (node (lf 12544308438262509879316) (lf 141296773922830) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727731871803) (lf 74774038741000) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539944263826) (lf 7822203197156533583896) (lf 891795197376643094) (lf 8043618172539944263826)) (node (lf 9224227824150619963546) (lf 9150548925446248644652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626341195851) (lf 1125988427595989014) (lf 67626341195851) (lf 67626341195851)) (node (lf 3293455) (lf 76973061865484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 78073110364174) (lf 92918464454791)) (node (lf 828759099802173576) (lf 8043591149838238384156) (lf 1071967769371164708) (lf 828759099802173576)) (node (lf 118210990497927) (lf 9298276008120105762874) (lf 118210990497927) (lf 118210990497927)) (node (lf 1056857) (lf 141299190399026) (lf 1056857) (lf 1056857))) (node (node (lf 113811198828687) (lf 3473791) (lf 891797393312530452) (lf 113811198828687)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 9224281857446180896810) (lf 16174686383)) (node (lf 131405532684431) (lf 88519813136392) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 7748263089678137262088) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488007) (lf 6420169582758764707864) (lf 115455969345556) (lf 100615985488007)) (node (lf 3825655861) (lf 8855401018067335692328) (lf 137447141703788) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1071945231530573838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 8781415865796572561416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 6863008534118911098904) (lf 747682203089272858) (lf 990895282853224602)) (node (lf 16980091067) (lf 9150485876150976970798) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 1157555956453589018) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 747674506507878412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11476770955) (lf 3539287) (lf 1071934784022020110) (lf 11476770955)) (node (lf 59926403915789) (lf 9371864809538799108124) (lf 135247849947172) (lf 59926403915789)) (node (lf 14564270217) (lf 9372026963314640552008) (lf 14564270217) (lf 14564270217)) (node (lf 9445732885817342951584) (lf 1157560357452955718) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82208726765350394861289480) (lf 6862900443329807499280) (lf 7784923156) (lf 82208726765350394861289480)) (node (lf 102816619585683) (lf 8043744273325080887326) (lf 8781560004074392862770) (lf 102816619585683)) (node (lf 5436416017) (lf 1125988426656464904) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 747672307484491784) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107194376) (lf 7895918115857467949080) (lf 137447141703700) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 6715425585324827770924) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 141299189956628) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889967) (lf 909801898499457032) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86441664369572614550765582) (lf 7822320290746845429784) (lf 7748434236359582302234) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855364995867386429492) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 10805379108) (lf 6241869909) (lf 6241869909)) (node (lf 3490079) (lf 9076545758776975998988) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 172041) (lf 3195187) (lf 891789699281633292) (lf 172041)) (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 891806189405683748) (lf 1315079681447624741)) (node (lf 1564857) (lf 7896134305132256542774) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 141298385092646) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 112710479126669) (lf 3178869) (lf 9224263827654508593166) (lf 112710479126669)) (node (lf 131403519221927) (lf 7822194193255813709854) (lf 909818391442309158) (lf 131403519221927)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 1157562557281550418) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161436819) (lf 9371720687753653223440) (lf 93466273333268) (lf 14161436819)) (node (lf 31339772796951) (lf 7822230227550390878248) (lf 945864780378947654) (lf 31339772796951)) (node (lf 118211795902611) (lf 1157555955514064908) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955257345633878072) (lf 6272586614173472079880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102814874558611) (lf 9371702677753190219800) (lf 8781415873493153955862) (lf 102814874558611)) (node (lf 105015911276715) (lf 9150422824656682041388) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885015) (lf 1157516373765963798) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 7748272099076415275020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1071933684913651724) (lf 1122313)) (node (lf 26940786663461) (lf 6862963500321660567580) (lf 1125997771565187108) (lf 26940786663461)) (node (lf 1679561) (lf 7896134307331279798330) (lf 1679561) (lf 1679561)) (node (lf 14967038159) (lf 1157540564364312618) (lf 14967038159) (lf 14967038159))) (node (node (lf 1216014783430770703) (lf 3219847) (lf 801723200399654932) (lf 1216014783430770703)) (node (lf 8781505959233624260750) (lf 8855247890182446678046) (lf 7748524317148222898218) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 88520216551438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 1157562559160598638) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033116695) (lf 8043618164838932889616) (lf 1071965570347876372) (lf 1252047979033116695)) (node (lf 135801968418967) (lf 7822320299542938452008) (lf 1107996566927278154) (lf 135801968418967)) (node (lf 120960776315090) (lf 1157518572252381198) (lf 120960776315090) (lf 120960776315090)) (node (lf 8255135803) (lf 1125974681820889096) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 9150368770466037219352) (lf 909809595349286934) (lf 1286173)) (node (lf 4094124085) (lf 9150666019036560490540) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1157516374034399258) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 1125976880844013580) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261111943) (lf 3539277) (lf 7748308128972945932302) (lf 110512261111943)) (node (lf 1342104577880981547) (lf 8043600157037493141532) (lf 115455700910116) (lf 1342104577880981547)) (node (lf 117661167575174) (lf 9298077857433082495048) (lf 117661167575174) (lf 117661167575174)) (node (lf 1827025) (lf 1157560356110778418) (lf 1827025) (lf 1827025))) (node (node (lf 7600842271574581174410) (lf 7600743184681767469072) (lf 84669643309076) (lf 7600842271574581174410)) (node (lf 11879653521) (lf 7600977379558972555294) (lf 1071950177185398826) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 801729253485199368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731607728) (lf 630578722407284744) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6715326495144419672198) (lf 7895909108658213191704) (lf 1126015363751493652) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 9298140890235679752232) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1157560353694859278) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 801715507710803976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 17044242358287) (lf 7822239225953552613400) (lf 909811792090529818) (lf 17044242358287)) (node (lf 12684992669) (lf 9150512897748741242926) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1157562553523453978) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 909804095509135372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 7453232281387094294542) (lf 13624270987)) (node (lf 103915460059277) (lf 8855419025868775440412) (lf 1126030756914511908) (lf 103915460059277)) (node (lf 6107553867) (lf 9150666036628746534988) (lf 6107553867) (lf 6107553867)) (node (lf 66527500509225) (lf 111061479784522) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 891803990382395412) (lf 82209907429036952849055752)) (node (lf 102266662445202) (lf 9150566932148176764958) (lf 8781596032871411892274) (lf 102266662445202)) (node (lf 16174948559) (lf 76974471151628) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 909801896485748744) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972865490711134344) (lf 9297870665461944008728) (lf 801723200399769622) (lf 972865490711134344)) (node (lf 1531963) (lf 7600869300864496861228) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 111059332055060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310388927) (lf 9076707886164538376200) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7010483411371519295630) (lf 9371846792941266337816) (lf 8781596019677272358938) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 9371900851529957670964) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 141303216980004) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 7748398199865981878284) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 303125) (lf 3326259) (lf 7748542315054057996300) (lf 303125)) (node (lf 161631833489447) (lf 7379409283991684235292) (lf 93465736462372) (lf 161631833489447)) (node (lf 1548473) (lf 8855401025763917086774) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 91270270582822) (lf 8523604059) (lf 8523604059))) (node (node (lf 918820095555379338) (lf 3252619) (lf 945833994321805326) (lf 918820095555379338)) (node (lf 131403384971431) (lf 9297933719155262193694) (lf 9224281855247157641254) (lf 131403384971431)) (node (lf 14027432077) (lf 9372062999808240975958) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 17247928424) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 7822203192758487072784) (lf 909824986230177812) (lf 46731190542357)) (node (lf 65425170161687) (lf 7896026211044618059816) (lf 1107994367903989830) (lf 65425170161687)) (node (lf 981902380739747986) (lf 1125988426924900364) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153058410315055288) (lf 9076491713382424199176) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073885339) (lf 7822194189957278826520) (lf 801723204023762966) (lf 120409073885339)) (node (lf 138001528610971) (lf 7896107278036934131756) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 1157540563022135318) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 76968230027276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2751668233) (lf 3260743) (lf 765690004797292558) (lf 2751668233)) (node (lf 57727112224777) (lf 6862972507520915324956) (lf 108858899480612) (lf 57727112224777)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157555957527330858) (lf 14966972575) (lf 14966972575))) (node (node (lf 113809185431687) (lf 3441021) (lf 82470351585300) (lf 113809185431687)) (node (lf 3288703017) (lf 7379517371482252951582) (lf 9076689890457726533674) (lf 3288703017)) (node (lf 131405666967751) (lf 1157502079175065608) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957436039342) (lf 630578715964833800) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 87421443301511) (lf 9371864802941729341456) (lf 945866977925742612) (lf 87421443301511)) (node (lf 135801968320663) (lf 9150485872852442087464) (lf 9224444004624952574026) (lf 135801968320663)) (node (lf 65427317907539) (lf 909815644944941070) (lf 65427317907539) (lf 65427317907539)) (node (lf 139654890217658) (lf 747672312182259720) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 85837127537679366701088780) (lf 7379508360984463310872) (lf 9224281846451064619030) (lf 85837127537679366701088780)) (node (lf 4094074925) (lf 7600869301964008489006) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 891797397272313882) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 7748308127873434304524) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 693632410356760590) (lf 110512261243017)) (node (lf 102266259734699) (lf 7896044218846057807900) (lf 1108000964973576228) (lf 102266259734699)) (node (lf 12101460473106039095304) (lf 9298086864632337252424) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 945864784204152902) (lf 1810641) (lf 1810641))) (node (node (lf 9346855575561) (lf 6641530507245635469328) (lf 93461307228180) (lf 9346855575561)) (node (lf 32439284441139) (lf 9150503881753393463326) (lf 7453376416366379712562) (lf 32439284441139)) (node (lf 5436465229) (lf 945844441561317384) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 639585916293333000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7896026205551489900678) (lf 6420178589958019465240) (lf 137447141605396) (lf 7896026205551489900678)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 84671052595220) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606779068) (lf 7453376393276635529224) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52228882915343) (lf 9297978751853001097240) (lf 1071941381091786778) (lf 52228882915343)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 141298653020196) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440925) (lf 1071933684510392332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250295785603809294) (lf 7453250302387237781643)) (node (lf 846773498580123788) (lf 9372026939125384740892) (lf 7305676356389798494246) (lf 846773498580123788)) (node (lf 120410282221707) (lf 8043744299713359953998) (lf 120410282221707) (lf 120410282221707)) (node (lf 1007725) (lf 1157555959674814538) (lf 1007725) (lf 1007725))) (node (node (lf 114908697043081) (lf 7379454313390888255504) (lf 91266713174036) (lf 114908697043081)) (node (lf 64324987412517) (lf 9372026940224896368670) (lf 97864320352306) (lf 64324987412517)) (node (lf 14027432081) (lf 88520081571852) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 1071931485487005704) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 6641584554839210524696) (lf 82470620135446) (lf 1269787)) (node (lf 67623924949035) (lf 8855247897879028072492) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 10805379092) (lf 5973401685) (lf 5973401685)) (node (lf 9445881518900173848766) (lf 945830696323792904) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 9150512885654113337368) (lf 1125984577426128922) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 9298239976024551850036) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 141303753916452) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 9224137725765430362124) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 13355786375) (lf 3522871) (lf 909804098328018956) (lf 13355786375)) (node (lf 100616656707719) (lf 8043492070646436053020) (lf 1125993373518610468) (lf 100616656707719)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 1125991177113255974) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3375481) (lf 1125977980356362254) (lf 1171471)) (node (lf 131404458746023) (lf 9297942726354516951070) (lf 945847188998209574) (lf 131404458746023)) (node (lf 61028331806791) (lf 9372026973210245202010) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 141303216980076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 9371729694952907980816) (lf 1071954575231434772) (lf 1237015)) (node (lf 101717107957927) (lf 7379535391378320605224) (lf 1107994367904088134) (lf 101717107957927)) (node (lf 1744981) (lf 1157507577135939598) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 891787497707962376) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 6862972505321892069400) (lf 7453376400973216923670) (lf 120409073901723)) (node (lf 138001260044443) (lf 9371864818334892130348) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 1157555956185153558) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 891789696731086860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 945833992576466958) (lf 40133852274697)) (node (lf 828759099802173576) (lf 8043564128240474112028) (lf 1126008766681628708) (lf 828759099802173576)) (node (lf 179226167279687) (lf 9371927876426256826426) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1157533967831318578) (lf 778321) (lf 778321))) (node (node (lf 113811198697611) (lf 3359103) (lf 1125982378402168852) (lf 113811198697611)) (node (lf 7583703057) (lf 7600896314765679738910) (lf 909820590465564714) (lf 7583703057)) (node (lf 131406606491851) (lf 74775447896072) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946257) (lf 6272523563778688778248) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 9372080975723843518480) (lf 111058459639828) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 7896134297435675148328) (lf 1126015363751706706) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 88520216346638) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 7305676339897124077576) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 7896017195049270280216) (lf 9224317875248083648534) (lf 103914386186381)) (node (lf 8389107741) (lf 7896044228741662457902) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 1157540563290570778) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900812294652502150) (lf 3391829) (lf 891790796242845710) (lf 900812294652502150)) (node (lf 1417261) (lf 9297996768450533867548) (lf 135247849914404) (lf 1417261)) (node (lf 14564270279) (lf 9371909869724328706120) (lf 14564270279) (lf 14564270279)) (node (lf 2105561) (lf 141300532609094) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898505) (lf 7895909104260166680592) (lf 115454224138260) (lf 44531361898505)) (node (lf 168229171806259) (lf 8043708244528061857822) (lf 891810590539431986) (lf 168229171806259)) (node (lf 5436448841) (lf 1071945231127920648) (lf 5436448841) (lf 5436448841)) (node (lf 1675407238955171892) (lf 8781289765007005958152) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 48932092846101) (lf 7379409281792660979736) (lf 137447141638164) (lf 48932092846101)) (node (lf 16711622839) (lf 7527055302971760164908) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 91270269943828) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243729007) (lf 8781541966586139164680) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86440483642843358226989070) (lf 7896044216647034552344) (lf 6567788572444494970906) (lf 86440483642843358226989070)) (node (lf 4228309023) (lf 8043699249423435006004) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029609626) (lf 111055640756257) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 6272640659568023879692) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 765690009763528718) (lf 42333143965709)) (node (lf 25841409253391) (lf 7379454321087469649950) (lf 8781415882289246978086) (lf 25841409253391)) (node (lf 119860459298954) (lf 9371909873022863589454) (lf 119860459298954) (lf 119860459298954)) (node (lf 909387) (lf 1157562556744679498) (lf 909387) (lf 909387))) (node (node (lf 7674638256168252850316) (lf 6862963493724590800912) (lf 1125991174495322132) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 8855211866882985787432) (lf 1125997771565662258) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 1157518572118163468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050661371592886) (lf 675614713312362504) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738740763) (lf 7527028270378879615000) (lf 6272640665065582018582) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 7896026213243641315372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 141303216979988) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 1071931485487726600) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 8043744270026546003992) (lf 909818389160312868) (lf 270361)) (node (lf 516153) (lf 7896044233139708969014) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 1157518573862993958) (lf 16980353243) (lf 16980353243)) (node (lf 3522857) (lf 801717706465624076) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 1204363) (lf 3506477) (lf 9224173754562449391628) (lf 1204363)) (node (lf 1319057) (lf 9372080980121890029592) (lf 1107976775717404708) (lf 1319057)) (node (lf 1056825) (lf 9150485880549023481910) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 945847192018108454) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093899) (lf 3482023) (lf 891790798524825614) (lf 112710479093899)) (node (lf 97318524510375) (lf 6641602572536254922782) (lf 891803992932794406) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 9372026969911710318676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 1157555960211685458) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 8855211853688846254096) (lf 93465468026900) (lf 14161207443)) (node (lf 12617949362) (lf 7379508369780556333096) (lf 909835984165224518) (lf 12617949362)) (node (lf 185823505580115) (lf 141296640262156) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393833) (lf 8781325793804024987656) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87421711769739) (lf 8855193843688383250456) (lf 7305676347593705472022) (lf 87421711769739)) (node (lf 138001394393267) (lf 7896044227642150830124) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 1157509776696098838) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 639588114242846732) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 1071933684510949388) (lf 13355901063)) (node (lf 100066833784966) (lf 6641584557038233780252) (lf 1071954575231434788) (lf 100066833784966)) (node (lf 2105505) (lf 8855337977568157040698) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 909820594022334506) (lf 14967070927) (lf 14967070927))) (node (node (lf 1215997190170869775) (lf 3506553) (lf 82465788182548) (lf 1215997190170869775)) (node (lf 8781442908838841073806) (lf 7527082316872943042590) (lf 7748434245155675324458) (lf 8781442908838841073806)) (node (lf 61029271330887) (lf 9372063014101892137072) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438094895) (lf 141303217029230) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252030385236410391) (lf 7379517363785671557136) (lf 945864778902454292) (lf 1252030385236410391)) (node (lf 105015642841255) (lf 9297996775047603634216) (lf 1126010965705162826) (lf 105015642841255)) (node (lf 12544308438262711230484) (lf 747686058359308302) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523833435) (lf 1071931485487136776) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539944263818) (lf 7895990173451506008088) (lf 9076689879462610255894) (lf 8043618172539944263818)) (node (lf 9224218816401005428890) (lf 9298122878036193493036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 1157562553255018518) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1071933684510261260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110510650499207) (lf 3391821) (lf 1107963581577723918) (lf 110510650499207)) (node (lf 101166882300040) (lf 8855247889082935050268) (lf 111058459639844) (lf 101166882300040)) (node (lf 118211393151111) (lf 9372062984415078187066) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 141299190431794) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 909811792090447892) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 9297996769550045495326) (lf 945849387216158762) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 141296371269640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 630578721601978376) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 118208171532423) (lf 6862891440528599253016) (lf 1071972167417741332) (lf 118208171532423)) (node (lf 3825655833) (lf 9150548923247225389096) (lf 1126035154961088620) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 1157555955648282638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 9224137723566407106568) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 765696601867190298) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 7896134300734210031662) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 88521021751322) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522841) (lf 765688905285795852) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 78073110495246) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 8043708243428550230044) (lf 137447141638180) (lf 90673421238059478307651596)) (node (lf 972891882211819656) (lf 9372062992111659581512) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 1126008769299300422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907356971112272592904) (lf 7379409277394614468624) (lf 135247849357332) (lf 82209907356971112272592904)) (node (lf 837769598330101906) (lf 9150548917749667250206) (lf 9224281861844227407922) (lf 837769598330101906)) (node (lf 7583965201) (lf 725157614727577612) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 765686706262409224) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280507017) (lf 8043492068447412797464) (lf 693636808403271702) (lf 119307280507017)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 108862456250388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 909801898767892488) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 87421577519247) (lf 7896107267041817853976) (lf 801725403047018522) (lf 87421577519247)) (node (lf 12819325111) (lf 9298086853637220974644) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 17247830052) (lf 6241869901) (lf 6241869901)) (node (lf 3522847) (lf 6567806579146423091212) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 303113) (lf 3227955) (lf 8781541968785162420236) (lf 303113)) (node (lf 1368103) (lf 6641539521041959993372) (lf 909820588183601188) (lf 1368103)) (node (lf 1564849) (lf 9150512902146787754038) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 91270270517286) (lf 1826911) (lf 1826911))) (node (node (lf 112711552868493) (lf 3277173) (lf 909805197302775822) (lf 112711552868493)) (node (lf 131403519221903) (lf 7895981169550786134046) (lf 8781559997477323096102) (lf 131403519221903)) (node (lf 14832738507) (lf 9150666042126304673878) (lf 14832738507) (lf 14832738507)) (node (lf 68727060930605) (lf 17247862888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 945853788618670227) (lf 6862972500923845558288) (lf 1107978974740693012) (lf 945853788618670227)) (node (lf 30239992635415) (lf 8855247895680004816936) (lf 945864781184254022) (lf 30239992635415)) (node (lf 120410819158163) (lf 88520082227212) (lf 120410819158163) (lf 120410819158163)) (node (lf 140754200477912) (lf 7305604282303086018568) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 120407060603027) (lf 6420241640352802766872) (lf 9224137731262988501014) (lf 120407060603027)) (node (lf 105015911276699) (lf 9297996777246626889772) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 1157518572789252118) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 8781289767206029213708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 9076870017950147264524) (lf 1677860873)) (node (lf 22542605918217) (lf 7379472334386467536924) (lf 909835981346619428) (lf 22542605918217)) (node (lf 1745097) (lf 9150512904345811009594) (lf 1745097) (lf 1745097)) (node (lf 17114587351) (lf 141298653528106) (lf 17114587351) (lf 17114587351))) (node (node (lf 87420906365067) (lf 3375485) (lf 891795194289242132) (lf 87420906365067)) (node (lf 3288719401) (lf 9150395795362336374814) (lf 891806191687614506) (lf 3288719401)) (node (lf 114912858300615) (lf 17247830049) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773255855) (lf 141303753916532) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421443301523) (lf 7600959357463881646096) (lf 108859436351508) (lf 87421443301523)) (node (lf 105015642742935) (lf 7896107275837910876200) (lf 1126010965705195594) (lf 105015642742935)) (node (lf 1761367) (lf 1157522970298957838) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 6272640657369000624136) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 15944730714125) (lf 9297942723055982067736) (lf 8781559988681230073878) (lf 15944730714125)) (node (lf 4094124077) (lf 9298239971626505338924) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1157518573057687578) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 675616912335618060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 675618016679084046) (lf 92919001391241)) (node (lf 102816082665643) (lf 9371765730346996776988) (lf 115455969345572) (lf 102816082665643)) (node (lf 117661570228358) (lf 9371864833728054919240) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105567) (lf 1157562555134066738) (lf 2105567) (lf 2105567))) (node (node (lf 7600842271574581174406) (lf 7895891089861657165840) (lf 1071941381091704852) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 7822338308443889827870) (lf 1107978974741233706) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 891801246032773128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663295664) (lf 9076428662987640897544) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7895918115861830975622) (lf 8043483061248158040088) (lf 7248609300) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 9371927866530652176424) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1157562552718147598) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067049149) (lf 8781451894593591590920) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 34636696870935) (lf 7896026202248525037592) (lf 945840589646364698) (lf 34636696870935)) (node (lf 16980091053) (lf 9150666020136072118318) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 91270269943844) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293467) (lf 945832893064970252) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11476885643) (lf 3375457) (lf 747675610717143054) (lf 11476885643)) (node (lf 846773498580123788) (lf 9150566931048665137180) (lf 135247850012708) (lf 846773498580123788)) (node (lf 1486237360290627659) (lf 9372026965513663807564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 141300801011786) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 79724190736521) (lf 9297870661063897497616) (lf 909818389160312852) (lf 79724190736521)) (node (lf 102266796662930) (lf 9298140884738121613342) (lf 945853786067976242) (lf 102266796662930)) (node (lf 14027448465) (lf 141296639574028) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 945830694041583624) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454294) (lf 9371657641756916432920) (lf 891795194289356822) (lf 972878685320454294)) (node (lf 67624059232283) (lf 7822230229749414133804) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 141300800765972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 9224281838754483224584) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191075032088930599054) (lf 9371864807339775852568) (lf 945840591928442906) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 8855419039062914973748) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 10805477412) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 765688909715030028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 9597689991) (lf 3391797) (lf 909804097522712588) (lf 9597689991)) (node (lf 161631833538599) (lf 7526983236581629083676) (lf 1071950177184858148) (lf 161631833538599)) (node (lf 1548465) (lf 9150548930943806783542) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 141298385190950) (lf 6376087583) (lf 6376087583))) (node (node (lf 918828891648401546) (lf 3277175) (lf 9224317870850037137422) (lf 918828891648401546)) (node (lf 131404458746027) (lf 7379481342685233922078) (lf 945847188192903206) (lf 131404458746027)) (node (lf 14832738445) (lf 9372081014206750490710) (lf 14832738445) (lf 14832738445)) (node (lf 8523751535) (lf 141303753916520) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801155093) (lf 7895990169053459496976) (lf 945853783786012692) (lf 46732801155093)) (node (lf 65424633159703) (lf 8855256902879259574312) (lf 1071965570348187718) (lf 65424633159703)) (node (lf 117661972979858) (lf 1157562552583929868) (lf 117661972979858) (lf 117661972979858)) (node (lf 140754200232120) (lf 747672307484622856) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 102815008776339) (lf 7895981166252251250712) (lf 801723204292198422) (lf 102815008776339)) (node (lf 102816351084699) (lf 8043681230626878980140) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 141297311350806) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 747674506507747340) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899151881) (lf 3293511) (lf 801718802353127438) (lf 4899151881)) (node (lf 89464347826477860678565896) (lf 7527055294175667142684) (lf 1071965570347876388) (lf 89464347826477860678565896)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1107978977626996778) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938927759) (lf 3473789) (lf 82470620020756) (lf 96217938927759)) (node (lf 7583703085) (lf 7600878300367170224158) (lf 9224263843047671382058) (lf 7583703085)) (node (lf 122609439695047) (lf 725157614459142152) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788145326) (lf 5534653800828964536328) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 100615985504407) (lf 7896134284241535614992) (lf 111057654333460) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 9298059825442386935848) (lf 1126010965705261130) (lf 7010591510958326464662)) (node (lf 52232641470487) (lf 1157536164438687758) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663316666) (lf 8781397851398063046664) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280084) (lf 7527082313574408159256) (lf 945838392099880982) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 9297969756748374245422) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 1157533966220705818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 675616916899020812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 756688309946753158) (lf 3277139) (lf 747675606019506190) (lf 756688309946753158)) (node (lf 95669055742090) (lf 8043618171436002656284) (lf 1126015363751493668) (lf 95669055742090)) (node (lf 99135754527527676485877768) (lf 9371873840927309676616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1157540566243360838) (lf 2105565) (lf 2105565))) (node (node (lf 26939175854093) (lf 6862891436130552741904) (lf 97859890610196) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 9298077834343338311710) (lf 7748524321546269409330) (lf 1378133375436881971)) (node (lf 5436465225) (lf 1157540562082611208) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 6272532570977943535624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 6641539518842936737816) (lf 130849266565140) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 9372062974519473537064) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 141297579147284) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153060609606779068) (lf 7748524298456525225992) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52231030431771) (lf 9371765728147973521432) (lf 84670180261914) (lf 52231030431771)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 97867339808804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 76973598867468) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3490145) (lf 7748398200965493506062) (lf 1155085)) (node (lf 103365704237196) (lf 9372080982320913285148) (lf 7453250308979743342630) (lf 103365704237196)) (node (lf 120410416439435) (lf 8855401038958056620110) (lf 120410416439435) (lf 120410416439435)) (node (lf 893003) (lf 111061479882826) (lf 893003) (lf 893003))) (node (node (lf 114910844559501) (lf 9297915697060171284496) (lf 1071947978161569812) (lf 114910844559501)) (node (lf 64324987412501) (lf 9372080983420424912926) (lf 1125997771565629490) (lf 64324987412501)) (node (lf 16174948553) (lf 141296639705100) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 74774575480840) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 6715371531134182948888) (lf 1071939182068531222) (lf 32437673631771)) (node (lf 67623924949019) (lf 9150395803058917769260) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 17247830036) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 9224317867551502254088) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 9298086838244058185752) (lf 765703198936973348) (lf 1318945)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 137449758998564) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 7305712370893166362636) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 10134610055) (lf 3359035) (lf 9076707888363561631756) (lf 10134610055)) (node (lf 100617059360903) (lf 8855148809891132719132) (lf 891810587452260388) (lf 100617059360903)) (node (lf 1515681) (lf 9298276005921082507318) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 1157562554328760358) (lf 8523604047) (lf 8523604047))) (node (node (lf 25840603766799) (lf 3408249) (lf 1071934784425279502) (lf 25840603766799)) (node (lf 131403384938639) (lf 9371729702649489375262) (lf 1071947978162143270) (lf 131403384938639)) (node (lf 44535523106831) (lf 9298276025712291807322) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574767) (lf 17247928428) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 7527082309176361648144) (lf 97864319909908) (lf 30238650343447)) (node (lf 135802102669491) (lf 7600896320263237877800) (lf 945866979670638666) (lf 135802102669491)) (node (lf 64327135158293) (lf 725164211931660302) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 909801896485879816) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868947) (lf 7379481339386699038744) (lf 7748524306153106620438) (lf 120409073868947)) (node (lf 7010609527555859234970) (lf 8043708252224643252268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978075) (lf 88520753315862) (lf 67626206978075) (lf 67626206978075)) (node (lf 3211535) (lf 909804095509004300) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 78072305057806) (lf 40134926016521)) (node (lf 101166882300070) (lf 6862999529118679597084) (lf 945866977925742628) (lf 101166882300070)) (node (lf 179226167328839) (lf 9150666026733141884986) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056863) (lf 909824992068845618) (lf 1056863) (lf 1056863))) (node (node (lf 96217938911367) (lf 3383707) (lf 84664811470868) (lf 96217938911367)) (node (lf 11879702701) (lf 7896044219945569435678) (lf 8781559999676346351658) (lf 11879702701)) (node (lf 122609439694991) (lf 141296371138568) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946225) (lf 6567671468958578475016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488019) (lf 5829873772398985314328) (lf 1107996566926999572) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 8855364989270316662824) (lf 9224444009022999085138) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 141296774479886) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732084845) (lf 7453250292487068925960) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 8855247886883911794712) (lf 1071939182069121046) (lf 121506572230797)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 141297579786266) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408153) (lf 7305604284502109274124) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 909805195020763150) (lf 900812294652559497)) (node (lf 24741897609229) (lf 9371783744745506291740) (lf 137447141605412) (lf 24741897609229)) (node (lf 13490512009) (lf 8855419050058031251528) (lf 13490512009) (lf 13490512009)) (node (lf 1777825) (lf 1071965573770756166) (lf 1777825) (lf 1777825))) (node (node (lf 26939175837705) (lf 8043483056850111528976) (lf 6979616788) (lf 26939175837705)) (node (lf 102816619602099) (lf 9150512888952648220702) (lf 9076689894855773044786) (lf 102816619602099)) (node (lf 7583965261) (lf 88519813791752) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 675614712372822024) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 7526983234382605828120) (lf 130849669234708) (lf 84628054144109948558278664)) (node (lf 12416622761) (lf 7600842279266732589100) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 93469293232148) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634616894) (lf 891787500795248648) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664234464075638292494) (lf 8043618169236979400728) (lf 7748398207562563272730) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 8855355988668131672116) (lf 8523341879) (lf 8523341879)) (node (lf 9224362949183415074970) (lf 111061479538724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408159) (lf 6567788564747913576460) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3309929) (lf 9224137726864941989902) (lf 42334217707533)) (node (lf 61026049810471) (lf 7895963155152276619294) (lf 9224137740059081523238) (lf 61026049810471)) (node (lf 119860593516682) (lf 9150666037728258162766) (lf 119860593516682) (lf 119860593516682)) (node (lf 909355) (lf 115459526295634) (lf 909355) (lf 909355))) (node (node (lf 7674638256168252850312) (lf 7379472327789397770256) (lf 801734195516096532) (lf 7674638256168252850312)) (node (lf 103366442524850) (lf 9297933724652820332584) (lf 1071954575634579506) (lf 103366442524850)) (node (lf 1728595) (lf 891801246301208588) (lf 1728595) (lf 1728595)) (node (lf 136356019486902) (lf 7453160220494521352200) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1270046982769180699) (lf 7600815246673852039192) (lf 6567788570245471715350) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 9371765739143089799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 17247928340) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 1107960283043561480) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 9150548914451132366872) (lf 945847186716147748) (lf 270353)) (node (lf 516145) (lf 8043618185729653817398) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1157522971909570598) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 801717706734059532) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 9799024774) (lf 3359023) (lf 7453376395475658784780) (lf 9799024774)) (node (lf 3020234789) (lf 6198817663272125448220) (lf 1125991174495322148) (lf 3020234789)) (node (lf 96718788214909369626001440) (lf 9371846809433940754486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1157540564095877158) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835723) (lf 3506545) (lf 891790798793261070) (lf 112711552835723)) (node (lf 131403519221931) (lf 6862963501421172195358) (lf 8781541983078813581350) (lf 131403519221931)) (node (lf 12249124504285802504204) (lf 9372081013107238862932) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7584194637) (lf 1108000967859552338) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 9150359758868735950864) (lf 93465736462356) (lf 12013756563)) (node (lf 12617973941) (lf 7527082322370501181480) (lf 9076707920249398837318) (lf 12617973941)) (node (lf 185823505596499) (lf 141296640294924) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955258445950812216) (lf 675614718681071624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 9150341748868272947224) (lf 7453250300183650320406) (lf 102815008792731)) (node (lf 138001394393259) (lf 8043618180232095678508) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 88520752660502) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 639588115316588556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 1071933684510982156) (lf 13356032135)) (node (lf 100067236438150) (lf 7379454319987958022172) (lf 97864319909924) (lf 100067236438150)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 1157536166317735978) (lf 17114587355) (lf 17114587355))) (node (node (lf 1216014782356914191) (lf 3539321) (lf 747680004065902612) (lf 1216014782356914191)) (node (lf 8781505959783715651726) (lf 7822230222052832739358) (lf 801734199408476202) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 9372081028500401651824) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735759) (lf 1157560360137310318) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047977422454807) (lf 9371765723749927010320) (lf 108858631045140) (lf 1252047977422454807)) (node (lf 100617327796375) (lf 9371783751342576058408) (lf 1071967769371443274) (lf 100617327796375)) (node (lf 14564368595) (lf 1157516373229092878) (lf 14564368595) (lf 14564368595)) (node (lf 8523833403) (lf 74774575611912) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618171440365453450) (lf 8043564126041450856472) (lf 9224263832052555104278) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 9371909854331165917228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626341195803) (lf 88521021095962) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375377) (lf 76973598736396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001325703) (lf 3457357) (lf 1125977980355641358) (lf 92919001325703)) (node (lf 1400875) (lf 9371756723147742019612) (lf 1107996566926999588) (lf 1400875)) (node (lf 117661570236615) (lf 9372080998813587701818) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 1157555958064201778) (lf 1827037) (lf 1827037))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 945840589646282772) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 9371783745845017919518) (lf 945849388021465130) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 747686057956655112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541424) (lf 630578721870413832) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 118209782210711) (lf 7379400274593406222360) (lf 115456506216468) (lf 118209782210711)) (node (lf 8120639543) (lf 8855419032465845207080) (lf 9224480053213180903534) (lf 8120639543)) (node (lf 119311441748167) (lf 141296774578190) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 7305712368694143107080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 7527091320773662916632) (lf 801725399423025178) (lf 990895282853224588)) (node (lf 12685058205) (lf 8043708253324154880046) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 141297579884570) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 801717702841630732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403045515) (lf 3391835) (lf 1107963581577854990) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 8043735265026314502172) (lf 130849669234724) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 9372081006510169096264) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1157562556476244038) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072140) (lf 7526983229984559317008) (lf 137447141048340) (lf 82209907429036952849072140)) (node (lf 102266796671155) (lf 9298122870339612098590) (lf 945853785262669874) (lf 102266796671155)) (node (lf 14027448525) (lf 1157503178955145228) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923154006) (lf 801715503818244104) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119309428007049) (lf 8855148807692109463576) (lf 747680004066017302) (lf 119309428007049)) (node (lf 16711622809) (lf 7379508371979579588652) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 111055640731668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578824415) (lf 8781559980984648679432) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105014032031887) (lf 9150485864056349065240) (lf 945840591123136538) (lf 105014032031887)) (node (lf 12819325103) (lf 8855392017465150701620) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 10805411876) (lf 8389369947) (lf 8389369947)) (node (lf 3178789) (lf 7305676342096147333132) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 172045) (lf 3277107) (lf 9076689873965052117004) (lf 172045)) (node (lf 1324087980348211239) (lf 6715326497336932417564) (lf 945849385739436068) (lf 1324087980348211239)) (node (lf 1564833) (lf 9371900852629469298742) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 141298385125414) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552966797) (lf 3309941) (lf 8781559984283183562766) (lf 112711552966797)) (node (lf 105015105904807) (lf 8043555122140730982430) (lf 909818391979180070) (lf 105015105904807)) (node (lf 13758980237) (lf 9372026971011221946454) (lf 13758980237) (lf 13758980237)) (node (lf 62129722466349) (lf 141303216980072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946361877) (lf 7379481334988652527632) (lf 1125993373518610452) (lf 1946361877)) (node (lf 65424633258023) (lf 9297969753449839362088) (lf 108858899759174) (lf 65424633258023)) (node (lf 120410953375891) (lf 141296640360460) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477880) (lf 7748326140072920563720) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 102814874558603) (lf 6641602569237720039448) (lf 7305712376390724501526) (lf 102814874558603)) (node (lf 138001528610995) (lf 9371783753541599313964) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 1157522970835828758) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 675616911396077580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3211591) (lf 9224479999337111142412) (lf 2751602697)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 945864778902454308) (lf 57727112241189)) (node (lf 1745101) (lf 8043744288718243676218) (lf 1745101) (lf 1745101)) (node (lf 14967038111) (lf 141298653560874) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387275) (lf 3391869) (lf 909809593067159572) (lf 96216999387275)) (node (lf 3288719377) (lf 9297969747952281223198) (lf 891806191956049962) (lf 3288719377)) (node (lf 131405666967755) (lf 17247862817) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654084813006) (lf 1157562559697469558) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 100615582834835) (lf 7600977371862391160848) (lf 1107994367903711252) (lf 100615582834835)) (node (lf 135802505322663) (lf 8043681228427855724584) (lf 1071967769774112842) (lf 135802505322663)) (node (lf 65426915254355) (lf 891801246435426318) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204578660539) (lf 7453232278088559411208) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51131384569877) (lf 9371729699350954491928) (lf 909809595886157846) (lf 51131384569877)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 1157522971104264218) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 6567716507153875517452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 9076473702282449567758) (lf 110511187435657)) (node (lf 102816082649227) (lf 7379535384781250838556) (lf 1071972167417741348) (lf 102816082649227)) (node (lf 1646665) (lf 8855365006862502707272) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 909835987185123398) (lf 1826977) (lf 1826977))) (node (node (lf 7600842271574514024582) (lf 5829873768000938803216) (lf 1107970178647539732) (lf 7600842271574514024582)) (node (lf 16174686353) (lf 7896125284738862252062) (lf 1125993373519151146) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1157533965012746248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 9224002615577585745928) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026205551489900690) (lf 6198817661073102192664) (lf 7785480212) (lf 7896026205551489900690)) (node (lf 3825541145) (lf 9150666016837537234984) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 88520752545812) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946140) (lf 801715508247674888) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 52228882915351) (lf 8043600154838469885976) (lf 84669374955546) (lf 52228882915351)) (node (lf 16980091037) (lf 9372026949020989390894) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 141298384551972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 76972793561100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 9224119712466432475150) (lf 13624369291)) (node (lf 103365905588394) (lf 9298140883638609985564) (lf 137447141703716) (lf 103365905588394)) (node (lf 120410416455883) (lf 9372062994310682837068) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 141300801044554) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697059465) (lf 6346436645261274316816) (lf 945847186716147732) (lf 114908697059465)) (node (lf 1482805) (lf 9371927861033094037534) (lf 9224317890641246437426) (lf 1482805)) (node (lf 14027432137) (lf 1157507577001721868) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 74773770174472) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576584) (lf 6346436649659320827928) (lf 909809593067274262) (lf 7969822190145161576584)) (node (lf 67624193450011) (lf 7896017206044386557996) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 115459526115348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 945830695786921992) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 7822347312344609701912) (lf 9076743924857162055706) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 9298140896832749518900) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 17247928356) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 8781415867995595816972) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 10134560903) (lf 3424565) (lf 909804097791148044) (lf 10134560903)) (node (lf 100617059377319) (lf 7600770212876601507868) (lf 93466273333284) (lf 100617059377319)) (node (lf 1548449) (lf 9371909859828724056118) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 1107976778603741222) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828892453707914) (lf 3309943) (lf 1071934784022609934) (lf 918828892453707914)) (node (lf 131403384971407) (lf 7895990176750040891422) (lf 945847188461338662) (lf 131403384971407)) (node (lf 990906280989769868) (lf 9150666044325327929434) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584211023) (lf 137449758998632) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704491029) (lf 8043564121643404345360) (lf 97863514603540) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 9150404808059149271080) (lf 1071965570750857286) (lf 93694038668630720082395158)) (node (lf 119860996235410) (lf 88520215658510) (lf 119860996235410) (lf 119860996235410)) (node (lf 2056315) (lf 765686706262540296) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 6641611576436974796824) (lf 8781451902290172985366) (lf 120407194820755)) (node (lf 138001260109995) (lf 8855337969871575646252) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 88520753250326) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 765688905285664780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282953) (lf 3342663) (lf 891790796242714638) (lf 4899282953)) (node (lf 97318121824393) (lf 7600842270470639566876) (lf 108859436351524) (lf 97318121824393)) (node (lf 1468220762757857351) (lf 9150566947541339553850) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 1157560355573907498) (lf 778333) (lf 778333))) (node (node (lf 113810124972175) (lf 3506557) (lf 1071939182068416532) (lf 113810124972175)) (node (lf 3288670225) (lf 7896026205547059920926) (lf 7748542331546732412970) (lf 3288670225)) (node (lf 131405532717255) (lf 1157503178686709768) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654017433774) (lf 5682227753418909384712) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 118208171548823) (lf 8043708236831480463376) (lf 111057922768916) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9224480033421971603530) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 945844441963970574) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555311210682) (lf 9076545756577952743432) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 85837127663781805736280076) (lf 7600869289869380583448) (lf 945838392368316438) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 6863008546213539004462) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 1157536165243994138) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277079) (lf 8781325796003048243212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 900803498022609030) (lf 3293523) (lf 765690004797423630) (lf 900803498022609030)) (node (lf 102266125508746) (lf 8855274910680699322396) (lf 7248609316) (lf 102266125508746)) (node (lf 12101532535098593320968) (lf 8855401035659521736776) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810593) (lf 141300532576326) (lf 1810593) (lf 1810593))) (node (node (lf 44531361898509) (lf 7379400270195359711248) (lf 108856349065236) (lf 44531361898509)) (node (lf 168228903354419) (lf 9371864810638310735902) (lf 891810589734125618) (lf 168228903354419)) (node (lf 7583965263) (lf 88519813693448) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768820) (lf 7748272096877392019464) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1253401) (lf 6715326495137909162008) (lf 7785512980) (lf 1253401)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 10804822036) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754468700348) (lf 891787499989942280) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 1107970178647621658) (lf 34636696838159)) (node (lf 4228341791) (lf 7600977391653600460852) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 108862456250404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 1107962482066227212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1946296333) (lf 3514795) (lf 765690009226657806) (lf 1946296333)) (node (lf 103365905588364) (lf 6715371534432717832222) (lf 7748398214159633039398) (lf 103365905588364)) (node (lf 119860593524939) (lf 9150548944137946316878) (lf 119860593524939) (lf 119860593524939)) (node (lf 892971) (lf 1157560357721391178) (lf 892971) (lf 892971))) (node (node (lf 114910844559497) (lf 6420241635954756255760) (lf 91267250044948) (lf 114910844559497)) (node (lf 64324987297813) (lf 6641602578033813061672) (lf 1071954575231909938) (lf 64324987297813)) (node (lf 14027399313) (lf 747686058225090572) (lf 14027399313) (lf 14027399313)) (node (lf 139654621749462) (lf 1107960283042840584) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 50029859676187) (lf 6862945483724127797272) (lf 1107967979624366102) (lf 50029859676187)) (node (lf 67623924883483) (lf 9297969755648862617644) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 10805411860) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 1071931485487693832) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 9371873814539030609944) (lf 801731996492808228) (lf 270367)) (node (lf 17114325151) (lf 9298276004821570879540) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 141304022384676) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 7453286323483111211020) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11208351879) (lf 3350935) (lf 9224281840953506480140) (lf 11208351879)) (node (lf 819750800968704134) (lf 9150296715071022415900) (lf 909824986230177828) (lf 819750800968704134)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 1157522972178006058) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789811215) (lf 3424633) (lf 9224443971639603740686) (lf 43432789811215)) (node (lf 131404458745999) (lf 6715425577628246376478) (lf 1125991174495895590) (lf 131404458745999)) (node (lf 61028197556295) (lf 9372063002007264231514) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 141303753916524) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 7822230214356251344912) (lf 1107983372787269652) (lf 47830836387863)) (node (lf 101717107859607) (lf 8043618178033072422952) (lf 9224317903835385970762) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 1157509776159227918) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8389615707) (lf 945830694041714696) (lf 8389615707) (lf 8389615707))) (node (node (lf 6862900449933387776138) (lf 7527055291976643887128) (lf 891795196571336726) (lf 6862900449933387776138)) (node (lf 9224227824150620029098) (lf 8855392013067104190508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 141297311449110) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 945832893064839180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 78072573493262) (lf 40134926082057)) (node (lf 96768366002312) (lf 7527082315773431414812) (lf 111057654333476) (lf 96768366002312)) (node (lf 118211393167559) (lf 9298239979323086733370) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1157536166854606898) (lf 761945) (lf 761945))) (node (node (lf 113810124955783) (lf 3408255) (lf 765696601867108372) (lf 113810124955783)) (node (lf 11879702697) (lf 8043618172535514284062) (lf 909820591002435626) (lf 11879702697)) (node (lf 131405532717199) (lf 725162012505718792) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 7305541231908302716936) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171532435) (lf 6198808653873847435288) (lf 1126010965704917012) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 9150512894450206359592) (lf 137447141638248) (lf 9076653868811560468630)) (node (lf 65427317907479) (lf 88520216379406) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732084797) (lf 7748398197666958622728) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730829) (lf 9297969744653746339864) (lf 1125982378402873366) (lf 121508719730829)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 141297579819034) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 7748326142271943819276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3359063) (lf 945833992576598030) (lf 9597722763)) (node (lf 59926403964965) (lf 8043681221830785957916) (lf 130849266565156) (lf 59926403964965)) (node (lf 119310502125705) (lf 9150666034429723279432) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 1157555959406379078) (lf 2105553) (lf 2105553))) (node (node (lf 44531361882121) (lf 9371648630159615164432) (lf 7248052244) (lf 44531361882121)) (node (lf 100617462112403) (lf 9298086841542593069086) (lf 7748542335944778924082) (lf 100617462112403)) (node (lf 5436448785) (lf 1107974028146950152) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 693629111150739464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210772) (lf 7600770210677578252312) (lf 1126030756914511892) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 7895990184446622285868) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 141298653020180) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186097745982) (lf 9076689871766028861448) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798358) (lf 9371783742546483036184) (lf 765696606296424474) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9298077846437966217268) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956382669815962) (lf 111059332055076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440927) (lf 7748380185467472363532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3342697) (lf 7305712371992677990414) (lf 42334217805837)) (node (lf 61026049810447) (lf 8043537107742221467678) (lf 7453286337776762372134) (lf 61026049810447)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 1007691) (lf 141301337882706) (lf 1007691) (lf 1007691))) (node (node (lf 7674638256168252833928) (lf 7600833256674315042832) (lf 891806189405683732) (lf 7674638256168252833928)) (node (lf 103366442524850) (lf 7379481348182792060968) (lf 909835983359918150) (lf 103366442524850)) (node (lf 50033618231379) (lf 909815644810723340) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371592886) (lf 7748308125674411048968) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270064576834273307) (lf 7822176175558769311768) (lf 7453232285785140805654) (lf 1270064576834273307)) (node (lf 94905178115550791936065562) (lf 7379535393577343860780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973385241) (lf 141303753916436) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 1125974681821478920) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9371909843336049639448) (lf 91266713174052) (lf 1319071)) (node (lf 1056831) (lf 8855274924974350483510) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 1157533967026012198) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 8781451896792614846476) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p39719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c00687750efe1e043c1896d12d625a41db86d1069a0bec40a87911046101c1ec83dd02fa0494a26c7c7289722ac3d954498eea1dfc3c0878312da25ac4b483e1288f0edc1a6943b8da250ea0f5c02b005a05cc9fe94290236026c0ff81eb03da0fcc20486470c66070c4a15445933a02844f054438dc21b944fe5439a4aa16ac92442f987560d0c169840728720be2a20c9af014227daa1fc99901422722a1ec243004e11924a4c997014226da4a1c94301422522a1dc2fb080e50e640a88b1104514fe3bd852510b61e44437889d0c8a14fc38354378302224e42987c991261f22a1ac40d048950ce27e810ca8630a3c12c53fd801a002400593fd1f2550be1c7832505d905a608d8168a85b33d46798426a8570b141e2826ca853046ca0d541f876a507aa13c3e504b137de6fa8df7084d509610193f90cb6109aa11c363282950861e282fea83f0b4c1e98817902e0be2a0ec3c5058a109aa0dc20302d150660ff81eaa82f2764050899aa82b29eca09c59702d529e653c836312b150462508438a81f1f5c2038797105150363028756966b26249fd8b349bf737e46fd8426a817009c0035409952a4fec4a953fd83560344005800d27fa018c04990df091e501e33a90d8a80b141c9d4d3a90f65500e34194018cea484a9ffc00b21b14ff69fe93fea7c71a0c9f14d5f9aba357c21353ffa7fe0194005800d21b14ffe0d580d1001a024c24793f4a7fb002c006868321a54fee101859702dd4fe6101816ea7ef0f9c1d153f5a41a4fce33b9240a7e307fc1f481eaa7df02ac9f6d3e710614fae29c93ad08754fa605587f327cf224c3cf453584f24f72298c5350a6219129f2c5590a314f8e33a9106a7c322f440e53df8216436a9eec39704b14f6e3b18700a7b311a424147618eee18743b053d78eee1d829eac8b10fa14f4e3be86c1080e220c4428826a7a3191443288bd10d94f3e000844c90bf22f442f484d917a21323c6c50510ae1b6c3c6888ea79b00240068fc6a79701942478092988f042c7cf4817902a205c3c8879310461f4c203864103712c8e3fa87b791021eda590c6550c9a042c08385d88f1716b49d8472b8f021dfc3c587210e4e1cac6504b1b8f0a1e0c5918b1b0cca2c823c5c7810efe1e2c61d871f188d1e2e39281178e3230e2060c20d0f0a1e043bf86550c9a108c20881170f161cc439983970d5e1ac415080bb018212fc2eb93c98216001a9ded3bd08714f1e43588348f1f1fe4283878f10b14f163f387ee9adb001c00a82429a0335b40078d00a76f1e143c193b6a7871e3c3fc53b38ff24e5e21e93898f1e20da3c5c117041a1e143c187810efe1954326878b0e621ccc9c786af0dee1be42cd836b0bae12642968309096e4e2416d880d101639543c3882f08794e2672093af1c751e2e08b820d0f0a1e043bf86550c9a109420f841908220cdc35786b10e621ccc24c82790b360dac1ce829703e21e2c9c48daf1a5a4ecc2eb93c11b1e203e0e5818101561f1c3cec8ab0f391e2e20881170efe1e1435884190f021ccc1ce8297041a107c19b8e4b022e1e043bf873306d61e143588279271a4e5c74a8d4b0c9a104421281f1022e1e043bf873306d61cc43c286b104f21abc24c86552782175c25b880f1cc61e2c3d087f5106602a4108843901a208a4118844f19c2005c02c53c18cbe19342e68105098e4efe2ad802502a94e369c68214a7130c3c9c4937ca77b20d443587f6a7771e143c186690cd630629d9c4990b36173425b93b31c814ee69d5843ca76f19a43358c8ca76b041400353b39c764ec629b93af887a4eb628393ab905e4ea645588509087224c42141178f021dfc39881170f021dfc39993a9072e391c3388e44a7534ea49a78e9aa75319dc9a78e329af737ac0098d7aa74f06b40bf53a5861e14dc40653a3802e001a9d0c01704854e7e36886cf273b0b6434c8504a73321ac42b48559102215208bd3990caa19342eb859b0f061e043bf873306d6045c184830f0df23a9c756c6711d3d203e4078ead26f237ca406c50705b61a6642b886b1021045e34c87830efe0b6c408878d10ae203428381170a5a1bda406ce850ce23a0a08bc2db10221e3442b880d0f121f2440587870fe21414283939d1b8605fc08b8d7aa73b14b43388e9f0a6e396c012844d097235049cdc28104291a66168820d0f0a1e0c3bf841f08220cd437c939705b6202c40887870f1a1fc442b939b0a0e4e7429d82150d323a9a9cecd9b0ce236629cdc7850efe3a1410a86998d461a6460d53998b9a4e429cbc30f26fd4e56455880aa72708bc1095391a72239cc3388e6ea72319d433d8e9a9c7f19ec71f538f8f061dfc20f84110dee1be42ae8334a71b1fc43c3880b05b54e2e08a8d7ca71308549c3d35310154e16187938385ae4e0640587870fe2084a9bfc30d1b414df618782daa6f720243f3c8a90fcd4de617982d8a6ef22044075375808a03f29b9c0ed002a017c06453718dc632029b7c021000d4db69ac8840a6d71e0c3bf85590ded4da608582eca6cf0c54109536582064d8e00e8006a6c3017c9afc015000d4d7612f8deaa6b7017c0035359915620ba3fec8930ff94d5e37b832b0acd4d562ad8518a6a722ac3f853518f0a1dfc14986b0a69f19c433e8e2ea69b0ca437c534b89c20ae433486c0a693108c20f82170479) (ReplayFast.packedGroup 6 0x250c4a483b503621f443c88823080e0d0c1a6943f28ee1c4c1978242861705f4005800d217906ee27494870cc506ce4ab809d1331061e08d802b283506160c280a1013e2a520c2cac9013a2f020c1c17d023600c4016802f01b2036c0fe809b0016002400681ff100a06ec1a0840b283207cc30686290c5e18cc31a81b3030e060c0c2830b12f2262c4c1898112ee1ddc1ec87290a620d6c1aa898712e61b7c1d589898eba205ea2984068a63262c3bb89810f0e25fc39483d912ea1b9417c875d12e622ec1b0879b130e21b42bb84290c8a17944bd430b8c96107c20d840b01360d741ab836514060c2c003821905521b34357430b83fa2524a1f82f9282d06ce08d809b03fe102c0f986350c5e18a4323860d083e104c0fe830b127e262c4c189810eee17a40d987cf0fa21e6c3c8886510de14c42d987170e361d4c4c4430b8236026c0ff840b03e618d4319862f0c5250641a081fd01a20d741ab836514060c2c1ab83650df6280c1ae8817032a27048729443139a1b7c4e849c19382277c17c89d4902f51b420d840b034e4e54a118006861707f4a208943129250fc1da83dd281e205a0ddc80503fe046c018802d005e026c01581bb07de0fcc185948912f225c4050897d0c6607b40c18185290a001c1108028a91700ac122437d8df21b84872430b83760fdc1f983ef07d210441e8880503fe05f4018802d005e03640fe800b001252244bc893f131625dc4ba89710eee0ebc05081b112fa1f3c3e8863309d21e6c3c8881d1046101c1a3830b130e0df42ca87290e3a198c4c185fb131152260dd802b286951de4f980a1135527aea3b89eaa90f116c263546b88de51aaa42c441000d520e35884cca8d7024c7c9541f8686507a0ddc80503fe046c018802d005e036406d81fd01a2026c0058009001a00aca0c81f30c8e1924325864d0c5218bc319863528d6060c0c2818703760f1c213948312f2262c4c1898112fa1ddc3c380a112fe25c415e9429038d520e08d94830e2a1bdc19e821b000d520e1e3947385da0bf2a22c30d21f106ee0fe81bb12e6262c4be8977000e1ddc05082f912e225d410e9482837706ec3bb8a0328e627aa0ddc1fd03765114a38947d85d651d20ddc1fd28e606ec15f8949282e0be4a1f82eb28f906ee21381bb1f2551ce23287130e0251cc013948385d60cd2a35c11b013607fc0f986350c5e18a432686470c1a20140be802d005e036c0fe800b001251aca41893f1316260c4c087770bd206cc3e787d10f361e44432886f0a6216cc38b87290e3625dc4c483bd0ea5520e00680090016046ca35809b283207fc0f9864d283a0344a40d47f1f25503e0fe9441128650fc0d883dd0616503aa3fc061012151ae016880500560034004800b01b60364017803102fa51aa501c7770ef6280aa3ec6f7067151ee0029394a8f315dc9fe546f8f3221e2a35c11b013607fc0f986350c5e18a432686470c1a07f4a358973127e262c4c18981076a06c43bb85e90f9e1f443cd879110ca21bc29885b30e2e1ca438d897713120f0c3a9546b813607fc0f986350c6618bc314864d0c961924a0c81fd01a251aca378003020e51cca2289eb28ea51de3bb9470a8eb085c19a5473889a1192a38c9c513660be44eb546f834e51b60308f92a8d707fc0cc9395058a0efc213539581223e4a402c1ff0236026c0158805081607cc324816a8f674e543d954698f26227aa27c1b327fb19143e888b110dd20160ff81688f0f178ca2741eba81e06c20bec11b006200b401780d901b607f404d800b001a05cc0e593fd03d6102c209841d2832201449e894f06ba0d5c1b2895512ae25a43bd82f902fa1f1c3c387b3024e070ca32c5e10bfa180c4b28961289f183ca3454298852025217cc3d305f1508e12682190541201620e811b0056508a189c77b05f620543c88823113a101c189870683d7513c204830703d5148e24784c688030804303808f038907aea278409039600b40158009001607f406d80d902e64ff4a1481eb127a08044aa81c30bc217f430186070c1225942008960890720144ae440192ba25ac20087790daa51943918747116622d43c9879510ba211c29185ab090551a62b984ff0c8a147ca33c86f1162216aa32c3d112b205f41f283eb0f8e255c4b6878706861ddc3d98407024e20a42b9861910eb1e5c43a8644a8c30f9ca308958880317aca2783d103d600ac0fe80db005a072c9fe942908020eac4ac817d07ca0fac3e3895712da1e1c3d981270ae61864372864510da1e6c45d93d70cf21d72a31c63107f151861e883ed07ea255c4b6945f8eee0be2a27c1cb005a00ac006800901b60364017817327fa50a40f5893d0402253ca2783c70386181c304945912ba25ac4a883b9109120162f5868f100902162748085000e1104232848f28bb1924263545b888200a2400c7810f061e144b5896912ce17b41dc86cf0afa1a34292826710ba22844005459858a0912a27c02b001a00240fe80db01b200bc016803102e6072c9fe942903d6256c4a7893d12aa513ca2c83a907960f3c4a8896b109210ac4ae54598402070c21386070c120b144ae896b12a20edc42454578ae216242ca858f12c625a44b0834d0da617b429f48498be21a44402c267090e201443b88489007200c44288b4a8ab101c9eb94539042514645e88baa89f)) (q (ReplayFast.packedGroup 6 0xed21d6c80112d2258c4ab86e30f3e1ed2042c80112c20f1c1008427283a0b344a88967010a064c0c8895912920eb42414085840207141da8065010a0252400c3c70fff08040c681c28f6b1bec1fc819323ad1e7e274879f03225214872876b09991e7e27483c7040207141da8065290a13343b591d685f713a44af896305f625744b4877b07ba25843c3896506162004a2c895087bb0f1c10086030386071c03083dd04375214003821b00510f7616f82fc85f7257c4b1895712ba25a437182fb0efe1bec6bf42fb92be258c4ae89690ef613a41e38201061625943c389610c060bec0e181c706874e5403094288617080440a42fb89d20804301866313d6518a133c02b001a002400580db01b200b40188183030e05a40fe809b07ba075c0ec809f04ce1ed42b8865b0b1216542c7879f0e2625b415f820105f627344fe89f906861dec36982f90626276c1d4830a85f70afc100812313a2272c3bd834d05f61b4c3c384270a7e273c2f58a95138d1c4e4f8896d0e251ed615f87ff0f6a13a44ae895f12da080445d89cd13fa1dec17c89db07820f9c213877f0df627fc3708d7e9177048c4e882fb11761dfc4ea86fb12d71b7c6bf48bb8402109c1fa83e713aa270c36f83e1139e20562fe941685f70d343bd83a9079e101c4e988230da21e4440a82fa8f6b0afc100896d13920d0c45d895d13e61dec17c89d90782109c3c087b513e922ee1fa83e713ee517c4ec47ff936e257c3cfc9bb024625b44d84267813a080408d81fd013626644cb82670ae21924328865b0b1216542c789a51356268c3bd834d0da61e1c29f89a70bd627044cf426789d202740ec81d703fa25744d5877b069a257c4d2812303661e7c1338781135a1ed61db943a84cf080413386628f3f17f430189a70f0e268a133c577069a1dec3128631134e26bc36f83e11336289c16282cd131a26a41d984071042208c412879b0f221e4c45d87ff113e4f5c13386b90e110f861a6877b13110f76015800d0016036c06c802d0062060c0c3816903fa25541f08279057e51844b6895707ba25a43c4c59512b90f760c38201030600b406c81fd001600343bd834d05f20f744ac80ab07821e7c21387890f021ed44b58127076e1b442bb831292db0afc10b824287bb0d343bd820105f225641e084270efe1e043c2896d12d6259c1ee86e1076e1a6c40b876092bb1e0c38a43e192aa080408d81fd01362664a0483e10ae219442c485950b1e515c4b1896912c225ac3bd834d0da61e1c1e7853f12ca070c2f5818d032225244ae43e192aa5124274820112be258c582871512d21dec1f04b0592be258c4aa89570e2a25a43bd82f912b251944f5c3c109d208040e1818b031e52142324401880225721f0c3e128ca198a1f0c34d0ef61834312863112ca25b436f83e113d6289c4ac898987561ca44c44a2784020f041f2842693d70f841a6877b058a0b344a8896707661a74a2a495f89d2251e21f846482d308040b4493f87da51f21dac5150bad061e0c1817d006200b401780d903fa002c00481870682257c49f897914f6289c1af836703ae2c141da8b32927f0d041ae836306ca26cc4ad8947127e279a4ebc4e9083e106c3bb877d1316261435686ca9343046ca09495f82fa002c004800d217a3e4c06880610856024a4a9c41b082609ba49fc1d7076b0ed43bd81ea8363028404f8952830f060c0be811b006200b401780db03fa002c004802b030e06c44bc8a7b144e4fe40ec85710b2616645958b330bde1deca2741b1830e060c0be811b005a00bc06c81fd01a2026c0058009001a00ac9fd894f013a075c0ec809f12e206c47c9430b87ce109a0d8c00d001600ac08d93fb129e25f485e84e900c2024c0d889730616103c20883e707da068c4ba86250bf2048c331858913010c2ea3f83c5057a002c006895e836324fc0058009001a0ed40d887cf0f3622ec18583e707da25dca0f8974861751fc15e8061012625f449f800b001200344d081a312ee067c31285f908de507c0838109099625d42ea86ab0d5a0ce438b898513161b743be875c834b0af413941878306046c018802d01b207f4068809b001600240068187061606944ad809d133a3e4c005800d28fe508c08389d7287e20124ebc94700160024006939513d651d44d989d7283e2712a11c2bf00c251fc003819f07a30f9ca1141a58616060c0058009001a0f440d2943f1f255106417843aa87f102403082fd071a041c0cf54178c4a198aa07c58f0a5526664cc8530a72b0b149ca41a587a20c2c068800b001200340d282c5290106969ca94808347069400281a2a72b0f144af46cd8f0a13d43664ac98c9a193c2134a958c4a13a423784cb0536090a4f5c2c51341277e3c286cc938311bc0dd43d181a20f440068009001651ec162948a9343002c00689a09333028404f940887a3061c185818302fa00b406c800b00120034015899907a20f9ca36819e87a351b4068809b0342067c1f583d109d25214312946b098d0f461e8877728812666185818300160024006899893430efc4af4999a8da03440cf9395077e0b144afcd591aae109a4a4c4ef290a18944a1c46f098d20161fa83e707da27aa298c95f013a26821e8c3d103fa250c4a48531076a06c42ca87d128ee1e441a68823080d1c4e09189c88a63104420683d103fa) (q (ReplayFast.packedGroup 6 0x1b3c74947b58efe1e1460d8781184210ac604868b0f6a00ac3c18c1f0846107c7468667048a2c623dac77f0f06307c3c28c1b0846107c3fc8667163209143bf878518361e0c60f87f90cce2c643c08c210f6a014c02889d5124e07ec272842b181217c4345881500ea03ac3d48791108a121a40ac77f0f0a306c3c08c210d16341c03d84831499201603780068ff31dfc3c08c210f0a306c746868b085630223dac2b905762c6402889268e970edc3a5479f913a22c445747878cbe1094211808d01fd1c563cc87c48e2735fc3828d748d9738bc683825d1bd114fe6be800f1a1d14c632d8425083e05b400b8170890719542128419038d1006084800687c3106420880c107410bee1cc82fa87a308bc5a943b39cce127c755437d86e620321a0c06703510c4e1cc819e85f31fe49c4843a84cf0c349c641b38ab611320ccc1090323019c003418f8efe18c4331418787d206640f841838bd2183c06d417d8ef615dc307864482d3101c38494691049036e9fe81b8810b19343bf94828063104432681f0805f00c4016802f01b2036c0fe809b001600340158183030e08040428341083e05a40be894f12f202740eb81d9013e25c44be89d7031e25fc36585710c9219442c485951302261c091878712ea260c1aa89730da61c4a0c7c4e9083e080408d86030b1e198c18586310c56260c4c58981024625d41ad8355130e25cc36f83e112ee20140c5818e82fb05a41a0811b03fa034404d835d06ae0d940be826703ae076404f8191138a27844d989e702461dec4f294710906062c0c789e30afa1b4c18983b713d218240d9418f8c0606ca0c5c18f0316001a0d9c41307b906461b2835706ba107c1a081b307a20be40c8837d139a26ec4fe857d0da60c4c1d9899512a60eac12689da85f30d941ab835d0836104c1a089b7139227cc4f7877b0afa1b4c17c831313b20ecc1a1899087a30804296812306fa27244d889d10afa1b4c29f877b0bc217ac3da89c70c4a27020d9c36506ae0d7420d84130b1e0f44200895f139a26ec4fe877b05f206cc4ed440186ca0d5c1ae841b082626dc4e489f30ef60be40d989d887a3163c301836506ae0d7420f841b0826080409189c913622744274830b0cc6273c31889d50dbe0f840d989c284cf0d941ab835d0836104c1a081fd12b625544ab89690ef60be453c826712c215f43698313076625441a1c24d04dd099e04d841b082603440d9c6030402070c0e3818f0316001c1e894288363093c126809482fb0d5c0b481b1036614c40be809d024626744d281918b12257a0bec169036214c41ab81b306ca0d7420f8413068207f44ad895512d21dec17c8a7902fa25842be86d306260ecc4a881910b12258c3c3853f12ca17ac0c98400832313a44af830b12c61e1c4b2417d836214c4301858f13d505a6100811b06c60d640be81691622048c596858d02d505f61b18201023650520b4c201134102160c3818302fa00c4016802f01b2036c0fe80d10136002c004800d005602140b4894f12f202740eb809f12e225f41338d59078e080408d83430e2a25fc36586490ca216244c081230f0e25d44c183ed1002109c15e879f0322001c402c21d28b51e7e10083b5038a11d423780948e2b0f1c27482010c06163c33181c3038e18ac0308981024625d41f68427057a50a2133c11b12e6099c3ba87810f062cd4a23898684cf25cc4bc82010686099c4bf86cb0ae2192432885890b2a26044c38787069a1b4c4c187138a7e17ac4e0897a8d9725fc274830b12be260c3c3898084cf25e42c78266868713a43bb877d1316261435682c30d95099e4bc84e90402046c30186630c562604091897507da099c21382bd0c06080485e8429038e018404a426792f20ea41e583cf12de2cd4424842912f502160c38183023600c401680d903fa026c005800d005605a4042895b013a075c4ce834304cd120e222821900510f7610081c286870f1c18342fb820e0bb2133c2bf040226cc4028267084e1dd43c0878313d2511c4f34267900a0afc1e083cb079e27a43bc9471042e24fc150821b800a095a042c02b001a002400580db01b200b40188183030e05a4100817d0236099c1e3808505f61924328865b0b1216542c7821b057e109c1fa83ed0df60d0c4e689ff288643921a1c3f507da1bec09189d513a21b7c872421b813a046c0fe809b133226944d589a302461dec0d98787134e200410d42fb813e07640eb81fd01a20f7417d87750f021e0c1a1848312be27cc4fa89ef0afa1e7a241c96d0f061dfc37d8483139a27fca218d7e89071e0c3bf812313aa25ac4e8437d9396048c4fc4343882233b41a18d5485f70afc1e38201084e0fd41f6871505f6257c4fb89c906fa27ca17dc3c704020afc21383f507ce0fb438a8a030e2613a418584830f6a27344fe89ff13b627e44fd857d28860bea3dac12313961e1c4e74483878e080430181c3038e01840d4810705f90f760ec809d023607f404d899912be269409181b307ba268c2b984830eea1e043c189ad13561e7e36785ed0c8a519c292448389d20c2c4d387870ef61c544d54085810a0afc12242fb8eee178c394864505f61d721d6c64527ae0beea28886c810b07f4068809b13320bec32486510cb616242ca858f12c625a44b0877b0f0e25944008085075a086e10d819108ea) (ReplayFast.packedGroup 6 0x1dd420c8411036e1f3c3eb879b0f2e1f6c45b81df0e8e0f5c38b83a318810c5e3c0877f0f0a329c1dd85f503f21dd432a864d07b60c5c0db87cf0fae1e6c3cb87db116e077c3a386150e2e176c64d431787b61dfc3c18785194a0d1c3c08ca7077617d43ba86550c9a1064208817702ea326c62085db073a1c5c06082d10e8e0c5c45688bd103127063c0877f0f0a329c1dd85f5084a00c4579811b0f0632943ba86550c9a10642088dc71a8e05dc0ba81d1193631042ed839d0e2e030416887471c2a22b4193879b010e20641a3831693771dfc3c2842500622bcc3c08ca70f06329432d86550c9a107c20c86cf0da232145fa852b060226ec0aa8519064e0b742ed8c41018205d46d549bb8efe1e14212803115e6197c32685090ab6326c263817718fe347c6db84a11b6926de32a8425083226cc08081c292d71954212841912d526ce212841f0cb605b24d8c539191d1f0e43b87c2935f01ac3da49858cd226124d6c7850efe0a7435849ab86661be24c4c3bb03711d2e368874a8e8b392470a841f0822367c19a8744930f1e143bf89870cca26224c3c7850efe261c63149a9813e191407389a310e5269e4d0886c934b1efc450887093471e543d641338cb61934212841f082204cc9fc801503e521a63cc8868934322f43ed499f905e10e24cec16312be06e24cdc6ed1333202c448c8ab11211a66281869905ad26363c1877f1319265e6cc8e45083e104419c8e9f0622021a4c8c061006126362b186f692fb396c74185371d3d255e3c287810efe255c4be8ca6931703fc49c49898cd62d4a4c3c667166d261601e8cd89307159c37b497f8f061e043bf8ca90dc632524bec68f1761255e3c2877f12ad25ee211841f0832104400c8023284925de3c287830efe32945008b5318c619ac01f8cd892c3392c9bf8e1892af1a2c3488bae92a704743718da092a3107c20c84110672085c08083a104b124ce368938a8f4f008c0034483883e106417e437f8f0a1dfc636878118e21064211827717360dfc49989510906298a3a2c30d010d0dfe3c2877f18da1e046388419084609dc5cd868d0d96197c21280ff01f601a400a80070efe120c531878518da1e046388419084609dc5cd868d1a0e37a420f8d79035a36fc083837f1c890b4e3cc87b0856b1e9c3c1877f18de1e1463682d31672199c6ba87451bca0ad44a98007129227b44b08d9512ae056400a8cd892c3005c0118cd9045a382a4abc77f0f0231c420c8423056a09bc3d3878318de1e1463682d31672199c3a28953000e255c6de839518520ec44a489ed0b0a0b441a882470eea1934212841103e62b5c4b083d70e160de49f0889a92af1e0c3bf8c6f0f0a31b41698b390cce37943268425082205cc4bb8e0b045a336400b801512ad25de3c1877f18de1e1463682d31672199c6de864d084a1044011801f12af36540f78d3d03962b5a3a2c7450f4f1e0c3bf8c6f0f0a31b41698b390cce390c6f2841f083235d41bfc2fd06fd1d163c1877f18de1e1463682d31672199c15a89530832108c13b86550c9a10942088107020625246ba81c31b7a36540f789ed0126056456b895719b10b4e15a89530832108c13b877f0f0631bc3c28c6d0c9a109420f8411048a08f400c800705a6313433287451b7a1e9c7218103129236540f7805715ae255e07681cb1a791e9e20f841905a20bf421182b5083e09143c1877f18de1e14636823d00320b4c62686651bca2f841788d748e8b1e0c3bf8c6f0f0a31b415a8423083e091411e801905a631343328de50832254c00381071aea0bf4721837f85e22f82169c419084609dc4a9877f000e01d4015896104de091c3c18c6f0f0231c43c28c6d0eea1954212841f082201440298933012627b40fe82bb09ca03ac2c283530f4e1eac3cd8793103a1efc44f81610e0e046c36e81c302e6041c0c5818d05fa0ce46148c6917c2021c1d882d30e460dfa15ac77f0f0631bc3c08c710f0a31b4211841f17361a3474686650cce313459c824500560144499895114c6120c3c2877f18da24cc272878118e22e6c3468caf07720ad43ba8075012a2584075806300ca01843d489570f2222bc3a2496f86120b5a4b5c061038525a632f865b0846107c025943c92cf009c12149638f021dfc1878eaf0e660e6c06049618f061dfc637878118e2107c20c86d1060e2f824afc7d111621ef24adc7951105255e38b877f0f0231c432a864d083210441d185db18521c8c63449538846106413b806304dd25460d5825b0d1a01e404c8d06924f115c451883b910a20ea3fcc1150226291a3dac01f000d1e1e211841f1ad9021e3bf878518361e0c60f87811842021c5be868d12ae3a7229fc41f08320c1a043c77f0f06307c3c08c21083e10644a9877f0f06307c04389d506a61e1460d87b5180e19942c084e10f0230843ba8e9d0e161a2c4518c090f2a20ec22b877f010e27543da8c07005600ec3c38926810f1dfc3c28c1b0f0230844ad8e9d0d1630244a887f90cb61954212841f0a5605b42988105000e021c29f495b8efe1e0c60f87811842255e20f841912a71b441838bd292a31dfc3c28c1b0f06307c3da8c070cca1e046108b7d0d1a3a324a4c65b084a107c0b685311177040c003484982064e8a40ac10127451fe63bf878518361e0c60f87b5180e19943c08c21181e)))) (q (q (ReplayFast.packedGroup 6 0x1f741dd81f90102197c21181ad01ae323c09b813b15e6021c1ed81db080e026c06a831681af21bc3ee87810efe1e1465385f503f202043c18ca50eea197c21284230dc6021c09a8af30c3619140ee809b01ae0c5e07d893883171dfc3c18785194a1e043a28ca681c70d340fc85850222057a040c7810efe1e146538783194a01d418b8a0103f616141a9895317ea020440e80810efe1e141bc8af301c60c5c50081fb0caa109420c81c302e601840c583b7000e3104456818d07ae1e6c64d87db0c2a077a1dbc7810efe1e146538783194a254c5fa86d1076e038c3ba80610316001c620818d1936179c391874681031e043bf8785194e1e0c652895317ea1b441bc8af301c60c5c50083530b0a01d43ba841f0822046c08e808701020ce436e8707113a1e443e8898914e625a40308933000d26260fd85f5022226224b4c655084a10640e140818f0a1dfc18b8a0106f22bcc08f8c8f0236254c5fa808101c6196c32a864d084a10644e285690216001c02f8061138e04446aa81cb1a31254e241877f0f0a0de457980e3062e28044a989bb000e040c16f89691b3d26ee3bf878506f22bcc32a84250832018c02f806100ca351c0e18dc7039629cc4e08d9e92a7020424189c50efe1e141bc8af301c60c5c5008781194e1e0c652865b0caa109420c86cf190a14ac085800726b6018403281c314e626ec4e4817502ee310464d82dd0a12021c4a98c8e939336f43828dc88e271c4c6be49c58f061dfc9a6499d83f626724e1c101132301840034825880e058441287bf91421efa1e8c65f084a108c05c80fc86f30f440718379000e193421284110206041c0f7437987a2038c20f841106f2264419c813d000d26461e880e3000e1dfc3c284110c9a10941bc8081066607bc18b8a011267042445b43798efe1e0c37c8378916f1e043bf8785194e1e0c652865b0caa107c20c83010a5624ca1bcc08707a2038c1bc8006903b29cc2fa81111312257c0af47f9904a101a1bcc77f0f061e14652865b0c9a109420883790dc6323c09f8569021207ba1e8c42500be26421bcc77f0f0a0c5c500865b0c9a0de408081091b4215a44e243798c9a109420881ef0efe1e141e840818efe1e141bc80e30102001c1e8c3170ff22802040c7850efe1094211841100c6017c03088b7054200c45e78af3013a24e40418081056a255c71783d11c1d1fe63c0877f0f0a329c3c18ca50cb61954212841f0832040c0828101060214ac0e18bf5190a1fe43a2c6d11af90de63bf8785062e28041bc881d116e038c0038781194e1e0c6528655084a10644e18bf50da235f43a28111020e271e0e18a72938b048464749c38f0a1dfc3268425083e106420882fd05be041c04381ef023a2bca4b4c11d010d24ce642893317e922de3c0877f0f0a329c32a864d08321044031805f00c2019469380c10746176c6a68c410e46326a40ec37901c61dfc3c2831714021934212841f0822026c0f98af3023a072c0438335103a001c03180611b5a0f446d5481d8f0a1dfc32a842508320b7c0838bf5038635540888a728f0f08f402a43d18f0a1dfc2118411013609ec1508bce86f31dfc3c28d8b0846107c6ca823d07a23622071c77f0f0a038c18b8a0106f2008400a801f116d0de63bf87830f0a32941a985850eea197c32684250846107c20880fd002e006c00c8045008607cc4c38af31b2a34f4705881b023a075c0e586dd010e36f4384833511361e6c40e8379054238b413d8bce86f30b443c0877f0f0a329c123839518820ec41bc40e38f0e006421180e312cf107c11e47958f0a1dfc32f80850d691e1e071877f0f0a24e432f8423083e1e5c4b38c6309c61e1c1218219010a1e523c3c0030002007c3c3496792d2038a3cac0e30efe1e1449c8783194a0c5c500858503f601d43c08ca70eea31fc40c8bcf0d6a02841578d451a62039c252849f0f5a34d43ca848f10e60ad42f8864490331e143bf8423082208643d5c6af05511e5e211841f12cd038e3bf87851272000c0008317140207ec03a8b5300720adc3cb8977113e1e4c3d580eb01c6136404d8c7f290a206244fc0390efe1e0c3c28ca506a616140fd865f0cb61efc0b0811b08ca000c00087850efe19342128411290a008463f8cb703e6027c57947978efe1e1449c8b53056e0c5c5008039000600043c18ca506a616140fd80750f02329c3ba865b0caa1934212841f0832104400a80170036006402e81f315e61e5c07587ab0f261efc44f81611036047c08e86dd191e021c3838567066a1b3c3688c8517ea10a428482dd012606a40e147978efe1e1432f8796936f07ec0b180eb12d71efc45087aa916f197c32d8423083e090c232897690371e143bf865b0c9a107c208856d067a323c090808690331dfc3c2865f0846109407e89390f2f193426c84df18fe148c15a43178a6226cc18b831982361e143bf8781194e1e0c6528775025a26dc098812f020604140808af314e6323c04386fb0aee1b8c1a383db1b923a24725817702ea4e7c620870707c2229c18c879910350c5e4d9811b00ea1e143bf86550c9a1094211841f08321044003806300be0184032896b006229cc57989bb062e021c09d8c8f0c361e5c0bb8175193631042ed839d01820c9c1508d271bf62f3c358827f1c211e5e3c0877f0f0a329c1dd85f503f2) (q (ReplayFast.packedGroup 6 0x120e25c847c876f04149aa437986f20edc1ba83771c3d0ede71c83711c990dfe3cc87e486f336b46e583731b5d035e15a895701ad0c6622e8058826702043c1877f188a199c59340e382f205d457740d98f0a1dfc35740d78efe108c20c8d0704e6035c46f807f1215035e03d807d146102063c2877f0caa109420c808101ae071c53940d781021dfc3c2865f084a108c20f84190822035c08d80e301fe509449c8a0101b20ad403d8cb302b233b206cc65f0102036432a849681c71dfc3c2802b01c632142928a010f02329c2fa83bb02661e0c652858506a6043c09ac1f9026904ce06b811b0f0a1dfc32d864d084a107c208817303de2bcc0ba817718820edc64d40e381b2035c08d87810efe1e1465383bb0bea1e0c65287750cb619543268425083e1044367857d01c605cc0f78af302ee326c2ed85d70e2e13f43a388b30f262174290811306f1038e3bf87830f0a32943c08ca701ae046c1dd85f50cb6109420f831881b3035c08d87810efe1e1465383bb0bea1e0c652865b084a107c06c8173026600ac0718c8506330de40c5c57d03f20d4c089813582c6257c0da40e381b21e143bf80e31936173c32d86550a5504ce06c87850efe038c64d85cf0ba6035c08d8423083e10642089425140204cc59088b682671e143bf80d902e604d40998c84826b1dfc3c18785194a108c2088419083e035c08d9425140216143c08ca7077617d40fc86cf022606d409a87d282671dfc3c284230822106420f80d702365094500865f084a020407f893901b2038c64d85cf00de196c326800703160c6401c8b530f2e159c0998c8f023e2bca18cc77f0f0a197c2118425010203fc49c8cb300f610a41bf418b8efe1e1421184110832107c08d94251402197c212808101fe24e432d864d18c625dc01d879719aa159c4d88cce81c7036403780d702361dfc3c2865b0c9a109420880e30c2218543078c7f15e6323c0f980bf097210042b340e38b3603640718107031504ce326811b082210940f987850f061dfc32d81330042007c50085670dee206a0c5c64d01ae046c208842501b201bc0d581a103e611f405f800681c703640b9818b01ae046c04087850efe196c212841f02da33b40718a008317035c08d87850efe196c212841f083205b4500811105fa2fd206cc0d7023602043c287810efe1934212841103de2bcc06c8c9b02ee185467885251402047404380e302222fd40c587311b95062e3c0877f0f0a329c20c84110e2e1c8c62082dd0741038e3bf87830f0a32941a985850f02329c1dd85f503f202043ba865f084a108c0da87d10f221ef443781630c8a00ac06f898a81b3035c08d877f0f0a196c212841f06f203643bf87850822193406b811b084a07bc57987810caa047c647818b01c6321428487330bb1062e3bf878501b20c6464280e38226355206cc77f0f0a104432680d7023610940f78af3083205d462080e3090632142928a010226062c38b83a300e20362292c0d7023626ca241c77f0f0a104432680d7023610940f78af302ea310432d841f076f0c641bcc16d1401036606c800686331dfc3c284110c9a035c08d842503de2bcc3c08ca70f0632943ba865b0caa16141a9811f023a323c04385090ad2176436e871706321b445fa82dd09050c661dd85f50e8e1e7c38340e38efe1e14208864d01ae046c21281ef15e605d4620841901c60e842e6810c83171e043bf8785194e0eec2fa8783194a1dd4367857d0e8e22cc09ac79310ba1492071c11b0f0a1dfc32d8425083e0b8c043816d01c503663bf87850822193406b811b084a07bc57981cb0102197c211841f083203644598793026a005400f80ff284a08ec49c8a0116a6227c4bb41358102339c0088d2281b31dfc3c280810f02329c3c18ca50846106406c8277175e14fc5fa86d11bde098c68740d98f021dfc3c280d881c7047450040d786f2035c3c880810f0a1dfc32f86550846107c20c841104ee125c5d783b70dc633bca16825f19f601c418c93a301c6062c09a8c8486331e043bf8785194e035c3c887d1010233bc20f84190632040c50082fd13122fd2371c3b70efe1e140408419084609dc5d786550cbe0de424b842500f2098413189391ba6362407d80ff00e24e8c12a82570202040c14883e11b9d0ede3bf878501ae1e44457878101b3329c2fa8783194a1dd43a580d886f302043c2877f0846106415a8277175e255c03f8d06862f00540ed41dd80e2001a0edc069000d038e3bf878510b61e0465385f50f063294367857d0a4a1e143bf865b084a107c08980e283171dfc3c2865f0846109404080ff1272196c20f8cb30076038e0b88a0081af1dfc3c280d701b314fc5fa40d790461f743de87810efe1e1465383bb03f202043c18ca50eea197c2128423069a038c50080d70c7215dc2c08c8f18c626cc09b813b15e6021c1ed840703c6026c07d893901b21e143bf865b083e0ff415b80d516a6078c0298af3026e4fe206cc77f0f0a1e0c65280d70b02318c2bb8c8f0c721ef40718a01069a208c3ee8781194e0eec0fc80810eea33bc09b813b15e6021c1ed840703c60adc06c8b5300a632ca06bc77f0f0a1e0c6528781194e1b4404080d71a1d04d62148c6281af109420f877f0f0a1e0c65287bd01c6280432d818b02da0d343c08ca70da21dd444e87071046) (ReplayFast.packedGroup 6 0x342c1308e9a915b370c1bb8eaa913f244449780a311cd220e43488eb0146245a434c09f01422a6242dcbc118aa1a74627482398962e443468c48903b061449647c583f2044c1a781628093058c22a80490f89206e16380fa9033189c3b947fb8352146431781f28fcb13e416780fc8fb7139c4a147d189de17e433146c18efa1b023dec203026e07ca3d8c4f701f51d4e3008752838f08040e347af821614623a4c3bb0e911eb609d835902f91eae2c4862b09d2198a243c4db090d1e7e00e80c483c719144d381e28e2707e41d7817903691a7e0ef85b310d21f92292c579023e057a291c1fd00f617cc0dc41d785e60bdc88841af86a6161432289a502bd05f62c6816c80970be410940418082026c3c0877f0f0632a404084250cbe196c32a841f0832075c291817d190e15f40d786650cce319c5ab846500960144029802b0d3e001c49d8a0503fa139407483530f5a22143e08163022a044c5fc8a750602041c0e1417d8a4601043c0877f02fa14946ba8007002a00742988cd91b2a056450245259aea3a4c3c0877f0cb6195420f84190a56042c389417d8a46075c020809b0f021dfc3c18ca90102197c32d86550cca199c6338b5708ca10a4025805100561a7c6388007127613740fe80e90f6220b443c852b0a16143464a8ca10bca05f2291c1d70082026c3c0877f0f0632a404084250cbe196c32a841900be019c0e28a7503f21494332866718ce2d5c232805100561a7c029893b140a13941a9858501d21eb444287c10a46058a292c7810efe1954020805f0832109429246e3892e10c2292c067038a149453a41d781021e043bf878319521b8c0eb479385220962389c3011c860bd45fc423580c6001a020c23500821b8e3c0877f0f0632a40408423083e06bc3338b5708ba091211ac7810efe1e0c654808103af319c33281af9d2637943c0877f083e10643c940418f021dfc212865f0cb6108c20f804101fa24ec0d78171140a148c6768cbd01a634620d7c7810efe01d432f8423084a010407e893b0f0632a4040865b083e05c450281af08ca319a0d7c58509ca0aec0fe8665007603ac22b87b1009320b441f404180821e043bf878319520204212865b0caa193420c841100560124332866718ce2d5c34f805300a2281449d81fb06a6161427286e301d626dc3d787b10f5a21dc4168885105221e43e08161023607cc57a811f192a159c0d781d703860766084899083af1e043bf841f083208d20d7c7810efe19342088425023607cc57a87750caa106467381c703ae076453a8407035e1912371c07501021dfc3c08783195201243328c670cce2d5c0298a050846107c11e85230f021dfc3c18ca9083e10643898d7d060e35644e28bf905e6358a291c7810efe109432a841f0832071c11ac30714ea04445fc416f822617bc4ce404980921a7c04087810efe1dd4212865f0c9a108c69e8e5702de08d436084e509ae137449d8c8318e2148c07d423580923a4c34f802b0f021dfc3c18ca9083e10644418889110a20b43fd86e3140a014c5ab8351046a1e4e6ba830705ee2fe2371c7c1114632b472b87810efe1e0c65487750cb619341a985850e12058436e854102361e7a34fc0810f021dfc15c82bb16ae014449d404980561e043bf8783195202043ba8c6709c216040248a051a7a395c22b883d10ee221c0b786c126960aec5ab804d127505be3c0877f0cbe193434984a9099a320a024c04902361e043bf87831952319c2c0808109c200ac0fd835302c21f14416883f08ad01263c0877f18ce00ac212864d082207cc57a89b3140a1b8c6ca40479d3a37a417b8d7880831e043bf8783195202043ba84250cbe196c32684110092319c27086650b0205bc015801b002e07cc57a8d3d1cae36543718a050082011c49d8b570576027c1a88c83099a1a4c3608883110a228c34f87088dc71e043bf878319521604040866509c21dd432d864d06a6047c64a856d0dba249c384469f8dba15043cf416f81021e043bf8783195201246338665084a197c32d8423083e03f449d869f004a05bc502803b19b11a7e3bf87810cbe108c21280fd0f2624ea024c69f08821eac34f87d10d261104040877f0f021b8c49d84e5057607f43c18ca90eea109432d864d082200ac00b804b009207cc5ab8a0515ea199c1a885850d82220c44288a30f821c240b086dd0f791eae32f865b08c91a7e3bf87810dc624ec3c284230822320c34f87db00461eac3c0877f19061e145e886b5014235123edc7810efe320c3ed869f0dc624ec3c284250cb6193420f841102de07cc5028af5013e32dc6a280390d6a20645ab47db8d3e020426b877f0f021b8c49d82bb03fa1e0c6548775084a1934208802b002e012c0f98b5715ea199c04f86c101d2221c3ebc8770f5d1b8e212865f08464dd234fc7810efe02043c1865b0c9a108c20886930d3e2f44154897b043a008c0138a0518421be437147d18cbe193422084cc81cf0aec27280e68f7b047c3cfc56d19291e6e3c1877f0ded1b8e2b686e28f3317949ec47978b9e11ea3c9c0810f021dfc32f865b0846107c122846516ae261463347918ab60532371c7810efe25fc3718c948e9721dc3eb474588ba016a371c1211b41038e0718a7114ba05ec51140e381c62b1c0bb8c3a8a4b34146de81ad1ae914863c0877f0e65))) (q (ReplayFast.packedGroup 6 0x242a4a4c3e1018225844a489571cc6399c71d8db506ea2caa4abc411083e0cdc4b0808707c203043c1878113922cac36f8541183a1c746d240478efe1e1435786b1052e09e424c93510f06011c37c86f706120cac29689499292349c6ff8d8b1b5610f40e593ee8f4b207c3d24949926634c46da8d910396215e9f482148f4721ac3d14047940625dc5019351008e1e2e70e81c38ce6383a023c65f0efe1e14357864d0d620a5c263878b13c610b4038827910ae270423d85090b36042c501842500621954211841f083221244a481c3060e03f40a782eb27960c241b582150fee21ac3e689e1083e10641839351084608f43c1878113f62a544ab86730e321b7c0238bf693c71dfc3c286b1052e197c357864d098e01c43c588571382278a4fdc77f0f0a1ac43578a0304f2126417483091266399c3398e5a93c7197c32d884913b7119421849c1821619343ed897b885e145a42bc77f0f0a193435882970f16042c50193510cb615b442b8514925f150421e4857884a00c442b842d12ce24bc4bbceaf0ce63a7a497c64d0cb615b458c892e92cf108c4b3492f8f02395c74c8dbd1b2a3a4c74681cb0a821cf45734857883e104419e8d2712ee34f23c5c7830efe196c326878b106b4d5c37c478ba6a21dfc3c286af09321ac413c8425052e00c4501878b1382197c32684c700e219542ec847b125e20d47448eaf1b9216b44248e951c32197c32d8423083e090c2328ce10462276a41ac2791382196c326856513fe20d44f18dfe906b0c2432686550bb209e4211841f042a27ec3fb886b106a215c5968a0112f61e0c3c0842b12ae1c6439286df193927fe32f865b0846107c0aa8017048611944fd8a7912ad270632d864d0aca19542ec89c113fe3a247578da11b92072c539478b9a62347c69c8d4d0f16352a501c7810efe288a4ffc9c1083e104419e865b0c9a159c50189ff13c7278c70e4a039b6a364450181cb156d27fe4998a0513fd24be9a8841f084608f44974b2d887a39547338db512d316b4283492f8206270432d864d0ace4d443c0877f125e1ccc20f8411067a195432685d9124e3abc74c89ff12d124be08189c126a21dfc3c286af09321ac414b865b0c9a159c32f84c700e219541cb85d908f610ac596892f1d292cb658c89fa9657104420f83370f06196c32689610ada021c5fd86df18012c9e00d800696431e0c3bf8b2126e2021a590c6df0dca303258ec019000d2c6e38286ea92bf1e144af8b1b0cd6199c6274b1b8f0a1e0c63e866918a12c664ab865b0c9a107c208856d067a29e653c892e962b173c23e4b11804a001a582c7810efe2bd62e6873095e7202c9be4ad7887a1bac41988959102225254ac6731d1929e6372897e94eb174c0604a738b5a2b8a4f7c91112ae1a6c4f74a718f0a1e0c3c0877f185631d463d8c7718f22cec333871d1d3127464e88c7a930f261c7534a638142028c474469d8d3a3a9a4f5c93b13d63aaa4afc7850f06257a4fcc9f91c6d25a63c2878312d129762e9873093df24443c1878113de1c7458e8667185928067338a011d5d29365268e1892c7258c7264a319cae3a5429b8e7e93b71e0c4ed49fd946227f472f49db93b62d243328b2e93d71e043bf86550c9a31ec63c89eb0e3a17641ca8c2a949b37fc29b8e0693f338ac29b8e22925f1e0c49789f8948f4ec47034a31894612a47284a23872e1cca502c3151b261e2c6c24a039bfe0c546c84531829e14c40aa4a018a6e3a2a4ffce1d062a36924c3ce5f0a6e3a12497c783130e4edc49749fd894239ca4fdce571d3236f43c58e7e93f3261c62c8667165927de3c1877f0102327c3338b4c93eb04242ea49f38f0a1e040408c990e3a30d24f8c59b0a0d27be5a0866918a527b66f580111a1527ae3c0877f18f231ec38d8c7293d34ef410a49278f021dfc49388df18661c6c61849e78b5631ca4f2c30705d1278e703878b1b5527866e58d83274e3452493c7810efe249c61749db8f0a1e0c62e8c970cd62d1a4ecd397102527267578e191c9627246e449cb861e27261ba938c938327044e58e62938327244e049d78d3a31f249dc7850efe24ec5e249d584f24e324e9c7830efe0204649866518b5274660586e118ed27363c28783191a1b8460949cb9caa14ec6c849c98a6e15046c949878f0a261a4e3c32702a92616370880c92c326146c58961062237f2488c9570f0a1e0c488871d163630f43358c2492231e143c187811221270674485391b4126ee9e3843c930f2d0c9db8c5692af1e0c3bf8081130e255c3348c64936722ac42885069363199c3348bc2934f173c28c49a582024d8a390c7210e4e01024cfc8ab288125fe3c2878312fe4eec60186671809262e43588570a0d26263c78214930b258418783151b1d25fe3c28783162a2c5c3328b1092f7212412149779a62352c3c287830cb6193468d856d062a150460a8c130cce1994025496998262c4c3338c1492bf2cf459f86651651255e3c1877f130e2d524a9c7850f062f2c5e486651781250e326865b0ada1e143bf8eab1d5e399c1d98da50a8224ee63d869d18e924e600e81e5019d24ce9d98214925f19945a2492d861e3902493cc890e3a322a48bc52d087924466518b510cd63182485ce0f1d3e0c3c72248df8e521c8c02048b79156113c4cf48b3970228ac03d88fa915f) (q (ReplayFast.packedGroup 6 0x254e3da87a713961b561d980710f6a11e432d864d0aca1fec0188e111c16293436a894388561a844e947b580620ecc3d3864d0cbe133424c86d512ce01c41488255003e088c211841f048a001c20f84110672108c20c813d018a03b413b46d58f4e1fec70586d51bf91e9e1d9807112221fec018865f0cb619345018eaf1d563a6470e87a702161ed42668d4d08f212a4215893b0ada0c9c4bf82ec8f4f1fec4888a031c3a00c475583b30cbe19343d384cd1a9a12a44bb47a780e20b8e148896704b20b8c3da43b392221fec01887810efe197c32d864d098a27844f189430766272c4e0892d0e62279c4a9856d0a1e1e9c031867b1a0125fe011897e92a7107c20889d10672041428a842d127619ec736493b93a21e143c1895f13b2085c49d89530dbe275a1d9c94313c61fec48889e10cbe00c432684c50f021dfc1d989c112ee269c1cd873293cf19ec73b49a79222197c018864d098a1fec4f089e312860ecc4e089770efe1e0432a85d70e6125de32d864d0aca1e143c18eaf1d3228044e88c77127631d4333821716750ece32f80310c9a13143c0877f0caa25dc2eb87310cbe19342628e7b0766279a4a1c7fb1222278432f80310c9a131432d8a031d5e39ec4f583b30216269c17683270ada36944a18541178a085c53849eb9222280c75789e30ff6278432f80310c9a131432d856513f6270450089eb13ce274410b839514e1279e32686550bae196c2b28e7b1d1628044f38dca93f7196c32685650cbe00c4262806905224f7473d8a01076627aa4f1c0311ce619d474d49e18062384433d8e0293a32c843c1877f13a125464a883a104b2095c14884cd08f2249e2118419124d271e01189c693b31e0c3bf80811902199462a49cb883e10440348291003e259c37f87b5027a0ce24e4cd4b0a82346a4e0c9fd093e34d24d9c0232769254603880310cbe193458a8951099925de20f841112ce25dc19c49a78216196c32a864d072a176c28c856d00460c9c4bfc227049e001a4a8c291003e259c1118951000d25de03682911271259e148801f044d255e1ca82ec8ff724443fd895692c701b41cd825892af00c475589498ce23a8a496c67b1cf5249e2478276922300c40e147fb81821cae1cd85208dff01a406741c38ce619e474d4047802e270a018d3510efe1e1435882970cbe1abc32684c70062011c0e18071084a10449c781090b9e0e54176832b0ff5070e37f81c28a631e043bf8a5c83874d446ff877f0f0a1ac414b8e070e5637f401880470386040432f86af0c9a131c03884990f06244437c86f70a5a051c21e8531035124463c1877f06d61be437b83090fe314b43c5c9d905b51c869ac880a8dff00c4023872b0cbe1dfc3c286af0c9a1ac414b84c704f21e0c48886ff1cce38ec37c83090e424e32395c04700621e0c3bf865b0c9a0e54083935705d91bfe3bf87850d5e1ac43c5804683871e0c3bf865b0c9a107c20883350ace1bfa023c77f0f0a1ac414b9351008e00c432f86af0c9a131c24c87811c161cac6fe86d50b9e070c3988e1c8dab38646ff87810efe196c32685651c0e293421e882f1156202c42885070a06166c36a82d906d6237c39a8e1c8dab1e0c3c08e150e0a1b54648472b8efe1e14358829726a2011c018865f0d5e19342638071093210942088a03072a041c70e872b0b9e0bb428c87fb028e06a2395cdff0cb619342b28e07149a10f44938531905e166c4d940478cbe1dfc3c286af0c9a1ac414b84c70062244402382790a62398c7338e3b061e08543f888ab10161c849be45318cbe1dfc3c286af0c9a1ac414b84c70062244402385310a5a1cac08489a68e571dfc3c286b1052e011c32f86af0c9a131c01889110a621cac3908a008a631dfc3c286b104f21abc24c89330a62258a395c65f0efe1e14357864d0d620a5c26380311222011c13c872b1c963abc298938c8e57197c3bf87850d5e19343588297098e00c448893510822107c023833704f21264211895714621cac4f4844f047a25fa488c7810efe0e6c53a87348e5714dc49643e1860e0baa023c65f0efe1e14357864d0d620a5c263807100620e5412b8a0304f212649a8825b020e107c20882ed05d60c2419e82ef12ce011c72b8dd9045e08549e2820a808f041c17582ef05da0c24499821513d214b43f888ab0fd2269c227825b1462280422889110cd221241058cc48063011c32f877f0f0a1abc32686b1052e131c03893510f061e04018938f07c237f4703872b0df21bdc3988733061214b42cd836b10191cae9c78dfd1c0e36ac70587830caa193420c8411074238742ec83750b5a11ec4f98c370cca10ac61143e1808e4d44018938f0caa193406083e10bb225243958e6692931dfc3c286b100621abc3c5c27909321e2a485c2f304151e2e3c1877f0df21bdc184852d126500c632f877f0f0a1abc32686b1052e131c24c9351006238646ff87810efe1e2c398859b0b9a291a018c0470efe1e143588279018200c47318e671c76272c6da4031a6a21dfc3c286b104f2011c06080311d5e2724298d351121500c632f877f0f0a1abc32686b1052e131c9a88279008e030424c894900e20f8412b8411083e0cdc212803112ae14b432a864d0846106413b848f08f61764082853092af1dfc3c286b104f21abc24c935112660c3c726890b8ce6) (ReplayFast.packedGroup 6 0x33a620c3c5057a109a602c7390e6617ec6024c3d9b7636e42134c3b9e6a002c87a4c33861e0b5a618c7050dad30b627889de9857164c0b64c29912a1fd2612c9df0d65308e9e885b298432d1c8c74c1f86120b9a5a3c53b168d307629b843a983713ac2244817902e1d7a60ac3370295304e111822706ae50d419c4c0f80264492606c5170a2a151c5d84c0b89662d0a604c7370e660fc440c4c078e721cc41e18756980b0f243ab4be197c2024a601c10b05d53006009914497f7004c8a3433f88fe10c219dc33f08160cea5fccf25001643825fac093057a2f861e5826e97a714b421d4bd18462084a4f5c44f13d52f3e78a800b21a12f2e0098ee2978b004c7794bc3802644aa5e0c0131da12ec62dc85c50cc52ebe2948516973710844ef4b91802643ba5bec7370eae10243b94b57802600347744b558d7219b25a9c1a1040206f43314b518a3a140a5a6c31116692d260068f46968f0c540954b4586a620aa5a1c45908912d060068eda967f09ec59ec315042926964d28896967709ec10a4b398b161c42454c8a923f12cd617982d6966727b43994b2f8dd619ac1094b2d88a210ea590c7050db12c669d58502962b0e1417541e7844e088c0f38af586ae0ce21c9c38907252ade17a82d6952b13cc07e43938726109a53cc7670d5d29ce16b86d914e321e44044a5d87de07ca526c00d1eed291e870851d24cd28c60058f24940b00448064a018a6e14ec8b649ff89d60b344ef49fd804e11324ecc52d13b127ee9cc87ec93f30a7411149ef8026449a4f6c3cd0ead1a6628e82f50d3127ae28d843093cf040c4f1c32705d927860068eee93b3126422649d78732273608382ea934b4e64281493f80ce269245ec45d0036015a458c10305d922a600990ea914316ac283488d804a270a445c4a10879221600990f28093160c024469f83ee1a7a06dc1f901b507ae0fc81ea830707e40c141af83f606ba440c357127d05be2bf816e831717bc0c5487780de2c52435c03113f11f162bf87c4907b2734040452583f61492243c5eb090d1d263bc8748905b0d74a0e470b8ef61c2a384c77b0e1106de0fc81b6836b07e40da41b983f206e23aec7770eb91d7e3bb875e81cb07f407247078ef61c1a075c1fd01d5058e0fd816282bb07ec0ae415f83f6057a0b0c1fb02c11d1e3bc87468d7f1df435f47d9905a1f6240fc87710791f8e43b87e29027207c40947bb903e1eea3e6c86b0f991ee643587b8908f221442348619142218242ec8a110b920e6450883890cf22c4433484591622112432c8bd10c921ee440888c8f9722043e548799152222a439c8a910f5191643c864490e321cc322486f90e21912436c86f0c8920a64368644880f20a42034827904e101a0efc1f703bd07860fb81e081d307f4074482f8cf220ba3dec62f0f791f6e31287da90331dfc40c47538f021d4a40dc20510351ec610287b082fb080c0be40e783fa039a389c5e90e2506ce01281b2830f07fc0c349d38f0250324e8c35d284103fe10280fe81f3081407c40fd840a03f207dc20501f5070610081c0838b08040e241f383fe07ca0f7c1ff03dd1b263c286c88d8f1e1436346c58f0a1b124e5c77d269505c6101817082d7080c0b5416d840605b23abc7810ead1dce3bf87728e231e0c388470f8f061c3a386c7830e1907b60ff81ec83e307fc0f847718efe1dc23b7c77f0edd1db63bf876c8eab1e043aa47518f021d423a7c7810e9d1f9610287e48f5b080c3d648018bfa20024e0c07108f9269e0188e229057101c322946f1055260e90f897f8026444a4bbc6ed0a0e1d642cd873892bf004c88c495380264452410c821080d2546203882d1055250e2618021089924e602f80ed012924b639d87369223084c10482d6915719fc3408673257520be33e8671259d133e0338938899314dc48842ab899e192c26442a5854a10341554807843a001a3e3c5db00da067a3d3c27904b11e6e45e8806884b0c2416d44018f4e1be21d9c6a10d2e0202018c3b30062397c3388e5a87671e6c1d987830efe1bdc2ae852d0df20c240188781084a197c32684110802280c2908731271e0dac1cd859b0b9a07bc26287fb0f8e270421e882f1156202c16d8e3e8f8f366c6e18d4513fa072c21e8181105e22ac3e347fb80d20a4400f80ce8803250c20086791d311006326865f00621e6c1d987fb271e100426689430f061dfc37c8419082224b40388b1508f20e842158259042e27bc4bb895e925b19e4496440188321044034801f0f2610041d04943806220d60e18eaa8f2701a43c947fb87661fec4e288351c3924ee036839504b120d63fd80310cf238423cdc3b30ff61e0c3c0877f0cb6193436a879b0a421cc437c86f706d6166c184852d0ace0ccc6fe880d1c0d1e6e1d987830efe196c326883512761e6c1d9493b9356159a488c5a9275d20d601887fb1c2219e470e47b580e209623d3c33313051b563c1877f0cb6193441a43b38f021dfc1d986d515ea1b543d383b300e224443fd80310cbe193420c841112a2387236ac3b300e200c43da847d08f2166c4a9897f0daa3a5473f8d3d09524ec236ac031076601c43da847912a625fc32d864d0aca1b542548d391a9614dc4a146d580620ecc03887b508f21b544bf864d0cb61594756807108f210ac49d497f891e27b24bbc4a91a99))))) (q (q (q (ReplayFast.packedGroup 6 0xc429040418f061e043bf81a51b32035c751873114ea383c4d580851d06035c75185311b7e06946cc877f0f021cc453a8e0f00461ccc1b5859b195e119c3ba8e9f269e280c722826501020104139846f056a13742f882b30a5e14cc436884509010ace0208e830a0e214444886e7273e3a72139c071006211e4215844884cb3a8c9a78a031c8a00c41d9867d06d6166c3c287830d2a1a8c132844d18fa14b44c242659d46280c722803114ea383c1b5859b08ce1e143c1878108de0994283880d10a60c2437087c9107a089c6358ca302fe10fc12685f10e92317c5d588b509b601fc423848484cb3a8c5018e4506d61e143c187810dca1b7c16d8c19179a31ac6518811042e09342f887cd169e2eac0bf82b3077201fc3a4880304c907163c1877f06561be20d2c1a51b7e1a4c2988272834b021474181a50d261e0c3c0877f0cfa38bc0e286f906120de432f8ea30e62280c2cd880d1c89197e01881731d06195432687170b5a1764283880d1382214472284b926a627146a0939b1c1d0de60188173010a1e043bf86550c9a108c208836b0e661ed42ec8ea313820dd425c8e45138a0aa20e2ce830236196c3268569034a1a4c0e28e45140609ce0e18ea2838b3a7c08d841f08220b444cb83390d2a20f20d2c7830efe14b429d86f71d3d04ce29689ba81b3173c084897b0f2d02160428b051292021406bc6930385021604280d7026611d406c87970846106441a826f0caa10641ee8096810b035c09984750b3603643cb8499010a2c1420c8411034a026c41a83a3115a12dc3ca8279191e07141bc810b100e4da20e2c423083209cc32f809b01f619540e288b3101e36fc67888af1b5922ce211841904e636646c68cef115f098445948ad884610641398411074619340f78d9b1b8638cc45781cb115a2a1a41acb050062322c41a41a581ae06940188c8b097235120d2c0d90f2e035c0428b050cb61934211841908220e8c13981a5156212fc25b8d1f1a5634c46a08d4d19ce15b41bb89c904c22e120d2c423083209cc582841101b21e5c1d187850f021dfc5c18927191e1ac474d8e33115e0692493c77f0f0a249c3588ab19d3619dc71949278f061dfc37c81330dee143c06b8475100d04ce06c879701ae021458287830efe196c32684230832104423d800500d60194038851904e60e8c49384b70f2a15b464786f9042e2e2c09949278c9a10440f78d9b1b8635140e58b2a8f2f01bc3cb40d981ae11bc06c810912f5036606b846f010a2c143c0877f0c9a106420881ef124e00c41d18ab117062e045c58e391b5a36340e580d897171a0433b8ea297071e143bf8379138a323c35888ad1c652e0658284110832249c01883a30f02108c5c08e9b1d5638cc247826f1d4a22bc39e8b8c970300c406b84bf1a5619dc6a04ab1924e021432680d708de196c2b6842f0a2128ae55e8ab102422562493c0850c9a10440f780d708e211bc5828419191612e46cd8dc31a8a072c4938b2b07460e8412a810b14552cae75587810efe258471988ad01b32afc562871b158d035e5828419082221dc06b83a3074201c423c89270062042c06c82551457322400340d790ee03645828423083e1064043827701ae258603882568d3f0194003453f80d64d8a0d2cb89171a1a2c5c04085960a10440428877083206cc01883a301b2107c04380d78d96035c1838c0281af1064211826f08220e8c3c287830f021dfc20f837905fe2e0c5c78b8917162e345b2869b18f5021e032848f08f10216082811b160a13f43c287810cbe19543268423083210444b0855b0aba00c4043853f073e001c037806b00ca11c423a8379010a07c407d81a5038a035c3658b81171a28ac5c38a870be2184c38d817707c61a7a4b0c1050f061dfc37b851908ea001c043c7850cbe009404380230062323c042453f8a7e156c0188105160a10642088c03100a0e8a34ec26f0121021e0018b0500621e143bf865b0c9a107c20c8411003e0074647833d0ada1ac428c85cf07464da44b083791656021c5ff869d176d30fe35c849f189d2eb6013844a8d971b2c5d68dd304c233d25d6c25f04c633ea5a5c02108912c9618789328633006c18c4b1f845e0842099ce2d026638e2395c03126d6195432685d50e56175a4fbc4991265064600f819090ff4f0c43f49f39b1a0c9c9e048df90264de2099c9f30266237c4fb4afd8f0a1e0457e8667175927ce3c287830f0227cc46f871b187e310c3338b2493e71e044f98c910cce2d2c38e8b1e99231e0c3c08c9d0e3a30da58ccb190879323e3c2877f0846104415182a1097e1aba290c41908221484298839c991b072c0554c8b8f0a1dfc25b86ae9913108c2088021004e0aa2643c01b089506760ce8990827b04f40f74c85820e0642641c5a90a0d230e4ad88c2990303ac007816298ff00641114c7b8da23a9263cc01500b131de356877298eb07f4438886f13461efc074840302c531ce00080fb01f20b2c02d4c718bee176a637c06b000d31b6013822698d30a941538027057e0892633c3f303e13196029836302e1318e2c78587088d31862e881090a2d317606780c718b70b0407f4c598a6e10f262bc72105ad1a9635286ec98ab0c3c1094c53820a465a626cc4d22353146296851b0a2931360058f4c98971744084851898930c4416d4c4583de) (ReplayFast.packedGroup 6 0x31ee29c850298d713dc07e4c658c4a133262fc4eb0d89313e35c8f4a98870d641124c418ea21d5c32385fb0ee61ce261ec3f70c6a07c2613c35b0749306616080b901f53036313872f0edd2ffe1fa83eb0f692fde1f683e50f692fc61fa8a86979b0f0c12b4bb78c622ec61f8876e974f1abc5d2c6b705870b0c4ef4ba3889211344ddc62313752e863178c66971f01b412b4b8d84f209525c5c39b034d2e164b0825507ce0afc1d24b838c0e071a5c0c5050a422c825bdc5870ad92d4e0138448969f13d43644b2b803e0a741134b0580e211e257ec4e709952be637c870115a3162c4ae4ab18c621dc2543c63118ed29d627680fc94c30d8c0a54a2d803208e410f4a278e0a21f43374a258b2e3192501c62513ff18ac28c49fb80d20a444cbc01f132e1e4a4f9c5cd0a31276612c83bf04a9272614282cd0592088c0008254938b0a4c12a49bb8b1219524d6c29312c52636013898c93570e1c12b498d8446263412c49a7891a116c1d349978446263612a83e506ae252a4c3c259129609524c2c3ef028e25f631781f292e709e40554187852625ec4b983e9030e07cc12a8023044e088c18f894a92e70a4c4bd88af04b20fbc4b9497b8c6618d435b497380da07c24a5c2c5077e0e9245ac01f1169252621f84c684cb07fc1018264924f07fc1008395033d235e10281ff116b0a4406248b38a724eba1cfc39f033d21f69e3887c915f0a4c12c8001044d22b627a86c4914718bc0f6488f825610f43dd883690d7161c422c62b074d20f63b186f6906b1ac435b89ff044520b62e6847a901f0fa4314819b03dd201e02f80ed1272200e04987ff87960f723e8c5870a1215a23d5c1050aba14523cac36512b90d361a686d10e0d1e0e31687828f0b0334064862f028e0fbc03381ee8f070fc437a876e8f031e0403d807f11f91e06516807d11ad1dfe118866f10fe084a37dc5990b1a1bea3bac59902d91cae012856308991b9e2cc895c82a725cc58581131449053e0a7800302a51b96031825507ce095a36ac5f90bfe145a365c09701260b1c07e46a38f3a512c05589d9025500c60188c408cc700c45a9465f8062303232dc03117610e4e01883928cab00c43e8464d80621eaa185c031061517c6018882c884f00c451341bb806206ea1d3c0310cc50e960188426860b0e9420483a686070c1420983028a670304576453182ee296a290d399111d12164fd85048903286408e894a88470c242968698883f51443af441994c22b440ba8c26882304242e881a0880328245478179150d0f4628485d6877303b402b43b38736095a1bcc68b0d1a2da21b9c1b705ff039c4d187d485730d4c2c287090d82256c45142b584620842159c541062a012a139c30d05ad030661c817514dd00c601882731cde1dfc3c080c10e660aca060c03104e639bc15a80c10cee389a15ac03104e639bc159c6731cf509ce139877f0f021ccc33f82b284e719fc13980c1056719d475140c1848e0e6c06042738d0619d4717419d8a5610c2060c77f0f021ccc1b587310b361e140ce86b104f21abc24c80310caa1934211841f0832104406085d704e636b41ce8dfb135a07c4695880f13e509ce32a877f0f021cc4018864d0bae0304399836b0b361e140ce86b104f21abc24c841f08224d4414b8a030e5636ac69381f1066e203c9e08d8a84cb0c9c0a541c580c602520e1d46910dd06760189390810b009c1114081804e0892020d37705ad00c60408031191601046bd40818102108c20c826e81031e043bf82650102322c0188e2f010a166c39886731c71021613280811916269c3bf87850d5e126401880850d62323c159886b275e0712040c265008238cc74d87850f061e0420f84191bd63a9404081c31d56280c72382ff05e62fdc5f8868d16e902060208ea51d1e37ac1328e33006201c412a8c8904ae3a6c04287830efe195432687051d4e1be49a480811d561cf457e82631a16123c0ce847a81031e043bf80810e6109961328c8b00820ad2132c2650cee396a132c0410f0a1dfc13286b10569099612381c5010a323c1598273057225f429b82648573071402087850f021dfc33b8e9b0d5e126421e883310aa1a0475189f10e6109ce0208273056b19dc74d42738c9a196c0428247191e0acc2b28273056a19dc4be42b58efe1e143578499097e091c64780410cee1e0c5d1877f174e1e145d08279195e350474f86e1087a2dec418821727ce1ff457c80a90156092c1a88667057213941f183b127a509ce1238041010a1e143c0877f0cb6193413982b50d62323c15986770aca25f45d242b5848e1e0420c8411056a1b542908e47073e3aac1b98b8c856b1e0432d864d0aca261c5d242b38f061dfc32d864d080109ce12387850efe195420c82730d5e1ac464786cb00ca123c23d8097012a0f4400c87ff000d09ce020935d1d35099612f8df2838b02140208e8519163a0c01886771c5506760ce85d8834b01c412a40d7864e31b2020c671008102063c1877f0df20c2437b852d0b3602143c0865b0c9a10443998a750a620dac040856703de035c50189c5191e36ac6c581a51a4e12e40358021019d035e326841103de0c24211841f0832148419a80d7038a09944068d39034a30f2132cdaf034a34b20e2c4b90ff506960e58181289a04aa06bcd93101a363a040c98d038a)) (q (ReplayFast.packedGroup 6 0x231443a875715891a1632e841d0e210dee32e841d0de21c4208bc3ff02ea07fc070820106f60f541ec8a9901c61b44574870b15da1c1c342864f081e045a342c7630d0a3a82383c64f081e1c1a385c4170cae1d5a383c7370ee11b4633084210d521b221bdc3ff02ea08140ff88eb06f6167615d859c86f70ffc0ba81ff0cba0dec3ca8aea86f70ffc0ba81ff03ea169c1d7871b15d220849f089511172105c32b875707fe0ebc0ba80e103fe080420b8421158a2bb43a487470da21a34554840113a20b44137824706f51aae0b181ad01d5169e0ff877d0b3b1c6c57443ff8402105c32b83ff0eae29ba2a1c039056e1fe40b144198e721d521ffc1ff0402286c1eb896507620db453683530b0a24b43bc8201040a23740ff8a1b01c2193c0fa86610842103c75083ff0ede038c310841913be29ac15d86b9102d10660ff8201143618843bc820511ba07d420c8a6b057613944a8882b114e1d0c385441983fe080450d86210ef2081446e81f50cc2108436486930ebe230446288c728d2254438582af0e8628ec43a86ab09b229921ffc6dd01c23a843bc8201040a23740ff81f50cc210844ef8e9714d60aec332868b12a2297c20c88a71a7210a4533436d8cba10744ae41178e6e1dba070c64f03fe080420b8657081e080c38b8755022e1dbc1b686f10dde053c070859d12ca0ffc0ba80c114d2150c52543ff83fe080c0a78657082e1c5c3aa8aed15722b8c09083fe8b3b07fc101814f0cae105c38b8755157e30e46178bfd0a87048c1ffcd970e7a3672070c7170c9e103c3b786dd0ee2195c20b875503fe07d4101859d0b5a169c1ff86bf0a621de40708177111228ac55e857910de21842a140e18ef207fc101814f040a07d41008a1111aa2924529811d068a0f6c2bc85431b2e218c42f87410e2a208441480e102c10ffe0ff82010e0d0db608b8657082e1c5c3aa81ff04020db41ff870782f605e43918a2087ff1c5c327840f0ede1b743b88205040225341ff8707111205dc46a84e509b2295c3538a508e0f1afc2c283530cae105c38b87550a621de42d3859d040a07d41008661084221d445289df0e0e1cfc415894502ee235415d8a56928b08140ff88e305762b021ffc657082e1c5c3aa85310d7e193c20787710d261dbc36e894507fd25360ff8201158605dc52c453183fe08042984945840a0804444817707be235451984e50d52295a444c20503fe238c27284d915821a9c55d46bf83fe0804101894502ee25621ffc3fd07f60ffc2d3859d03fe07d410086610842161443a88a5110e277c383873d0d7e2b040bb8a5686db1c5c327840f022e1dc4349876f0dba195c20b8755040a07fc0fa86610842080c4ef894d06da2afc4958c3913ba30dc61a877907760d4c2c282bb09ca2224169871512a207440e6836f81ce06b40af436d840a07fc0fa836d06de25940ba8aeb15da23ac5cd8ae8929b08140fa8201040629545378a6d11ba2534535836d06de2e6e3bc83530b0a0aec27289511113229c44487070e7a1afa562c1750bea2bb24b2c1ff0402080c4b281751299070e3bd83530b0a070c384482793be30d238dc6611735045e0ff8201022e038a299c0e91346209a08bc657082e1c5c3aa85330e36045a299c1ff04021ca438e85328e3707fc100871b0a6314c45624d83840a080420b842104de09dc03180929afb0ca43b186f91b060ba4001822506ca35f26c1c3291aff1d8c37c93db15a30d845684d7d86521d8c37c8ad127b535ee1aa833c950f17344e08a870e7135e600180050b9a20b428885ff1aeb325c1d3469d8842105c10082050d3935b615e82769ac717f41ee4d598bfa1ffa6aac103020e18cc0f7840908160fbc1f48d4d860e0b9a6a5c38104360baa6a3c6230acd35161af8d418b2605c269ec291044534e62be86cf0e0d051e0a38d358c5e07ba698c5750c2e1912696c05b01f934ae0478b829a4f0b1c07f4d23852e096268fc3331655346e22584e9089934660b5858d0b26144268ac9690b5a50da687c47b09ce11f2685c7bd0b1a04dc205816c9a0f17e424b4c8788ba321a682c6350edd340608382eb06aa0bb267dc25b06d6095a435c4e70daa1464435851699eb0e445ff873899e300840634cefa50a19c49434313820e0c4a280c43d27561402676c2050402024a673c52d275d33863b186ae99b30a4c3594cd58a5a0532667c14b029e00942b24cc586d6099a65ec539061a2032654cca91ca532de66984511cf932ce102820300a932be10281ff004212e40634cad889e015a493c107124d32a62e78db0994f07fc100867f0cf63aa42088dc08f2307fc10181050f211e1e20e82050842080c3c347f98f7e1fe2652c3d5080d328e1c28732983313b460c43d186ba0d5411240cd8bee188c1e840cb8196000406648e985220a641ce48cd91d204744664275877a4da2138c271082a09d2650c05b00aa162427b83a692d70aec27286c08adf0d4c2c2816112d603a22b5c56f0c9215aa4b6c35712d9327e31a81f2993b005c0aa4c9b8216326c1768c99a7e20fa40f885571931326e08583ef130a07c464cc6290a31325e2c785870895325632386530995324e2fe85d899230fc431686f50ee51d4e1e48752991f01ac25c847898371b3460d89de93f3007c4fc4c8b897e11e2644c58b0e1931f6011832d044d) (q (ReplayFast.packedGroup 6 0xc741d2474184d20a1c12a473f8e7217ec4f641cf83f6073a1a6c1fb069903860fd80e08cc70184331404983f601220e1c1fb03851cd654387b48e471354698471b80e22e12385c459134d1c1e4c68c6c835f1dec0d7419d89ce0672379c4d30f310db62c2836c8483007c69e423f8482106c11f46f193f62caa373c6230fa11b4603488d684cb040c132418783fe061a35fc06911691aae14986b68d4f0fd463b468d80361d121edc02307b50eee08183ba86df0fac1b7414787de051a342c3cb1a55199e0348d228c8700943c8463b80d632ba2fac3f71a09179e1fb8c9e8bbf01b449345dd86ce1b9a1d9c06d0765169e08585148b4b0d9c3ba459d87d630322b7c36302d9150e27680fa8a6301c423d44aba0f60a4c84e419d8ca61964274819c8833018424783ffa796063423d43fd89520a0449943fb82060ba21f1c5df0c8e17721efc0230516089a1edc333044d0eee19582e8876316043328708875f0ac4360437b857e0fb410b82a086df1cbc313877086db0d4c38443458e520d121a6c58506a620921a2c3d90eb907d60ba8a4283ab019423d41d3840a07fc56d8937013a2f1a0e8c4bf08f9073e2c28b44839b1d6c37641ad80762dfa060c20103fe068c06081699b4e004c6a841178a6e2c92071cd83013103861a9858502d1030632e841d040a07fc0fa8201082e195c10180e10182045c0bd8179127a233c38d8a1d0efa13940d681cd0d26073c071873907b21d543af8a2128a2179c414858512ba287a0e7c1cd0d2606b410080c1022e05ec10281ff02f2233c38d8a1d09ca1df40fa84170cae073c0e9896b110e074443a41d38182045c0bd8179039e07340d68201040a07fc467871b143a139415d877d040624f4070865d083a07d420b86570842074c36e87630eaa3a8451085e707621a344378875080251a44ae8a1f06a6199c1a68407140e28341e989d1141e0ca411e41d3840207fc101893d0cba107420b86570e22287c1a981d303aa07462f381d083ab073c100820503fe233c27282bb0efa080c49e81f510de21c43df89a31901074e100820503fe233c101802d1279073610080c1022e05ec0ff81790e36287407084170cae1d5c0e981cc839f08040ff8203127a15e42c28a1907f6287a0d6c0c1040207fc32784170cae103c30980e3039e0804060811702f205ec0ff84170cae06b41d881d18eae28820d6c117018205ec0bc81ff0402184c0718611142e1ab450583d50d26080c49e860f14320fec50f83530c720814467871b143a139415d877d0cba07d433093d3080e19943eb87c3142610fc232802b1901045e10281ff0cc2108408b88e303aa1c6c06086bf06da25342c281f503fe080408b8a110bd206b40e880e30c260d120e8c6610842277c0ff8117035a030435f836d129a16141008a110bd207d40e883458c8a0d4c10288e3128a00b438a82d30d55074606081ff0402045c07084170cae10842d2861115760d1456081d30d5a07443aa8ea11cf214c434687b504de10020e7c1cf0ee10d1633084210d4e1b220d6c1ff022e1984210877d0359075627281ad93be2b0208bc4170cae06b420c8117040203040bb871b14ae06b407081cd8e6a3a8475486b91d2d045e1028201018205dc46a871b14ae13940ff81ad01c61ddc08b86150d7e038432e841d03ea105c32b86930ebe231439c87550a62179c43a858512ba25320d6c201018205dc3308421035a277c52b41ad840203040bb86bf01c2197420e81ff040606b40e981cd129a0dec1fd8a49029e04746d187630e210736102820102ee2354519809d09ca0aec3be86150d7e07d42c281cd0c8a0b4c01680e883a7193c20781d2835b045c060864f081e06b40e9c77103a3105c32b81cf8eae1cda0d6c205040205dc46a84e50efa185435f81f50d261ab4528809f039a06b44a6837b07f62924529811d0af2078a0d6c5850359073610084170cae179c3ab8a5a835b081410088d509ca0aec3be865d03ea198443a88290c8a221c42682d30d8212ac0748665086600ac2328a4e822f081410080c102ee235435f81ff07fa0f8c0e881cd07be0f6c0718a3314921b441bd8a57129a1394016856e8183045c3308421104e080c08b89dd06da30dc1a2820114aa081449581ff157e07d420b865701820aec2c28353077606b40ea81d3039e101c3eb87c306dd06b61dd85f509ca0aec2c28353105619140e881cd05a6039c0d681ae868b045c33084210efa209a060c7570181045e070820503fe07d4100896507fe05d41d788eb022e18e432185790b0a2b8c575834507f6038c2a185a70b3a25422d3c65d03fe0d3c3ca8a7e8a87197420e88c70eba14ce36e871087f7197420e86ef0e210d160ff820107a60f6455c837b01c5045e0ff83ff02ea081447583af12ca038420e8201082e045c53f8039056e0d3c1a280e307f62ba42728533136e04441838aa88a6707fc1008417084201d403c827708010fee10281ff11d607d433084210d921a9c3688adb01962a6426c886907aa32ac299434592ca0d3c10281ff02ea23ac15b8039075e07d433084210eee0f642a18951080e06b446387d701d618ec272875f15d21a4c364411783fe0ffc0ba820511d6259407081f50402105c32b85a7022e0fec1a2835315722bac38d8ae909ca0dec07186850dba1bcc57186190eba) (ReplayFast.packedGroup 6 0x2fd449c84e708560ee402c8363057e08f40b6829d0c9213125fac003000a03b40628297033a276c26288070c9210ac543c3b90adf15bc02c493981da00145fa893893b7191c32984c4929b021c5fe894d020e042c00680131dda123c4ed8a8703a9276e0ea84bd0962041c08580050bb230e4328895901da276a61cc1070216001423785d9186f17f40494c358ce619e499c4c2f93a61cda613cc27262a19f49574c278ce219dc9584a67800600145334ba58ec62e946704c0d8a7210f25fec94d17fa021c25f8013225619c48944bfd929a021c25f8103002627445ead0b70ce242d25e3c00d1db91da629c876897370a5c12a4b858a724ee463d494d929a042c04384bf16ff493455cc671249d2a1e2de880694cf03b49b980c714b70fcc0f7494d929a021c25f8a21a46627a63389234929b040c00289d1129a45ca4e8c539139b021c24784990ed207524a6c6770ce219cc8b4917522f20a5c9ee42df85be25340098936929b0b7c82e88dd8cea418240bc5390875200642f93dc85bf000c00282df10020f44183848f078e0f1404b48018216040c28082df020e000c0028817010e123c24c819d03aa025404b859b0c4a17f4045830b099a176420a8b25079e328c6be80fd0d5a118c11184310452146c52d88010026299c81f481782160b7c0018087091e06740ea8625099a205c20d8413063609bc413c293044d205e0858103020e140412d8087033a123c0ea8625099a166c6c1849905be000c0028ab90f220efc1e583cd05ce1b2c1948749194616f45f8818f0446118c11484310a36296c400c50510a2213c9ac87e70416288462c88dc85c3004c81d42df800a0b7c170848f10010b8616f8107000a0b842098b7e85c30b7c4f4810b0206041c0028b8508122c941508087091e06740ea809713be18940df83c1099a176417386b10ec60cf216fc9e90216040c0028087091e12640ce81d50b36189426689d105c20b7c5438259129a1ab41b086f9180a205c41393af0a6e27324f4c41508362e124e8c10b0206021c0ce848f03aa189426689df13a210242098b25077e0a8417386b1067a1d8c3a449d18216041c24781d5010e06740028b85168a09bc9e586cb09da18942cd84990206042c4f48397102e209c9d789d10a7219cc82849e9883a106c001800505ce0964184835906ae09e4696844f08c60e9c2de882713d241b4339906e8a03419482f905b2062412424785390a3a14025c2c107000a2ae45bfc0910116123c04b4ab9968a0c1c9e58205058e09bc5bf83a515720b9a5a2c3dd011e2d125bfc26f07160e92045c3dd01162d162fe81d49667506c0b6859700b12c961358d4a8c0f191c32885668123024404a860707b92bae2b38d470c5611f2574c26904ad2b261d28ac90cba159a56dc62518e129a60028a68958b156c2254ac180ca122c1d384ad08f12afe16482cf01292aee1c582ed15730fb412c4aa987020f1412b4aa188fa11e431185f90bb12a6625a848a952b024454a8096950f0f141374a6d840208140484a57878e0f1452b8a6c94ff0c6c1104a6f89761dba536c415078e0f1407e809094d70ca41104a698606000c17083d104ae0f14183494d86060c1c17083c512c125164a286751299299e12f903294cb0c0c183839706aa4da2530c10b0605297e1f6803094b7424c33b907490030754400809694b3266458d4a57812e13cc04847918006001450582930e82089c12c83e50749122e245879090070194245847909da200a3ffc7ff012928f61f28a56941b102420a84130672091411241f5947a07d45068179155107d60bd81f4947b28f45ea81771541295e1f38c6c94ab0f041ee4a538a8e325c28a4a518a822c6a527c37105b1211623e8d0f1089292e011831f14c20892524c7630e61290e11c8224947718a40f64a2b80320762510d08905ee40da50fc35902d9287604983cb0129286e338908c91bb237485049fb93f6410c1789080943332d4509c00b1a2d284603187d6941f17ec3a74a0b85262762503c4c70c4a18ac3d749b7821626da4fdc2f305ee40d24f8c7630df12776149822293a3421c29c904c939b14e482749b786520ba24d5c4b708fa2e8c23c479580460ccc3b193db044a1be42a8879487f70c9c1fd47478ec61d1a4d3c10b05d1200e4018094931b004c82049658e061b624acc5f70bfe11ea4a8c22f127925363419076928b423433b9072927b0c541098c29163524de431903892570194257848b08f11da62cd93ae87f31da41c883f8924f4f1c9cc88eb887a238e24c89f108f9237e1cb8c028a0301940ea84790b36126428048dd85ee411246bc25b171923562e6882d10d611f2460c5f7074d22e603193db0fae309c41e427385e609ca45ac3951399229e2b18889804a112a434c82505b5218e33a903e85ab4ddc43d86db0db21cec38187330df20dac18482d4863b4f741cb8295063a0b9a42fc279163d2136426867f0ce64232426d0910cea426a413d08b0ce6421a412c2150f4f0dac3d34817a12a19cc849474780ca1d1c23d480d86d6237a3fccb3312c11f5e13589aa8fa314e43ccc3750b5a20323c8c491074d148629086d88eeb0dd42d6939c8eab26ec23e47498e921a0433b909a8e9341f433990768e8f124460347458c9217623a1d05b002640da39fc763072e1ccc39f8960863b)))) (q (q (ReplayFast.packedGroup 6 0x49426c4d221020e473239fc4310e7e25642ec47cd83021f344084d558e0a15041888ad6883310cc2478418949f0bd45274d2d8a820c44447426784f6099a587c54102552c1e0e588b693d70014406808b13a34954339924c92df174c23e492d8cee1a0493248b780060844052822901a20162406c5d308fa174c6aa4807981a12160e58d9281531644218408b93a2040c08084fd086600140458087091e067424c81d5100e0ffc2cd8625013603440c684cd01e2277c242880d0f4a204c45b926123a2488c28e82f5273a0dc40549212916f166c9d785370a5a040c08080050cee19cc05492172432482490d82f512de4f6a054c0a904f209644ec86b107d616743b183a0901b20dc42c843913d6141236dc59b125a1b6a3fcc003000a34b23a3c4bf0cce0a5c23e872f0d6d1216009808b93a2040c08084fd0866021c2478c37033a12640ea880707fe166c312809b275e0634266852d0a6e03c44ef808b21be44648ac91570ff21d1c24247f9a19600148ad85d906ea25649bc8431116e202a045c08709fa27440ce848f07fe10cc403809b031a03c44ef849903aa166c9d785370a5a040c31284cd060630dc33b86730ff2022c87290e71b124f6a3fcd10d221e12163ca876327b61ac419882a0811719cc4e8848f07fe03c404381d50c4a166c27e819d0206040400287910ff220346cb822f160e1f5c2de813301160e9c88f809708c6096c218890b0a361212583c673020604040029121141e17641798959086201445878689160d365e87490f90e8e43ea406d0f722c204cc8b147f9a29e445c8a891530e8f1d1c3b1880d0b7a1fe42968391117134e629b830f1b5a084a099c9df174a1d8c24c86b104f20a5458f88b902661fda4e8cd3913a2365c00991729b2f274469c8d970cee004c8b44d979a72123c4e881d50b36021c24c8433100e4ebc29b862509fa067404d84cd002645dc6cb8673021a1cfc8bc4d3989fa10cc69c8087091e07544038625013636be0ce84cc9a7313f4043848f13a212640ea859b275e14dc69c8daf1b6b42d433b90a89b5f36bc85a90b9021a1cfc33990ba9b5f041c8554d39891e07544e884fd05a204340b98d389b5b249c3fb4dab89321da2575d3db13e2162c5754d8d845e36323c8c0030f220a4c6d2c22706ae088a471c539000a4f1c9cc88e31819291e523847c9b470b2c3a1480d8ec61d1c2cd85bd0a0e1fe440688589b3f0c346cf4da1981a04ac05182149b3f04ac6cec7b7289620cc42888ea9b37166c9ce4d9981a202a26cbc1010ba645cc33991789b2b09e46c84d93a7da029a6c8c7630d6134e685a86731a71363e85281012179363618682129b170c841134d89866222e26c2c83710b223aa6aac96307361ab439c4d4b8aa220f269ed0cb020242d269cd0a30ba642ea698d0b302024322696c6d1132f0a444cb89669a57457433891569a4719dc86f4ceda2d219dc8b9437d8a720df25bfc29107b527ee4fd90e0948f199c14b880f019d1d0e111822706ae091220cc8070e861064523800d000a11e425f8b7f105a2f165e28c538ce219e49324bc5a4be19cc9354b458ce24932523c00508f212fc52380050ce219e47b7882d1efd291e0028f711ef620b43398f8093f719c486f499b8ce23c8a49ccc5325d5201e3a1841903aa166c0028479093212fc4038939001a004c7784939800a11e424c81d50b3612fc403800d0ce22f12403c807127210e441988550a0a498428e90de927310e441988550a0a19c45234807900e3c8c2289256900f201c338845124b1201e3388f2490070c444cd47438832123c0c6c00503aa11e41ff84ed01fa1b2c20a818d01150ffe00283ff0a03025404983cb168910663a1850101da10621ffc00507fd140616f87430212040428089fb000600140438419091e067410280f103aa166c312818d0b7e0e9c04b846304b610c428d85931a5a08a410587ed273214141704743900e1d0c49c8803091e30dc28682e0986f00146764803a0be3484286c48f03aa170c2db850d10060e9c4a6c463086124e600284fd100e24e4043848f0932067481f81d50b361894266894d0862256429585910bb2161c41e93b1208925363128d1708c60e9c2de8673208d24e616f8807002624e2403c48f01da00140ea8c37100d24e627e906520624164829851d05ea1dd4043848f20d212640ce906103aa166c2de85c9273a4ec4266867706d6419c3b187f920ad0b7e16f8bf5129a24e45fe8a67001a316633a8f5897fb435c0058f1a94cf004c8914939820e040c49c8a6697eb0b7c083810317fa299c5fa8c58990300346404d05802644ca5fac103020e0b7c4a68bfd14ce2fd2657c0131dd52fd65fa8cab193d2f1e0098bc69957004c0068ca38cea3bc264fc013001a3baa5fac10702062fd49ff8c9f0016429264fc539001642f42d5850710a24d6459690dc94cf299c3238649100e10ac543c0ed00062a1a5fecbfd1272316662c800d021632060098eec98ef0e5c12b4c5982164f7c0058f1e927335544a681070206042c49c4bfd97fa12644a681070206042c6aa8939001a316478186751df9316662c8edf18723baa62ccc59187219d47884c398a7230e262ccf690a3a2e1261cc5ab275d2ff66aa894d020e040c085893917ea002ca0390de97eb3c7433a8f229273000c00280ed018a) (q (ReplayFast.packedGroup 6 0x1e9c4854e11800a095c12a836b04f24de49c38b1e9be7004c7088df3229a386470a915717f643ca70cc683220d38567088df31aee04cc33d915488d714e41868dd9106e2164606846b0a0d3846009808b226e37ce33a80130cee022c6f991009c1f19c495e4df39be637ac5fd82f3011643b40458a691bfa1fe404584331ad204cc705c2ab22721b1c703c6b909522f8a701c17302360b44a194dff8ce24a326fed0ed0ff240e26f9c08b226937ae00986751bd537be51d93f10bce1ce2363c9c90d8d37ae045913a8f2304ac0bd82da82671e440994de9a47a04148b74de5a47a04248e54dd3a286041485a4cf3a49a04148b94801a49a04248e840a98ce644fa045c08b0152042c4008dad1002022c6798d899a46003c6c44cf39002022c6798dc1a1be003c7e84cf3811620040548dcf020a00146e0800f1f5a3f3c67986731fb220b42e68489091a10bc23e8511180e12640c78d550a923f5a6e0c8010152041400290a521a6374c1868dd90ce620dc6e090e69bb34f0c40984189ba7200404590d1026619c48704dcf9faa003c8714dcb861a47fa587c1cb161d02a604580a9100237267e6800f21b5371e85881032229370e9748103236d2006400808b1b2f00444714aeb80263e7a400c011100202a4045801315d52c1e583810502163eba583cff902063eca575cf9f020a3e3a3d3c7e90fd64d4c9bb8b1f0f4e4de2400c011100202a40458aeb02162c1a623c63303dd2bae7fc8013188d2006008880101162bac5fd80131b2e19c47d14dc1905a1734217847d0a22364e24c891695d7004c7d348018022022c57540a9811620046c98103015236fe7d6800f214936de3b187388153022c27e80a9100200440098db69b27364c04584fd015236b67e3800f21a936762468c069b27022c27e80a9183f0044583c0131f3120064008b071b5a2c1c6c98800960f0044400808b11c719dc406c0131f452006400880d0116238c3fb8b07001e001486990df0ce219cc87090e702664f741cb8c7721a209e46b682151552307a583c08b1faa238c04581071f721fdc0028f931f8a3f4428e800b0ce219cc63d8b851d723f4c7ec8851093204cc9ee87470f3a11e47e182791f0e10ac58348018022238c3fb880d011600145758dbd00263e8c3398d9d10023eaa6dec0131f2d367633880131b2d2bae0098fa0901b36f429c811b09fa02a40458433000a482491186710ce6489491581330e8e20348fb9059238e072c6ce812b168e0c2457592289b7b004429c811b09fa02a40458433000a3f947fd90011f8e3ff447187f70ce219cc7ff900502663f741178213127a0c2457590029b770ecc1cd89630ba635b41e687369b730bdc97c4db79f32040c7c74d979f2e3e540998fa48f43205c9d58c7a815302a43d08d971b5b003c6914d9781521e846c9c08b1b1319dc7e84c3783820f041e5825693d7072c09549278596150a054c7a1011602a4457cfc5001e434a054c8af0012003c3d0808b1dc2437c4f58c37214a249c29b90e50ce6439c4fd80050e8e02a2493cc37214a437c87190dd01160014338867321c2439c3a380a921ca1c1418786eb124e225a054c7631b120504191883d12ba194432c8463180e2e9423780a89b13000c9ed89f1026215444ae841b06ca29c602a87b100b527ae3d0808b21a227ec099c003000a04ca457c08b0f423f447ea8f930a3a0bd445786731fb227ac29685371fae0b543388fd285ab1d8c41e93db05aa1c0c18487f50db229c420c49eb85ea147404586990ce2140c184830f1fa6213c7eb896593e221e44b248af81161e847ea8f931fa222bc7e1809b13d63eb40808d890a5a14dc7eb8333187b1bf438085dd187a053a6c4c08b00061a643388309104e3f4a61bc8e3061a1fdc408841893d71e84168808b000a046c338810d1fa620343398fd8915f3f147c387f91f851f2e16489de8f430044009808b1f423e8c3d086771f2d1e860458fa705e600143d093c72732238c7c788eb0ce614b429b8fab1f5219c47d2879527b63e54184822f27051e8600287f710220b6416b867106d60c247d28259115e09e458f8f948e7f0bc47d3450d8a3a31ea20cc00510d10ffe3b182931069063617982f122150606184882682670a4c505825504460b1413b408b891e30dc20c809b01160424286818c8117022c09981810cee49320c0c01302cb19dc8a14133810e123c0ea86250832026c219819d099a12640458005026605940b981812442483c08183ff22e203440e580a727ce20c421c892f089e1cfc9294181811604cc0b28087091e07543128419013610cc0ce84cd093230dc00981d50b3600141ff91152206450406881030f2242c487781cb045e029c3d093e70f961fcc0c087a7042105960b280131b11059688a8107218d04ce0458087091e07543128419013610cc0ce84cd186e00144f58133241e1e443a0924d02e60b44043819d091e07543128c3700060634086867324aa16f41d3846302ca10c402d8587047a102c1ab81f1029d2fee13993871b1904ce0458087091e07543128419013610cc0ce84cd17f60bcc0098c3707fe06348819141228603c43c8867321de452c1178133270a45224f5c087091e07543128419013610cc0ce84cd0116364c90789eb2399364e009808b091e075486391430ba619cc8a54bfb97f6) (ReplayFast.packedGroup 6 0x3b6e25b844c932f007c3688069132d3b4612082910532261a757c06516391d5603584b900421d52756d16f0206487a755d111020642b2754c6830cfa4c0a753c27d21c13a9691a8ea38cf648b24ccc9990dd53a7e8e4810122d90a661978299044d3a7629b85029d371a0433992ae9d333a64984868325693a66340867f25513a5e29c85a9093e4eba74ac49f09913a4e9248e8f8cf2490a746c1cb1a293a2e316876c9d134ea428148b7916e44626f9cdf304ad3a1671b8ab6904b20949be4e83a2e604048e84e7b86e239ea73fc30f273539ee1878d749c47388c95d46a383961a8a73cc159025139de94f8679253939ce73992b70cfe4b22739c6810d064c7a737c6810cfa4d02736d2c30cf24af2733ce5f11564b3a731ce630cfe19ec9a04e63a65a19e49934e5f8d021a0c9964e5b9df219fc77546ff8006040437f477585ea1dd272bce570cfe19e48d64e57a36619ec8e04e55a302040c9404e518c5a1dc2726c6712665262e3fb859b1315392e184814e8eab11243aa844c95632ac437b4c8f991e446a0e6c895039939261498706991f041c86647558c7612e43aa8c8e9c8f0b6c13c836b0f6939168898103215d390e33a92429c830fac3b9419585221c1a09fc13f032938ce1b08b388dff1bfc1ed8e330e5618cc6334e3f92b2144271dc5630ab2043271cc2f5246d38de4048b2190f22c82719c72b0dfe030c1ed4e2f8ac6250a716c5630df904fe001813e94870c7c52146ff8666158c71688a6827f130c14b8943027e1bfa716c225144a053a715cc352675389e338933c9c4719f49934d35974e2e943168568832b065469a4dd98cea37626ffc6751bfd35e6001844d1a3612d46bc4e1f8c5e031a70ec5fb0bad1f363e682da9c3319ec34192ca9c2b157c708c4c10899368e2e9847a863b000c002831c92bf000c0028d7312bd2b066d190c295332a642e485bd1581383e2f381a29b47041c88847859286130c14e8b2b13f2383c6d187849c1f250c261829d165627e43c28051089106560018667052e130c0ca86fe9c1712640554df384aa0dac4ea49a58a760c444d28b1a9bd34e6444b4dd98cee383a54cc47d153211ea22fc54d08be112a6e3c6770ce2442218ecc8f097218ec18e4dc3861a4e6a133c37104cd35d613d938c90d31fdc40888689a6b000c00284c30cce250c14b80cf07d234d2523c003000a12fc5234d05901e1bfa528c003000a2942558c6fd07e22ac25fac31103992e8e2a6844a94a325646ba495fa07a323c25c831d974611f216ad1190216450a099d113021644ca045c08b063a04cc16a810322e5022e18e813301160b54085924c85ab0c7409982d52445022e18e813305aa022c2199223020e49048e885ab1166128416f8dc08f4346540828dc28833371c0858418863b0c7409980130f4222de08190b4863b04cc18e87a10216004c8a147a185aa257a18ec013063a04cc21987a1020e432c2d588b309420b7c0088fa28f430b5488c431d8266022c00991368267022c18e8a51020604cc33a916e8a1b003c7e641338cea0c740458d0514a2042c91e90d9248a14743d084511e3a143442893530f3a113c08391cb1bba10cc002800f0ce619c47e586772492490c5fa920d27ba04cc0e58279116e47ea682c31d011648fa528c31d05aa022c33a921e927b0b3c16680588ff3466408292ec863b004c18e87f90206022c33a90ae8faf19d4889431d8cea0c743fc810b0116341218ec6750026294429c87f90116001489d8d6900223e7433891390cee19cc880913f02661d041cb87d721da08bc49e913d0ec6301418e4a518cea022c4b2c01322691fe633a87f886b70d6c4ae47f985aa022c4bf473b80264472363d1e502124b9a20ccdc7020a42aa16ac6c705aa106467984190d8e022c920896501161064363924105aa4934930925721be379c33d867f24be499409991ff061a376444c800f1fa21fe452892628d8f0b5420c808b0d8e19d46f446c78832022c39d86751c1629846f984190116436491f8ddd05ea19cc363924923f60c346ec86711132490c0078fcb0ff229449234e0b85aa10640458e078cea48f26f9c419011619d492247f9800a1d8c3fc8741072222e428783870e62194c24a860913be025c12686b08ff3001412c8257057a1d8c14a87390a1e22e21c3c7390e620e1c3ab42d5811610643fc924105aa259634192128ff3022c20c82d50e7719d4235c67724190b5620c808b05aa495c235926121be49048b9851d05ea04048e885ab0eea14143c6939d24ca19ec427873b06d6497c43c873316421d8c931446b88320b540458de7248211ac8ff81330cf6497a16ac6750116106416890d9248a147417a83030ce6492436391fb0ce2490c3fc852d0a6e0b5492347f985ea147434c850306120c3c4278965248d1b1e045923f1bba10cc3fc813320ba490c36382ab1c0d1e9e8b78101239510666f987a7083235de0098dd28833004c20c87a70116386489b44199be61e9c69e915705e6022c6bb914d226e19ec33f915522b604cc879822f1c22096c48587e90fda1fac9a9939926ee10644508c33061214b49ed91589bfb211c43847a78026022c3d38deb8cea19dc88047a78cea37ac17982d10116001418191351bfa1e9c8764dfd811644d46b48433041a1fe40998e0b1bf91e9e1178e1104b6))) (q (ReplayFast.packedGroup 6 0x29ec069809f1a062ca49e584c6805b00b46b780131bc100b6168865d083a07fc10084170cae00b421180010006008c00b852b0602043c1b5819f1602108420e823b0a3a0bd40bb8b0b1b5233041168da6821f108c00b801d004600b408782d10cba107410281ff082e195c29583011602147417a888d02ee247c16c8aa71b523474405809f013a392a446c2f51371108e087808b021e00b4211888d03fe080c0a58333029a0c242968d5b11fe2c0665c800d1aad290620e84170842103c00680092859282600b909b029a0c2429688fe92f3081410192b0805b043c4468a090866197420e8661084200b42328017196500b6102820325623a44709841d040a10841018cdd0486114411888f3005a25e2504c1ff04060ccc045907a911b043c21982d10cba193c0ff82030aca053c045888c90b7282465a41858cc21084364841d0486103c15481851a4a350c65a8d3b10b608c4598869b166d285e65a84511a7526c620e84210486335c6638cdb05022c044d88bc8941312a466d488d8cba193c20e81ff081e080c2b2833700460532087c10f1aca08141018d57117a003465c410f821e282417a8e61111a003c6864a098202282432e864f040a07fc330820313723984012814b029a0c2429682d710224e64283859b0cc622f4686800919b926e608081ff040214742118001033e06841b58d9a884707fc101814b08460532087c2d1082e107418086570cba14ac50482010406285c6e282f50a3a290408789b8942f282450b82f105ea37b250bc2d1082e107418086570cba14ac102820302ee147473088bd001633720bbc1ff04022904553817702ea4e72504ce531ade080c10288bd0016334a47fc2050406015402b8229089e012a47bc205040632b402a48d9802e0532467ccdf0aba334a411c1ff0406485a051c20503fe208c46c88cf00fe238405188f6919f08140ff820111a2028c46748d983fe080403e809f00f62822411c82300f6285a411c205040223fc03f88d88f030614102820119ca34fc3c088229ceb334498f8e4e987f198421086c90cba119432784c51a6632d469d8d431a7e34bc2288c3e9c7b38f46b482f51ce94d2699c8cc8a68333440048cfea63f4c7c7355339801233e298fc65d0c9e19842198451098e11940c25315801e32c290bc32b02951dfe382877e995b10741028421040608a41218cad009538c613d8e309ce339c472792171cb939c625084a91ce14c266b2800b19994b3e0078cfc93ef09e44fb52c982020682725c1ff04064d649a9843d042a14b47254a3799fe003c6b44a1783fe080451b809d142d4ac600b805699e308140ff84c319e10e7e0ff8201082e103c0848411073d35766ae9287801e33e2441c41d082e1084207827f050237ea0e9c20503fe220c0e95217893e128c69751e58a1203028ecc64f03fe080432b81a1033e0e6c2ea5199882e10841375197895210f2659c23d196546560048ce89da308cc1188dcc921f332433e8cda830b08140ff818491cb12fc151481d804e3b420c2c185103a243c05188e4903b08140ff881ca2c703140658021098931be00a8c6ea2c30fac1d1515986c605f28a8c59302d521f631585688cdf1144337887d08754326864816c84eb0ca413a89b6a243189c3d7511d8ea21d5c2dc860120e943e603580cea1df089415f8226a1c708dc1448c7e90331dcc40c862d0f5d43361af89a6a19316342c98514a0df1be4568906ea18f0b2c07f50b38b0e18041d350a387da0f9c205840928e542861f7815103d9427630e877705761a6ca2a509b802e052a2f2c4690bca219e43688670b694256045800691871a6c36088c30ebd424e27f85b2a12318243ab508d87da509a845c2c104a90b3e27c82ce965f180c29541c7878e071a09cc139000d0ace11884510565297e1aa8c7714be4f72592c89126a64d6429b830f165e30723bac51d0ee92aa60318aa9164931f614d8c7ca1130ccc011822494e701a409f8006852b0c345394287852a0a1a843c9c90d61420684091d9239a16a48e55081a87216bc2d6923c9403280429c9238a0fb01c41c59430a0f7008c0a550758216145a821c959208535162fc846f0bb5327608587ab0aba0cac1dd8c9d1a8a053a525c103149541be1948700938f040c4e34d7ba6d235ec6014d4d8812102c1f68d4ca0db14ec623d40502551d162fb87450a550b1e2b585690b121122044c2c7011209da1d5c0c5188e03221a4c3ab0691419600f821ea0a3041c081941886930d24410504f882a0f72167c2cf01f541361c583970edd29e62608a78a08f024c27680b30d95411641e835b27b5410e2c38844a07b17dc2c38623074d39be687818f08f902fe05f81a89c8f1fdc4088e470429388e0378071238935e66bc89f29b47368c711474780e21d1a6c5c0691b15290e00b8a429cbf19dc72f4e198cee39ba6d1c6751c312ba60318ae88e83018c3a043b9802a0ee24b7c06f1b451bc6037896e8da31bc400f86d084cb008c1324c7981da31e281dc02118dd400e33991d89fcb166c0d44c39894230e20edc01f03b53f7600f935a9f5f018c58e4af592ce09043c98d8b07ca2bd27bbc6831ee319dc9804287850e0e927a6c7631c2a387639c8e1d0e653d2e1668c1a832b009c368806903293cd63c188349da312dc2244d8b803e0a443688d8b1da1) (q (ReplayFast.packedGroup 6 0x80c0ff814b00021a745204313805a0c4c3c783ba8f8f19842108c248f1f107420b8306886f08140ff8925177202745594313807a081410093cb2332080c32e864f03fe00b40818ccf0842103c13282a1007a081410083131a4a33dc21b846f08ea001c4248149198e034c46d890100fe24c221bc10304ca08140ff80a308e6001c4248149198e1f1c0698a6312690c4e18982030cba193c0ff802d0206333c210840f04ca0a8401e859b0f1e001c2398475086e34dc694850710a24d4c44886ed0eb2085413e86b71a8510de0518d03086e33e2051c20503fe0804051889f0fe22d6c03c8a348fe302740508aca8f1f1084207802d04ca0a8401e820503fe0804012801702921e3c6948cf919921f1c0698a6311b6240449a807f08de24c23c7c2050f1e34bc6728cb510821fc4480484184061fc44ca803b0072012a3f8c25d1a411f1e10282011472245403c8b5e8f1f08140ff820104f628e454b891516be027c03c893319f90c4e01682651d0e38d470b8d4913162cea01ec02d020609942cd864f03fe080432b8203007a175c2ea831305f60004033806106120534296878f0f8e1a0c94347c7883a105c210840f0d06357a3c7ce691c4a380469984378f1e2cea01ec02d020609940ff82030c8600f47278e01086e00740a6814b0a5a0c2419b805f11fe4d0221bc1ff005a0994321803d1c9e380471281030842103c10182a11a661f1c296843702960c2459d87f7278e10ec22789791cea34ca21bc02d02064664321803d0842103c13282a11c023894699827b0f8e142410282010406000400b8a6d19a233fc21b80d31192234408989128f8f34cc0ff8203029a005c73a403d8c864664016810304ca166c20e820503fe105c3308421081e080c3418e211bf61f1c50382a11a5212843f8846d030a2104296935926a6053c0a684390612005c1098cc9007a00fc46547f1840a080423f80a3013233e23e3c40f083a105c0168265084237ec3218e21020607fc101801d029a052c2968309066e017c6ae4337803a08140ff879f13ee031a0bbc00f1ab504565148941022a28ba016c02d1baa00b40098d60805b05dc0168643066e1cd671086771cb10cde53d801702ee00b410181ff020a05342ae86430c9e080432b833701821cd40ee87c68e6b103c39a8e4f0cea396219bc177005a190c10181ff020a29ec00b814d0aba0cdc44682d10c9e105c330840f0fe205cc1d0899f0b9a167472784c70d5619ec72e499f94f600b4082899f12f11fc66d884fd0fe232a42e88e4f0cfe3992446c02d020a0b4420e81ff081e080c446814c94f700b43218177261123ce10281ff11e6027c53d4a178046077219bc02d020a0b4420e820503fe103c101801d0d7e30520bbc02d020a05dc19b899f885a145a1cfc417081e01bc038839c866f285c0168105040607fc84d8017029a14b41848177089e0cdc2e7839f133e202a17ec43705fa004c3418dd0886f107420b8421081e2c2a19bc02d020a190c0bb8a17002e080c0ff909b0612081402a814d0a5a0b4420e840f0aba0cdc10b8437082e108455380131617357c3418d68954f377433a8de6886f113c327820503fe198421086bf03ba131c21589df1b063364129836b05b6202c9ac8437146f345c0098d20886f39c421b4a17805a05dc321865d0cc211923f8c1ff040201b40d046639ad20bf60098ddc82ef00b408282d1083a08140ff840f040605dc000814d0296015c2ae833705fa286410281ff082e198432b840f00ce1afc02f89af073a479437142fd805a04140bb81ff040600040a5814d061214b432182fd08ce128433187f106d603042cd80cd086211fc0c24663805a190c330810502ee080c0ff8001029a052c18482fd08ce128432b80610dc61424060836b0fe10bf610282030002015c168865d0c9e07fc33082fd0a12285c331806f146d0bf610282030002015c20e84210862091428b84731bba33447358233083a080420b82031ad20bf471e8152942f026c0008417081e1424060839d049e077473a4177805a04140ff820302ee26e684d89b38846247e65c87818026330a211c00d0016355a0c2c4a111164db42364177830a05dc211802d0c860414168865d0c9e10740ff82010cc2195c2078203066e15743d58519029a176c00e8017208a1e0421786ca8f03198421086c9082e195c3ab840f0552193c263865d083a125c6c18781142e257448f4185805a04140ff8203030a15740a68017040208149e58a4113634c5465c46a78016356a0c2c177084600b408282d1083a07fc2078203066e053c0a5909b003a1a9c100820527961974327841d0cc2108420785090b9a10c43b7871108de2e9c4ef8185142e247e210840f0552247c52089b0923f216c25480091a111a9e10082052796193c20b86570842103c060839d074209dc4e082550d4e301a446c14b0aba0cda211c9b300590e7e16b82db06d603042e6839f05e236041ba8d50873f107420b8421081e37dc1ba8da682ef0b44016839f03fe080408281a10b9e067c20881730c86193c3308421081e080c49f8007098e008c00b89df02ee1acc5d3824d0ede15740a78309060237cc70043018cea19fc75041778842103c1548c3f194e39d2087cd3719a63814219865d0c9e107410281ff040219842108e7d196e1194121823111e6) (ReplayFast.packedGroup 6 0x844ea80c484cb08140ff821504f2031406580030932245c28c4077805a32fc10281ff0d7e331c20e840f0406334c03b80c106d60e5c1cd83351996330418682db10260994668863b199a14e46c2426585b620449cc85ab11421f3408f89ce80ef01dc2e98963049733440a4c297014719ec66d40778b36334c10281ff0d7e331c0168cbf0c9e107420b86570842103c2eb863b199a2b2403b836b072e32f46654077805a32fc31d8ccd0a7208140ff86bf198e166c12c827900ee12640638003131200b465f8309061a0bb46654077805a32fc10281ff0402080c49988cd090201dc3f88cb0809719d4731403d845e082a016c02d089e00f44bc8b00807b108c3c0802d089e25e2016c02d0146465400580a2805b028c025802d001a375a016c02d020600f40318b108147012c0a486a7014626c20a4c02d020600f403180071092009466640a3804a00b41328786809700b408181ff0406012c18489b8809700b4132804b1ab6002c0a4404b829200b408181ff0406012c296814d003a284c10181ff005a040c025852d029a052401584330cba198412588370872002c05184651ae608c4479424ba786002c5e88d7280970524125804a82930a8c1368433005a040c132865d03fe198410182f905fa05240a7909b0a5a331c21d88372786085413c8465086d0bf6016810304ca07fc1018313196a331c00e8cd505f90c4e10181ff005a040c00b814d0a5a099401e831711fe349217cc02d0206197432781ff0406159446c8cd2829300b408181ff04060524296814d002e247a0a4c2f9005a099401e85df0c9e08141008657087620c441b87c927860c4c00080170292331c3d782150b3609e49ee82590bb60dac65c93a7279632c2189c02d020600f40038063136200b413288ff19ee003c016826511ee356a17cc02d04ca040c01e85df03fe080c6d482f91412330217ec02d020600f40ff8203003a01a419b830902950a8e1368433005a040c01e85df0cba193c0ff820309fa15940a6801705460be466042a384da0bf41518537001a37c2151c2fd040607fc01681030cba10cc327826d09fa15940a68001199e0c24132803d087620cc41b8855112a4f0c151839727ba25dc13c82151c2d0bf610181ff005a040c32e84330c9e09b427e8565029a005c0008ccf0612099401e8cc719be14dc60e8833106e21549e18969042a14d4671426d805a040c01e85df03fe080c36e832b029e426c176852d072e09b4419885505fa3304467896919c50bf60ff802d193a0bf40068de085fb07fc01682030656053c296803d02060bb41cb826d1066215415182f9807a00b42ef800d1b4d0a8e4b4800d1be909b601681ff0656080c5e9814e84770be410a403d807a0bf20bbc01319d1043e0078d56814710742108023274100f62108661014605dc1368001007a0304207841703fe080408181a1074611ec23e80250c9e13344ef919914da197400b846504ca0a8410186b1085e1d8c28b8ccf0612286411d810f1082394a087c0a302ee09b400b82651082043a136c17702060994051803d03fe080c0a6814b06120a8c03283130c86103c23b852d08420a84136823b143109b632e8661128d08ee210841704da107411d8205073e37e47068cc71b9a382467b825f1da2034c477439f89320e7c25b89b10496084c3fb93c7087a1cd21cfc421083a08ec1028203073e243c1258aff11e200ec4b84643807a0a8c1898477093205dc0ff82030206052c0328309029a14b44118265040a25e402a844f087e190c353d2cf1ac9190e65684391c2e38247098833112a2c6a1cfc8831c610c4e1518471007a0304207841700de0e8c0bb81031046108405182650542193c32b840f0f8e1dcc60342a3917605da125c22d0462378a0bbc03d018207fc1008417081e0e741cf92c8814700f4060820503fe080420b8421081e0074035879f018e12fc1518265259223a201ec20503fe1084207802d04ca00f4051801d00d61e7c47280c6814700f4016810304ca07fc20b840f062632742e785cd07460bb40518177002e05241254177862600b4081803d0b9a05dc0038065269219dc3408ea082ef028c0bb802d062600f432185cd0206173c207841707460bb418488ff0e39028e0bb802d0626099401e85cd0206173c207841707460bb46018421054234946fc8da91c360ddc3a981490d4e331c424820504060194239847500aa33dca1580a28ea708140ff8bbb157a02744944177805a099401e831303fe327408182030a5a053400b824b02ed1c7642d8e208497173c20784170b9a0e8c60185a70ea6193c3b7842105420814100824b19924f2c99c424b8b9e103c20b85cd07460bb418482050402092c68b800f27963392125c5cf081e105c2e683a304f62cec3f987fd0fe2092c3c7871d0012338a38ec20506ee330406989190e3a246a3c7c5cd0d02344a125c27b040a08045df8bbd121a28cc125871900f2344a0bbc205040205dc9e58cf6862700b4189803d0f1e1fc4420485b8d023992420c20303fe040c296814d002e00940a7832b1082337c0048d10908314dc67e800919991fc6102820127951e3e71486771d010c4e01682650406197432781ff02060c4c1848ccf2136053c2b18421081e0a8436e859b0f1e233c66693ad087a12643e3885a8f1f0c4c01681030612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c0ba81f7075202742718b5910da4f540db80d510560d4457b888104360dea466c4db10da4f540db807500f6232e07d88f8919304443ee93d5036e01d407f804f08610446088898f02262db2088c1190222264a200c4011f72471413091d083c707dc26c809f0c3e078a460c3e903e504e631a81ee825f04bc09c408d89e602321b3c59906ce1c4208ec8c1023a26040918974823b047408f8b12918329f44a7812114ed13963778b3881d3139407448bb918222ec95782631fcd23069198fc904c2482a45dc25f04ba402a45cc57b0a36113c01584530dc6022c63748ab823e058244fc5550a3122361de83e70625220e036864288cb149c19a4441888213a42324803900631221a1c41308360d0a435c59509d20cd242dc31128892116188830d1e6d2106868823121b9208e1178ee290370c3418790b88ffb00447f847f389660cd23f8c01322191f2685081f08f87437c1308f928e2b0bdc7cc461b8b7a11ea2f2c5e505e20bdc97945e5a29e0bcc88b453d8a7a0bc46dc453da2320bcc8ab44058d261d7a200c40104c609748ef44019f82097c7dd434b8c22134c2f241ad81fa06b405b80b9150506b654480b516b9060e1588ca4809315c4324865903f614b4024811102262dc45b28b6d16ce2dcc30781790b221df4322886f16ea1f6438a946910720d4c33281b7076201d43e481610a821152024c5710cb201241a5802b03062ea43f9877d01fa03fc03a80db0c36185c54780b71739060e01585710cb207ec30784010306191403a87d901fe1c4c0d688fa880300ac32c877d17122eac5cb81790b2200fc01d8b9f15f624146a984ff218e01846b88109034d0d2e2b881fb0802183c1a586450efa10145c4817902690d2e3ec87150e26058c1a58b64880315c432481fb170e2dc45ca8ba906961df409a816302e605d43e087150802268c39181f1173a026c05b890301d30aec07440498ae207ec3bd83530fe2058c3e187bf114a21bc3078b95175219941d8853d00911fc63bd87030a5a15c4324865900561f2403a80db0306186c30b8a8f0fe62e7405b80fc8f9307ec01580ff0f921fc43f985e90c1e1ff43bd886d27aa206c0888b67007623e240dc1af0236047c0da817303de10023fecb990076241a3f9cb950076240a3f8c7f1172e139447e47f18076138448247c9972600ec48047c793fa346c31283348f3f2cf43c7c1cb27d105de0a681550b2605da0cdcc9d0aba08040cd87ae8f1700945624787861a1e0610a8b2302550946134828504a108e611b82390625182630483cf07b91d4e38e8f191e4e0bd477047359eca19dc79e471d8e3a3d3c17b8ee68e3b0bcc1788ef48e3710b432e844a8e171c2c76a80631d611c2e02f80691d751c1e28a8adb0a311afe72f88ab1cce19d496146a7a41648649d8920e8d3b4ecc108466389d213d467046619256197e2de8334850f0bb41748a3d077a0c4a016c02d050d197601690b28cb700b48214657805a39ba32ac02d1089193e0168a5e8c9b00b481e4643805a392231dc02d14a117c60168a988bbf00b46bc45a9805a2352245c02d0915159601688b88a6b00b44d54481805a328221bc02d1375108e016886a884300b44c3441d805a1c6a20bc02d12951046016870a881f00b43834031805a00c21f0c02d0cbd0e9e016865a872700b41c943a5805a19521cfc02d0c99063e016818e866f00b42f841bb805a06ea19ac02d074d0c4e01683a4860300b422686251a36145452988c0854716442ee895d06460542125c59112b90816016820308f211f4214903d088d080e22c848908f20004224420186560bb20e8c06b03a102360468d2683ff03ec40d908a83a705340bbc35902e105a622e8ac4821f156462540e3888e1134000842b08f103066ec8da280ef15644fe402d805a043c10280e3040626cc00c842b00ad00b6016841d082e103c4d987870006030419a807707c103064d98787000605a417680778182177c1008205021e4f2c03b809b0c9e198410189b3117a131c0318a6d0cae09341cb85db02ee074a0b4c9b30f0e000c1008205021e4f2c03b80c1049607fc0e5816906260c041cf41ff873e0804102810f279601dc04d864f0cc2080c4d988bd098e092c0ff83370026356c6b282a31ac10e7e1008205021e4f2c3314337849607fc6e68dd71baa0a8e250830d156905de1008205021e4f2c20e84170842103c0bb80131bba369c2d78df682ef35a46a885af1b010306087869d00021e1c4d9407780ee28dc087805f0d3a0a5c19b89b280ef043c10082052796193c32b8a3700be29b434e807702ee093406082a30bb505de327820503fe19848b1410f821e00440bb410f883a105c210840f021e50b219bc20503fe005406240e3840a0804071431383fe0804036841123b10bf65a982a085f301ac64542a38c9e07fc1008657018227d40cf426d8b5222ca132c02703b9092e0168d4f0026361a03bc06900ee005410281ff0d7e1e1a03bc42300ed05261cb82ec81470e5c9b4407780ee028c1cb93dd0182173412540a3805a32fc0ff8077040a1afc663864f083a1984207833519960c3413285cd19a2028c666814904b2032c1b58499098a1e2c0168cbf0a5a15049ed8cde814733c40514265805a32fc10281ff0d7e331c665830d00ee03041b582db10164d649a98265199a) (ReplayFast.packedGroup 6 0x2dac5bc872d1a8902663e9874b27aa1efc203886d0a4a0f5430b8a8516b2030c5b540398b2e263c01c8af7005616545ba83530b122dbc1d2857103721f3c3e987d50f361efc4d1815f01ce04845b98b6312da090c5a78b59041a1a4c1ea82af050501461e783cd079228a40fc83c316ca0ea420a84090132263c08f86490ae216542c483a516ea2dbc3bd835300a200ac07f80fd00ea06e43e9874b0fb21efc2928a85016a02dc5ac8b6b0306185c5b9864509a630b45b4405186a61dec09a899d02e605d403a82cf150a03fc05a81ef00a22d6408d8af707aa0ab41a6411f87920f3404c898f009e0f3c51483c30752105419a811f0f6203fc04d802b00a22bdc1a781e102c204420f0cb65145205bc09a81b50af21f3c5b789a109ad05be0ba8179150a18a45b84161879a0f2402783350132263c209816108522da44ae8b750ef6161427e860d079e0f341e48a2903f20f0c5b284150e9e277c38b85c516e62dc426e817918450586027940e823f013c19a83c9079a02644c783cf14520ea403a84ff005601440768af7069e05bc5b6811f00c210a404b411f879a0f241d483cf145205bc5b683c316ca102416781b70f9e1f4ca2889a110ca1efc08f8a850c5e50645b7811b0af2058208fc60d079a0f0c1e48b6507ae077c0f0811f16de18ac22a8b6a89ff026420a80fd009e0cd402f809b00ea18341e483cd131e0f3c51483c316ca0ea404b842916da04442bf81b90f9e1f4c4d0885d09ae2dbc28f84ff0e9e2dc4396862916f22a141ec817503c1135e3068b650c5e188c54281f5056f0f5c0f040998826165c26b404f879e0f341e48a2907862d9420983a9082a1944302874d0c0217ec5b48b7102f215143e987d527aa1efc4d1804f09ae28a45b6898f013203fc07e805f012d026601580510f8a2bda027ca2916d2013c5b28b7102f22db40fc809911f201ec26f82b7131e3e447d58ceb0afe21b42d085a31f3e1e5c7ce42b782e200ac02980eb056e2bda027c11102e22894015804f15ee23e403d84df056e03aa2a2c1b7036a01ec08888f909af013c0b843a58b1e165c0884119879a0f24091811916d60f0c5b283d7079e28a40ba877b03f20ea420a85e10c7e17bc2f985e916da2da45b886250c9a0cd45b785930b1e263c5b3811f06a6077c3ef89a10f7e2084455802b007623e407e80b916b20ac41a84123879a0f0c1e48b6507ae0f3c51481750812192c32c81230be617a45b48b71074a13cc27884e716ce23e45b98b6b0cca027c0f087e112b625ac349869b16f21cb43b8412389a20f341e183c916ca0f3c51481750ef607e4209812309ae268441485810aee16145b38b6f131e13bc0be85a516d1135e268865316ca0f5c0ba877b03f2078426b93d510da16042bb8b6716de0e7c27b8b6b013e23e226bcb6502ea0ea41bdc1b7001e06d2091cb6502ea1dec0fc83a916da15f4436864527aa0dfc0da80d5022104661e683c307922d941eb83cf145205d43bd81f9075210541bd8b6f024604643e793d528a2268443281e10136027c47c80fd005611545b6857d031621b44c784d5009e2d9a22ac3cd07860f245b283d7079e28a40ba864d0cba2dc43168b7903c71ca43af84a30b69048e1e483cd06f62dbc1e78a290bde048c2c38b6c82330f241e6837b16de0f0c5b283d7079e28a40ba877b03f2104c1d481b508aa2db4088857d02fa035408d811903c623e222ac3c9079a0dec5b783c316ca0f5c1e78a2902ea1dec20983a90c9a161c32e8b710c5a2de422a8585131e05f408d87dc88ab0f341e183c916ca1ca41eb83cf145205d41d484150ec220ac3af437b879a0f0c1e48b6507ae0f3c51481750ef607e420984150aee11544d085451052135c269837a8a8b105420983c9079a0f3c51483c316ca05d41eb84550fbe21842bb84090bde17a45b68b71024619242c9858f131e2d9c08f84350a8a1b7436f8b790e5a1dba091c3cd07920f3c51485e916e21784091833488ab15dc3bd81f903c2077c04d809f0236047c47c898f01fa0134015804f15ee2d9c33584d5086a115441d88710bde30ac5b6476183f222fc46293d50fc621d40db81e109b201d404d88ca82470f341e183c916ca0f5c1e78a2902ea188c3138b6f16f21b7c4408761118a1f8c0ef811b0246047c5b18a1f131d22061e683c9082a20ae349869b0d922dca3eec1df0fba4f544d0877b03f206dc41588290b0216145b3898f085205c45b4804f00f623e2415c4d509a62d9c2148b688b4b046c1e683c307922d941eb81df0fba4f541bf89a10cb2134432983cf145207e41d485f3036e01ec47c84f909ee13b45b98b6716d61df4391882916de16042c18b75131e0d9c2ae852a859f05d40bc8a8516e2086e31481f082330ea43ee93d5036e01d43ef883906fe26841e683c90232146c0888413082a086c0b8804f16ce15ec2d286450efa2dcc27c82cf1192181445c45a5879a0f2420a84db09c20dee5b48351985a2dca10dc6590b32165c2c680ff16ea2d9c5b7804d0ef62bdc391835116d6208460c82ad16b103565b283d702ea07dc20983a9082a077c0f0811b013605b4a0d85a502fa19642b8859716ea2dbc5b3877b02462d8c06a88f9009a03ec57b807506a219ac0db87d30e961f64a3484070e461c241568b6b0dba1b7c5ac8bf116f103563bd809b16ca)) (q (ReplayFast.packedGroup 6 0x194c1e783cd079228a41e18b6500a22dd404f87170e5a2de41ec80b916d217cc05b80c396de142429540b989a213cc27784e711f22d9c5b582bb0cca187446140b78aee1df401c84d10ca60f3c1e683c9145207e41e18b6507b2058204fc0390ca61d3a028c0390cb2104c4ae403987920f341e78a29082600e42f78b6d00a2092c5ba4051879a0f0c1e4805116f20f3c51480390bd22dc42f78b6d0c9a17cc5b486410c6e17841d48415081204645428629066a163c2c9898f06a20d4c5b38b6f0dbe2d941ec86650762038444d82bb0562514447c8b5927ae02d434982a7171e07c2028c039079a0f241e78a290bd201265b8872d141d00e61e783cd079228a41e18b6508260ea4204803916ce014404f80c316e602dc5bc8049066a1d3430085fb0ee225745b8869316ea19940a3811f16d501261e683c9016e2de401c8b6701862dcc27083cf14520f0c1d484150812194405c858b0b322dbc4c780dd009102e61e683c901722db42b880b716f200e45b380c316e61384028809f079e28a40fc840916ea199409088750c8a20a445288870fb2219409a8b6f02ba1dc43b786930dba1b04201870882bb0f3c1e683c914520f0c5b287170e5a2dc40bc9092826b0f3c1e683c914520f0c5b283a9081216344c781110e2605743968b7082430f341e4803916ce030c5b98b750cca02e405b8b7900a20f3c51483c30812048434987710ee61cb45b8860f0c2218545b78b6b150a16342a8854d098a13340f78111224e01ac04581a682430f341e4803916ce030c5b98b750cca02e405b8b7900a2027c1e78a2907862d941d48415081204845b7858d131e04440ae872d16e2184409a415d8ede1e0c8a986dd06da0b9c44e911727aa0dd40da4121879a0f24328860f16e20376396874e81730f341e480b716f200e45b380c316e6138402884090cba1644090859316de2dd4396898f0cca1dc43b786930dba0ae40e182b10c2e2d643568b6a816f0f341e480c316e6014401c8b6701720cd405b859116ea19940af40b780a202e419a83cd079200e45b380c316e6138404f83cf14520f0c5b283a9082a102406e8b750cca02da06ec57103f2162c2cc8b6f131e044430c886f0c8a036c3df87d900ea06d40b98175150a07bc08d815d005600ec07f88f88173027c1e683c900722d9c1e78a2907862d941d484150c0a18042fd8b6916da2dc42bd80dc816f0f341e4803916ce1604028809f079e28a41e18b650752105405b83350c0a17ec5b480dd16e102de1e683c902be2db41e18b6507b200e45b3858101862dcc270809f079e28a40fc83a9082a1024328816116de16344c7811102c618743108b6b150a02dc5b186e101c20db415d82b1113a23e45ac93d5017202640da416386a607e443781cf01b61efc15d807502c623e401580fe82c3186436f8875118a1d7438b874e82bf0f341e4803916ce030c5b984e100a2180432e833516de164c30c86df0386263a0a3c693079a0f2401c8b6701862dcc2708051013e0f3c51483c316ca104c1d48415066a18143008b6916da15ec06e8b790d5a2d641d788870e96207c3898457022200ac0b8413596da15c45b28a2916e205e45b38b7309c207e44c7811100921c4c5b787d527aa162c4ad886d16ea25ac1d78615031623e401581ac82430f341e4803916ce030c5b984e100a20f3c51483c307521054204865d16de164c024898e823f2db42bd84e103f205e430888750c8a221c3ec89cb12d61c4c0db8af711f2044403a804d218d037e09b817c816f26140a380b702e623e401d818a81bb136c0fc81790e520d2c30988cd16d6191404d87d906fe0adc0db8a8500f602dc47c40c3882a277a04fc3c9079a10543be80dc80a30f241e683c316ca0f3c514816f0c921834323803916ce07e41d4841500a223e404f8a8507ae030c46380df023e191426a84e116d62dcc0c7862516f22dc436487290809047e1e483cd07862d941e78a2902de19243238b670eee2de40c786270c5a2dac0d18b6f086a111c6d940df8c9218341e683c307922d9420985810aea2dd45b787110c4618b436e8b7116f21ca43ae40c3875210543ec837f036e0adc03a809b01f5027e0b781f90c6a18cc3178b7916d62dbc3bb87230fb20dea028c3c9079a0f0c5b283cf145205bc01c8b6707520dec2718b65145205bc324860d0c8e07e43e787d90186514443280df150a027c5b5818f0c562de45b787770aea1912027c02b007605c44c7403987520f241e683c316ca0f3c514804f00a223e401c833502de0dec5b28a29066a05bc30687cf28a2268443280c301be2a141eb809f03be2dac1cf818f0c4a2dbc5bc8b710e521d7429d85b281bf183431486350c662dc45bc8b6b07b2078a061c7cf10ca2684a2887d916ca28a40b7860d03f2135c5b782b7150a18a431a863316e22de45b5877707b21ca43ae84d90b6614bc322403987920f3402888f9079e28a41e18b650752105420486490ae216542c48597074a2dd45b7898f06a6030c04d803902c61f044d180e901bb277c5b940c3813206d43e987bf02be149408d81f3150902660b982ce80730f241e68597131e16545ba83530ef616245b783cf14520e942b8864903f20f0c5b2841307521054204809b007201ec06e80df16d202640da871302e605d45b88a8503de046c0d786170c32) (q (ReplayFast.packedGroup 6 0xc61aa87b512c22fdc01841ad85ba30220d1c76319c22e9c3618c2c83370ccc1ed8c6702a9062e03885a88307068446081a682f31acc03f86ae82eb0c3c3bf4145828a06a20b7c0250891058e61a8e271c55058603785d31715057e2e9896f0ec636720aec70504662c5a09cc55b0271056e1808518828f0a4c79a8826827314640128300826f173428b41358c4a000c3ed843109d2131c096c5150b6e0e7a091c83d0b224112090c7af0cb641d208fc92f0a8220cc44a8bf48233126404340eb8206066c64d8c9c81d3041c1758d010061039e03682fb0c9e22d2072c2c118d503861fb8138808b13dc02280fc81bf0e3c39c83f105d903762048415054d036e00d845d0891035616080fa8187189426540b987420c141f38254816f206c42d90a6816b1d441e68bcc80ff0fd43b7407d80fa044403f8079123901f608a88d300fa28fa056c40d0edd01462948511086210fc83a86530ca2191c28b800500060414045847b0ada276c26380511152027e04f90ad225a435c8888bfb224d027e0098099a45a01ee33a923280a32cac14e86f51069013e25b82030a52149c10283350002154c76d404d8b120cd2024c3e5082d00ee31385d480730f341e483c3079e104c1d48b65145207e401c84d10cb201445b685ef017200ec47c84f909ee13b45b98b6716d61df4024811102da05c4061802b009a21c457b883b0cd2115a024c3cd079200e401d88f900a22db427984f916e61df427684090752104c1e18b65079e28a405c85ef0c96134432981f90092191443787d910ba06d4389851f02e605d404c8b7109fa2a1405684790bad01261e683c9007200ec47c84ed16d613dc5b384f916e60f3c514805116da17bc32584d103f20f0c5b284130752102430e86170c22187c5bc8b6f16e22a1439684e50f061dc43b78b7516c61a4c36e83470cca0f4c1d893d3113a0ac49ea8b59036a02d404c403b80a200e41e483cd079e28a41e18b6508260ea420480b7007618f40248b6709de13a427a8b6916d62dcc03d85230c3a185c30882bb0faa2de45b78b7113461cb427280e70f062dd404d8b63068e02641e981ea809310241d48413079e0f241e683c316ca00e402880b7007628a45b685ef009e02640da87d30faa51a4423804916e6027c5b584e716d201ec3438486813f00e432583c9079a104c204861d0c2e184430f8b7916de2dc4542872d09ca26143b78b7516c61b741a383b080930ea41e783cd079201441e18039016e10245b28413007613ac5b5861d0c2201245bc404f88120ea420983cf07920f341e18b650072014405b803b0c7a192c2688653145207e404d804f16d6187430b861116f22dbc5b8872d09ca1e0c3b88b7516c61a4c1a383d3013e2dcc27886a916d20be45ac807b0bb60abc0b981ea813f0aec33293d2809f139c2758b6916e601ec17f8522807728a405c8b6d0bde196404f8171131e013c3be8cbb16e600ec27a8b66809f196426881f901b6191403d87d916d206d4277809916ce026c0278c74813f28a45b685ef09a207e401580d516e61df4438864513461f64074809f036902de51480b716e6035627a84f1086102de08884130cb205c4015816d08120ea45b280b916da17bc26881f90efa02dc03d8b6909de139c5b38b6b018620a443889a110760354542813716de10d422940c38c2e187c5b78137150902de15d877d16da17bc32584d10ca607e405b80eb0c8a1ea49ea81b702e605d40bc8099150a2dc409b812d16de0ed430b84b116d502e65b685ef0cb218e42bd857d0afe15cc5b38b75131e2dbc27784e909ea13945b48b6b16e62de41ec869b017215140ba80df150902e63e794510a664f5a028c039079a0f240288b7309ea2d9c05c85810b062dd42ee898e81730f3c1e683c9145200e40288b7309e22da42f984f911f201ec2758b6b09ea2d9c32c84d10ca60f0c5b284130752102402780b7109620fc22986f3086a030c5b840b78fb20b4c0db80e5013f026c04c40518072196426883cf079a0f2451481f908261df404f8b710bd2014427984ef09ce23e45b38b6b0c2202dc5b78575086a21bc41c804f08a502de1e683c9013e2dc401c805109ce2dac30884ef16ce13cc47c83c316ca0f3c51481790bd21df432c864b09a2194c0fc8409016e2dd42c0866510ea20a4443886512d61a4c34d8b790ee21c5c05c40b7879a0f0c1e48b65079e28a404f8b71016e1c4c01c805109ce2dac30884f311f217a43be865909a2194c0fc841307521c44272852b0dba2de4285855d07b21a6c864909d075a056c4c740b7879a0f2404f8b71007201442738b6b0c2213bc5b383cf145217a43be865909a207e41e18b6508261f3c9ea945110da16045ba871109ca1b741a28b7880a30f341e183c916ca0f3c514809f16e205e42f4803909a20ea42048b6900a2183c308861516de2dac54284ed09d223e45b3807b057606dc1b987d50136268c3de80eb0076263a028c3cd07922da41e18b65079e28a404f8b7102f217a43be803909a207e41d4805116ea048c54280b711f201ec06e81b728f22dba05bc3c9079a0f0c5b283cf145200e426886590efa027c5b881790bd2194c0fc84f709da2d9c5b5858108d220a443280b70b6103763be81f900f606dc1b993d5013621b46858585131d02e62d980b789fa14aa04fc0390cb2) (ReplayFast.packedGroup 6 0xf2c3158afc820319ec7bd40ab86f2000c88380ab0892117431f40ab932e19148aa8003015604240cd800d1de2321c31584cb020211a2055c2d1132e00142078279051e1264322915500061a1c055810d033619ec89b84b50c7e15fe22e8c870a5f1a141e540aba07e432c16883030a7a453427e81051ba650640e5800d155602ac778879d08ba18743348aa289bf163445e43798026191404583790ce244aa1bcc6710c8a0de40099109132e0f2c22e83cf801a3bca1e5c003000a10c42248bad192e142c295895919290de600986450116000c2158671221244ac4cb8449175a139c31584cb091e14ba0fdc40b048907061e7909082272f9c522811313790226304837917ce2fcc5ee89bd0bda1de434881fb0afe2dcc1e5808907ba07046b1892100ea01445f684df0d362f8a1bcc77d0d7a1aec2f5868b06f22f644da83cb011217b40fd857f07ba07046b1891d00ea14440288bdb0c1a2f5c451861113522a922f5c77d0c122fa45ef89bf0d1e17ac0fd857f16ee0f2c1ee81c11ac601d40288bef17ca1a6e3088dfd0de51a1e4568c5f08911a162a7866b891a0cd2332c63d0cee004c32286618cfa455232ec0132251196e045913922560c748204645802619121b2c9f106ca2be2322c5770116191489486498cee43fa322c57727c6001400185350aee19066f591368c7f0034778463d802618e4879808b21d6001400185350cea43b231cc01321e619c487a46378ab2321a31ac30f0c2518be33a91d08a4314749ed89f10a5a1c0c2908b508c53158c45393db107a0c8c3c446218f66312230fc53b062204aa16bc80b05ad187640587e9000a0b6467d820a8c33072c70546178006001425f80cf01c21ada30ac30f045e184e9c08b3487d3000c00280ed07560fa4062460f97fe1dc2080c96f0ba60e6c1d987390d0a040221bc0030892000c002844d08fa10dc23c460d800600142268e1f018d18164e087fb101e1e4a2f9c41b082609dc05c82568be316dc19a45ef86520fbe1d682ec827b0fbc09e41018202383a2f4c62b129116962fb8c970b49066e0ce8b42822b008c0cd40bd8ba202f2088c1110229178628e81e28bb70ca483745d5804229ca2dac001208d16ce08d8a008b6301a457a45658e82159222bc4b708ad169601387c68b47172433041e1803e0782128c06304a11686083895682d3006c0b4404b88ce012a2ccc285210d165e2618b4a8b0b041409c42018206080222fc01b08bd061e368818685930b2436645838dfa18b437c41318036112c003805702624562162c271058a2f822bec01b03b915e6637800700ae0194639443b879a193201fd359007e10ea1a3c003000a0d1c62e457780060014024c827052627141118da50092096201fd353289604a401f82128aeb0a9416086e50551149618185248ae718ac31686b68ae312a425093268903120402b45678c5618b4357454589d61ada178c2f505e114ce009903287b34de417983d91011120619a858d01f603e416584808a5f00447d24525847e0da20ebc4ff25b6075c90e42f185e2499a291c4bf0de1120e794800b21c90f5e24183d70e2a3f1a12ec7c304ba097c7d1451f9ac6104c61544ff89fe0bc4179912c89ff38e486b44f9802643f227bc813122113961d38518839f0f9c0e7839c87eb0fd41f3873289c718b472043f78e6e189c399422d87ee08b442044e18bf2188c19a44dd8c4a16f4256833489b7156422344d986fe135e2e3833489ab1d8c8b044d38c4615b432885da89a3028c32788de81d301b41ca893b01d2095a197c0251a350c861978321062512c6140879e890f173423b448385a20f5c17a82f31f2511a6338867922b5115e03885590bbe2ac422a85b71c7d11562ac84b5095a0cd443585910896000c0db445380d6008429a443586be30aa064c29700d2095404680c88807192c20143ab802a017c07683aa87e70e5c9ee800505d5031e0638a5b019102f6036839b12c6001c0d480bd07e625f2116c22d046643c220fc14f02a204040f8440788ee11e403785d8880b00447c8440389762e9a1fbceef10463b821ecc8790dad0f5e7ea873f20010f567f4901704be3f2a1a4c77707b2107c1a443d3820a008c19383b187620ba21e6c64b0cb2159a1e1c48906690aee01282ba876b269c1d8c3ad26d1080e2568202875f1bf437c83eb1ca10eb6877822707a222321d4c06b0b510e961a28f1686ff146428b837b8aa60dce294833486db007c3c24353885a111a1a8c51d05ee1e321a7c0931ab202521a6c0050a2a154c28b800114a608142db834b88b20cd21a3c4e909ee031a1a2c0131dc90c06225887d089107f624c80a683ef07f40fb80a727da10f217fc01d26b50b7626087f285a714ec7448b46859f17fc19a42bf8a6e2b5c21e8b190da6315a15dc5631db50ae60e582b7963604ac3dd889885631dac1978af8855f1cd434186751e810ab678e867b1e490a6600f829885130a6c41a83f1044d0a0e18783fc84971964a2e4243862241b210fc06b09050816000843108e211220fcc55902b507ce03285f083df0afc20d840d084107ae03285a883c70bd471b8c3283c30a2410f41dfa192164c50f90cc839f102420a82a083870e5c018c2eb00620bb20dcc92f0e4231220dbc5170a2a16dc2a48334836b072c29c8d14835f06a40d083c11705)))) (q (q (ReplayFast.packedGroup 6 0x41472a84190f421fe411786b90022039458340b5811201f40018687007202d494092ed25d208bc35c80111ff24454072c00505ee0c0c586823f08ba03b409840b58112029601c8013001a00447738f9908ba321c2a38a86811300e404480a5002640d2052c10b05c1022603e80030d0e00140448113016a02940858162814b00e400181110212041453081ed014a4bcc36392f10bca464c07292f4814b044453081050212029409741ed914607b4319844c825f00e433892f8822701f404480030d0e00e40558111021204145308def0226029439d41138072004c88b40a58072029494190e923b609248be40a5807200141178281163e1fdc3f787a310e6004c85590c12232072c35c8b5515020294227823f01a204c2088c0390ce24ba2055c00527ba31dc1cb82bd1a9a0aa2044cc010072042c009911a80fb0014534840f050a0a3c044820700fa02ac0b140e583961cf455740ab800a29a42078285051e022410380b5000601f40cd899720a2040c055824701ca10dc25a863b0c1e04440898013216e45548af915d03961cf42d6800d15da3bcc237845d0795044e00984688223119c0018687022204bc0898671207d04be338909882270bdc28e8be70d2a2faa088c65b0956427c088909681cb05cc1f1801301c9044639e85ad06a10396072867b207244fc89d90af039616b4576873d226d039689c90b722aa457c820915d0b561cf40e58aec81230d8c6214089932e000c0728089175a17ac224408981ca000c03e819b132e00142078285015605cc086808901fa0a3c01c842b022608a410b8245144a0244131867b12fd02462098173021a00e400180050122024c1a7825b068607041ee87370c8e107c296812f049a141c42787e70222082a126d2ef0cf24baa097c12f25de16bc96f412f8b5616b497241138856000c03e819b132e00142078285015605cc086808901fa0a3c112831f0626044c13581c48227265c001807d033602ac0b9810d044a0014097842d011229a43438039186e044a072c00300fa066c4cb8005081e0a140558173021a022407e8a690d0e00e421b84b50c760394215845b08f60d3c26e830b0be609140b881138226445c0078ffa82270934131811302a719c488c411382a6044c1198c4e84c7446c0078ffe849b14f433892fd05ee446a072c437096a14bc5d640898006117464384490c5615fc2f6407d815605cc002840f051e0a144cb810b020a01f41018437096a115c173808908ba321c1e585470cd502264cb8003000a03f450683130be6123c280407d821602ac002840f051e29a44cb80030d0e00e41bc844d08922d0c03b85530a1e142c2a3842b08ba03943b9833500fa02d430580890223003438e408980060de4224845d021605cc3438c4d020a000c224845d089a143c68c842b0a16042c044867925f501f60828d19021605cc01c80050e621ce4304824d0d96044488b85e500fa3fea088c111001a3b9a088c1110c1a098c1c38ffe8c1b14f403e8ffc870f1ae4131811305ee40021bcc0030bd62eb468d842d01861442173c005086e115c2e6882d17e212341c342498d72072c17b8aaa840f31dc1cb82e706360ca460483130e9a27b2055c013040e00e40559118840f00e40838013219602ae3388c8e807300e410680aa82031c1429d831113322d3201cc08b0072092408080130c91040610380ab045e0404179861d26a6217c00283788493081c055822f02020bcc01c8003000a092429a80131b8e18749a98b1f04f20de612c825506d6096c16c937b007909261bc82490072004c338913886f319d401c4249815604041038bfb049209ce00990ae849302ac0808207045e184c18783090006092412bc013227909262b18e151c5a38bc38085dd0ed6107a107c4950861081e05580130202095c13988090fce202c9a9944b061a046c01c82070cee05cc00283790ce2003400886110c7a1834882852d0252055c124820f11ae242a31ec08b255a42149888f572012199c14b83e88c230c3408d82d10116072c095852d013e18366438eee86f3040412b827310164d4c045860d0a5a0de46e191270006001429a8c8714991836080825704e6202ca25830d040e04ac0e583798116257c89342578072000c002801306f2095c0068eef08ba11243158675226a080c31d860d0862153c246846f0ca918361bc845d040618ec218848f00223ed21bcc08b224d095e64389e0840f081c0098d30840f022c4f7810104e6202ca25830d0236000c1038157025214b42258c8708b605aa103c0390202004c13988090fce202c9a9830d05e6081c105824984521a341164207800a096c12f8207220a2e34107413f8f1e370a080c0390026022c8968003000a19d46958535227500e630683790c2202ac179800517f6004c01c803d04b6040416c880b26a62c7c13c824904aa441a080cd3d000a0dac1b88257220d00e60458bfb05e6004c8948d3d000a1fa43f687eb26a64e649bb887b26f20dac1b88375220e456c12c8279056a18f428d80390b36141c2968c871de100e6002825704b6096404591290e6e070401c89d31ada11ec2188093226e1174072813f020118f636d850486f302ac1bc8611802645321bcc3790c1b004c8ab437997f635da055c08b0c7a19941bc865d002602aa2f5c43f0bd517b622e8c870bd7) (q (ReplayFast.packedGroup 6 0x494070c0ab013e01f401c808b01c23a7c91b923122da0414081922f243a13fc3ba923b0cee482c2bb91f90bc248e42908141066215940ac40e180fa00e400180050a6a038433a923e81c300140018535013e01f401c80e10cea3ab2070c07d0cea038400280030a6a02ac04f807d007245bc92291fb020a48f433985e12492491c07685632089038600280030a6a02ac04f80390aee0e1c8b787a7248a483408286ff05ea293c91e83431012147459040ab80fa00e40458003000a435c15e90e10a6a501a04fc0e1013e01f401c8003000a19d4055853501ca042c90f40ab80fa19d4338867701c2027c01c8005178a48949219215063a4f74055828520fa29a410340e580fa19d4339867701c2027c08d80390006001429a921f241a492408380e483fb002c78c411388b6151c22540e58226130407241bf80163c720acc00f1f91038604f80390116435c91b921d021648bc28e81072392046c03e86770ce219cc33a920b246a48ec9168a470aee0e5c82d91f903960b4c91c800f0ec636dc7e487330b7a2aa43ab409f80fa00e404580e1246e48c404f922f02b247e418690d7057a0bd42f0851d0d3248d491c82950ce614b4381883d2475056604580e10072056403e409f8072022c070807d013e47e40acc1590aee19dc905415981c20496045803913d201f204fc0390116038486b8109246e48c4168811b00fa027c1868ab710161e74a25935317a2084c10a8f1b045209e44f4808b0072038418691c90236000c002861720b6072c13381252416055c6f9805500b60b2406881fd0d650386168811b000600140ac8c0b06f20db44a184c30b2e2e9c215845d08b610b4316833506a20424287855901c205ac19d870d019e0d1c292829f051a01fc189874d037e182a1bcc07d0cea0de21dcc00b1e550de6001811b06a204240f68a6109fa00140ac853500fa00e49228de520ba436417a81cb06f215dc235437985a2046c8fd830d153e002c19d86371e390d46002800302b214d401c835106f20e1c8fd924521b20c3434c800b0a5a321c78e43878cea01f21bcc07d0072381a1a8c07d0cea00e40ac8577000a000c29a846b00f90d0e92382f78d06486216fc30d062248120acc07d0ce200e4933925905ee056493483110686493c16f82b98a760ae21a1c03924b2499c382807d0006438417a8ab710162024448887916361b64618852d0a361cf42258d1b0a2249ac22d83a682b300e493380030d0e046c03e80ed0686493c530855921c2112c68d8c8705ea10ac2168f2502d614440ac83a7141e26d44de868b137d0d0e70182f78072499c92c800300fa43848e98109249e14744d2926901da19dc33a8bc5242a490c0f98dba85bf01f401c9063063a390a15ec67100fb00e486f8039011648cc03e9061063a490433d925f0016165c22e8f2280fb00e4045923324c2495c001809b00fa484c15e917319e60414081819b2446002c791845d016a229c2bb92630bc247fa15ec2df02e6026c01c808b24664984001811b039607b417b924d0216298491182f5057a112c643845b1e4605ac0ac8954857b29840858039011648cc93092571c76151c931870d05790bde08d82df02e600e403e92130136022c9198003000a13f40cd810d00163c8c22e8c87016a1124315853524820394173c67f24c90b7e01c82df05c3002c79142df8072022c919800323a204240cd810724462004741807d2426026c9308c87016a14b42bb8dcb0d3101f601c808b2466000c002867d24be14d434192408073022c03e80390cb90b5639e8a92857b1c1455640398cee00e2131c48f05f100e603e808b0026098c01c82df00223e6a01cc07d0072022c0098eab1582098c894912721fe001433886730cea44ac89891230aee4f748758279045e084400887f71f361e8c30c808684c701f40458039049b004c888424989760cd203ec013049201f40018005049a098c88485351bd5098e3388248849b19dc124c07d0026441c1248683226d092600180050a6a19820b1c0131dcd054e33f867525f5022664b843080fb0224002800300fa14d401c813380261f5c88c412f801a004475e411398161134224845b1a690226002800300fa14d46058103020e042c04493dd072e0b0c7a68a7901ca0b1c226408981120014001807d0a6a0446009800d1cb503969ee83970d5a3872044c00300fa001429a80390112004c16a867502650226001800500fa14d42bb801301ca0224876867521e5039689a867522990226009800308ba112424c8c870a5a001403e85350baa00e404480e52275022608386750112432a072c0110026000c22e84490982321c29680050a6a302c01c8e451f3a44dc4a8913d01da0cd424a84310bee180452480a88113001433a88a10cfe40fc45b885122b6072c3ce897327b901f6001807d011213f408881030336004c006801102260c7409780e51f3a04c633d8fa4825f3bcc33d8eea822702ac05a84691de502d6001800508ba321c224862b099618ec218848f03fe02d2088c0130072054c88d40b582620c62052c01321d9022604480a5021602d2076c45b1745039622e8c87150e16341dc40b5800a004c00680111f3e3bb422e80ed026231e2052c089007202d449c92eb0236029205ac089007202d49738105014902d6044807d00061a1c01c80b50236) (ReplayFast.packedGroup 6 0x21c13080cb15421934102845d02f23aec0058f96858f05bc02784fd01c612dc03889c11542032a0b7c4b700de05bc23e42a1896e021c15042bb8a0e4ea473c4261896e11f40008edb0892098423b40cb896e3b6c00084790142123406542a1896e036c12f8179801e00440048ee082df172c2df8479019712dc1018411066a111c2a680ca81f30bb41de82e88197038c25b80cb09e20572065c0e3096e1acc35785ef00fd01e63b782a10d6d013e03c804f01c612dc065864b02de112426d800101f211e20b7c64b01c612dc27784f508f21acc35793cf0ab201fa065c0cb0c12145a069c5c30be1032e30485c30b6e05e203cc4b7019611dc071847900023b6c31184070ca601e415d84b708ee11e40008edb0c4611240718ba700fe1dbc359840d0d9901e625b807901b63bfc0069170819712dc0658edb088e0004277847d0822189c5d340cb80f2038c25b845302de46ec82591b7010e09848da8fb3103a11248c08001003611f40658eff047e46e450780d304621cf447a416f896e09840b74179866a151c28a4079896e01e41018179000211f423c85c30b6e104419a8547088d05e6027834d0a6905760ae8ba681f313c40bc4079896e01e407c847d0002112476d8261882218b420140f980f2038c25b85f901f2172c1018411066a2e9c223854d02bb01fc3b786b3081a30b207cc0790bf2038c2ec80a18c4e100a03cc15d096e11dc071847900023b6c31184070bf617dc2fe865302360b1c03784531476019458280db174e03e4377827100f23dd476b8f0f1d863cfc7b981cb04c20b5203cc07900123e2a03cc27100f2072c8f88fbf23da1004069873d121101e621580a111ce2b3450a8ad515a601e4367902288572a2c5488a9311c21b3c069902281431a3c3488adf11da2bc405082c31535057625b80872042036c0048f6e81c712dc215800108fa172423c80e30a5a185a071c4b70856000423c81a30c16006c071800b001e123c76640e381c612dc2158001004a18242d4801b02ba3bfc04380091f65057607186dd0c1612dc215800108fa172401286090b5211e42b4859b004e141c4288891174e1d642ce815d0026459a0aec6ed06120c3c176801322d5038e30586dd096e10ac0128609000216a423c847d0b9215a42cd8027174e1d642ce80e30a0e214444886ed06120c4418a82ed002647da071c42b004e006c25b800108fa009430485a908f217242b48ba708a616f430587590dba167411f8087066a038c2c5861903861ed419d82790b124a6c8fe92951e624a04188815c8b130c542c48b3c8c33009c30c920f258a4b1c4a892768c33006c30c83150dda225c44c87b9278639e459f8ed68c33009c0078fde81c712dc071460b896e10ac000847d0b9211e430586178822111a305c4b70856000423e85bd0b92009430485a908f215a419a801b004e14b42a68ba70eb2021c116860d0c1e182c308cef7001a4392307cf8f00224292306d0d100223e52305c31526ce162661486ec8ad3196427884ef19c215a4223442b896e112476d8589040610ac5d384770ece197a304c005000614d2302c2310cd917be25b85670c4e3b6c000847c899f09ec15a41e9800a00042f740cf80d60be40e884bf0bf2133c06781e90bb117d61878e468bdb072c13d87808bd7042c1d443f1871e4da460183f11809179629b888a8b1f19c433a9018898b012c73186731c9904b601c85e5098a163c09685168bcb00e4501458f92b2163c19a428587020a122f0c0391762413417645a58d621acc146c6310edd0a161e28252844700e459340af89e600641a38325015e088c14a825f0ce60c941438039050a3fcc58a83c905190a1e01c8381050d0a36192838507ee1ccc1468dbc850b00e47e28fd90702094c19b8b1484bf19dc279421784be082a057c38700320d1c18d8217007202bc58e40d5850a0e0418940af80aa287c5998659015e03522bfc0270b4914f601c82eb05da35ec1aa8409060d11962e185b708ca169a297c00d1d7d1486119866e8a1f004c7cd450b80e20482280c2370e6113fe1b0830689e720347e844c980722c72260c001058112ae0e5888e88af106c538444f8cfa3fb2160c03903f10156000805b00aa02bc16087b0886f042c2048415070a049211bc10b223a0f2458a41e1846e078220fc783083d10d61498039065229ac41382e905da0d74000838b0841107e5db844c88331284264440f8a6e361209fc281027d0fbe01c800687a3072c29c812a8797068c582439da44603a48e8438780460c9c1a340e9807201b455d80e886f30eec1958d7e86a3124c218434780720d0e1f782e8863b164c21a8c2b143e102c20982e90739033e00e80ce8593019c06742bd8d660dba14fc35706ba269a065c4f301f1023603881d105f212fc3338297101e095404680ca852b08e463f428d80720ca4826828784a60cdc17542679392277a103cba50cb241120acc329004e43bc01c828707a20ba20a0cb1505d20c6c189412585da1cdc17583c906aa0c4a01dc5f5033e06a42fe803a81db003c86840e582b2435a070cfd7001e439205ad0d10157003c7e1409f8c0a1e4c24c836b037101f60048fce807301f4055867101c2027c01c924f020a45d2055c0e501c202ac03e8039000613f40cd86770ce219d490a9243063a002c05a8f2481cb))) (q (ReplayFast.packedGroup 6 0x44009809500e21b1c7cd84fd041a123c0ea861b0b36172426e803908624e8c28d843b00ba048c0eb912d225e2e04893405d891e075403885c90c36137401c93a30862146c2cd808702e6133427681c5279609a40d5851f00ba08f420582a904b20dac282889302fd02de2b28bf727b502560068013002202547cd86bd1dd1025600680131dd2177c009850f00ca13f41068173058a123c04381d50c36172426e803908621a7c9d1843b0d9a0254117804301e61334091830303ae444405b833b16050b162ef80130a1e019427e81731092123c043839f03aa186c2e484dd0862146c04a80f3099a048c81b857f225e0b4c8564095891e10c403293cb012a147c162805c8d9b4ab433b930e8d9302cc1a746c78072070a287c0110a1d1ad601c8c6e857b24ac3a084bf03a2199c14b89df057a1ad235ec03926c103fe96e80ff1841144625a85c913810fae3b9840907d630ba167c2cf0ada144235dc01b0d3d15f601c857c8bbf177c35d86c7261600e433e86bc8d8f1b1c032822319011b1e0088aea8d8700447f546bb807227cc2a78039031607ac33e86ba8d83005c34f46bb80223f9a2efc6bb009e30043aa804f0b9a161401c85df03d6062c9f2852d0d8200447c646c18d8200447f746c1802240b425b8fb68d771aec60746bda55601c40e192d5001a001c7aa8017261a2fec8ce46bb807207ac50286b380721aa609b89f30b0e173434dc42f0a52092234cc06917351a5600d82348d23100462881e285ff041417f42a1820a0a82347c06926c90ff629b83fc8d17018c9d145a580720ca432582e905da0ebc00083610716108606a842114d5051e0138147190d063e1b78ad1075d01de01389970226032c2ac80770aee346c1ac8c95031d0906120896700d20d5c2d2468796a60c043158659099516c61228220880b004c202428d80460a4c63e8743139216641468cd88b4b423419c4287904e0c9400c828689d727242d2432d81220912133c76305261aac6c884eb04cd0c7e12085b112ce0a44034831f065a10821d8c0270b6d016e013810b076217b4089845d2792287c5a9805700b60b2c05882c30a85045619981148d0b10341f3824514d519be19481488cdb009c4ee882705263d2c20f86b0866f0cdc12941ad89da132a051c23711be06b4051464d8c9a0522108d35326b21d8c1098211061209e49ed8d930d6d19ae01c86698ab24f9428a85270cd231c22dbc5590226346c1d385b68cd3189c1ac43af875e0bb2332c0630e822aa455d83128cbf08dc511465d8026430a32dc6750caf0044279462f8c5e18ec33a8013219518be317863a8ca700247dc464f81f20e8c20583068c9b0e5c32782ea8ac70e5c1f88d7a8a3b004c8674155807205220a8c51d05ea3a120a5c14b1742054208acc6d004e1bfc395856302aa001c05d86330229192e19483428c93289c60e46458a6e11445138b2c8c7f2c8c9b3463da70e2f421b7c7af0b4e4da4380862706de1d8c63842878526277414382948273042c09c463ba396004c86244738b9216f426e8431007211cc00344dd88c613721afc00f2179078685e800f1f71015600f935b03c208e458e831320ca0d7c02a4497892e149c32b8c06859f139c16746239f263e847cc8f9517f63e9a2b7c56f00ad18760089016809b188c02646199d364ad230bc013221d182e00990be8c130c3425645e38c621db2256d3b304250b1e31582c7098d05363e4814c856b11449de82b4875b440c009920e86b70ca401183fb075a22c21acc6f706b61c020e9c55b020a00940e9416b82e205ac1ac85e281b7036c22e801b190e00e425687ad0af105562b181548c0b105415441b7836e170c28b45f980ca0d3a23bc3eb0ee1092623b84af049117c603280d90be216241a784ed08f117c629385290caa1eba096c43109d204b2230c03926b5101e23084068bdf00e40ad45ed8216038a056c4c30b2e008405686b28bc704149df40d38a52034c19a847b0856001428c45bf8a4e25322cec47908f612bc069408988b6006c04444ef8a520dec27284d90e0e111a230c52708b610c2203c20308c2034c25a840683a7074c0aa44d782121674277842908b6135c28945b780724f92288c3a70a2116762fc85ff0a25162629380d28aff42b40e590c288ab11545584569852608820d7c48f00de04240d743738b0e0dca2abc42104aa276420682768a9f151c2a983c308c2154c2a383c3095a10fc1bd843088c3080c0698476883b019401c8007088a021a1cfc607091e021c0ea839f087610c220bc0390d3d00c6018829f07020e2c20b841c81df005423080ef00ad153627680da859b117429a803908621b5437142c38a8e156c2a9845d041e0cd407991591179083e294820e810b277c16182cd010913d643f860489670fc417e8d7b004e302a17ec4b30e5e0e5c35786b709ea1b0c2cb82fc8a6b116400d843109ce2d0a278cc0709c62df226ec461066903fe8c7907f03964782063c0c701fe316c2068c44896f0c542f643c3891a0f0a229cb0509ba14c20b6ca1f219a05b2215c6230c5611da203c0510669100652c8ab6869b178c43342d590263122163c54f06690a8619a83a70aae14620b7c51d05ea1e32071c5150afe1462065d3e50ab215fc28a40ad89ea306c0568ba6809f0a8402784fd01c612dc0b782c70406) (q (ReplayFast.packedGroup 6 0x36f217cc30d0a7224ca086c06f0ba61bc4083810d05f10dce1f58c0686cb02dc20242f9820e0e6417c86310e710be617d839914ba06a20a1c0111fe904362e982fb0732001c0a181a8816f13f405b85050219032625f80c905f1043627e80b702e600b40f882d106ca05e40868c6e86cb0d9427e80b700d6007484a4365805a13f405b82438eaa039205bc1f1005a08341218433016e123c04381d50932166c9d888b3275e14b41b2906120ce02cc33b905686cb00b40b9825f048e0dc413d8d75061233b40438499063a30f492d82b51e51097e247808704be45dc18e848284bf12640328433041a022c0599211095a484c15a867104f248546c8892b157e277a05bc02d06d207c401680b706e239ec6ba830906e6000407083650afe002412f4365805a0d9433e857486cb1d8c1b28456816f00b405b8373848607c4016837309c705e42718dbe8a231244271899a892319c48b940b780e222ba059c0b70165115e3b189f115f2177422b443b80ca4f6c4f8858b0b4607542488654883b3c8c3609172856701c428f85f4848707c40168173056607cc91982430cee0f0a121c2b3091e0754016817303e6021c24c8511246a24ac82d859b14221d044ef841d061a072c12188571b2a48e220ec48f00ca45b418e8d630d9507ce2478065083a080c0f98c87082a03f450e41f380ca07cc01c8b2708751446338923288b719c490942b3805a0834288859108b60aca2c8c02d0cee164492f4511805a083422d867d115d116e03880e5040607fc0b2817902cf116c00d816682cb14440b24591809e48ca2c1d05b009e418a1fccfc9009e3f4a159d20b009e48520f8c17301a213dc0168dad02e6034427b81f101a20fe401c82b28aeb3f4c00790e082f305e475c800b1f250ace0359365005a31bc33e81791f9e3ae47e98fad056608447eb451fa7324f1c29b88ea87f303440f8802d0116070c1fc43bb87763f121fccfc518de0eee0048f1683e3034401681f10eaa48720f8c0d1005a07c43aa8263246a1b1c1bcc67d241507c63aa81f081a300b41dd83f901a2416482f848f010e075424c86c70b36415c9d8867d1166419c8318379209103461fc83bb005a0344910848f010e075424c92230b364ec433893af2452489429681230b4620f4267c595086103461fc83bb005a034436384b7a49a19dc90740d181161b1c0b9802d0a3e15d42198065041a19f434f84cf005212dc2478087073e075430d8499069e06742e484dd01a213342188807024645da25bc537096e33b2267c27b005a1b04267808709320ad479283791e51133e032840f2786133c2bfc6771e4515d6016867724ad147e219848f010e075424c92130b361a9c33888b3242a0de48b444ada2d21b0478b43f9805a0fe490e804f244a19c491143f9877600b41fc8453007207cc03281730d7610ec52b8b1488a719dc91943f9805a1b1c1e1d2132416013c3389214877700b46d683bb04be0eec007802d1a450eee363802d115d0da67c382d9801e40c212ec8af009e003c86e90e104e2437c12e86c50d722d820f8c02d01c905961e1845281e30c542a084ac805b03c424b802c807b0c342fa87b9161d00b60b2802d007a0194009800d1dda45048a38bfb00724e8c8584165807200f4078802d03d6070c4a940f1807200f401681eb002605941d640b383aa172403284cd0cb213b41ac81c517fe1cbc13482a904b1017620581f08087123c04382d903a900b601e817309ee00f40598a1109fa019402e8433041a05cc2478087033a075430d86c70b920d3c18184cd066a08040788463086200e484a85870b22164c09186c100860cec6f78369062600b41fc431d80721b02059c05d007a019405983bb063a14160b984f780ca123c04381d50d9211821ddc30d0a7236149e184f6863b13f401e806502e6123c043819d03aa186c2fc82010072004c9d18db484031b2c82780fc816700f40328173091e021c0ea834f040202cc2304201802600f424781d50b36021c24c805d11660174219803d010e123c0ea85c909fa067426684990b364ec418e800d040219dc88c420180ca0eec1008db4877742e44248ef6863b443487e8379215108061dd820106560e1418383610b061be437e872f0aa2122c0ea403d8026004401e806b00ba0034759801521290b662cd84992761084617c84bf034500f602e82c50d8e004460f803d0026125c7cf403d863a01c4009800d06e608447628ec7045e19c469c8ec91d9a00f4765421180e2141201ec21105e61fa440582d919f600f2282cf8f09c7005c84a44978072062a1b9c5390396367a18ec0131f090b166cb817e826f17341f8850113e604dc40c85870d35001624485ff0b9a0b140028496858b17344f983730c5a301a0d5c315161d017602e875502e601740d58071063a07cc50882c508771964328848f07ba1b2a12ac57504a90c7616282d38022004c0068eb2858b01742be81aa83df00e40ee416780ae01640b381ef047906ae02e81ab002600340eb82c5009e3bca162c05d0356004c00681d70cfa3b920ebc065044506ae02e804f02e605fc008800d035619f476441ab8036013c101845d190e00e422480070af212d423a82050bba036c38d87310e6e0c7471684e282ff00446de405d80260034774801100263e6c35e805c812b00e418b405d8bbe) (ReplayFast.packedGroup 6 0x34c103d13d057a3e72069c0ff000a07140f080130022034c103422ba35218548d74207861e004c89a90af1b1a2c8c58740d3800a034c9d141f1801a004c008800503e207ce1308f6683e3001489c8f9d0952018c09f93a3215d07860e28005002600440afc15f2225073e822824b040d05d600981748363004c88041a3894222ca07fc01103c207c40e785ab045603fc0f9831d06460d043b18629068a2844031825f000e0e442b2844519c2068c35b87e503610d1600680111d8a3ad45fd8eca86830034198c0131ded0c8e00682090a0e14ec1918063000e009478386151e010c8e00680111d8a1854765431d8036001c03182d98cea13ca0f9c00d00260044773801b000e018c33a8ffc81ff08ac0e781f103c2003400280ff03e6316415ec7631422018c3a0825f27460e442b283cd13be2e9c2b384c683e700440f940ff8b560034008817301fe0af4989900f1ebe4c6c0318bfb2746469215ec00d0412141c29d82bd1eae18547ae42bd802600447cd80632746467c30a91a281ff00340088ff525ae3d1c96e8063045e4e8c07f863f231d082642c881310a24d4c62a82091865097e3b18db70e6617ec3ab422b83d6073e0f881e1001a004400281cf0456097c31482b500c62c9c7a48f631ed22fec77e42b59fee405480d8bfb1f61097e006825f1e923d8c7b586151ed1097e008801b000e018c7fb901d202a185480d422b8022003480392ff1ea64b4c03193a323362fec98241cf83e207840068173000a0834115825f0e6a006c22e8f4d039e364413dc93d1835097e00281e10026440412f8e7b04d319dc995425f8cee4b820f8c1e1001a004c0f8825f0cf609a45e18ef30022006c22e8007114e018c7db8fff204a2fec8154269801a097c33d800504d209ec0318b2704fb19d47bd427b8022163c8134269a6324c4496c822f0c6a4c5a12fc013000a097c98186712601097e89c800d04be018c59382618ce23d9212fc0110b1e405a12ac00d0689092600990fe84573dc495441f1800a03020f0c01103c207c432680630cea20320f9c675201507c60f081eb80264f8a0f0c013002200140af81c5800a004c880800502eb19dc89b4165802644220b0c0631f49057e32680d380c63e72068c255038902de1848323066237cc13483128167018c326403d861e2092016c30f1cfe31549be8c330dda08ac1a44005807a07ac01c803d0b9a00b428c85170b52161c0008529000a05e424380d30856092427484ed0ade1574278403d82be02cc01e802d016e098c06840b382be00b405b80b302ca4732059c02d016e057c82f80b3007a09ec1b8938d1cf60c24929843b01a319f492740b3805a02dc91080d1021a473201ec02d016e483c0af924d007a0af455c403d816e00b4907815f249a08340b091cd03e2492c0f0922f0ce2493c24781d50b46494401e811b063a3c7c228817504be1544929403d82be00b405b8087091e0784917820d02c247340f8905f22e20e7c01e80b324a50786106815f02c207ca0afc0b71b9200b6016816502bd00b60f0802d042300e41d4402d83c200b405b801109ee3efa0f0c1e102be07ae01c81ea83c302dc016815f02ca07848f491e7045e47b433886350c2647ac10891ee83c307840b2867723d1078610681e123c61b1c8ee41e1821a0584952415f816e07846dd82610ba61bc44b7815f002219dc81042618ba61bc44b7815f0d850786016840482bf042421140b782be02dc0b2c48f12dd05862e986f10736258c67a8ae90e721ab4154408f92de058404783b2816f057c27b816502be02dc106905303c24724247808703aa12648e891cf0b36475401c86711166474c8b285a30d823c2415a8451046209ec32491c523ae15440594211861210ea0f0c1f302bd05960af84f7016e057c0b28433091e07542e4859b010e1264032861b09fa08340f0839f212a00a426e8431033a4ec426681230a3907860af831d016e078400686771e21078605b815f02ca021c247831d041a003424c81d50b364ec42198f0b1e26339c059416589ee07cc32e415f816e0d940b2815f042207843788523017e126449f835f04c20024007827d0a720c34753893285670dac1a0427d9df6363c63742619fa609f47d641e186ca02dc0f0421182be0d9410885231b76097622d92148423057c0b28365016e471436391c70566475c8e882110ce2474a0afc16506ca02dc12e82611f0e3ee413d86f1021a12647e38fd1022e3f5c338815f1fa509861b282d904c21bc424c810d04ba05941b2827b06be045c1fc867724c6057c92f43f9801209ec4b786f109ce10cc34984cd0c6201bc2e98739198a14421afc677244509861b280b706bd09761b2825d1b7622ba12ec0b706ca115c711816520a647148e384e3048714e40b3c30d1b0a391c3dd93c3278e36820b2c36504860d940b283f90ce23f420b2c16502ce174c1b284ad04ba098407244ad8cfa160a12ec20d02ca091c152836502ce25bc37884e704f60974072416782ca0d9405b867723a105961b280b702ca1d548e48dbb241505961b281651b760f0a0b2c20d016e0d9471191c91f724714101816503fe00240b38f0888af1b1c08691c48193004c854408d811a007406443eb8a72182215fc30f057d09f613e82f8817f041c2e986f100d60e6405f8c8486cb00441b28dbb11c6))))) (q (q (q (ReplayFast.packedGroup 6 0xac20e9c10903a501de03b866c80a700947088889110627741468053029908ee0068f04833f29740cf41bb821616ec0dd907483a713642dd837e80a300942ad81690226135c0e9863300a106f619a81090b76144c0ddc603030501460dd85bb00a1018603081090c8e06f42dd8182838b0074099c6752499011e6f488a0805b146c5c2401d803a00340098011005a00e411d401d800a00b40088013001a007401c8132803b00340098281005a00e40238069062e001c00e8edd062e003400981c4808f00e402340bd821202f2140c03901e108ee11d8fa084fb0044009800d1f3e4d84776426180263e9211ec0ef066903c60068013002200b400280f10d0604ca11dd3611ddd045e0068116808f00b40088013001a1a0c023422f8b5618ba103c00d1eb107de009913a83c3004c89c41758cf609f20afc00d1ea504ce7ce93611dd503c601680110026003407841179fee4d847a440f1808e01047cc93611dcd011e7cb93611dc90106034864c805b00e40028013126e03c400280410c5e00b408b8133001a004c3418eeb008e057a099c005008218bc078802d000a045c030800d002604cc9d18eed017a3b92099c01302ea02f40994175802645048588bfb228d045e0098011022e004c00886831f39045e7cf80bd1f2d00b6002802d0d0605d2016c0f109fa004c00280410c5e1c5c0fb821b022e1284016820712c609e417c8cab0866001402381e117a9081e07881f7000a01043178117043600340098ee50942011c88290a9045e0faa08bc00d00264404657896304f210cc27e801300221c5c6b58d67226e045c33882072271086e009801105b23e720fbc00d00260014020862f03ee2644104800d0026085c00d8ca2842f004c109c67522510826030821283ef003400980111f363e5c759806d164d00b625085370bca4ec40fb8833106e167c9bb8895278600b208bc209061e14dc08b8e9d0a0e08ec10ac49d094e15ec1a642139dd62c9c891414583923f9205ec39b00da174405e8c4a81e3004c0a29035000a010431781450026098400680130022444c87e8f991dce01b44b18047164e09e488c90ab2222128488b822f0ce21a74078911b0a5a073c88f414580260014020862f028a40e434180e72065051600280410c5e275c17d830905de004c0a2822f04261fdc3f793c70fce085410b8683000a44da10ac17701ce00340098215043601847729103008e2c9c85490ff0a72222a10dc0110cea3fb210ac0e72201051600280410c5e004c4b2868301ce441205ec0bd028a001a0bbc5d1073208dc39b4165801a3d22020c0390081034e0099038816700941db855b0b8a14540a681771a82102c10d40418026034c10a8433001a004c0088041016605cc002820d1d663bac25081650d063b945088063000e00a41818753047e08b4584824b0882083c1ee82a109ce16d210ac005016601040088013001a3bac7598ee91dde059477386831dca018c00380251dba07165fd8ef482cb004c00680111d66059403184d082cb004c00686831dc904c626884c10ac501663b185451b2100f69e18813007901060b2868302ca02cc02c8041038a1284219801300220b440b9820d026204cc10a81cb061a223c29685150a32149c1d3862301e6124c031834e842b004c1424133a20a08f48544131802e085411a8fa9026604c210ac2d1000a08343f8813322120a941558303031a0a045d941c5802600440e282bd05461a0c10a42a38546006c31b82351f510af68568637217108563f8863721fd071634182148083004c0088e7b061e01040e284a103e20a1633a90b4838b00440098e7b061e0104168820d038a0a14151801b046a188a151d12717f644b2142d105047b2fec885404185a2005c11e82351f424e4c3fa83d7008108f688293930fea06340204215802e085411a81691f3508560b490fe827f128c09f41c5a152183c34a90ac82cb016400281c50022004c7ce80632746057e857913b17f644d2099c0170aba1eac151883c80b3001409980b3057a237c0a4835506121344000839702ca001410680110026057c2508a650812105414283c9024a09e41fb85b9042a13743fb823d00b21e8c6cc43498a820c5444743238cee46aa161c541062a0ada15ec00504a7004c0d1d3e30c8105960598011002605940d1801b000e018c7cc820d072e052431b85851af6102420683ed04ee094a0d1d11109a2018c7cd4165800a05940d1801321fa09863419112834705cc00280b30036001c039801b02d2294c0ad816d05861a320b2c013000a43fc341912281ff128c25840d3800a24da059c0b30026218c0598013000a40e2059c00d0026034c77680b301fe034c0098011000a068c0b241f1839634b20d1c43322663e7c2508063274642c40e5830d027e34b44479145229214b40e741658026004489286951f3d02ce008801301a603fc88a80b31f3d03fe069800501fe058634183ac81ff4adc33b931c81a7003400280ff0866034c25085ab0cf64ec40d18165275e14b40b081cf03e219d47be41f1802642e400980112746018c7d44161801a07c40b0827c83e319d48de4161802600440b093a283c342e415e860e82cb03fc06985ab0d0612849d8867b000a10cc00993af0a5a05940e7910c81a7001400680131dd603fc00281c503c207c421980130022) (ReplayFast.packedGroup 6 0xac4013801b05a5044e01c86930c5e038c025820f0226074e33c92928227012c34986dd004e014c07b8c1304f2059413982d705e600347b440e38072044c02580e3045a074c949868124e909be008901e845b0a3405240e3845a1b7402580e303f508b634986dd0096038c098c67904dd044e317822d009604c402886810e2e0c1436e804b254649d495c92bf230e0dd401387050396044c0f6870d158504c638b813085a70034797422d8c5e1b74025822d05a64b94999830525264b0c1b88051004e07b48d993350226072c38693250e0a2b0a169c04b051a0b3693a82a38cee4a2a146c02705620302116c04b045a09be33e92c2845b1a4c107c6dd01c7012c0598013002243b47ce822d01c507f674591210ed904862e7806f024107ee098933283b31a0490641ad802644fa0bec011200904e633e921a82631a0473640f5801a3db2065d21f23f6370c92140c3a0d6007482e4097a2de00748bf4081a1de02040fd8c6881270c8c8c34079812205f2025c4670096042c03c809302f2006c22e82cd1816044c277409380f205e40b4845d018501e623380cb00a2012c085809705f603d429e8093071a0e0c1ca81d905de056c2a98445083601e2049c04b08ce032c02880970216024c2d3870706a5024e025810b08ce032c028809705f603d429e810f00c6001c0d68553088a110c2f08ba70d5e083c24987e514aa024a07ac0cb0096119c17d810b004e17b41a1841f1816044c1bf828d09c210c40868ba6812f042c158817705460fc40008027027204c46bd85290a4e10b42178a55070a13bc04b80f5012507e607482e682b70cf44f2410f821e0f9419e84130745032e23380cb098903d607a826e821f193c17440cb8096042c065855903f24f9408785a7000207f2065c04b0166032c0d6810b076e08b43d785a70b8a16e4293833508b2124c0ad84470a7a29542da422d8a8e154c1168baf09e1032e0858027019617b41a1811319221404116c6e7074e11641a841ad82d211741af80c38036119c2f781130892154c0d6856e8097012c0bc86370185012e02580c3021e15642db800100064f9428a81fd8b8a16e4293833508b2124c26d80ff89da0d3a061c04b018603fc116834a81ff030c02580b301fe42ac00982fc81ff030c07f813f827e3b9c00690d4827f004c0fe40ff8096030c059846700360ea41af81d90c5e04fc00991f720b248a407f9224827f40d488f911b21d20b6425840c3809602cc09f80c3045a0d92061c04b016604fc17a80c305a6004c0058efa8187009c15880c285eb012c09f80b307520d7c169801305e312448ba42d3a14a0074853413f809604fc0bc822d8166119c00d845d059a149c2b7854d016603ec20d82cb18561a320bcc2d302f104fe02580b306620cec23382f1027e0ac401c800105ea08b463085d1189601842939151085a10bc1bf8c07088a322429285e703520e4c55f80f509f508b61cf862f1bde072c11642f5861a0c44422800d240908b6181823f14ee2a7c116800b0ea504fe1cf80b308ce0edc31782f5027e18421dbc0b30ba2312c030855309e10bd6188839f047e119c31781cb027e08b46f78a76827f004c0058f25027e3c52178c04b01660cc419d846700360d7c0ec830303da18bc178830d0622216c009920485e30af40e58a9f05ea007409f82f085eb0edc00982f524050ede86882f321ed0cc602580b3004e0ea415881d9004e119c3178c1304f20e7c1db875305ae0cc479442d7804e0c4435182d6876f003400589fa8767228c51d8518875b018c1f741bd8cd615642c2810903f24f9428a80010b76171c29381bd06b2116426d82dd0ee22ac4205895c8097161402543a988ba006c2338bad16a6044c2a980390ade13b427784cb06be0b321cfc39f17823b4a1cfc00d001640c21c7c38f001a0044758438f9da600247c3436586ca002c0078eb486cb3b740048f8e86974f3475e800f1dcd012e025834b0cfe45e21a5c0130cfe42ea025c04b06960d941c7816a87333f640048f2a871f00341bd835f0cfe3de45fd8f8286f7004c008820d0c450d961b2867f24550d960068013183e0d7c773434b869606cc1a5800d0022004c33f8fab054a0d7e00d845d0226112410782dc83a7009c08981d28697119c03b834b06ab19fc903434b802619fc87d432f83960dd42d787cc80a3156c0128e1100a10bf6059916a85e30bc487042a38ab20a8a17dc10b0cd2156417742f98cf619fc9a342e78d0619ec33f92d083671a0c33f921a82d719d4173414d8cf6017633f926a80a306cc3c58025020a156c0b4811300a205340b5805d02e10a56936873d24c50a2e189828b0529074e60581d2827304e4085907509660f82177c7af0b4e0bbc2fb852705b90bbe3d785a7088e17dc2e38c6306950b6681a84a322350af633a867b212d0ac660580390bde0a341f040c3818619c411d9174818745cc0068f0280a706cc2ad832f020a014c061851881ef009c0898c8708ba154c01c8b530ade08d426580f70a850a963418f448547048c01c85148167156c0828169189602ca150c04f08a906ee32381ba826f042c09b4125871e0bf206fc0df02490a3e01c866481ab0a3c06a428d8a4e0dea0d7c5cf035d0506a17814083bf042c0ef428580721a2a018c10b0061043627485e8817f02fc08642818816)) (q (ReplayFast.packedGroup 6 0x19cc921814d2491025600882b480a3024c03b80b1003600e464382350a5a0144923923f248a0c3c20090d880a3007400880508127024c22e8198812701dc078845d016205cc00d8095114e321c22480390a5a001c039816d0a36140c428944b128a024c18689ea812b01dc05886bf003a0834061920d1cf6491a03bc0cd012a03340588077014a47ea03bc45d004201dc0d240cd88ba03340ccc5970181033622e81730036066464384490072157c003807302da033406086bf18161c6c5244199816205cc07882cd08ba006c5d68b53007214b4315800701821afc0398c0b02da1c6c28d80cd0e6e1cc4281836b17e221646368813084905b6315845d0a6a10c426584950106137c16e41699436423a0b0d0d902a7003c7e5414d8072006c003802108be3d343b1824f0d6e0d64358843f04f503c60588021003600e491e931d0cee4adc11a80bb8022404a058c0b1017600e4341867502a64a9c911807701e24a0a05dc14d016302c42d5845d02e6006c05d81611816112403b844b00721264315852d0cfe19d418e850710a6210c236847f0862146c066871b02d200449328a4924ae498493181e321bd05a644291fe82c302ec01c867b0cea0c740a3c01124bd04ee33a927881771a0c33a81eb242502c60588021017601dc33f867502d101de22e801b181600e42258597028e209c4ee8289010a0ffc1ab8077067102ee01081608163066405880210276008433d816c816311745d68b5300724d7c05d80b118da1eb445e41998042066401081bd88ba06965d68b530c56067426541998cf604ec0b6c1c5253105a694b81c52675053633d867525ed04ee33f867b267904362bb823480ef006c41389dd046a336409d8927021a015a025c59b0f9900862c2804b00420b0403b4131a6b605e2095d28b0cf64a7203fc14d1d2501de03f812b0096175426284b910ee01da095c07f026205a40b686710256012c00e85d5248505b6095801d248105a633a867b003a012c0adc5d524bd04c603f804b032a04ac2ea81311bfe4a2a098c67b009606542ea8c3b012a012a063c675244502e674585e3089902b6341868125c901fe05c80c70096250c2a984c30042302c5d3807f015903de0d9920c818f012c01082b08173012c0108199017201dc06380f7024a02e406380f700ee0074341924281ef01dc95e82e7003a4852063c67d00ee04c407b40778096008403584b9040601dc10f84170b86031a098c0b9003a012c3aa867b241902e605c813124f6012c3aa8683251904c605c867d00961d5433d92748257012c03584b90b9a11f205cc0b9009600842618b2b05620a7420f86b6817302e406041258d06043a07bc6930cf6043a05cc54f01ee101a02dc75b1005014e03881a512c20f9c30280b880a3407c339901680970144025840700ee123c1c7404b80960144069905c80a3014c02d8051009e044e0028bc480a3016c0258051248e1564643828c80a3016c025805101974924059c67324810146028810b0096016c91f86dd00a608340598177012e18bc18a81cb248a0adc29687af0b4e149c29e84e5072e0494906867d24850146025805b247e014c90f830f01964924340920d248a1c1433c924300a245bc089862f00da00f444c86eb0dd214b43938c8726fa18f478e4113861e072c1ba937d0f9a202c39288910dd1032e029805b0096487c187923f0dba083405980970676491438280cb0562006c92086771e3a08fc9068231162e02f41b38c891bde0472065d21f061e083492180cb0cfa1fd49068895017a1ba431786a10961016e029805b080e044c0e9848f00ee0d1409740778a9e006c2f7405b80a6016c00e820e80b7016c029801d037a012c0958051003a01dc07486be8257012c029801d037a016c0958169193d04ae00e807701d2043e09881fa80ef042c00e820d0a7a043c1c5838102b60a7c09585a703be01da095c54702da01de3468c9e80b7014c025805b00a201dc115919080ef01dc317810908660034009820906f501de03b852d04e501de0e583150256003400887b7056a1fd41af93931ec5016e029804b0b0a007402d91ad0cf246ca02dc05b0cf24b8c9918bfb265d016e00e932525ca2fec99a40538096014c0e9807723f6074c1e9805b051b4ffc78e407780a6074c03b4273990e327a0e9c2030a9e11943d7407780960294029804b07a6016c64f405380a601dc2a78407091e03dc05a407780a6012c8fd81d324921a0490680771d1d074e013804b0562038e92086712485014e02981d30a9e101c24780f704e6153c20380e3091a080c150803909b610a40db427380223f8a0e9c05303a6083e02581bd266e19e4998800d00223dac1af901c83a7012c0e992910ab2321c16941d3804e0ec4158932b0ce24cc2029c053009e153c203848f01c603dc0e980111fc1074e3388e768227101c2a78025020a11343c58471290903de5d689fd096a1042071c03913e5014e0718113017a1b7402581d300a649fc9469293251201448bf928f06220bcc3828b4d1016202444888790dd21c646184053817a012c029888301ed074e0718113017a012c0e9806d0212502a089c039022618bc07186dd0096083c139805100ee49fc949928922fe4a3c1ba81cb06221c143e6871f07b109ce025928d00a603de07b822d801a3d9a107c04b041e) (q (ReplayFast.packedGroup 6 0x497a02dc05d248500f601e8836806f00d4927922504ba01c402d9063006e45d429c808f02ce4802047c53920c609740388b1d1e4a2f1404791d30396361400487a5005e3f4c08c80a6806f00d402d825d00e24e8c04f803724020014029811f0ae9027e01a825d00e24e8c792843305ba074a02dc035244a14fc02d81132401016e8ba825d013e362c9344035807200d412e8bc5023a4884020864d0292039c0e1805b20be018c184862f247a3f340a691710396223c00485411e3e494c166817a829b0c9c0bd411d978a097408e80410292039c0e1805b061218bc0a685390cf6223c0e5905c829b070c0a48309008205340dc832b05ad06e633d905d23f60ff4923414d83860e5c4f382d6823b00d412e8bc5023a19ec90f411d80e2001404791f7238e2c7478c814d22d606e408e9058837300148fb801f03b905360028a1723ed0516074862e806b00e401a412986222c3a078c2770f6a10341d04035968a00d409481b904ba2f1400280f100e22c740a288b30ce2166c79185310012123c2794035825200d412e8bc51b16053410cd1fd0393001417d414d9b1601a49af85390432053433d81c8829b01a49af849f1e3a47ec91f8697061a11440a64219800a03c20e4cf1d23f648fc1188608825304a40dc41c580da2c720dcc67b034b19c4920417b838a47f20abc2a723f504a601a8bc504ba0014094825d011e00141788071274603c419983db2112008c877832d0295051624c84a9010e0e3a094cd8b0a7e459a08fc1a50d3d00fe0388409082a0aa44ec403ba0d219cc8304037942e097201ac25d04d600d401b82f305ea14e438b83110076127c252849b00b6377c6ed806926be076c78e91fb007a00fc41b88591132202c40b82b118f6141c3758c490b021e1c0bd834c807722cc69681b902f60dac317806d0075016e24f84a920b900ee45981451a5900de01b925524a648f424f811e806f10cc08d856b05a214e40ab8311006e04a4160833b00d200ec84083e3182100ee08d82d10676055c29c803b2492481c24f88b3069206e42cd81c9056500ee1888433023615ac3ad805b182e0dac01d4157a4e23a5c923412982360b4401b8241058100de254811f0cf6492201ac26b04ba2f14002808f006a046c92991fd239a027c82f84a903e100d6047800500e214e46c287bb102600dc16f9205238604a4587879120aa4fac63780351e2900de038808f163a00dc8eb8f2903ba007c833811d895200bc403403780e22c7429c8d8510261eec219811b0ad60c4430f8c49013e04a40e4836b02ae1ed414181dd161e1e4410c821d1da64fac01b811c8507023c16c426b84ba2f1413582ef050647f417dc1c524790a0e16b82fb00d2018c070853705050bee17a853726c60a0e33d905d050647ea177c25d05de2f12179c67b24790bbe13582ef00c60bca17ac67b248d0bce33d816085df001c01182d78cf645ba135c00504d648148fe867105ad09ae0ee80230921023e0478dba834b123c043826b03490b7649f848f010e14c40ce8c6485830b0482e42d98ce2474216bc0710a3e17d48ff405b8a82016a169d07516f61eba0b8c54b02e10b3600c864a854f19d48ff405587f60c9c07c83070816106c5168055054d031e063921e858f26dc13a8329058713fc1d742c19d2a41a2098c01f02610ad633a8dc0856314dc352843c854301bc40a425d84ba19dc33e925e84f710cc02242738772439a131c5db0e5e1d9423e8d0f099903ee03280fa808b011491691f9000a02ce91d867324650116022921f27e6483405992490072098c32640b3808a02ca131c06302c1093e29384e4808b01148fb817323ea1b1c0ccd2070ce647fa0b9c67723fd01160028045245619cc9114045849e09cc0b980050332486c8738071000a003c7ec8263091e1d040ea909501d20d3c3a2804508610666002892c82e7093c13986730d02484c92690df00e219cc1ce8173001e3f44131848f010e24ac0ea8741069e126407e803927460662139c00504f609cc496921a851300247ec4273800a142c139819a84f719cc34092130a163704139c10b04c6123c34f80870be204d2127c113047f03c4900422b8d823caa10fc21f027249aa10fc6810cf24852107d27106ee475a104c5bf0b3907ee0e582c283a700247e941a58a62358c2da419ba1ce003c7ec4199a2e647442d688b282db3c5c00590d2829b13d45e8412d8ce63c8a07dc48f0be204b404340f18ce247fa03ac00d08ce0b4403a80f1004e2f2a078c0110cea03c41d684f281e31a0c009846705a201d477240b181623c7a066c0111d8502c600590da80a3014403a863b003602c401c9241000e01b423540b180a201d431d80390036264404ac01100263e7203ac68300ea014400d862f0072001c03686750d7e0074909409388ba006c0108c870892066c2b084ca80eb1a0c028862f0036024c03a8039000e01b403cc01123e901de22e801b0042321c03b844880eb01d400d80210072001c033806d08ba2eb45a9862b00f2290c0cd82c709960a24145841501f622f43d682270d5a1afc2e083890e7101e600d80210072001c22e8bad00f2066c63988bc81270144317801b0072001c4c8806d1b7a3f1203bc62b060219642c68651090101460588983012601dc22e80b102e6006c02888a7007208d404a92410ce2) (ReplayFast.packedGroup 6 0x644368819527e906460ca8190833f1b4435f4117a43e004408b4197832a07dc9224195804a008403580d1135e04140ca85cd105a11f468784bd059e19441b9419581a20c7c02d419183b60302068c0d1135d016e417805a82eb003479c414d80a204fa012c025032a0db43aa80c0826700440068ec0818b000c5fc409b802214ba03fc17503e5009603f802500f70a4403493dd063d014e95786752551009601c807b004a014c008800d003e026c7ee8007015e1c2a03dc07b00a5027e341826880f726bc00886830cee3f7480b405380a6022c4d7819701160642012c039004a01ec062920e80f7027c4d780250d0601ea04fc025013d0336099923c818b3f7436140bb801a033203dcfdd0175009601289af018a085c03d40c594ce48b2012c19f135e01fc00f81a9053a0094033c763106900965958309053a007c012862f00ce1a0c41a8759008e19d496640478a6e011c37640679fba068433b861c804b07ac0a68013003e0a746d28067165627e406282cb004a166c1648499276244f20d4c9af018106860088fe8829b0a7400f814c833f26bc0c88197a80248320c8c9af02cf1a0c9f941539b8e1984883414d83ca079a01ac035144105267a086711e8504f60068f5a8273000c9354125801a3d4208fc01104c1044e0089028821f00440098faa81d3004c8af407f807201fa068c01f053a2cac0e884bf21f2065c4bd813c817311441198648816b0b9c087407f80fe02d403482e2816b0c7c03fc07f06da40ec05a812505ce440205ac01300fe0db410f407f935e01fc74c40ad802644c203fc9af1ce606444d7807f0c5e007c32580ad016a02e45958d1f0612032429c86170f3213e205cc1b1002619ec88440b5806a486c9048b2b1a3e0c243e89168815b007c03f864b032226bc31780ad016a2cac68f830901721a0c2d6801322260df485740b98d0606b2056c6810d06492203fc07f04fa027e86d801f000e017c286407f935e027c03f81b10cfe185a04fc9af032201fc05680b5053a2cac1938325013e0eac341868104dd02d64d78124815b0494595862f06121a0c056837105b620449cc82570a6e25a40d6409f8d06327a03fc191135e00d4840829d16560c2404f8327064a06cc86c916f00fe3c7400783ab1f95027e31781b3243e492492385370f3101fe29c82ba80b738649658e190ce64b4201fc539188d00960d484270341000e349805b007e000c0108c530272134403180e480372ff47d780e48007000c33d828d0d26052400d81390006436401c823502a5000e349803f02721b1c349807f02721a4c0a4857d004a000c08940258d2604e40748025041a067c0bc807101a10096349802508ce067c0a4809f037a0d5204fc693013e0092049c68323f500960cf80e902ce052401f814d004a18bc1f1908120ba47ec0138159248e02e43ad809322de07b40e58aee8127436404981be804b05240b3819f01d201c401281b90006009c00d80b501a3047c24780d0837300fc20b80b502b201dc089402582ce052401f807102064e8c012414da40e49240a681b8833f05240b38069033d03a60b380e9007d070e1ca810713c50676340920e82cf059c33c921a82cf19ec340814921ce4924007827303ae3f6206bc32701ae31a451e90a305c9010601c804082930174751803900ba052400291f917fa3abc072414980ba0522053d23b0d02482a01fc0a7007e014400d81ef0271036e10186b508ba006c5d68b530c56132410280db0e3631b41fa8c68807f017475180a700ba00fc00291f9003207bc02e8378814f19ec05341398ce219f490940a7807e0174053811d0231029e5e780050231014e00f846101c900fe02e803f0042052201bc06d004200da01fc67900a606740b38051014e070c09c8071007d070e0ce816700a204e40a6c0710991014e0ce814d02cd00fe01f805300a2006c10184170be635b40ff8557063100960128112833b029c02e90d7243a48ec91791c90eea48da0a6c75500a1029e0b3814d014e01420a6c167029a01740728ea3091e021c298819d0b961ad426641b9804e49247958417051105ee6d78086829b01740a6817b034b1a0c0b6419f80724dba0bdc46700a21a0c905414d80ba04640a681678cf209ca0a6c0a7029319e491d411d8226009c5fe4119a45a436402881be8227105c0bc40a7803601bc1f7405d80b600bc01a84330aea03ec02e409f8cfe09ca047c5c7033d012e08583fb064e4da42d080f91932292c183402f8072016c12e808f00b6489401a80a70232027c9219063094200bc900825d022602f48e993a322ea0c340e58857111e09e429682590a320dac025411980b62fe2053c05b014d00be02d825d011e016c04f924304ba00d40ed90630942044c92c80bd23a62c740038f25004611448ba9411005e1212089c09f00fd029e12e831717f1027e01a825d092e2f1202dc25d006a2f1433d8497034900de08485cf10ee343c4ff84cc806b00e401a924f04ba00dc04f924300b645d429c80a720c6128433f926b0292039c18484ab23a5029e29c825d008201a49af926b1e4a320c4289359165a496202dd24304ba029c831811324d20cac0a4805a8227097429b84190bca49ac41980e710aa22848e940a78d1e097204fc03704ba070c5e24037806a00dc02e408f80c615d202ed2430cea)))) (q (q (ReplayFast.packedGroup 6 0x419c133867320d1043633b9060808f0b54207402f8ec6049428b400780c200bc058802f0036018402e8007003203a4078402f80360184003802f008e017405d8128808f006402e80bb021a0ad40b0402f80c200bc094800700c2045401780468233498c33b92188197474433b91c4808f3624457402f8036018402e8007003210cc07489ad05260464413862f106a0c243ac802f0cea018400d924d008e0472017d23d02a24362003c061005e001c058c16b0195001e058801b00c201742198179091e01944958039010e07540038589026903c64968132806f006c030805d00e200dc1498a0b01e22712017c01b00c202c402e80bb02f200bc094c12d27e900be02e808b00c60434017829304ce008c12c836b0252128433a8163a4ae498c9308d5522e504b60b3940081b749c41369176816302c4030812d001609cc33990de81630184058806102f2036c0b193f500c206920b1c01b02f2036c030805d0866018c08689ad05260464011862f04b20dac09484a10b564ec433a811c8253491c8b78621025103de07b8681249104ce90d8673242504b60968f2a826349c414a926d02de439206dc01b00c201742478065125625bc30d80da823b006c030805d08660464931409d80320eb40604061813a094c0308019075a027410d410980ca168c23d847d0976122a04ec061013a00e475782c48203040481386771fdd0406338844e813b018400c801b00e2425204ac2bd02d1019e33b8681268501861cf813f012a019c0068013003610cc08484a102f204c438e830300c219ec77981011df23bd4778874f0d021cf45f28ee5030e0a4c3a08aaf176a027453a89228213036464f40679956047404a801b02c6019c00680131dca1a0477c406782c60034219810902da04cc7b081190262019a0b6c00d002225bc24781658cee3b1a0b1c9ad02da327a08ec09502ca0034009811d1dca058c77c411d803602540b2811d02db10cc07f817882cb059400981528213042479e4165801a327c123810882c719e433b9154829b03fc81741438ce6457a097c0751efe19e47bd412594921804603411d801a07ca084c96f091e36ec0088eba812b04fc04a8255001a004c33b8ef081b708043ff86ca8177022c3544095812a008c000801b002600341cf81791dba3b7c77886711de60a4c4e28a0b0e82096412d836b1dea1c749bc880b1012512c3f3812904160d04114811c814f003400880bb1d8230e475a4095875a05e2024c08b005d006e04a801b0212029c04a810901b6006402440db812a04245fe4049a1ae288400780db0091047619082208213009c084811d082e014208ec095023a04bc092867f03b104be04a810900c6190c062411d812a0472092c095003609ca084c09502f20144001804f0ae903d608481c4812b006c04a8013226219fc04a80f514cd045601c8eae81eb025409280f481ff0194247808700721a7c08a81d50f2e04d407f8588822b0194247808700722c7434f811503aa16d4312819302f60a4c3da412580ca00e40a1411580ca123c0438039163a1a7c0ea85b50c4a324a01bc797035e061c01b40f5812a143a074c57703b9025604a868101d1025604a80e901ea0254028800d0cfe3d2207ac0270072077427c40e9803602540748051024903a6013841702f9025604a801b01d21a04028868301e903a604a801b0cfa1a0402780e8812b006c04a884d009e045483c804f00e213245a04115801a04543389076822b01c426486711db1025604a801b0d7e006c0068051004e004426288830aee19b4413862f022a08d41848eb51d820cbc7674095804e105c32b8203004e008400d8095190e117401c8b5303ba001c402857908ea0814182858d165e063430583031a1607d204ac011001a009c20b804f0ce23b2203ac6730ce23e0200dc12f00ea487400d8247012a04fa098c023138504be0978075049904be0978075001a119c0288162825f01d4097805102c904be03a801b004e091c04a8417025d04663b18795039e181c1e68c07174a092c6a341019896174463080610b0e301c3b387630ad901d600d80751eee00e400d807508a6040400c869f1b2e006a080c01b00ea19dc1034075803604043418119041a01d41238095193d04061238095004e013c20b81010262002433e8fd28203003408041318cfa3c92080c67d00223b22040c027010231b200dc03900360404950921d16923ebc098410180360404904809502e90406132814c803700e400d40679ed63da47b181011df9006e033801b241602540b640db80c63f2200dc01b004e036c0bf804f13f5036e01380db02ff014411a817882a3000c923923f248a490c0c0815081b7000c038804f099228c2033c06701b60924028825481b7019c1248027082e05fa033c0db004e077406d805100ce327a0a1cb1d16ad036e5ab8faf0a1d0256028804f01b5019e1068074805f02f40c5862e803f00e402f8143003e00bc03389971fba05fa033c14300be007c0178683004a084404a401f803e0a7403341438072050c068819e8287017c4d78d8b016902567ee809480bf00e40ed805e8263050c90e405f80be04c49b0865b280506560068ef8832300841244117804244c202fc039032a045c0c889f904522cac18486d1032e065400f81a1166a202400887e7000e242c02f83d48343) (q (ReplayFast.packedGroup 6 0x2be08580210022003458e80fb1d9902b60038037014e04dc01080ad01f61ff2056c007006e042c03880ad001a2c747be40ad806e19cc01080110299029e02a80370042001c2a080a708ce128444582ab10661edc05781fd03f215040038c9b015a18ba057c0210556150408d8007021605dca1783b30c5e2064056c1cb161e2b8456c83090dc2269c7198adc814f02bc05380ad00aa001c06385410ae24c9c99692bb125e168441983090399031e01b8007015e07f401080a7015a0aac02a8c9b0c5e072c0d681e109521d6c57040af814e02b4003803701464aea056c007006e04dc01080fb022619e401080fb028e409a053c09d006e001c08580110ce24af480c8faf0459027601b8007026e001c01b802101f6043c33c811e811f0ca49b48275136e036426a906e80ab001c01b8055013a023c0098681022d027601080110026003487f80210526026c14780af1d7d026e14f8a7e806300c404e8568811f023c0108216811f01b40108a6680db042c354405580da001c01b810b0042023c8d0804b00aa04f2048c10b0135023e33d809080db024401b8007014e01b4173808f0b420ca407a8340811f119c08580210cf64c644db8329031d01b608d8091006e001c056806d0022003434180211fce28ac79d406d821601b41ca85a1116a06ec6808325018e023c0d340c7878e0c4c12881c6815b00dc05380070dba07f4010809108ce0aac64d862f1786072c01084a315c21d6c05640a7800e00dc04884670042029c754810b0042031c166866f1e76002c87f40c78042035c95940a788ce008475486dd01ae0642048c0a70122001c01b80dd022200dc01080c7022b0f4c0034111800e00841e9918481bb008403f91a70cf24682053c091000e00dc08581771936037436e89b7014e07a42d440dd8216008406b81372336026e02a8327138e292c0b8907a8123001c01b810b00420444048809b058e4c1a04dc007006e042c010801101ba0b3407d809a81bb008407d900e8123001c01b81110042024498180dd0cfa4aa206ec10b0042004400690071f5e3d4a048c121022a1b740fe810b0042326c008800d0122072c099815506ee04bc13f875b153a2b1c06e93f682ab008407d90108267008407d8fe6825f03ec8064115821600840388011001a2c7407d8ebe8223042c0108111022a26dc16681e90b52057a08ac021026e4c1a088c0210dba04dc53340d7821650bc40c865e81ab022c33740a7814e009c1c3864b2361029e8cd835b260d02761498071141641f418d84eb062501fe081807e81233c347578fbc80ff070c1938023044e052c04880d480cf0ddc08a4043852624ea01fc32900e241f404583af05d20bb41b08420806f00dc033803f002644cc33a9142807f010c01f8007012a04fc4a2403f800e010c03f813f0026004405786bf0032001c01c8387132250bc1a1862f06120c6c1458415070a037c2cd8db5039600fa03fc0430022001c04e80ae80cf00dc0218011010a001a021cc81073e003400880070086019c21a8d7d01ae35f421a832901160a041a382ed01f200041d1812502ca3aea033c07f000e010c0888132808704bc02180a7000e0034033800d01ad029e003812f008615dc149811d127618bc05380630e82282c12c838b06260c6c110835d05d1019e08682ae808704bc0068013002210cc00380430112019c7a286731e81010e0868ee51dee19dc0218ec6825f0554006812e82ab0034009815500ff003403f4155800e1b1c772867d1de505461c3801900720d1c18d828b082a0e1458a83c901be0fdc2de847309ba14ac61586590af104fe00c8286826b04d43408677237d028623e8479014212240ae40b9a20e19cc88740678cee1a049a2933f00ce02e47bf4135a31a19cc8c44133865210cc045834705d20bb402d800104c503fe8e08671237d00de01b80fe822b14ec7464111865210d40aa85a481ff004c07f8213224503fe5ab8019082e143a042c0391d5e02ba01bc00702b201dc1cf800702b201dc01b808501fd01de1c3807681ff013c08840d781ae19fc15240d79eda1a0479e4085800e02040278159001a0214157408182b204343364037806e001c0ac81150266320201bc027000e0564008803701ae04cc040830901fe009c05a8417020103fe008800d018202fc20b8ec51d6a3b3475b82b91d9500de013800702b200340098011006e045409984c5082e3aca044c07101fd01de013807708ba321c11183010112163404188bc810b009c605808514f200e41a1831b285e0e1c027807708ba0a2c4c88301082a0e1432885d701bd04ce013807708ba321c20b8686825b00e43264125891e24ac23d81930d9504760118327104d03fe003829304b20e2c4e28a0b01fe09dc4e4859914de336208ac387000d035e003810301ad035606a82ec821b00e43268001007250bc149839713ba0cdc1f940c78cfa468201bc39702aa302401c832518820f24175400780c2001c0638007006e006409f4037800e018420b8dac8037198c19f400780c2001c01b905d00361a0c82b401b80360184003810d00ba15dc7d78368821b001c1cf40e98976324a01bc061000e00dc023c10d20ad00de00d806100ba03a4003801b00c20174219804720be02ec07f8036808f006c030805d05261ed41b58007000241840119049008e) (ReplayFast.packedGroup 6 0x12640188007006a10e401b8451212a429400b8ee0806b49bc3399260805f006c23380210002011200dc05d004200040948035003647ec01e808b0162073c024802f0a5a15742a4916f074e0c340e5805904f21e0201ed247016202f4317923f23f649140fd8097020a436401bc30f0d21006e01a805d025200840008037011602c40e7802f0a5a15542a485090b3616e40c2801b066900de05880bd0c5e128427e867524c647fc93090df24ae07c418781e3080233cc62840358252000401a80b10cea488c26880631b8100d601080448047024c8fa400781e202c403880070356126443b8022806702c420e8673045645e2018d2570ce64972011d00323a1001e01e892e800300dc00380230002056401a80070046000401b8d7d086a03c2011c037004201540108037000e008c01980a30062482c0188129017603c2019c177008603c2011c007021600dc49686a902cd000601b80010046417401b88dc8047000401f804f0046022401b90690d02415a011c037000e043402340018002008c01b80cc804700dc0008057007e001c011925501120672011c10d096d000601f8037000e00040118043025200dc003810700de2c742414023806e015c0009239007e001c0119247094200cc06d811d05ed00ce08681288047000401b91d700ae48e401f8007006649c40449219041e06d48bb8023082e0382019c10d0231000601f8001006e001c02180f1008602fc0944001807e00dc00380010066019c025800680cf001c01b803f00ae0004019806700da040c011832707be0894113824506c6052a036d16d22f210648b74067807e00dc04480f0806704341c38cec800300fc00380010066012e09f803701e100ce0008057023615ac01b85b3007e001c019862f21020f8c0e58ae32832102c2068325015900ce0008057007e00dc0448033091e105c04385b501d20752019c3bb0732019c025400180ae046c2b5803f006e001c0868039285e00040a88128800300dc0948037023637bc2d980730002032c0e58033091e021c2da81d5159e12640e0859b15ce22cc34492328067072c1388a8d117636141dd806d0f7619dc0938f2324c200cc3224073806e001c1a1869f06361c3c06581cb15ca0eec03687050cee4982036c07d1e41015e01f8037000e013c040812880ab0174510404b8ca63c2201fc03700ba001c01f8077144100fe0628037800e00dc025810b059a00fc1cf404b8096091c01f8749000e00dc02a804b048e00fc0bb806d00ae034c33a800d1db1015601f809d01a619ec4c64031821a010c018807e809700fc003804b00aa010c299405580aa119c025803f000e00dc03f853280ab012c01f8007006e015406c804320e501560038037007e012c02a807320e601fe086809a80e7012c00380370176024202ac021210641c40368030809700fc04a8007006e008407d803f000e00dc0858011071e3e240388b1c807f001c01b808f000e00dc01f80d902ee397c03f403f809601fc1238007006e00fc1e98055026a01cc12383d300ae2f1a039c24707a602ec09a404b80fe00fc02a8007006e02143178e5f048e015c02585410681015e11b810b285e0f4c00c8b1d076a01cc18d828b21920e1421b83f70b72137402b808301e616fc1d3404b8396091c3418677013e4ca40259320810b001c0428007006e00fc02a80bb00fe091c08580a726d203e41d1840b081a02b614d85b0814f001c05680af082a0f1c1e280a6815f0c6c18340ad800e02b4042c011010902b601b80071806015401f80bb00fe091c4d3832507460f041df8415014f05e40328a9480ff001c01b807f011f00fc21a808f1afa1afa051c43506524da44db827509aa13fc37c407f800e00fc03f8043006e03640bb86be81370f4c08580210526026c26985a70e0e31c431386aa813700843d7857305a501fe03f803f000e00dc05186bf0526026c147821a814701fc01f8007006e024601880070022003404283a480ff001c01b803f07a60154086806d0c5e01fc8c38675231101fe086807f0a821fc203fc1cb021a01fc2508675111e003418483b500323d0203fc1cb00da0434960810d257e4ae4025c7050a420adc157830900320ed201fc007006e012c0bb8121007e070c05a403f807e00dc003804b02ee048472b404b807e001c01b810b009603ac166807f0cfa08ea03fc007006e012c19489b7021609d4075803f00aa0b0c06a80c88097012c01b803f0cfa045433b91bc8097001c01b803f00fe028c72b80071936012c04840a381ae0f4c064407f800e00dc09b803f006e028c003807f022a462a03fc07f238219cc8de40a3807e001c33c805b00fe03fa01fc007006e028c01f867d02160b3400983ce814700fc051867d00261a0c89c40a3800e00dc090803f00aa001c01b80a30a5a042c4f985410d0200440578065205d028e09b80a3004203ec08f40a3895209fc8cb883127ce323433b867923e500fe051803f000e00dc4db8329021605dc1d7836104ea0c1a01fc037007e001c051810b059a0ca41b782550aaa0ca49b4810b136e19bc23b85da807f001c01b80a30236015401f810b136e07a401085cf0376227c0c180fb038d00fe4db8329021607a42d483af06c200fc9b482cd04ea1a141d140a3806e02b405380070fe2042c0518011001a0be47b58faf2039))) (q (ReplayFast.packedGroup 6 0xc008800d01e1002600481008023003c00280110006007c00691f48017000c00581528027003402e4011801e004400985eb000d004e008800f000a0152008c00d0005003e00780030016068a007c00f000600040068156801f003c00e81290022008c00e93ff0005004600e8041000d003e001800b0059000e00780110006001c009802c8023000c003800f002219cc08780110ce6000c0038013001e0064000801521f601240279131091e021c20b803d0a62126400b914b0b3622cc85d40118006001c00880131f46000c0038013002a013c00c8ef12252105c2478087007a005c298849922861da485a40158006001c01086790006001c0078013006e0052010c00f0026457c3399154800700640078003004a008404680751ef500960128021001e396a016c035226e19fc8ad402580720064034935f004a19fc0098f1c804b003c0108f6d0cea3dfa010c039062e0062001c6710cf2003c00180158026456a000c9970001003e00c800f00f60002007c00f0032125c00780190d8e00640078005004200540038b91000e003c027800f000a0064009803f1dc643ac01c848f0d82021c2988dab214d0086010823e801f0064007802d005e0004012402f80f60092016c00f00320074003802d00d204b402882ac801f0064019801d000e01a4096800f1e3a012c78c400f803a001c034812d052e258c333839106d6175434c8031004600bc022922d248e436491f80470392003c0298fca806700640188157110a19d405240318da20002010c01d004100b602e8ea4804b37fc09540238cea012c91140198032008c002801d0251008e01180f1002602e2011c0f1002600ca00dc0d100010066012800100320094068801b00d6132200dc1490cfa19dc7bd4019804a030435f82af0032008c018801b0002007c08583d3165627e414e936121c60fc40a0831b047220d486483bd0ece037c077803b0b72341c021804d08610096012802d0d060a8a021c24f0a2900b602b802d009e009433b8f33250a022c8ff801109e6123c04386c103aa12643b49182805b015c01286770d0200b4359929e805b19dc94b402580ae3cb4021802524ee49e433986b324f9009602c9273005a009202cc04f008500b60168043827649d2016c04300ca04242478039010e4e8c2318431093200b48bd405780ae00a6014927a80af19f433b929c80ab006c8fa405385fe0eaa025c467009600740298129003a19ec33a800702b648ca029c04b003a19d423380530252493405e801d00ba001c3338069052e437c0058f23001e4d7c7e8810507d1014e025801d00ba001c33a846702521a6414b866712c60dac31785ab274a00bc931404b88ce012c00980b08093004c024404b8cfe19d48ad4049803a0652023cb2515e5010e03c8fda802b0a5c3338747011a12fc0e880cf002a3412014c67124f1009693e867324f1008601286390036008400f802900360184010829905222dfc00f8b5714560eaa01fc0130c1900960128638807b123c03282088077077c2948527047900de2348142806b19d405440338d0219dc8ad40319eee014a017cd9100b21f2a014c50f01c9007e00f8000804b017c000402386da000200dc0250001001e0039061000e006c0009055000a19d4061401b8076001e00380010052006c001920123f2013c8688023005e01445e7402f825a018c0554023800648048fc804f004500a600d80070062006c017802900360014017803500c6088c146402f8cea370433a86832426018c11182e121bd006e00d81b3006600bc0cd8063044609ca019c67f003500be00d80070cfe48ea00dc01b005e03dc09c80070d020f0a017c01b01c600bc2be80c4805f001c510401b8162001c02780b2800f006c0038001043200cc000802f000200cc00d80370002055a01bc037240a14dc07689cd1f8500de02e8763080600dc2cd85bd07961264257846f11664ebc19a91670a5a352c09184ce806f36742984033807a000400d803304f600dc33a8063025a488a01bc037007b00d400d4037800200cc13d803701c2006c00285370bca20cc42a88a10c5e039c9138b5121a900de000801b000a00cc13d805d0866073c296888b1066215433a88a1028a488a019c01b006600d60028128806700dc00d8035142201740008033094200f433a828502c500ce03180050e2e377c6ed8033050a025a019c30d006621a201bc01b006a284402e8037094219d4930803d057e498a01ec0050866073c12f852d073608bc9d74037800a0a3201ac2b50052006a019c539278e1ee49cc8c0d102e0f4428182150a0d00a60028160803703c405880070036000401a80370332021c24c848f03aa166c9d7852d11664ec401c8029005600ca014c05d091e07542cd80870976105c495874100e210cc00085b5005203f418585fd143a1764092818902621ed405b86ad0df6053a01bc0010332006c01a80b100e2090c00d80b1006a373c0bc819b0ce645cc15091d10eea437a01ac00713a1006e21980010162119c0224007800e008400091f9003600c600280988037001c01080b2800f000400d8007000a125c017c17323e9001e02e801b000e022c017807101e100be01781b70cb212242ce402f8a4e10bc2ce400781e200040cc800724c619cc9384007803601c4017805d0bea4f1c3dc80390142) (q (ReplayFast.packedGroup 2 0x143aa801319dd001e001800d000d0016001800d001e0014004800300562f1404680068013002c0048677000600348ff800f000a03c2005c00f0036002a004c011002e309c0048017001e004400a8005005100260078003004e105c0044017801e004400a8005009e006c9394015801e016c02786188023) (ReplayFast.packedGroup 0 0x2400080030012003c0158007011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39719 : (runProg 6 (evenMask 217) (s39719,get4 s39719 0) p39719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h53 h57 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s39719 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z6989 u122 122),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5053,(R Z7497 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1635 32),Z5660,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2386 112),Z6418,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z276,Z3823,(R Z7125 u122 122),Z276⟩,⟨Z1167,Z5204,Z7581,Z1167⟩,⟨(R Z1945 u34 34),Z5836,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z6634 u118 118),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨(R u65 Z443 65),Z4807,(R Z7230 u74 74),(R u65 Z443 65)⟩,⟨(R (R Z1356 u74 74) u122 122),Z5332,(R Z7771 u118 118),(R (R Z1356 u74 74) u122 122)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6072,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6773 u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4946,Z7325,(R (R Z644 u5 5) u9 9)⟩,⟨Z1497,Z5455,Z1497,Z1497⟩,⟨(R u48 Z2259 48),(R Z6230 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6880,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z7017 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5071,(R Z7515 u82 82),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),Z6458,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z310,Z3861,(R Z7170 u122 122),Z310⟩,⟨Z1195,Z5236,Z7634,Z1195⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u53 Z2801 53),(R Z6686 u118 118),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z522,Z4834,(R Z7247 u74 74),Z522⟩,⟨Z1395,Z5369,(R (R Z7803 u116 116) u118 118),Z1395⟩,⟨Z2159,(R Z6114 u82 82),Z2159,Z2159⟩,⟨(R u53 Z3114 53),(R (R Z6800 u82 82) u116 116),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z666,Z4971,Z7366,Z666⟩,⟨Z1515,Z5495,Z1515,Z1515⟩,⟨Z2307,Z6288,Z2307,Z2307⟩,⟨Z3386,(R (R Z6911 u74 74) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z172,Z3663,(R Z7049 u74 74),Z172⟩,⟨(R (R Z1039 u82 82) u116 116),Z5120,(R (R Z7541 u82 82) u118 118),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1798,Z5749,Z1798,Z1798⟩,⟨(R u48 Z2463 48),Z6508,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z345,Z3883,(R Z7191 u74 74),Z345⟩,⟨(R u96 Z1235 96),Z5264,Z7665,(R u96 Z1235 96)⟩,⟨Z2020,Z5970,Z2020,Z2020⟩,⟨Z2865,Z6723,Z2865,Z2865⟩⟩,⟨⟨Z554,Z4906,(R (R Z7272 u74 74) u116 116),Z554⟩,⟨Z1413,Z5395,(R Z7845 u118 118),Z1413⟩,⟨Z2209,(R Z6152 u118 118),Z2209,Z2209⟩,⟨Z3167,(R Z6824 u118 118),Z3167,Z3167⟩⟩,⟨⟨(R Z718 u74 74),Z4990,Z7394,(R Z718 u74 74)⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,Z6334,Z2331,Z2331⟩,⟨Z3436,(R Z6941 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R (R Z7090 u82 82) u118 118),(R u65 Z225 65)⟩,⟨Z1105,Z5160,(R (R (R Z7558 u82 82) u118 118) u122 122),Z1105⟩,⟨(R u98 Z1857 98),Z5784,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2485 112),(R Z6590 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z372,Z4769,(R (R Z7211 u74 74) u82 82),Z372⟩,⟨Z1286,Z5291,(R Z7707 u118 118),Z1286⟩,⟨(R u48 Z2047 48),Z6024,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R (R Z6750 u74 74) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4930,(R (R Z7290 u74 74) u122 122),Z590⟩,⟨(R u96 Z1452 96),Z5427,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R Z6190 u74 74),Z2233,Z2233⟩,⟨Z3236,Z6856,Z3236,Z3236⟩⟩,⟨⟨Z748,Z5013,Z7435,Z748⟩,⟨(R u32 Z1581 32),Z5624,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2348,(R Z6374 u82 82),Z2348,Z2348⟩,⟨Z3464,Z6967,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3553,(R Z7003 u116 116),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u2 Z897 2),Z5058,(R Z7501 u82 82),(R u2 Z897 2)⟩,⟨(R u96 Z1643 96),Z5679,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z6426 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z287,Z3832,(R Z7142 u122 122),Z287⟩,⟨Z1180,Z5214,(R Z7606 u116 116),Z1180⟩,⟨(R u98 Z1951 98),Z5855,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u53 Z2742 53),Z6648,(R u53 Z2742 53),(R u53 Z2742 53)⟩⟩,⟨⟨(R u65 Z450 65),Z4811,(R Z7234 u74 74),(R u65 Z450 65)⟩,⟨Z1360,Z5344,Z7775,Z1360⟩,⟨Z2110,Z6086,Z2110,Z2110⟩,⟨Z3077,(R Z6779 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z648,Z4950,(R Z7338 u118 118),Z648⟩,⟨Z1502,Z5460,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6240 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z7030 u118 118),Z139⟩,⟨Z989,Z5089,(R Z7520 u82 82),Z989⟩,⟨(R u98 Z1749 98),Z5724,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2431 112),Z6466,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3866,(R Z7176 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z5242,Z7652,Z1199⟩,⟨Z1996,Z5872,Z1996,Z1996⟩,⟨Z2822,Z6698,Z2822,Z2822⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4853,(R (R Z7260 u74 74) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1401,Z5374,(R (R Z7809 u118 118) u122 122),Z1401⟩,⟨(R u98 Z2167 98),Z6122,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3121,(R Z6804 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z670,Z4975,(R Z7371 u116 116),Z670⟩,⟨Z1519,Z5499,Z1519,Z1519⟩,⟨Z2312,Z6298,Z2312,Z2312⟩,⟨Z3393,(R Z6915 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z176,Z3677,(R Z7054 u82 82),Z176⟩,⟨(R u53 Z1046 53),Z5127,(R Z7545 u82 82),(R u53 Z1046 53)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5757,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6524 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z349,Z4737,(R (R Z7196 u74 74) u116 116),Z349⟩,⟨(R u96 Z1242 96),Z5269,Z7672,(R u96 Z1242 96)⟩,⟨Z2026,Z5982,Z2026,Z2026⟩,⟨(R Z2890 u118 118),Z6727,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z558,Z4913,(R Z7276 u74 74),Z558⟩,⟨(R u32 Z1424 32),Z5409,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z6162,Z2218,Z2218⟩,⟨Z3182,Z6831,Z3182,Z3182⟩⟩,⟨⟨Z724,Z4994,(R Z7402 u82 82),Z724⟩,⟨(R u96 Z1558 96),Z5562,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z6344,Z2335,Z2335⟩,⟨Z3445,(R Z6950 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3741,(R Z7094 u82 82),(R u65 Z232 65)⟩,⟨Z1124,Z5178,(R Z7562 u82 82),Z1124⟩,⟨Z1873,Z5810,Z1873,Z1873⟩,⟨Z2647,Z6602,Z2647,Z2647⟩⟩,⟨⟨Z378,Z4778,(R Z7216 u74 74),Z378⟩,⟨(R (R Z1304 u81 81) u121 121),Z5303,(R Z7713 u118 118),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R Z6034 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6755 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4934,(R Z7308 u82 82),(R Z612 u74 74)⟩,⟨Z1463,Z5434,Z1463,Z1463⟩,⟨Z2238,(R Z6202 u74 74),Z2238,Z2238⟩,⟨Z3252,(R Z6860 u122 122),Z3252,Z3252⟩⟩,⟨⟨Z768,Z5019,(R Z7469 u118 118),Z768⟩,⟨(R u96 Z1601 96),Z5636,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3560,Z7008,(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5062,(R (R Z7506 u82 82) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5693,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6436,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3852,Z7151,(R Z294 u66 66)⟩,⟨Z1186,Z5219,Z7610,Z1186⟩,⟨Z1959,Z5860,Z1959,Z1959⟩,⟨Z2754,(R (R Z6662 u116 116) u122 122),Z2754,Z2754⟩⟩,⟨⟨Z471,Z4817,(R Z7239 u74 74),Z471⟩,⟨Z1376,Z5353,(R Z7783 u116 116),Z1376⟩,⟨(R (R Z2130 u97 97) u121 121),Z6094,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3101 u122 122),(R Z6788 u118 118),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z653,Z4958,Z7345,Z653⟩,⟨Z1507,Z5464,Z1507,Z1507⟩,⟨(R u112 Z2280 112),Z6260,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,(R Z6902 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3645,(R (R Z7039 u74 74) u82 82),(R u2 Z154 2)⟩,⟨Z999,Z5101,(R (R Z7533 u82 82) u116 116),Z999⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5741,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2435 112),Z6478,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z330,Z3875,(R Z7181 u74 74),Z330⟩,⟨(R u32 Z1210 32),Z5247,Z7656,(R u32 Z1210 32)⟩,⟨Z2007,Z5954,Z2007,Z2007⟩,⟨(R (R Z2835 u115 115) u117 117),Z6713,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z542,Z4870,(R Z7264 u74 74),Z542⟩,⟨Z1405,Z5378,Z7813,Z1405⟩,⟨Z2193,Z6136,Z2193,Z2193⟩,⟨(R (R Z3152 u117 117) u121 121),Z6811,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z692,Z4979,Z7375,Z692⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2317,Z6314,Z2317,Z2317⟩,⟨Z3399,Z6924,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z186,Z3699,Z7067,Z186⟩,⟨(R Z1089 u81 81),Z5140,(R (R Z7549 u82 82) u122 122),(R Z1089 u81 81)⟩,⟨Z1828,Z5765,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z6572,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z353,Z4754,(R (R Z7202 u74 74) u82 82),Z353⟩,⟨Z1254,Z5280,Z7684,Z1254⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2959,(R Z6731 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z562,Z4922,(R (R Z7281 u74 74) u116 116),Z562⟩,⟨(R u32 Z1431 32),Z5413,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,(R Z6174 u74 74),Z2225,Z2225⟩,⟨(R (R Z3206 u118 118) u122 122),Z6838,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z738,Z4999,(R (R Z7406 u82 82) u118 118),Z738⟩,⟨Z1572,Z5586,Z1572,Z1572⟩,⟨Z2340,(R Z6354 u82 82),Z2340,Z2340⟩,⟨Z3452,(R (R Z6954 u82 82) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,Z7109,(R u65 Z239 65)⟩,⟨(R (R Z1144 u82 82) u118 118),Z5186,(R Z7566 u82 82),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1901,Z5816,Z1901,Z1901⟩,⟨(R u53 (R u49 Z2682 49) 53),Z6614,(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩⟩,⟨⟨Z391,Z4785,(R (R Z7221 u74 74) u116 116),Z391⟩,⟨Z1315,Z5308,(R (R Z7718 u116 116) u118 118),Z1315⟩,⟨(R u112 Z2070 112),Z6044,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R (R Z6759 u74 74) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z617 u74 74),Z4938,(R Z7313 u82 82),(R Z617 u74 74)⟩,⟨Z1483,Z5438,Z1483,Z1483⟩,⟨Z2242,(R Z6207 u74 74),Z2242,Z2242⟩,⟨Z3261,Z6865,Z3261,Z3261⟩⟩,⟨⟨Z774,Z5030,Z7473,Z774⟩,⟨(R u96 Z1605 96),Z5647,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R Z6394 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,Z6980,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3572,Z7012,(R u65 Z117 65)⟩,⟨Z968,Z5067,(R Z7510 u82 82),Z968⟩,⟨(R u96 Z1651 96),Z5702,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z6444,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3857,(R (R Z7164 u118 118) u122 122),(R Z299 u66 66)⟩,⟨Z1191,Z5230,Z7614,Z1191⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u53 Z2791 53),(R Z6672 u116 116),(R u53 Z2791 53),(R u53 Z2791 53)⟩⟩,⟨⟨Z478,Z4824,(R (R Z7243 u74 74) u118 118),Z478⟩,⟨Z1385,Z5362,Z7792,Z1385⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6104 u74 74),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u53 Z3107 53),(R Z6795 u82 82),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z658,Z4967,(R Z7350 u122 122),Z658⟩,⟨Z1511,Z5470,Z1511,Z1511⟩,⟨(R u112 Z2287 112),(R Z6276 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,(R Z6906 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3654,(R Z7045 u74 74),Z158⟩,⟨Z1023,Z5109,(R Z7537 u82 82),Z1023⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5745,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6492,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z336,Z3879,(R Z7186 u74 74),Z336⟩,⟨(R u32 Z1219 32),Z5253,(R Z7661 u116 116),(R u32 Z1219 32)⟩,⟨Z2016,(R Z5962 u74 74),Z2016,Z2016⟩,⟨Z2841,(R Z6717 u82 82),Z2841,Z2841⟩⟩,⟨⟨Z546,Z4900,(R Z7268 u74 74),Z546⟩,⟨Z1409,Z5389,(R Z7823 u118 118),Z1409⟩,⟨Z2204,Z6144,Z2204,Z2204⟩,⟨(R (R Z3157 u117 117) u121 121),Z6818,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z697,Z4984,(R Z7380 u122 122),Z697⟩,⟨(R u32 Z1534 32),Z5522,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6322,Z2327,Z2327⟩,⟨Z3428,(R Z6932 u82 82),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3706,(R Z7084 u82 82),(R Z190 u66 66)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5145,(R (R Z7553 u82 82) u116 116),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u98 Z1845 98),Z5776,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2481 112),(R Z6582 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z359,Z4760,(R (R Z7207 u74 74) u82 82),Z359⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5286,Z7701,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6008 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6743 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z567,Z4926,(R (R Z7285 u74 74) u118 118),Z567⟩,⟨(R u96 Z1445 96),Z5418,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R (R Z6180 u74 74) u82 82),Z2229,Z2229⟩,⟨Z3211,(R Z6851 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z742,Z5004,(R Z7410 u82 82),Z742⟩,⟨(R u32 Z1576 32),Z5618,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2344,(R Z6368 u82 82),Z2344,Z2344⟩,⟨Z3458,(R Z6958 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3764,Z7114,Z261⟩,⟨Z1148,Z5197,(R Z7573 u118 118),Z1148⟩,⟨(R (R Z1920 u97 97) u117 117),Z5826,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2692 49) 53),Z6626,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨Z401,Z4800,(R Z7225 u74 74),Z401⟩,⟨Z1328,Z5321,(R (R Z7724 u118 118) u122 122),Z1328⟩,⟨(R u112 Z2076 112),Z6054,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6763 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z628,Z4942,(R Z7319 u82 82),Z628⟩,⟨Z1487,Z5442,Z1487,Z1487⟩,⟨(R u48 Z2249 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6873 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5036,(R Z7492 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z5652,Z1624,Z1624⟩,⟨(R u112 Z2376 112),Z6402,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3506,Z6985,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z6990,(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5055,(R (R Z7498 u82 82) u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5668,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z6420,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z277,Z3829,Z7137,Z277⟩,⟨Z1173,Z5208,(R Z7583 u118 118),Z1173⟩,⟨(R Z1946 u34 34),Z5837,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z6636 u118 118),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨(R u65 Z446 65),Z4808,(R Z7231 u74 74),(R u65 Z446 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z5340,Z7772,(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6074,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,(R Z6774 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z645,Z4947,(R Z7327 u118 118),Z645⟩,⟨Z1498,Z5456,Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R Z6232 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6882 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7019 u122 122),(R u65 Z128 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5072,(R (R Z7517 u82 82) u118 118),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z6460,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z320,Z3862,(R Z7173 u74 74),Z320⟩,⟨Z1196,Z5237,Z7635,Z1196⟩,⟨Z1993,Z5869,Z1993,Z1993⟩,⟨(R u53 Z2802 53),(R Z6688 u118 118),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨Z531,Z4836,(R Z7257 u74 74),Z531⟩,⟨Z1396,Z5370,(R Z7804 u116 116),Z1396⟩,⟨(R Z2161 u34 34),(R Z6116 u82 82),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3115,(R (R Z6801 u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z667,Z4972,(R Z7367 u122 122),Z667⟩,⟨Z1516,Z5496,Z1516,Z1516⟩,⟨Z2309,Z6290,Z2309,Z2309⟩,⟨Z3388,(R (R Z6912 u74 74) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z173,Z3665,(R (R Z7050 u74 74) u122 122),Z173⟩,⟨(R Z1040 u116 116),Z5122,(R Z7542 u82 82),(R Z1040 u116 116)⟩,⟨Z1800,Z5750,Z1800,Z1800⟩,⟨(R u48 Z2466 48),(R Z6512 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z346,Z3884,(R Z7193 u74 74),Z346⟩,⟨(R u96 Z1236 96),Z5265,Z7666,(R u96 Z1236 96)⟩,⟨Z2022,(R Z5974 u82 82),Z2022,Z2022⟩,⟨Z2876,Z6724,Z2876,Z2876⟩⟩,⟨⟨Z555,Z4907,(R (R Z7273 u74 74) u118 118),Z555⟩,⟨(R u32 Z1414 32),Z5404,(R (R Z7847 u118 118) u122 122),(R u32 Z1414 32)⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨Z3175,Z6825,Z3175,Z3175⟩⟩,⟨⟨(R Z720 u74 74),Z4991,(R Z7398 u82 82),(R Z720 u74 74)⟩,⟨(R u96 Z1549 96),Z5548,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6336,Z2332,Z2332⟩,⟨Z3437,(R Z6946 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3724,(R Z7091 u82 82),(R u65 Z226 65)⟩,⟨Z1114,Z5164,(R (R Z7559 u82 82) u118 118),Z1114⟩,⟨(R u98 Z1859 98),Z5785,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2487 112),Z6596,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z374,Z4773,(R (R (R Z7212 u74 74) u82 82) u122 122),Z374⟩,⟨Z1292,Z5298,Z7708,Z1292⟩,⟨(R u48 Z2048 48),Z6026,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R Z6751 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z591,Z4931,(R (R Z7291 u74 74) u122 122),Z591⟩,⟨(R u96 Z1456 96),Z5431,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R Z6192 u74 74),Z2235,Z2235⟩,⟨Z3248,(R Z6857 u116 116),Z3248,Z3248⟩⟩,⟨⟨Z749,Z5014,Z7437,Z749⟩,⟨(R u32 Z1582 32),Z5628,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R (R Z6378 u82 82) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3465,Z6969,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3555,(R Z7004 u118 118),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z905 u17 17) u50 50),Z5059,(R Z7503 u82 82),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5681,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2399,(R Z6428 u116 116),Z2399,Z2399⟩⟩,⟨⟨Z288,Z3842,Z7144,Z288⟩,⟨Z1181,Z5215,(R Z7607 u118 118),Z1181⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨Z2748,Z6652,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z452 65),Z4812,(R (R Z7235 u74 74) u122 122),(R u65 Z452 65)⟩,⟨Z1363,Z5345,(R Z7776 u116 116),Z1363⟩,⟨Z2113,Z6088,Z2113,Z2113⟩,⟨Z3078,Z6781,Z3078,Z3078⟩⟩,⟨⟨Z650,Z4951,Z7339,Z650⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨(R u112 Z2274 112),Z6244,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3324,Z6894,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7031 u122 122),Z141⟩,⟨Z990,Z5091,(R Z7521 u82 82),Z990⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5726,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2432 112),Z6468,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3868,(R Z7177 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1200,Z5243,Z7653,Z1200⟩,⟨Z2002,Z5883,Z2002,Z2002⟩,⟨Z2823,Z6700,Z2823,Z2823⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4854,(R Z7261 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨Z1402,Z5375,(R Z7810 u118 118),Z1402⟩,⟨(R (R Z2185 u74 74) u122 122),Z6124,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u53 Z3125 53),(R Z6805 u82 82),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨Z671,Z4976,(R Z7372 u118 118),Z671⟩,⟨(R u32 Z1520 32),Z5503,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3394,(R Z6916 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z177,Z3679,Z7061,Z177⟩,⟨(R (R Z1063 u5 5) u17 17),Z5133,(R (R Z7546 u82 82) u116 116),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5759,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6528,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z350,Z4743,(R (R Z7197 u74 74) u118 118),Z350⟩,⟨(R u96 Z1244 96),Z5277,(R Z7678 u118 118),(R u96 Z1244 96)⟩,⟨Z2027,Z5986,Z2027,Z2027⟩,⟨(R Z2891 u116 116),(R Z6728 u122 122),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z559,Z4915,(R Z7277 u74 74),Z559⟩,⟨(R u32 Z1425 32),Z5410,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z6164,Z2219,Z2219⟩,⟨Z3184,(R Z6834 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z735,Z4995,(R Z7403 u82 82),Z735⟩,⟨(R u96 Z1559 96),Z5563,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨Z3446,(R Z6951 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,Z7099,(R u65 Z233 65)⟩,⟨Z1129,Z5183,(R Z7563 u82 82),Z1129⟩,⟨(R u53 Z1885 53),Z5811,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2648,(R Z6606 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z379,Z4779,(R Z7218 u74 74),Z379⟩,⟨(R (R Z1305 u81 81) u121 121),Z5304,Z7714,(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R Z6035 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6756 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4935,(R Z7309 u82 82),(R Z613 u74 74)⟩,⟨Z1466,Z5435,Z1466,Z1466⟩,⟨Z2239,(R Z6203 u74 74),Z2239,Z2239⟩,⟨Z3255,Z6861,Z3255,Z3255⟩⟩,⟨⟨Z771,Z5020,Z7470,Z771⟩,⟨(R u96 Z1602 96),Z5637,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z6388 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3493,Z6975,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3561,Z7009,(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5063,(R (R Z7507 u82 82) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5694,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R Z6438 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3854,(R Z7153 u118 118),(R Z295 u66 66)⟩,⟨Z1187,Z5220,Z7611,Z1187⟩,⟨(R u98 Z1963 98),Z5861,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2787,(R (R Z6664 u116 116) u122 122),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4819,(R Z7240 u74 74),Z472⟩,⟨Z1379,Z5357,(R Z7785 u116 116),Z1379⟩,⟨(R Z2131 u97 97),Z6098,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3103 u116 116),Z6791,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z654,Z4959,(R Z7347 u116 116),Z654⟩,⟨Z1508,Z5467,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z6268,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R (R Z6903 u74 74) u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3647,(R Z7041 u74 74),(R u2 Z155 2)⟩,⟨Z1005,Z5104,(R (R Z7534 u82 82) u118 118),Z1005⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6480,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z333,Z3876,(R (R Z7182 u74 74) u116 116),Z333⟩,⟨(R u32 Z1212 32),Z5248,Z7658,(R u32 Z1212 32)⟩,⟨Z2009,Z5956,Z2009,Z2009⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6714 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z543,Z4875,(R Z7265 u74 74),Z543⟩,⟨Z1406,Z5379,Z7814,Z1406⟩,⟨Z2201,Z6138,Z2201,Z2201⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6813 u118 118),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z693,Z4981,Z7376,Z693⟩,⟨(R u32 Z1530 32),Z5513,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,Z6315,Z2318,Z2318⟩,⟨Z3424,Z6925,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z187,Z3701,(R Z7068 u82 82),Z187⟩,⟨(R (R Z1090 u81 81) u117 117),Z5142,(R Z7550 u82 82),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1840 u34 34),Z5766,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2478 112),Z6574,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z354,Z4755,(R (R Z7203 u74 74) u82 82),Z354⟩,⟨Z1255,Z5282,Z7697,Z1255⟩,⟨(R u48 Z2032 48),Z6002,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R Z6734 u82 82),Z2962,Z2962⟩⟩,⟨⟨Z563,Z4923,(R (R Z7282 u74 74) u116 116),Z563⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R Z6175 u74 74),Z2226,Z2226⟩,⟨(R Z3207 u122 122),Z6848,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z739,Z5000,(R Z7407 u82 82),Z739⟩,⟨(R u32 Z1573 32),Z5597,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R Z6356 u82 82),Z2341,Z2341⟩,⟨Z3454,(R Z6955 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z244,Z3761,Z7110,Z244⟩,⟨(R Z1145 u118 118),Z5189,Z7569,(R Z1145 u118 118)⟩,⟨Z1906,Z5823,Z1906,Z1906⟩,⟨(R u53 (R u49 Z2686 49) 53),Z6616,(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩⟩,⟨⟨Z392,Z4789,(R (R Z7222 u74 74) u118 118),Z392⟩,⟨Z1316,Z5309,(R (R Z7720 u116 116) u122 122),Z1316⟩,⟨(R u112 Z2071 112),(R Z6046 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R Z6760 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z618,Z4939,(R (R Z7315 u82 82) u118 118),Z618⟩,⟨Z1484,Z5439,Z1484,Z1484⟩,⟨(R u48 Z2243 48),(R (R Z6210 u74 74) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3262,(R Z6866 u122 122),Z3262,Z3262⟩⟩,⟨⟨Z775,Z5033,(R Z7482 u118 118),Z775⟩,⟨(R u96 Z1606 96),Z5648,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R Z6396 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3501,Z6981,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3579,(R Z7013 u122 122),(R u65 Z118 65)⟩,⟨Z970,Z5068,(R Z7511 u82 82),Z970⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z6446,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z300,Z3858,(R Z7166 u118 118),Z300⟩,⟨Z1192,Z5233,(R Z7615 u122 122),Z1192⟩,⟨Z1983,Z5865,Z1983,Z1983⟩,⟨Z2795,(R Z6676 u118 118),Z2795,Z2795⟩⟩,⟨⟨Z512,Z4825,(R Z7244 u74 74),Z512⟩,⟨Z1388,Z5363,(R Z7794 u122 122),Z1388⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨Z3108,(R Z6797 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z660,Z4968,Z7362,Z660⟩,⟨Z1512,Z5480,Z1512,Z1512⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨Z3341,(R Z6908 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z159,Z3656,(R Z7046 u74 74),Z159⟩,⟨(R Z1036 u82 82),Z5110,(R Z7538 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5746,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6500,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z342,Z3880,(R Z7187 u74 74),Z342⟩,⟨(R u32 Z1221 32),Z5260,(R Z7662 u118 118),(R u32 Z1221 32)⟩,⟨Z2017,(R Z5963 u74 74),Z2017,Z2017⟩,⟨Z2843,Z6719,Z2843,Z2843⟩⟩,⟨⟨Z548,Z4903,(R (R Z7269 u74 74) u122 122),Z548⟩,⟨Z1410,Z5391,(R Z7826 u118 118),Z1410⟩,⟨Z2205,(R Z6146 u116 116),Z2205,Z2205⟩,⟨Z3158,Z6820,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4985,Z7382,Z705⟩,⟨(R u32 Z1535 32),Z5536,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6324,Z2328,Z2328⟩,⟨Z3430,Z6934,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3708,(R Z7086 u82 82),(R Z191 u66 66)⟩,⟨Z1095,Z5146,(R (R Z7555 u82 82) u116 116),Z1095⟩,⟨(R u98 Z1846 98),Z5778,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2482 112),(R Z6584 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z360,Z4762,(R (R Z7208 u74 74) u82 82),Z360⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5287,(R Z7702 u122 122),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6014,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6744,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z581,Z4927,(R (R Z7286 u74 74) u118 118),Z581⟩,⟨(R u96 Z1446 96),Z5422,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,(R Z6182 u74 74),Z2230,Z2230⟩,⟨Z3222,Z6852,Z3222,Z3222⟩⟩,⟨⟨Z745,Z5006,Z7412,Z745⟩,⟨(R u32 Z1578 32),Z5620,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2345,(R Z6369 u82 82),Z2345,Z2345⟩,⟨Z3460,Z6959,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3793,(R Z7115 u122 122),Z262⟩,⟨Z1160,Z5198,Z7574,Z1160⟩,⟨(R (R Z1922 u97 97) u117 117),Z5827,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2693 49) 53),Z6628,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨Z403,Z4802,(R Z7226 u74 74),Z403⟩,⟨Z1333,Z5323,(R Z7726 u118 118),Z1333⟩,⟨Z2079,Z6056,Z2079,Z2079⟩,⟨(R Z3048 u121 121),(R Z6765 u82 82),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z634,Z4943,Z7320,Z634⟩,⟨Z1488,Z5448,Z1488,Z1488⟩,⟨(R u48 Z2253 48),(R Z6220 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6874 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5042,(R Z7493 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5657,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6404,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3515,(R Z6986 u116 116),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3533,Z6991,(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5056,(R Z7499 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1638 32),Z5669,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z6422,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z282,Z3830,(R Z7139 u116 116),Z282⟩,⟨Z1175,Z5209,(R Z7600 u118 118),Z1175⟩,⟨Z1948,Z5849,Z1948,Z1948⟩,⟨(R u53 Z2736 53),Z6640,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z447 65),Z4809,(R (R Z7232 u74 74) u116 116),(R u65 Z447 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z5342,(R Z7773 u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6080 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3054,Z6775,Z3054,Z3054⟩⟩,⟨⟨Z646,Z4948,Z7334,Z646⟩,⟨Z1499,Z5458,Z1499,Z1499⟩,⟨(R u48 Z2261 48),Z6236,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6884 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7023 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5075,(R Z7518 u82 82),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5713,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z6462,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3863,(R (R Z7174 u74 74) u82 82),(R (R Z321 u3 3) u5 5)⟩,⟨Z1197,Z5238,Z7636,Z1197⟩,⟨Z1994,Z5870,Z1994,Z1994⟩,⟨Z2807,(R Z6692 u122 122),Z2807,Z2807⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4839,(R Z7258 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨Z1397,Z5371,(R Z7807 u116 116),Z1397⟩,⟨(R Z2162 u34 34),Z6118,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u53 Z3119 53),(R Z6802 u82 82),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z668,Z4973,Z7368,Z668⟩,⟨Z1517,Z5497,Z1517,Z1517⟩,⟨Z2310,Z6292,Z2310,Z2310⟩,⟨Z3390,(R Z6913 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z174,Z3672,(R Z7051 u74 74),Z174⟩,⟨(R (R Z1041 u82 82) u116 116),Z5123,(R (R Z7543 u82 82) u122 122),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R u48 Z2471 48),(R Z6516 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z347,Z3885,(R Z7194 u74 74),Z347⟩,⟨(R u96 Z1238 96),Z5266,(R Z7667 u116 116),(R u96 Z1238 96)⟩,⟨Z2024,(R Z5976 u82 82),Z2024,Z2024⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6725 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z556,Z4910,(R Z7274 u74 74),Z556⟩,⟨(R u32 Z1419 32),Z5405,(R Z7848 u118 118),(R u32 Z1419 32)⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨Z3180,Z6828,Z3180,Z3180⟩⟩,⟨⟨Z721,Z4992,(R Z7399 u82 82),Z721⟩,⟨(R u96 Z1556 96),Z5560,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R Z6338 u122 122),Z2333,Z2333⟩,⟨Z3439,(R Z6947 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,(R (R Z7092 u82 82) u122 122),(R u65 Z227 65)⟩,⟨Z1119,Z5167,(R (R Z7560 u82 82) u118 118),Z1119⟩,⟨(R Z1869 u116 116),Z5787,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2645,Z6598,Z2645,Z2645⟩⟩,⟨⟨Z375,Z4774,(R (R Z7213 u74 74) u82 82),Z375⟩,⟨(R Z1301 u81 81),Z5300,Z7711,(R Z1301 u81 81)⟩,⟨(R u48 Z2050 48),Z6030,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R Z6752 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z600,Z4932,(R Z7293 u82 82),Z600⟩,⟨(R u96 Z1457 96),Z5432,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,(R Z6198 u74 74),Z2236,Z2236⟩,⟨Z3249,(R Z6858 u118 118),Z3249,Z3249⟩⟩,⟨⟨Z761,Z5015,(R Z7438 u116 116),Z761⟩,⟨(R u96 Z1599 96),Z5630,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R Z6380 u82 82) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3467,Z6971,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3557,Z7005,(R u2 (R u1 Z38 1) 2)⟩,⟨Z936,Z5060,(R Z7504 u82 82),Z936⟩,⟨(R u96 Z1645 96),Z5684,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R Z6430 u118 118),Z2401,Z2401⟩⟩,⟨⟨Z289,Z3847,(R Z7147 u118 118),Z289⟩,⟨Z1184,Z5216,Z7608,Z1184⟩,⟨(R u98 Z1955 98),Z5857,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2749,(R (R Z6656 u116 116) u118 118),Z2749,Z2749⟩⟩,⟨⟨(R Z455 u74 74),Z4815,(R Z7236 u74 74),(R Z455 u74 74)⟩,⟨Z1374,Z5348,(R Z7779 u122 122),Z1374⟩,⟨Z2116,(R Z6090 u122 122),Z2116,Z2116⟩,⟨(R (R Z3099 u116 116) u122 122),Z6784,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z651,Z4952,Z7342,Z651⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨(R u112 Z2275 112),Z6248,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3620,Z7032,(R u2 Z152 2)⟩,⟨Z992,Z5092,(R Z7531 u82 82),Z992⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5729,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u112 Z2433 112),(R Z6472 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z328,Z3873,(R Z7179 u74 74),Z328⟩,⟨(R u32 Z1206 32),Z5244,(R Z7654 u116 116),(R u32 Z1206 32)⟩,⟨Z2004,(R Z5930 u116 116),Z2004,Z2004⟩,⟨Z2833,(R Z6704 u122 122),Z2833,Z2833⟩⟩,⟨⟨Z539,Z4860,(R (R Z7262 u74 74) u122 122),Z539⟩,⟨Z1403,Z5376,(R Z7811 u118 118),Z1403⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨Z3134,Z6806,Z3134,Z3134⟩⟩,⟨⟨Z676,Z4977,Z7373,Z676⟩,⟨(R u32 Z1521 32),Z5504,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6304,Z2314,Z2314⟩,⟨Z3395,(R Z6918 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z184,Z3680,(R Z7063 u118 118),Z184⟩,⟨Z1070,Z5137,(R (R Z7547 u82 82) u118 118),Z1070⟩,⟨(R (R Z1817 u97 97) u115 115),Z5760,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),Z6532,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z351,Z4745,(R Z7198 u74 74),Z351⟩,⟨(R u96 Z1245 96),Z5278,(R Z7680 u118 118),(R u96 Z1245 96)⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨(R (R Z2892 u116 116) u118 118),Z6729,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z560,Z4916,(R (R (R Z7278 u74 74) u116 116) u118 118),Z560⟩,⟨(R u32 Z1426 32),Z5411,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3194,Z6835,Z3194,Z3194⟩⟩,⟨⟨Z736,Z4996,(R Z7404 u82 82),Z736⟩,⟨(R u96 Z1560 96),Z5581,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R Z6350 u82 82),Z2338,Z2338⟩,⟨Z3447,(R Z6952 u82 82),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3758,(R Z7102 u118 118),(R u65 Z237 65)⟩,⟨(R Z1142 u82 82),Z5184,(R (R Z7564 u82 82) u122 122),(R Z1142 u82 82)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5813,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6608 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z4782,(R Z7219 u74 74),Z380⟩,⟨(R (R Z1306 u81 81) u121 121),Z5305,(R Z7715 u122 122),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6036 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6757 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4936,(R Z7311 u82 82),(R Z614 u74 74)⟩,⟨Z1476,Z5436,Z1476,Z1476⟩,⟨Z2240,(R Z6204 u74 74),Z2240,Z2240⟩,⟨Z3258,Z6862,Z3258,Z3258⟩⟩,⟨⟨Z772,Z5028,(R Z7471 u122 122),Z772⟩,⟨(R u96 Z1603 96),Z5643,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z6390 u82 82) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3495,(R Z6977 u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7010 u116 116),(R u65 Z115 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5064,(R Z7508 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5695,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R Z6440 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3855,Z7157,(R Z296 u66 66)⟩,⟨Z1189,Z5225,(R Z7612 u116 116),Z1189⟩,⟨(R u98 Z1968 98),Z5862,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u53 Z2789 53),(R Z6668 u116 116),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨Z475,Z4820,(R Z7241 u74 74),Z475⟩,⟨Z1380,Z5359,(R Z7787 u118 118),Z1380⟩,⟨(R (R Z2133 u97 97) u121 121),Z6100,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z6793 u82 82),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z656,Z4960,(R Z7348 u118 118),Z656⟩,⟨Z1509,Z5468,Z1509,Z1509⟩,⟨(R u112 Z2285 112),(R Z6272 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,(R Z6904 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3649,(R Z7042 u74 74),(R u2 Z156 2)⟩,⟨Z1015,Z5106,(R Z7535 u82 82),Z1015⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6486,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z334,Z3877,(R (R Z7183 u74 74) u118 118),Z334⟩,⟨(R u32 Z1216 32),Z5250,Z7659,(R u32 Z1216 32)⟩,⟨Z2014,Z5958,Z2014,Z2014⟩,⟨(R Z2838 u115 115),Z6715,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z544,Z4877,(R (R Z7266 u74 74) u116 116),Z544⟩,⟨Z1407,Z5380,(R Z7816 u122 122),Z1407⟩,⟨Z2202,Z6140,Z2202,Z2202⟩,⟨(R Z3155 u117 117),Z6814,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z694,Z4982,(R Z7377 u116 116),Z694⟩,⟨(R u32 Z1531 32),Z5519,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3425,(R Z6926 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3703,(R Z7082 u82 82),(R Z188 u66 66)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5143,(R Z7551 u82 82),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1843,Z5767,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6576,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z356,Z4757,(R (R Z7204 u74 74) u82 82),Z356⟩,⟨(R (R Z1275 u9 9) u17 17),Z5283,Z7698,(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),Z6004,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,Z6736,Z2965,Z2965⟩⟩,⟨⟨Z564,Z4924,(R (R Z7283 u74 74) u118 118),Z564⟩,⟨(R u96 Z1440 96),Z5416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,(R Z6176 u74 74),Z2227,Z2227⟩,⟨(R Z3208 u118 118),Z6849,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z740,Z5001,(R (R Z7408 u82 82) u122 122),Z740⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,(R Z6358 u82 82),Z2342,Z2342⟩,⟨Z3455,(R (R Z6956 u82 82) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z7111,Z247⟩,⟨(R (R Z1146 u82 82) u118 118),Z5192,Z7570,(R (R Z1146 u82 82) u118 118)⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨(R u53 (R u49 Z2687 49) 53),(R Z6618 u122 122),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩⟩,⟨⟨Z395,Z4797,(R Z7223 u74 74),Z395⟩,⟨Z1317,Z5312,(R Z7722 u116 116),Z1317⟩,⟨(R u112 Z2073 112),(R Z6048 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R (R Z6761 u74 74) u122 122),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4940,(R Z7316 u82 82),Z621⟩,⟨Z1485,Z5440,Z1485,Z1485⟩,⟨(R u48 Z2247 48),(R (R Z6212 u74 74) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,Z6868,Z3264,Z3264⟩⟩,⟨⟨Z777,Z5034,(R Z7489 u82 82),Z777⟩,⟨(R u96 Z1607 96),Z5649,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R Z6398 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3589,Z7014,(R u65 Z125 65)⟩,⟨Z979,Z5069,(R Z7513 u82 82),Z979⟩,⟨(R u96 Z1653 96),Z5705,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),Z6448,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z308,Z3859,(R Z7167 u122 122),Z308⟩,⟨Z1193,Z5234,(R Z7623 u118 118),Z1193⟩,⟨Z1984,Z5866,Z1984,Z1984⟩,⟨Z2796,(R (R Z6680 u118 118) u122 122),Z2796,Z2796⟩⟩,⟨⟨Z518,Z4829,(R (R Z7245 u74 74) u122 122),Z518⟩,⟨Z1390,Z5365,(R Z7798 u118 118),Z1390⟩,⟨Z2146,Z6110,Z2146,Z2146⟩,⟨Z3109,(R Z6798 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z663,Z4969,Z7363,Z663⟩,⟨Z1513,Z5483,Z1513,Z1513⟩,⟨Z2305,(R Z6282 u122 122),Z2305,Z2305⟩,⟨Z3384,(R Z6909 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3658,(R (R Z7047 u74 74) u116 116),Z160⟩,⟨(R (R Z1037 u82 82) u116 116),Z5116,(R Z7539 u82 82),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5747,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2459 48),Z6502,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z343,Z3881,(R (R Z7188 u74 74) u82 82),Z343⟩,⟨(R u96 Z1229 96),Z5262,Z7663,(R u96 Z1229 96)⟩,⟨Z2018,(R Z5964 u74 74),Z2018,Z2018⟩,⟨Z2844,Z6720,Z2844,Z2844⟩⟩,⟨⟨Z550,Z4904,(R Z7270 u74 74),Z550⟩,⟨Z1411,Z5393,Z7829,Z1411⟩,⟨Z2206,(R Z6148 u116 116),Z2206,Z2206⟩,⟨Z3163,Z6821,Z3163,Z3163⟩⟩,⟨⟨Z706,Z4987,(R Z7388 u118 118),Z706⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R Z6328 u116 116),Z2329,Z2329⟩,⟨Z3433,Z6937,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3710,(R Z7087 u82 82),(R Z193 u66 66)⟩,⟨Z1101,Z5147,(R (R Z7556 u82 82) u116 116),Z1101⟩,⟨(R u98 Z1848 98),Z5779,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2483 112),Z6586,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z365,Z4763,(R (R (R Z7209 u74 74) u82 82) u116 116),Z365⟩,⟨Z1281,Z5289,Z7703,Z1281⟩,⟨(R u48 Z2044 48),(R Z6018 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z6748 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z587,Z4928,(R (R Z7287 u74 74) u122 122),Z587⟩,⟨(R u96 Z1450 96),Z5423,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,(R Z6186 u74 74),Z2231,Z2231⟩,⟨Z3234,(R Z6853 u122 122),Z3234,Z3234⟩⟩,⟨⟨Z746,Z5007,Z7427,Z746⟩,⟨(R u32 Z1579 32),Z5621,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2346,(R Z6370 u82 82),Z2346,Z2346⟩,⟨Z3462,Z6960,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3799,Z7117,Z263⟩,⟨Z1161,Z5202,Z7577,Z1161⟩,⟨(R (R Z1923 u97 97) u117 117),Z5832,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z6630 u116 116),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨Z404,Z4803,(R Z7227 u74 74),Z404⟩,⟨(R (R Z1354 u74 74) u82 82),Z5325,(R Z7727 u122 122),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨(R (R Z3049 u115 115) u121 121),Z6771,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4944,Z7321,(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z5453,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R (R Z6224 u74 74) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6876 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5044,(R Z7494 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5658,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6408,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3521,(R Z6987 u118 118),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3536,Z7001,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u2 Z895 2),Z5057,(R Z7500 u82 82),(R u2 Z895 2)⟩,⟨(R u32 Z1642 32),Z5671,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6424,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z283,Z3831,(R Z7140 u118 118),Z283⟩,⟨Z1178,Z5211,Z7601,Z1178⟩,⟨(R Z1950 u34 34),Z5852,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u53 Z2737 53),Z6646,(R u53 Z2737 53),(R u53 Z2737 53)⟩⟩,⟨⟨(R u65 Z449 65),Z4810,(R (R Z7233 u74 74) u118 118),(R u65 Z449 65)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5343,Z7774,(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6084 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R Z6776 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z647,Z4949,Z7335,Z647⟩,⟨Z1501,Z5459,Z1501,Z1501⟩,⟨(R u112 Z2269 112),(R Z6238 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z6887 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7027 u118 118),(R u65 Z130 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5078,(R (R Z7519 u82 82) u122 122),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),Z6464,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3864,(R Z7175 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨Z1198,Z5240,(R Z7638 u118 118),Z1198⟩,⟨Z1995,Z5871,Z1995,Z1995⟩,⟨Z2821,Z6696,Z2821,Z2821⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4848,(R (R Z7259 u74 74) u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨Z1400,Z5372,(R Z7808 u118 118),Z1400⟩,⟨(R u98 Z2164 98),Z6120,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u53 Z3120 53),(R (R Z6803 u82 82) u122 122),(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z669,Z4974,Z7369,Z669⟩,⟨Z1518,Z5498,Z1518,Z1518⟩,⟨Z2311,(R Z6294 u82 82),Z2311,Z2311⟩,⟨Z3392,(R (R Z6914 u74 74) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z175,Z3675,(R Z7052 u74 74),Z175⟩,⟨Z1042,Z5126,(R Z7544 u82 82),Z1042⟩,⟨(R (R Z1812 u97 97) u115 115),Z5752,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6520,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z348,Z3886,(R Z7195 u74 74),Z348⟩,⟨(R u96 Z1241 96),Z5267,(R Z7670 u122 122),(R u96 Z1241 96)⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z6726 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z557,Z4911,(R (R Z7275 u74 74) u122 122),Z557⟩,⟨(R u32 Z1420 32),Z5408,Z7851,(R u32 Z1420 32)⟩,⟨Z2217,(R Z6160 u122 122),Z2217,Z2217⟩,⟨Z3181,Z6830,Z3181,Z3181⟩⟩,⟨⟨(R Z723 u74 74),Z4993,(R Z7400 u82 82),(R Z723 u74 74)⟩,⟨(R u96 Z1557 96),Z5561,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z6340 u122 122),Z2334,Z2334⟩,⟨Z3443,(R Z6948 u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3735,(R Z7093 u82 82),(R u65 Z231 65)⟩,⟨Z1121,Z5173,(R (R Z7561 u82 82) u122 122),Z1121⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨Z2646,Z6600,Z2646,Z2646⟩⟩,⟨⟨Z377,Z4775,(R (R Z7214 u74 74) u82 82),Z377⟩,⟨(R (R Z1302 u81 81) u121 121),Z5301,(R Z7712 u116 116),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z6032,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6753 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z611,Z4933,(R Z7307 u82 82),Z611⟩,⟨(R u96 Z1458 96),Z5433,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,(R Z6201 u74 74),Z2237,Z2237⟩,⟨Z3251,Z6859,Z3251,Z3251⟩⟩,⟨⟨Z764,Z5018,(R Z7468 u116 116),Z764⟩,⟨(R u96 Z1600 96),Z5634,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z6382 u82 82) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3559,Z7007,(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z958 u17 17) u51 51),Z5061,(R Z7505 u82 82),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5692,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),(R Z6432 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z293,Z3848,Z7148,Z293⟩,⟨Z1185,Z5217,(R Z7609 u122 122),Z1185⟩,⟨(R u98 Z1957 98),Z5859,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2750,(R Z6660 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u2 Z470 2),Z4816,(R Z7237 u74 74),(R u2 Z470 2)⟩,⟨Z1375,Z5350,(R (R Z7782 u116 116) u118 118),Z1375⟩,⟨Z2122,(R Z6092 u122 122),Z2122,Z2122⟩,⟨(R (R Z3100 u116 116) u122 122),Z6786,(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z652,Z4953,Z7344,Z652⟩,⟨Z1505,Z5463,Z1505,Z1505⟩,⟨(R u112 Z2279 112),Z6252,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,(R Z6901 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3644,Z7036,(R u2 Z153 2)⟩,⟨Z993,Z5095,(R Z7532 u82 82),Z993⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5738,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u112 Z2434 112),(R Z6476 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z329,Z3874,(R Z7180 u74 74),Z329⟩,⟨(R u32 Z1209 32),Z5245,(R Z7655 u118 118),(R u32 Z1209 32)⟩,⟨Z2006,(R Z5934 u118 118),Z2006,Z2006⟩,⟨(R (R Z2834 u115 115) u117 117),Z6712,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z541,Z4868,(R Z7263 u74 74),Z541⟩,⟨Z1404,Z5377,(R Z7812 u122 122),Z1404⟩,⟨Z2192,Z6134,Z2192,Z2192⟩,⟨Z3147,Z6810,Z3147,Z3147⟩⟩,⟨⟨Z690,Z4978,(R Z7374 u122 122),Z690⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6308,Z2315,Z2315⟩,⟨Z3397,Z6921,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z185,Z3697,Z7066,Z185⟩,⟨Z1082,Z5138,(R Z7548 u82 82),Z1082⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6570,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z352,Z4751,(R Z7200 u74 74),Z352⟩,⟨(R u96 Z1247 96),Z5279,(R Z7681 u118 118),(R u96 Z1247 96)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z2958,Z6730,Z2958,Z2958⟩⟩,⟨⟨Z561,Z4921,(R (R (R Z7280 u74 74) u116 116) u122 122),Z561⟩,⟨(R u32 Z1430 32),Z5412,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R Z6170 u74 74),Z2224,Z2224⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z6836 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z737,Z4997,(R (R Z7405 u82 82) u116 116),Z737⟩,⟨(R u96 Z1561 96),Z5583,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,(R Z6352 u82 82),Z2339,Z2339⟩,⟨Z3451,(R (R Z6953 u82 82) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,Z7106,(R u65 Z238 65)⟩,⟨(R (R Z1143 u82 82) u118 118),Z5185,(R (R Z7565 u82 82) u122 122),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1899,Z5815,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6612 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z4784,(R Z7220 u74 74),Z386⟩,⟨Z1307,Z5306,Z7717,Z1307⟩,⟨(R u112 Z2067 112),Z6040,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R (R Z6758 u74 74) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z616,Z4937,(R Z7312 u82 82),Z616⟩,⟨Z1482,Z5437,Z1482,Z1482⟩,⟨Z2241,(R Z6206 u74 74),Z2241,Z2241⟩,⟨Z3260,(R Z6864 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z773,Z5029,Z7472,Z773⟩,⟨(R u96 Z1604 96),Z5645,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R (R Z6392 u82 82) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3498,Z6978,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3566,(R Z7011 u118 118),(R u65 Z116 65)⟩,⟨Z967,Z5065,(R (R Z7509 u82 82) u122 122),Z967⟩,⟨(R u96 Z1650 96),Z5697,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z6442,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3856,(R Z7163 u118 118),(R Z298 u66 66)⟩,⟨Z1190,Z5229,(R Z7613 u118 118),Z1190⟩,⟨(R Z1974 u118 118),Z5863,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2790 53),(R Z6670 u116 116),(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R u2 Z477 2),Z4821,(R (R Z7242 u74 74) u116 116),(R u2 Z477 2)⟩,⟨Z1381,Z5360,(R Z7791 u122 122),Z1381⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6102 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3105,(R Z6794 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z657,Z4966,Z7349,Z657⟩,⟨Z1510,Z5469,Z1510,Z1510⟩,⟨(R u112 Z2286 112),(R Z6274 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,(R Z6905 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3651,(R Z7044 u74 74),(R u2 Z157 2)⟩,⟨Z1021,Z5107,(R (R Z7536 u82 82) u122 122),Z1021⟩,⟨(R (R Z1787 u3 3) u33 33),Z5744,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),Z6488,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z335,Z3878,(R Z7184 u74 74),Z335⟩,⟨(R u32 Z1218 32),Z5252,Z7660,(R u32 Z1218 32)⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨(R (R Z2839 u115 115) u117 117),Z6716,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z545,Z4878,(R (R Z7267 u74 74) u118 118),Z545⟩,⟨Z1408,Z5381,Z7817,Z1408⟩,⟨Z2203,Z6142,Z2203,Z2203⟩,⟨(R (R Z3156 u117 117) u121 121),Z6816,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z695,Z4983,(R Z7378 u118 118),Z695⟩,⟨(R u32 Z1532 32),Z5521,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨Z3427,Z6928,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3704,(R Z7083 u82 82),(R Z189 u66 66)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5144,(R (R (R Z7552 u82 82) u116 116) u118 118),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1844 u34 34),Z5775,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2480 112),(R Z6580 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z357,Z4758,(R (R Z7206 u74 74) u82 82),Z357⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5284,(R Z7699 u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z6006 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6741,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4925,(R (R (R Z7284 u74 74) u118 118) u122 122),Z565⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,(R (R Z6178 u74 74) u82 82),Z2228,Z2228⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z6850 u116 116),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z741,Z5002,(R Z7409 u82 82),Z741⟩,⟨(R u32 Z1575 32),Z5617,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,(R Z6366 u82 82),Z2343,Z2343⟩,⟨Z3456,(R Z6957 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3763,(R Z7113 u118 118),(R u2 Z258 2)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5196,Z7571,(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5825,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2688 49) 53),Z6624,(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩⟩,⟨⟨Z398,Z4799,(R (R Z7224 u74 74) u122 122),Z398⟩,⟨Z1327,Z5314,(R Z7723 u118 118),Z1327⟩,⟨(R u112 Z2074 112),Z6050,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6762 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z622,Z4941,(R Z7318 u82 82),Z622⟩,⟨Z1486,Z5441,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6870 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5035,(R Z7490 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5650,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R Z6400 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3505,Z6984,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3613,Z7015,(R u65 Z126 65)⟩,⟨(R Z983 u81 81),Z5070,(R Z7514 u82 82),(R Z983 u81 81)⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),Z6452,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z309,Z3860,Z7169,Z309⟩,⟨Z1194,Z5235,(R Z7626 u118 118),Z1194⟩,⟨Z1989,Z5867,Z1989,Z1989⟩,⟨Z2797,(R Z6684 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z519,Z4831,(R Z7246 u74 74),Z519⟩,⟨Z1394,Z5368,Z7802,Z1394⟩,⟨(R Z2158 u34 34),Z6112,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u53 Z3113 53),(R Z6799 u82 82),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z665,Z4970,(R Z7364 u116 116),Z665⟩,⟨Z1514,Z5490,Z1514,Z1514⟩,⟨Z2306,(R Z6284 u122 122),Z2306,Z2306⟩,⟨Z3385,(R Z6910 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3660,(R (R Z7048 u74 74) u118 118),Z161⟩,⟨(R (R Z1038 u82 82) u116 116),Z5118,(R (R Z7540 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1796,Z5748,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6504,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z344,Z3882,(R Z7190 u74 74),Z344⟩,⟨(R u96 Z1232 96),Z5263,(R Z7664 u122 122),(R u96 Z1232 96)⟩,⟨Z2019,Z5966,Z2019,Z2019⟩,⟨Z2864,Z6722,Z2864,Z2864⟩⟩,⟨⟨Z551,Z4905,(R Z7271 u74 74),Z551⟩,⟨Z1412,Z5394,(R (R Z7836 u116 116) u118 118),Z1412⟩,⟨Z2208,(R Z6150 u118 118),Z2208,Z2208⟩,⟨Z3165,Z6822,Z3165,Z3165⟩⟩,⟨⟨Z717,Z4989,(R Z7391 u118 118),Z717⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,(R Z6332 u118 118),Z2330,Z2330⟩,⟨Z3434,Z6939,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3716,(R Z7088 u82 82),(R u65 Z221 65)⟩,⟨Z1102,Z5152,(R (R Z7557 u82 82) u118 118),Z1102⟩,⟨Z1853,Z5783,Z1853,Z1853⟩,⟨(R u112 Z2484 112),Z6588,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z366,Z4767,(R (R (R Z7210 u74 74) u82 82) u118 118),Z366⟩,⟨Z1283,Z5290,Z7705,Z1283⟩,⟨(R u48 Z2045 48),Z6022,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z6749 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z588,Z4929,(R Z7289 u74 74),Z588⟩,⟨(R u96 Z1451 96),Z5425,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R Z6188 u74 74),Z2232,Z2232⟩,⟨Z3235,Z6854,Z3235,Z3235⟩⟩,⟨⟨Z747,Z5011,(R Z7429 u118 118),Z747⟩,⟨(R u32 Z1580 32),Z5623,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2347,(R Z6371 u82 82),Z2347,Z2347⟩,⟨Z3463,Z6964,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3800,Z7119,Z267⟩,⟨Z1164,Z5203,Z7580,Z1164⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z6632 u116 116),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨Z405,Z4805,(R Z7229 u74 74),Z405⟩,⟨(R (R Z1355 u82 82) u122 122),Z5330,(R Z7770 u116 116),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨(R Z3050 u115 115),Z6772,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4945,Z7324,(R (R Z643 u5 5) u9 9)⟩,⟨Z1491,Z5454,Z1491,Z1491⟩,⟨(R u48 Z2255 48),(R Z6228 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6877 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5046,(R (R Z7496 u82 82) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1631 32),Z5659,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),Z6416,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3528,Z6988,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39719 ok39719)
