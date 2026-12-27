import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23882 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855148809891132719132) (lf 90117) (lf 90117)) (node (lf 1378131176279400466) (lf 1157507577001721868) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8120901705) (lf 738672811790483470) (lf 8120901705) (lf 8120901705)) (node (lf 9445881518900173848766) (lf 1126034061355073618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 918828892453732493) (lf 6715398556030482104350) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074925) (lf 141304022384666) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 945838390623027222) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 84628054252200188107210760) (lf 9372080988917983051816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 696325) (lf 141303754948726) (lf 696325) (lf 696325)) (node (lf 15772262573) (lf 1125991174495322138) (lf 15772262573) (lf 15772262573)) (lf 3440993)) (node (node (lf 1035927981531660455) (lf 9372062982216054931510) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1712209) (lf 9076689871766028861448) (lf 1712209) (lf 1712209)) (node (lf 140204444672231) (lf 945847186716246054) (lf 140204444672231) (lf 140204444672231)) (lf 7600815242275805528080))) (node (node (node (lf 1630375) (lf 7895990175650529263644) (lf 1630375) (lf 1630375)) (node (lf 65424633258007) (lf 88520215707662) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 1107963581577773070) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 44531361898509) (lf 9297996769550045495326) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309039) (lf 141303754293366) (lf 4228309039) (lf 4228309039)) (node (lf 1826977) (lf 7748380190965030502422) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 8043618181331607306286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14027399367) (lf 639585915622244360) (lf 14027399367) (lf 14027399367)) (node (lf 1648386740299874350) (lf 1107996566926999578) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539313)) (node (node (lf 163831125229612) (lf 9372026955618059157562) (lf 163831125229612) (lf 163831125229612)) (node (lf 50033618231379) (lf 7748272099076415275020) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130805) (lf 1098993768940060710) (lf 16712130805) (lf 16712130805)) (lf 9297996761853464100880))) (node (node (node (lf 13490135177) (lf 9371783744745506291740) (lf 13490135177) (lf 13490135177)) (node (lf 8120639543) (lf 1157560353694859278) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 1098969578073276430) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 12147990681) (lf 9372026940224896368670) (lf 12147990681) (lf 12147990681)) (node (lf 516145) (lf 141300532297778) (lf 516145) (lf 516145)) (node (lf 1892551) (lf 9076689879462610255894) (lf 1892551) (lf 1892551)) (lf 3227975)) (node (node (lf 52231030431771) (lf 8855419035764380090414) (lf 52231030431771) (lf 52231030431771)) (node (lf 5167996941) (lf 9224047651573859532808) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200477232) (lf 1107976778805067814) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3342715)) (node (node (lf 61026184060967) (lf 9298239993616737894484) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416787) (lf 1125976880844062732) (lf 16443416787) (lf 16443416787)) (node (lf 140204578857179) (lf 1126010965704917042) (lf 140204578857179) (lf 140204578857179)) (lf 6862891440528599253016))) (node (node (node (lf 1155085) (lf 9298140883638609985564) (lf 1155085) (lf 1155085)) (node (lf 8254906427) (lf 141298384551962) (lf 8254906427) (lf 8254906427)) (node (lf 14832738461) (lf 9076707889463073259534) (lf 14832738461) (lf 14832738461)) (lf 3244315)) (node (node (lf 47832446984211) (lf 8855337967672552390696) (lf 47832446984211) (lf 47832446984211)) (node (lf 2105533) (lf 1157540566511796298) (lf 2105533) (lf 2105533)) (node (lf 16711753897) (lf 91270471270426) (lf 16711753897) (lf 16711753897)) (lf 3227987)) (node (node (lf 1319069) (lf 9371846809433940754486) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 1125990075923906568) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664330421) (lf 1071967772995338314) (lf 139104664330421) (lf 139104664330421)) (lf 7526956208386795044880)) (node (node (lf 3288719405) (lf 88519813054472) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 945832893065084940) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549853) (lf 9224317901636362715206) (lf 16980549853) (lf 16980549853)) (lf 7822257240352062128152)))) (node (node (node (node (lf 872488965) (lf 6715371533333206204444) (lf 872488965) (lf 872488965)) (node (lf 1387141674337476658) (lf 88520081686540) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14564384969) (lf 7453160223793056235534) (lf 14564384969) (lf 14564384969)) (lf 1056889)) (node (node (lf 43433863553039) (lf 6862999530218191224862) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 11007172658) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 747687708163620886) (lf 778333) (lf 778333)) (lf 3522857)) (node (node (lf 17044376608779) (lf 9371756733043346669614) (lf 17044376608779) (lf 17044376608779)) (node (lf 1468220762757857351) (lf 5239505895649074839560) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980222125) (lf 130849266090010) (lf 16980222125) (lf 16980222125)) (lf 3539297)) (node (node (lf 97318121824421) (lf 9298077849736501100602) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448785) (lf 9224281838754483224584) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421687) (lf 1125991174495420454) (lf 140204310421687) (lf 140204310421687)) (lf 8855220860888101011472))) (node (node (node (lf 40133315338245) (lf 8043591149838238384156) (lf 40133315338245) (lf 40133315338245)) (node (lf 135802102669463) (lf 747686058359308302) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 891802895702867982) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 9298059819944828796958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341871) (lf 891803996489564198) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 9224119716864478986262) (lf 1777873) (lf 1777873)) (lf 3522871)) (node (node (lf 33537051025421) (lf 9371783754641110941742) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270217) (lf 7305550239107557474312) (lf 14564270217) (lf 14564270217)) (node (lf 140203773452463) (lf 134156391399450) (lf 140203773452463) (lf 140203773452463)) (lf 3309943)) (node (node (lf 1417261) (lf 9372026963314640552008) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 738672811656265740) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 9076870032243798425638) (lf 2056315) (lf 2056315)) (lf 8855337954478412857360))) (node (node (node (lf 110512261243017) (lf 9371846795140289593372) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 90170759233558) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 909805195020877838) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 12080873624) (lf 7822203205952626606120) (lf 12080873624) (lf 12080873624)) (node (lf 1056825) (lf 17248976946) (lf 1056825) (lf 1056825)) (node (lf 16040911015) (lf 9076707893861119770646) (lf 16040911015) (lf 16040911015)) (lf 3490121)) (node (node (lf 86441664369572614550765582) (lf 9372062977818008420398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14832738507) (lf 909801896485797896) (lf 14832738507) (lf 14832738507)) (node (lf 16577896691) (lf 115459727441970) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 7449468943) (lf 9298239994716249522262) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 945846091097194508) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134042) (lf 1126015363751493682) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6862900447727854010392))) (node (node (node (lf 42334217707533) (lf 9372080982320913285148) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873627) (lf 141300532297754) (lf 8254873627) (lf 8254873627)) (node (lf 6376087583) (lf 9076743918260092289038) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 10256777044239291965458) (lf 8855364989270316662824) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1450145) (lf 141303620386890) (lf 1450145) (lf 1450145)) (node (lf 136354878521512) (lf 115459727441946) (lf 136354878521512) (lf 136354878521512)) (lf 3375445)) (node (node (lf 98967590600869) (lf 8855364996966898057270) (lf 98967590600869) (lf 98967590600869)) (node (lf 131405666967695) (lf 1098969577670623240) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135041812513849524) (lf 1071972171041849426) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7822122127965194256400)) (node (node (lf 3288702993) (lf 141296371384328) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061571270) (lf 7453376395475658784780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243729007) (lf 9224480031222948347974) (lf 69827243729007) (lf 69827243729007)) (lf 7896107267041817853976)))) (node (node (node (node (lf 1237129) (lf 8043537106642709839900) (lf 1237129) (lf 1237129)) (node (lf 12685058213) (lf 1157540562351046668) (lf 12685058213) (lf 12685058213)) (node (lf 16711885013) (lf 9224047654872394416142) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 9961593097067841052682) (lf 7822239229252087496734) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12685058221) (lf 111061681578058) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 945846091768283158) (lf 761937) (lf 761937)) (lf 3309867)) (node (node (lf 32437673615379) (lf 7822239238048180518958) (lf 32437673615379) (lf 32437673615379)) (node (lf 13893181639) (lf 6124949611188743929864) (lf 13893181639) (lf 13893181639)) (node (lf 138554170245292) (lf 909835981346619418) (lf 138554170245292) (lf 138554170245292)) (lf 3309935)) (node (node (lf 11342766217) (lf 8855364999165921312826) (lf 11342766217) (lf 11342766217)) (node (lf 14027448525) (lf 1108019657879502856) (lf 14027448525) (lf 14027448525)) (node (lf 9372063017957968232630) (lf 1098987171870195750) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7896026197850478526480))) (node (node (node (lf 40134926082057) (lf 8855256896282189807644) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287311014) (lf 891801246435426318) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003407855819) (lf 134151425605646) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 8855392005370522796062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325087) (lf 1157540564095877158) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 1071939182068645910) (lf 1712289) (lf 1712289)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 9371864819434403758126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486237360156401674) (lf 738672811387830280) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9372026984762366017710) (lf 137455329034266) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3449251)) (node (node (lf 11879686285) (lf 9372026965513663807564) (lf 11879686285) (lf 11879686285)) (node (lf 119861130461395) (lf 1098960781845905420) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 9224480013630762303526) (lf 69827243499579) (lf 69827243499579)) (lf 8855391997673941401616))) (node (node (node (lf 106507) (lf 7896134290838605381660) (lf 106507) (lf 106507)) (node (lf 12416622761) (lf 1157536164975558678) (lf 12416622761) (lf 12416622761)) (node (lf 14832853205) (lf 1107963581577969678) (lf 14832853205) (lf 14832853205)) (lf 3293463)) (node (node (lf 116560313417880) (lf 7379517376979811090472) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564861) (lf 1157536168196784198) (lf 1564861) (lf 1564861)) (node (lf 16712081639) (lf 9076743922658138800150) (lf 16712081639) (lf 16712081639)) (lf 3244363)) (node (node (lf 999903581619609742) (lf 9372026952319524274228) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 44535523139655) (lf 747687707224096776) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 137449960325170) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 131404458745999) (lf 9372063014101892137072) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426780905495) (lf 7305658327697637818380) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372076526007534436538) (lf 137455329034290) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9297915701458217795608))) (node (node (node (lf 95118293082253) (lf 7822176178857304195102) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705696443) (lf 141301337702426) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604047) (lf 9224443971639603740686) (lf 8523604047) (lf 8523604047)) (lf 3408159)) (node (node (lf 12282175639) (lf 8855392010868080934952) (lf 12282175639) (lf 12282175639)) (node (lf 630857) (lf 134154512769106) (lf 630857) (lf 630857)) (node (lf 1925323) (lf 137449960325146) (lf 1925323) (lf 1925323)) (lf 3490133)) (node (node (lf 1368103) (lf 8855392018564662329398) (lf 1368103) (lf 1368103)) (node (lf 122609439694991) (lf 909801896485994504) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511223) (lf 134156391841902) (lf 69827109511223) (lf 69827109511223)) (lf 9297861653864642740240)) (node (node (lf 11879702701) (lf 1157555955245629448) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061472918) (lf 1098989369148653580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711701987074490430) (lf 9224317903835385970762) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9372080980121890029592)))) (node (node (node (node (lf 1368207) (lf 8043555121041219354652) (lf 1368207) (lf 1368207)) (node (lf 1499191) (lf 141303619878924) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 891790796242763790) (lf 16711884953) (lf 16711884953)) (lf 3219847)) (node (node (lf 927837191354318991) (lf 7896044219945569435678) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091037) (lf 16375906465) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 1125990076863430678) (lf 1827037) (lf 1827037)) (lf 3227955)) (node (node (lf 50031738740763) (lf 9297978763947629002798) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035945575865450695) (lf 7748263089678137262088) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826572574767) (lf 1107994367903711258) (lf 69826572574767) (lf 69826572574767)) (lf 3441009)) (node (node (lf 12416524453) (lf 8855419042361449857082) (lf 12416524453) (lf 12416524453)) (node (lf 14027432081) (lf 6124958620587021942796) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 1098989370893484070) (lf 2039929) (lf 2039929)) (lf 7822257235954015617040))) (node (node (node (lf 9740205152083657170948) (lf 8043618171436002656284) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1107989974220062870) (lf 1071945231530573838) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126021967399051466) (lf 7305658328797149446158) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3178765)) (node (node (lf 5570224147) (lf 9150566932148176764958) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 141303620091942) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 7453376400973216923670) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 17044242358287) (lf 9371900848231422787630) (lf 17044242358287) (lf 17044242358287)) (node (lf 128656686547147) (lf 7453160220494521352200) (lf 128656686547147) (lf 128656686547147)) (node (lf 9372022478413690945710) (lf 909818395200405542) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3219847)) (node (node (lf 12684992653) (lf 9372026966613175435342) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 76969169600524) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 134153706717234) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9372026932528314974224))) (node (node (node (lf 5033287691) (lf 8855392004271011168284) (lf 5033287691) (lf 5033287691)) (node (lf 16711622809) (lf 141303619960854) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 9076689875064563744782) (lf 14832804045) (lf 14832804045)) (lf 3473689)) (node (node (lf 47830836387863) (lf 9371765736944066543656) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105535) (lf 141303620354118) (lf 2105535) (lf 2105535)) (node (lf 16711999657) (lf 9224443976037650251798) (lf 16711999657) (lf 16711999657)) (lf 3391821)) (node (node (lf 270365) (lf 8855274924974350483510) (lf 270365) (lf 270365)) (node (lf 61028197556239) (lf 945846090828759048) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576213) (lf 134153707487302) (lf 139104664576213) (lf 139104664576213)) (lf 3473791)) (node (node (lf 1071961176731410574) (lf 725156514947497992) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804250415315) (lf 9076545758776975998988) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227422780) (lf 9224281872839343685702) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 7379517368183718068248))) (node (node (node (lf 94568470151309) (lf 9297915704756752678942) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124085) (lf 17248976922) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 90170020020246) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 963870386419859607) (lf 9298122875837170237480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 598021) (lf 141303620681838) (lf 598021) (lf 598021)) (node (lf 16980517099) (lf 945847186716147738) (lf 16980517099) (lf 16980517099)) (lf 3539291)) (node (node (lf 161631833489447) (lf 9371909859828724056118) (lf 161631833489447) (lf 161631833489447)) (node (lf 8781650092566125297862) (lf 1125974681821003784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1684415537923153974) (lf 137455329378426) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7526983229984559317008)) (node (node (lf 11879686289) (lf 1125988426656464904) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 9076743917160580661260) (lf 8120901719) (lf 8120901719)) (node (lf 140204578693311) (lf 1126034060818202698) (lf 140204578693311) (lf 140204578693311)) (lf 7526983236581629083676))))) (node (node (node (node (node (lf 155653) (lf 9150296715071022415900) (lf 155653) (lf 155653)) (node (lf 1378133375302656018) (lf 88520081489932) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5973286937) (lf 6124994650483552600078) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 9224480037820018114642) (lf 2105473) (lf 2105473))) (node (node (lf 1171471) (lf 6862972508620426952734) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 91270471270433) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 134150485131286) (lf 14967038111) (lf 14967038111)) (lf 3326247)) (node (node (lf 10330573028833030774792) (lf 8043618180232095678508) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1459212463857270788) (lf 137455329353850) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16980517069) (lf 108856349179930) (lf 16980517069) (lf 16980517069)) (lf 3473761)) (node (node (lf 1384489) (lf 9372080996614564446262) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 9224263824355973709832) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 1071947978161668134) (lf 140204444672183) (lf 140204444672183)) (lf 8855193839290336739344))) (node (node (node (lf 891803995751956616) (lf 8855220867485170778140) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 65424633159703) (lf 141296773840910) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1125977980355690510) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 26939175854089) (lf 9371783745845017919518) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309023) (lf 137449960644730) (lf 4228309023) (lf 4228309023)) (node (lf 1810649) (lf 8781397859094644441110) (lf 1810649) (lf 1810649)) (lf 3424565)) (node (node (lf 85232590957988797898440714) (lf 8855274920576303972398) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14564270279) (lf 738668413341253640) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735787) (lf 1126010965704917018) (lf 140203907735787) (lf 140203907735787)) (lf 3211639)) (node (node (lf 163830319906826) (lf 9298086864632337252424) (lf 163830319906826) (lf 163830319906826)) (node (lf 1522263958689046546) (lf 8781289767206029213708) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16712130777) (lf 9076743931454231822374) (lf 16712130777) (lf 16712130777)) (lf 9371783738148436525072))) (node (node (node (lf 13490266249) (lf 7896107269240841109532) (lf 13490266249) (lf 13490266249)) (node (lf 3825639449) (lf 1157562552718147598) (lf 3825639449) (lf 3825639449)) (node (lf 6241869853) (lf 9076545759876487626766) (lf 6241869853) (lf 6241869853)) (lf 3293455)) (node (node (lf 14295474329) (lf 9372080983420424912926) (lf 14295474329) (lf 14295474329)) (node (lf 516129) (lf 141301337702450) (lf 516129) (lf 516129)) (node (lf 1892519) (lf 9224263832052555104278) (lf 1892519) (lf 1892519)) (lf 3260743)) (node (node (lf 34636696838159) (lf 9371927869829187059758) (lf 34636696838159) (lf 34636696838159)) (node (lf 12249052440094493458444) (lf 90169080496136) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974511) (lf 1125991177314582566) (lf 1974511) (lf 1974511)) (lf 3375485)) (node (node (lf 3154436111) (lf 9372026969911710318676) (lf 3154436111) (lf 3154436111)) (node (lf 16443449557) (lf 747687707492532236) (lf 16443449557) (lf 16443449557)) (node (lf 140204578791643) (lf 1071972167417741362) (lf 140204578791643) (lf 140204578791643)) (lf 7526974227183351070744))) (node (node (node (lf 15944059559941) (lf 9371927859933582409756) (lf 15944059559941) (lf 15944059559941)) (node (lf 3959840795) (lf 10804936730) (lf 3959840795) (lf 3959840795)) (node (lf 16980353181) (lf 9224281842053018107918) (lf 16980353181) (lf 16980353181)) (lf 3277083)) (node (node (lf 47832447049751) (lf 9298059825442386935848) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515697) (lf 1071967772794011722) (lf 1515697) (lf 1515697)) (node (lf 136355549855944) (lf 11006263322) (lf 136355549855944) (lf 136355549855944)) (lf 3277139)) (node (node (lf 1319065) (lf 7896125297933001785398) (lf 1319065) (lf 1319065)) (node (lf 131405666967755) (lf 747672308289945608) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863572) (lf 134153975922762) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7822104113566684741648)) (node (node (lf 3288719401) (lf 90170759118856) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 134149814239244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549821) (lf 1099009164250562630) (lf 16980549821) (lf 16980549821)) (lf 7896044216647034552344)))) (node (node (node (node (lf 73733) (lf 6862945485923151052828) (lf 73733) (lf 73733)) (node (lf 169328817668149) (lf 891801246301208588) (lf 169328817668149) (lf 169328817668149)) (node (lf 16711885015) (lf 8781325797102559870990) (lf 16711885015) (lf 16711885015)) (lf 1056881)) (node (node (lf 43432789794827) (lf 8043591150937750011934) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107741) (lf 17248321586) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 90170020216854) (lf 778329) (lf 778329)) (lf 3195179)) (node (node (lf 32437673631771) (lf 6863008546213539004462) (lf 32437673631771) (lf 32437673631771)) (node (lf 179225630408775) (lf 5534653800828964536328) (lf 179225630408775) (lf 179225630408775)) (node (lf 138554573144268) (lf 16374972442) (lf 138554573144268) (lf 138554573144268)) (lf 3211631)) (node (node (lf 101716168335525) (lf 9371864826031473524794) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 1098993766926794760) (lf 7583965257) (lf 7583965257)) (node (lf 135805995245751) (lf 7453376409769309945894) (lf 135805995245751) (lf 135805995245751)) (lf 9297942718657935556624))) (node (node (node (lf 22541666230281) (lf 6863008536317934354460) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322663) (lf 1157516373229092878) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733439179) (lf 909817294212382734) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 8043699237328807100446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341855) (lf 1157533967026012198) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 891795194289471510) (lf 2105561) (lf 2105561)) (lf 3391803)) (node (node (lf 51129237069837) (lf 8855337970971087274030) (lf 51129237069837) (lf 51129237069837)) (node (lf 972891882211819656) (lf 7453124191697502322696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407143362735) (lf 1108016358136594458) (lf 131407143362735) (lf 131407143362735)) (lf 3342711)) (node (node (lf 1351112876781576204) (lf 9372081006510169096264) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 133605092925651) (lf 6124994649384040972300) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979483) (lf 9224443984833743274022) (lf 69827377979483) (lf 69827377979483)) (lf 9298059812248247402512))) (node (node (node (lf 900812294652559497) (lf 8043699236229295472668) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 1157516373765963798) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 945833992576712718) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 14228357272) (lf 7895990182247599030312) (lf 14228357272) (lf 14228357272)) (node (lf 401441) (lf 141303753916466) (lf 401441) (lf 401441)) (node (lf 16577781959) (lf 9224281846451064619030) (lf 16577781959) (lf 16577781959)) (lf 3539273)) (node (node (lf 855771900802154638) (lf 9372080992216517935150) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13758980237) (lf 945830694041632776) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 130852890460210) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 61026049777679) (lf 9372026971011221946454) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 1107975677682827276) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034555501134010) (lf 134156391399474) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7379409281792660979736))) (node (node (node (lf 42334217805837) (lf 6420223629252828135454) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550665754) (lf 111061479538714) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376054863) (lf 9224317870850037137422) (lf 6376054863) (lf 6376054863)) (lf 3473693)) (node (node (lf 10671562903) (lf 9298086847040151207976) (lf 10671562903) (lf 10671562903)) (node (lf 2105521) (lf 1157560357721391178) (lf 2105521) (lf 2105521)) (node (lf 136355549610152) (lf 130852890460186) (lf 136355549610152) (lf 136355549610152)) (lf 3391829)) (node (node (lf 11544101029) (lf 9298086854736732602422) (lf 11544101029) (lf 11544101029)) (node (lf 122609439695047) (lf 9076545756577952743432) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982617780) (lf 134154512793682) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7895909104260166680592)) (node (node (lf 3288670225) (lf 909815644542287880) (lf 3288670225) (lf 3288670225)) (node (lf 8191327264458147414166) (lf 1098987170125365260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243728991) (lf 8781596046065551425610) (lf 69827243728991) (lf 69827243728991)) (lf 9298059816646293913624)))) (node (node (node (node (lf 1368201) (lf 9297915703657241051164) (lf 1368201) (lf 1368201)) (node (lf 134702859460773) (lf 1071945231396356108) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 90169483149326) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 9961593105863934074890) (lf 7896026205547059920926) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685058205) (lf 141300801503306) (lf 12685058205) (lf 12685058205)) (node (lf 729169) (lf 1071946881334886422) (lf 729169) (lf 729169)) (lf 3326251)) (node (node (lf 50029859659795) (lf 7896026214343152943150) (lf 50029859659795) (lf 50029859659795)) (node (lf 127008023060679) (lf 630578717978099720) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554572898476) (lf 945864778902454298) (lf 138554572898476) (lf 138554572898476)) (lf 3342703)) (node (node (lf 97318121808009) (lf 9298086856935755857978) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448521) (lf 1126034056389017608) (lf 14027448521) (lf 14027448521)) (node (lf 9150697582724241866934) (lf 9076689888258703278118) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 9297978747454954586128))) (node (node (node (lf 9740061028098951421956) (lf 9297978754052024352796) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1107989974287310998) (lf 909815644944941070) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9224371956933029675210) (lf 1107975677817045006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 9298113863140357341214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 1071947981584711718) (lf 17114325179) (lf 17114325179)) (node (lf 9445732885817342951584) (lf 134150485327894) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473729)) (node (node (lf 10478164998020239958028) (lf 9298086850338686091310) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486237360290619402) (lf 6124994647185017716744) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8855513644349823500462) (lf 1126035154961088538) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473785)) (node (node (lf 103915460010125) (lf 9372081008709192351820) (lf 103915460010125) (lf 103915460010125)) (node (lf 133055269994707) (lf 9076473701182937939980) (lf 133055269994707) (lf 133055269994707)) (node (lf 1702429936701104218) (lf 909835981346619442) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 9298113855443775946768))) (node (node (node (lf 5033271307) (lf 8855364982673246896156) (lf 5033271307) (lf 5033271307)) (node (lf 12416622745) (lf 1157540563022135318) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 1125977980355887118) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 1237015) (lf 7822239234749645635624) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 945864784204152902) (lf 1564857) (lf 1564857)) (node (lf 16175128777) (lf 9224317875248083648534) (lf 16175128777) (lf 16175128777)) (lf 3260747)) (node (node (lf 8191210140627843072142) (lf 9372062981116543303732) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535523106831) (lf 90169080692744) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315731) (lf 909835987386449990) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 855780697969049742) (lf 9372081028500401651824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 103367511432038939215052822) (lf 7748380185467472363532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 1126035154961088562) (lf 2072701) (lf 2072701)) (lf 7527046284777389129752))) (node (node (node (lf 112710479126669) (lf 7895963155152276619294) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705696443) (lf 130852689133594) (lf 137451705696443) (lf 137451705696443)) (node (lf 6375989279) (lf 1108019658282156046) (lf 6375989279) (lf 6375989279)) (lf 3473695)) (node (node (lf 14429659287) (lf 9298113868637915480104) (lf 14429659287) (lf 14429659287)) (node (lf 5167980549) (lf 141303620452434) (lf 5167980549) (lf 5167980549)) (node (lf 16846282987) (lf 91262820859930) (lf 16846282987) (lf 16846282987)) (lf 3539285)) (node (node (lf 30239724216359) (lf 9298113876334496874550) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717199) (lf 945830694041829384) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440148023) (lf 1108016361223667822) (lf 66528440148023) (lf 66528440148023)) (lf 6198817656675055681552)) (node (node (lf 11879702697) (lf 141303619846152) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 9224281840953506480140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578889967) (lf 1099009164518998090) (lf 140204578889967) (lf 140204578889967)) (lf 6198817663272125448220)))) (node (node (node (node (lf 1630351) (lf 9297933718055750565916) (lf 1630351) (lf 1630351)) (node (lf 31339772796967) (lf 1107974028415385612) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 909805195020681230) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 1187857) (lf 8043618172535514284062) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 17248977060) (lf 1564735) (lf 1564735)) (node (lf 1827033) (lf 747680004871340054) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 50031738707987) (lf 9371765740242601426990) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 1098955284019249160) (lf 1646665) (lf 1646665)) (node (lf 62129856700463) (lf 945866977925742618) (lf 62129856700463) (lf 62129856700463)) (lf 3457393)) (node (node (lf 11342749833) (lf 9150566947541339553850) (lf 11342749833) (lf 11342749833)) (node (lf 16174948553) (lf 639588116256112652) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259286072) (lf 9076707902657212792870) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7896044212248988041232))) (node (node (node (lf 11342585993) (lf 8855274910680699322396) (lf 11342585993) (lf 11342585993)) (node (lf 3825655861) (lf 1157555955648282638) (lf 3825655861) (lf 3825655861)) (node (lf 1126020867820241098) (lf 7453232281387094294542) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 3422773267) (lf 9298140884738121613342) (lf 3422773267) (lf 3422773267)) (node (lf 17114325167) (lf 1157560355305472038) (lf 17114325167) (lf 17114325167)) (node (lf 16242262246) (lf 7748524306153106620438) (lf 16242262246) (lf 16242262246)) (lf 3342661)) (node (node (lf 52228882915351) (lf 9150548926545760272430) (lf 52228882915351) (lf 52228882915351)) (node (lf 128657491853515) (lf 8781325793804024987656) (lf 128657491853515) (lf 128657491853515)) (node (lf 1974385) (lf 945847192219435046) (lf 1974385) (lf 1974385)) (lf 3244411)) (node (node (lf 846773498580074636) (lf 9372081009808703979598) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531274456747122770) (lf 891789696731136012) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1702429936633724986) (lf 945866977925742642) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9372062961325334003728))) (node (node (node (lf 221195) (lf 9371900838335818137628) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 1157560354231730198) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 9224263827654508593166) (lf 16980353237) (lf 16980353237)) (lf 3490073)) (node (node (lf 47832447000599) (lf 8043618178033072422952) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548473) (lf 1107994370789785670) (lf 1548473) (lf 1548473)) (node (lf 15503794345) (lf 1108019658819026966) (lf 15503794345) (lf 15503794345)) (lf 3457357)) (node (node (lf 270361) (lf 9297996782744185028662) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 1071946880395362312) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028053) (lf 1107994370991112262) (lf 139104933028053) (lf 139104933028053)) (lf 3506559)) (node (node (lf 8781505959783715618958) (lf 1157502079175065608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 9224119711366920847372) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 8781596043866528170054) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 8855256894083166552088))) (node (node (node (lf 112160656195725) (lf 6862963501421172195358) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094124077) (lf 135250735710234) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 747680004065935382) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 1253401) (lf 9371909852132142661672) (lf 1253401) (lf 1253401)) (node (lf 696397) (lf 1157560360137310318) (lf 696397) (lf 696397)) (node (lf 16175161549) (lf 1071947978161569818) (lf 16175161549) (lf 16175161549)) (lf 3318163)) (node (node (lf 161631833538599) (lf 9371927874227233570870) (lf 161631833538599) (lf 161631833538599)) (node (lf 8191291231262545068174) (lf 7453376393276635529224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684412239320891446) (lf 1126035157779693686) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7822131135164449013776)) (node (node (lf 16174686353) (lf 725157614727577612) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 9224317869750525509644) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388927) (lf 9224480033421971603530) (lf 140204310388927) (lf 140204310388927)) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 155659) (lf 9297870667660967264284) (lf 155659) (lf 155659)) (node (lf 1378133375436873746) (lf 90170759151628) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8120901657) (lf 675618012786769934) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 1108019664724607086) (lf 1056895) (lf 1056895))) (node (node (lf 25840603766799) (lf 7600842271570151194654) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107765) (lf 91270472278054) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 1107967979624284182) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 10268893321) (lf 9298140892434703007788) (lf 10268893321) (lf 10268893321)) (node (lf 1630279) (lf 141304023384186) (lf 1630279) (lf 1630279)) (node (lf 16980517037) (lf 111055640870938) (lf 16980517037) (lf 16980517037)) (lf 3490145)) (node (node (lf 10920724719606218145800) (lf 8043681238323460374586) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965263) (lf 1098989368880218120) (lf 7583965263) (lf 7583965263)) (node (lf 136905775308983) (lf 134151559069734) (lf 136905775308983) (lf 136905775308983)) (lf 6862963493724590800912))) (node (node (node (lf 1122313) (lf 9297942725255005323292) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 90170759168014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 747687707626749966) (lf 67626072694811) (lf 67626072694811)) (lf 3326211)) (node (node (lf 44531361898505) (lf 7896107270340352737310) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341879) (lf 141304022728826) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 1098969578610147350) (lf 2105565) (lf 2105565)) (lf 3359031)) (node (node (lf 85232590957989897410068490) (lf 9150422825756193669166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490512009) (lf 6124958618387998687240) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090831) (lf 134154512121882) (lf 132507192090831) (lf 132507192090831)) (lf 3252619)) (node (node (lf 163831125213194) (lf 9298113886230101524552) (lf 163831125213194) (lf 163831125213194)) (node (lf 1522266157712302098) (lf 1098956383799328780) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 16712114393) (lf 9224317884044176670758) (lf 16712114393) (lf 16712114393)) (lf 7822320286348798918672))) (node (node (node (lf 92919001391241) (lf 8855337961075482624028) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 88520752578582) (lf 8120639541) (lf 8120639541)) (node (lf 6241820749) (lf 9224119712466432475150) (lf 6241820749) (lf 6241820749)) (lf 3440913)) (node (node (lf 14295670937) (lf 6715398561528040243240) (lf 14295670937) (lf 14295670937)) (node (lf 499761) (lf 141303216980018) (lf 499761) (lf 499761)) (node (lf 16577847527) (lf 8781559988681230073878) (lf 16577847527) (lf 16577847527)) (lf 3293511)) (node (node (lf 86441664369572614550798358) (lf 9298239972726016966702) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027432139) (lf 747672307484540936) (lf 14027432139) (lf 14027432139)) (node (lf 1974481) (lf 108862657577010) (lf 1974481) (lf 1974481)) (lf 3391869)) (node (node (lf 7449468967) (lf 9372081013107238862932) (lf 7449468967) (lf 7449468967)) (node (lf 16443482325) (lf 90169349128204) (lf 16443482325) (lf 16443482325)) (node (lf 140204578660539) (lf 134154512121906) (lf 140204578660539) (lf 140204578660539)) (lf 8043483061248158040088))) (node (node (node (lf 24740957921293) (lf 9298239962830412316700) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873651) (lf 17247387674) (lf 8254873651) (lf 8254873651)) (node (lf 1826911) (lf 8781596013080202592270) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 10256777031044749778962) (lf 7822347321140702724136) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1515681) (lf 1157555959674814538) (lf 1515681) (lf 1515681)) (node (lf 136355549855912) (lf 108862657576986) (lf 136355549855912) (lf 136355549855912)) (lf 3293523)) (node (node (lf 1319057) (lf 7822347328837284118582) (lf 1319057) (lf 1319057)) (node (lf 114912858300559) (lf 7305658325498614562824) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982863540) (lf 1107996570014367818) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 5829873768000938803216)) (node (node (lf 3288719377) (lf 747686057956655112) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164759) (lf 1107962482066341900) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 1108019662040252486) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043618169236979400728)))) (node (node (node (node (lf 106501) (lf 7600815248872875294748) (lf 106501) (lf 106501)) (node (lf 12416622757) (lf 909815644810723340) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 1098960781980123150) (lf 14564384921) (lf 14564384921)) (lf 2105599)) (node (node (lf 43433863667727) (lf 6863008537417445982238) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107381) (lf 108862658322502) (lf 12685107381) (lf 12685107381)) (node (lf 778273) (lf 891802896239738902) (lf 778273) (lf 778273)) (lf 3244331)) (node (node (lf 50029859676187) (lf 7379517380278345973806) (lf 50029859676187) (lf 50029859676187)) (node (lf 179226167279687) (lf 630578716367486984) (lf 179226167279687) (lf 179226167279687)) (node (lf 138554573144236) (lf 135247849472026) (lf 138554573144236) (lf 138554573144236)) (lf 3244399)) (node (node (lf 92919941079177) (lf 7896134307331279798330) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 9224317867551502254088) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957968363734) (lf 7748524314949199642662) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 6862999522521609830416))) (node (node (node (lf 40133852274697) (lf 7379517370382741323804) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968320663) (lf 88520215904270) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 945846091231412238) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 9371873817837565493278) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325111) (lf 909818394999078950) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 909809593067388950) (lf 1777825) (lf 1777825)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 9298059828740921819182) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 8781289765007005958152) (lf 1663051) (lf 1663051)) (node (lf 140203773255855) (lf 1126030756914511898) (lf 140203773255855) (lf 140203773255855)) (lf 3408249)) (node (node (lf 97318390243469) (lf 9371873843126332932172) (lf 97318390243469) (lf 97318390243469)) (node (lf 133605361361107) (lf 675616913275142156) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979451) (lf 1108019659892768806) (lf 69827377979451) (lf 69827377979451)) (lf 9371864802941729341456))) (node (node (node (lf 1006739467) (lf 9371864809538799108124) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 141297310908438) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 1071934784022134798) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 14228553880) (lf 9297942731852075089960) (lf 14228553880) (lf 14228553880)) (node (lf 1056817) (lf 141304022384690) (lf 1056817) (lf 1056817)) (node (lf 16577781927) (lf 8781596017478249103382) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 999887088878010510) (lf 9371765743541136310324) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 990906280989769868) (lf 134149545607176) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662547) (lf 16375906354) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 131403519221903) (lf 9372081014206750490710) (lf 131403519221903) (lf 131403519221903)) (node (lf 47834326425623) (lf 1125990076192342028) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034554964132026) (lf 1108016358136594482) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8043492068447412797464))) (node (node (node (lf 81000834017446539126980612) (lf 7379454321087469649950) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12752224443) (lf 141300800765978) (lf 12752224443) (lf 12752224443)) (node (lf 8523604055) (lf 1099009160492466190) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 100615985504407) (lf 9371873823335123632168) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105505) (lf 1157562556744679498) (lf 2105505) (lf 2105505)) (node (lf 1958123) (lf 16375906330) (lf 1958123) (lf 1958123)) (lf 3424597)) (node (node (lf 12080971941) (lf 9371873831031705026614) (lf 12080971941) (lf 12080971941)) (node (lf 131405532717255) (lf 9224119709167897591816) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 1108000968060878930) (lf 2023543) (lf 2023543)) (lf 8043483056850111528976)) (node (node (lf 7583703081) (lf 945844441561317384) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 9076689873965052117004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 1098993771355979850) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9298239960631389061144)))) (node (node (node (node (lf 1630345) (lf 9371702679952213475356) (lf 1630345) (lf 1630345)) (node (lf 16443154597) (lf 1157555955514064908) (lf 16443154597) (lf 16443154597)) (node (lf 16711885001) (lf 747675606019424270) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 9961593105864873598986) (lf 8855256897381701435422) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980091061) (lf 130852890878062) (lf 16980091061) (lf 16980091061)) (node (lf 663585) (lf 134151425671190) (lf 663585) (lf 663585)) (lf 3391789)) (node (node (lf 32437673615371) (lf 8043600166933097791534) (lf 32437673615371) (lf 32437673615371)) (node (lf 14430052551) (lf 7305541231908302716936) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 1071965570347876378) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 11879653541) (lf 9371873833230728282170) (lf 11879653541) (lf 11879653541)) (node (lf 14027448465) (lf 5534662810227242549260) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957162926262) (lf 9224263840848648126502) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 9371765723749927010320))) (node (node (node (lf 9740205143287027277828) (lf 9371765730346996776988) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1107986675685179542) (lf 1157536164438687758) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999920078253867210) (lf 1125990076326559758) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211529)) (node (node (lf 1812127763) (lf 8043744273325080887326) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 1157555957258895398) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1107967979624480790) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 990895282853224588) (lf 9371873826633658515502) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120410416455883) (lf 675614714251886600) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762365821102) (lf 91270471368742) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506553)) (node (node (lf 12684992677) (lf 8855392031758801862734) (lf 12684992677) (lf 12684992677)) (node (lf 133055538430163) (lf 90169348931596) (lf 133055538430163) (lf 133055538430163)) (node (lf 1702429936701104186) (lf 945864778902454322) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9298122862643030704144))) (node (node (node (lf 1812062219) (lf 7896161312436369653788) (lf 1812062219) (lf 1812062219)) (node (lf 16711622837) (lf 1157555956185153558) (lf 16711622837) (lf 16711622837)) (node (lf 16980353243) (lf 7748524301755060109326) (lf 16980353243) (lf 16980353243)) (lf 3408153)) (node (node (lf 17044108140563) (lf 8855256902879259574312) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564849) (lf 1071965573770756166) (lf 1564849) (lf 1564849)) (node (lf 16175128745) (lf 1099009161029337110) (lf 16175128745) (lf 16175128745)) (lf 3293515)) (node (node (lf 1318945) (lf 7600896327959819272246) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 891802895300214792) (lf 61028197556295) (lf 61028197556295)) (node (lf 1126035163149394130) (lf 945864784405479494) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3408255)) (node (node (lf 1071961176731410598) (lf 9372081032898448162936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 103367511432038389123694614) (lf 8781397853597086302220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711438235534573660) (lf 1098989373040967750) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 6862972505321892069400))) (node (node (node (lf 112711552868493) (lf 8043537107742221467678) (lf 112711552868493) (lf 112711552868493)) (node (lf 16778756283) (lf 141303216979994) (lf 16778756283) (lf 16778756283)) (node (lf 8523603999) (lf 1126034056791670798) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 118209782161559) (lf 9371900844932887904296) (lf 118209782161559) (lf 118209782161559)) (node (lf 696393) (lf 1157560358258262098) (lf 696393) (lf 696393)) (node (lf 16040943819) (lf 891803990382395418) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 1324087980348211239) (lf 9371900852629469298742) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131406606491847) (lf 134149545803784) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826975031351) (lf 1126030759733182574) (lf 69826975031351) (lf 69826975031351)) (lf 6346391609265000529936)) (node (node (lf 16174686383) (lf 1107974028146950152) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 8781596011980690964492) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889919) (lf 9224444004624952574026) (lf 140204578889919) (lf 140204578889919)) (lf 6346391615862070296604)))) (node (node (node (node (lf 1368215) (lf 7600842270470639566876) (lf 1368215) (lf 1368215)) (node (lf 30239992635415) (lf 1125988426924900364) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978075) (lf 1071934784021938190) (lf 67626206978075) (lf 67626206978075)) (lf 3260675)) (node (node (lf 9346855575561) (lf 8855274911780210950174) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341791) (lf 135250937036833) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 7305658333195195957270) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 50031738707979) (lf 7600896323561772761134) (lf 50031738707979) (lf 50031738707979)) (node (lf 4899528713) (lf 9224002615577585745928) (lf 4899528713) (lf 4899528713)) (node (lf 69826438094895) (lf 1071967769371164698) (lf 69826438094895) (lf 69826438094895)) (lf 3482023)) (node (node (lf 6789194545579406164104) (lf 9298140900131284402234) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948497) (lf 7305550241306580729868) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259286072) (lf 9224281855247157641254) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043618164838932889616))) (node (node (node (lf 13490069641) (lf 9150422815860589019164) (lf 13490069641) (lf 13490069641)) (node (lf 3825655849) (lf 134151224279054) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967331868874) (lf 7748380186566983991310) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293453)) (node (node (lf 5570256915) (lf 9371927861033094037534) (lf 5570256915) (lf 5570256915)) (node (lf 17114325151) (lf 1157562554328760358) (lf 17114325151) (lf 17114325151)) (node (lf 1958119) (lf 8781541974282720559126) (lf 1958119) (lf 1958119)) (lf 3162439)) (node (node (lf 34636696870927) (lf 9298122879135705120814) (lf 34636696870927) (lf 34636696870927)) (node (lf 128657491869899) (lf 1098960781577469960) (lf 128657491869899) (lf 128657491869899)) (node (lf 1657395039200723024) (lf 1071947981786038310) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3277179)) (node (node (lf 1433647) (lf 8855401042256591503444) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 1071933684510310412) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140467) (lf 1071967769371164722) (lf 140204713140467) (lf 140204713140467)) (lf 9372080975723843518480))) (node (node (node (lf 5033385995) (lf 8855419025868775440412) (lf 5033385995) (lf 5033385995)) (node (lf 67624059232283) (lf 11007172634) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832803997) (lf 8781559984283183562766) (lf 14832803997) (lf 14832803997)) (lf 3522841)) (node (node (lf 30238650327059) (lf 7600959370658021179432) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548465) (lf 1157560357452955718) (lf 1548465) (lf 1548465)) (node (lf 16712081609) (lf 1126034057328541718) (lf 16712081609) (lf 16712081609)) (lf 3359055)) (node (node (lf 270353) (lf 9371783759039157452854) (lf 270353) (lf 270353)) (node (lf 100949364644900102929465358) (lf 134151425556488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028021) (lf 1126008769500627014) (lf 139104933028021) (lf 139104933028021)) (lf 3539327)) (node (node (lf 1071961176664227982) (lf 725157614459142152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068499) (lf 891789696731332620) (lf 135804653068499) (lf 135804653068499)) (node (lf 1711438235534327868) (lf 1098993771087544390) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 9371765728147973521432))) (node (node (node (lf 112161729937549) (lf 7527046288075924013086) (lf 112161729937549) (lf 112161729937549)) (node (lf 4094124061) (lf 141303753916442) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 82466727739414) (lf 14967070879) (lf 14967070879)) (lf 3227943)) (node (node (lf 10330428900450345598984) (lf 9298239969427482083368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5704884229) (lf 1157562559160598638) (lf 5704884229) (lf 5704884229)) (node (lf 16175161517) (lf 134151558971418) (lf 16175161517) (lf 16175161517)) (lf 3375457)) (node (node (lf 11745435815) (lf 9298239977124063477814) (lf 11745435815) (lf 11745435815)) (node (lf 8781650092566125297806) (lf 7748524298456525225992) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1684415537855774774) (lf 891803990382493734) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043492064049366286352)) (node (node (lf 32439284441139) (lf 1157503178955145228) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 1126034056657453068) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 1099009165055869010) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 141838208024580) (lf 9371657643955939688476) (lf 141838208024580) (lf 141838208024580)) (node (lf 1482805) (lf 747686058225090572) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 7305586271203111387150) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 9224480053213180903534) (lf 1056893) (lf 1056893))) (node (node (lf 43432789811215) (lf 8855220868584682405918) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 141298385584166) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1125982378402201622) (lf 17114587295) (lf 17114587295)) (lf 3457321)) (node (node (lf 7969822190145161576584) (lf 9372026947921477763116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 1157562559697469558) (lf 47834058006599) (lf 47834058006599)) (node (lf 16174915757) (lf 115454224252954) (lf 16174915757) (lf 16174915757)) (lf 3514795)) (node (node (lf 1333096279248805896) (lf 8043699252721969889338) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 7583965261) (lf 9076707886164538376200) (lf 7583965261) (lf 7583965261)) (node (lf 140204310421719) (lf 1107976775717503014) (lf 140204310421719) (lf 140204310421719)) (lf 7600842263873569800208))) (node (node (node (lf 13745036271621) (lf 9371729701549977747484) (lf 13745036271621) (lf 13745036271621)) (node (lf 93696104730989123407757334) (lf 141298251186190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 90169483345934) (lf 67626072629275) (lf 67626072629275)) (lf 3350935)) (node (node (lf 44533509398537) (lf 8855337962174994251806) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228243487) (lf 141298384650278) (lf 4228243487) (lf 4228243487)) (node (lf 1810593) (lf 9076545764274534137878) (lf 1810593) (lf 1810593)) (lf 3424567)) (node (node (lf 1286173) (lf 9297996778346138517550) (lf 1286173) (lf 1286173)) (node (lf 14027399305) (lf 639585917232857096) (lf 14027399305) (lf 14027399305)) (node (lf 140203773485231) (lf 1126015363751493658) (lf 140203773485231) (lf 140203773485231)) (lf 3277175)) (node (node (lf 163831125229578) (lf 9298239987019668127816) (lf 163831125229578) (lf 163831125229578)) (node (lf 1522266157846519826) (lf 9076437672385918910476) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9445854497302812229816) (lf 1099009162103078950) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043681215233716191248))) (node (node (node (lf 110511187435657) (lf 9298059818845317169180) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 141297310711830) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 891790796242960398) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 14295670941) (lf 7379481348182792060968) (lf 14295670941) (lf 14295670941)) (node (lf 466993) (lf 16375881778) (lf 466993) (lf 466993)) (node (lf 16040911047) (lf 1098989369819742230) (lf 16040911047) (lf 16040911047)) (lf 3342663)) (node (node (lf 86441664369572614550798350) (lf 9372026949020989390894) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912724082829) (lf 74770146344968) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974449) (lf 111061680865330) (lf 1974449) (lf 1974449)) (lf 3416479)) (node (node (lf 4228243471) (lf 8855419057754612645974) (lf 4228243471) (lf 4228243471)) (node (lf 1098999269854716114) (lf 891802895568650252) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138005018534075) (lf 1108000964973576242) (lf 138005018534075) (lf 138005018534075)) (lf 8855139800492854706200))) (node (node (node (lf 42333143965709) (lf 9372026939125384740892) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 108862456250394) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 1098993767329447950) (lf 8523604059) (lf 8523604059)) (lf 3375389)) (node (node (lf 10256777044238889312274) (lf 7896134297435675148328) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2105529) (lf 134153975898186) (lf 2105529) (lf 2105529)) (node (lf 131956832010408) (lf 111061680865306) (lf 131956832010408) (lf 131956832010408)) (lf 3342675)) (node (node (lf 99517413531813) (lf 7896134305132256542774) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405666967751) (lf 7453232278088559411208) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117027414004367540) (lf 1126010968523882570) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6862891436130552741904)) (node (node (lf 7583703087) (lf 1157516372826439688) (lf 7583703087) (lf 7583703087)) (node (lf 135804116066455) (lf 1125976880844259340) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 1126034060549767238) (lf 2089087) (lf 2089087)) (lf 7822320290746845429784)))) (node (node (node (node (lf 1171593) (lf 7822176177757792567324) (lf 1171593) (lf 1171593)) (node (lf 134702591025317) (lf 945844441829752844) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 9076473702282449567758) (lf 14564368585) (lf 14564368585)) (lf 2105597)) (node (node (lf 9961448981879765196810) (lf 7379517371482252951582) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685107373) (lf 141300533067846) (lf 12685107373) (lf 12685107373)) (node (lf 761945) (lf 909817294749253654) (lf 761945) (lf 761945)) (lf 3260715)) (node (node (lf 50031738724379) (lf 7600878309163263246382) (lf 50031738724379) (lf 50031738724379)) (node (lf 179226167328839) (lf 738667313829609480) (lf 179226167328839) (lf 179226167328839)) (node (lf 131957100478636) (lf 137447141163034) (lf 131957100478636) (lf 131957100478636)) (lf 3285391)) (node (node (lf 11342766245) (lf 8043708259921224646714) (lf 11342766245) (lf 11342766245)) (node (lf 7583965201) (lf 9076870015751124008968) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957968363702) (lf 8781541983078813581350) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7379517363785671557136))) (node (node (node (lf 40134926016521) (lf 7822239228152575868956) (lf 40134926016521) (lf 40134926016521)) (node (lf 855785096552431766) (lf 141296774037518) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138003676356811) (lf 1071946880798015502) (lf 138003676356811) (lf 138003676356811)) (lf 3514795)) (node (node (lf 7674638256168252850316) (lf 7896161313535881281566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 1157536166049300518) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 945838390623223830) (lf 2105553) (lf 2105553)) (lf 3408193)) (node (node (lf 10478164998020239958042) (lf 9371846805035894243374) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1486230763086635018) (lf 1098956383530893320) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9372026984762366017742) (lf 135256305745946) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424633)) (node (node (lf 11879686309) (lf 9371927886321861476428) (lf 11879686309) (lf 11879686309)) (node (lf 133605361377491) (lf 7305586270103599759372) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 1126034058402283558) (lf 68727731871803) (lf 68727731871803)) (lf 9298086833846011674640))) (node (node (node (lf 1812045835) (lf 7822347314543632957468) (lf 1812045835) (lf 1812045835)) (node (lf 16711622839) (lf 909815645481811990) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 134149948456974) (lf 8389369885) (lf 8389369885)) (lf 3277079)) (node (node (lf 14228553884) (lf 9371729708147047514152) (lf 14228553884) (lf 14228553884)) (node (lf 96718788214909369626001440) (lf 909835987185123398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15503777959) (lf 1098993767866318870) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 999903581619609750) (lf 8043618184630142189620) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1695823) (lf 1125974681820807176) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 135250937036850) (lf 16846348531) (lf 16846348531)) (lf 3539325)) (node (node (lf 131403384938639) (lf 9372026973210245202010) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 747674507313201164) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298289549712696230074) (lf 135256305745970) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8855193843688383250456))) (node (node (node (lf 81000834017453136196747268) (lf 7600815249972386922526) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 137451705696443) (lf 115459526115354) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054815) (lf 9076870019049658892302) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 118208171548823) (lf 7896161319033439420456) (lf 118208171548823) (lf 118208171548823)) (node (lf 9445588753034933305504) (lf 1157555960211685458) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2056427) (lf 135250937036826) (lf 2056427) (lf 2056427)) (lf 3473749)) (node (node (lf 12081004709) (lf 7896161326730020814902) (lf 12081004709) (lf 12081004709)) (node (lf 131406606491851) (lf 891787497708077064) (lf 131406606491851) (lf 131406606491851)) (node (lf 69827109511255) (lf 1126015366570393682) (lf 69827109511255) (lf 69827109511255)) (lf 8855139796094808195088)) (node (node (lf 7583703057) (lf 1071945231127920648) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 7748542315054057996300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186097745982) (lf 9076743951245441122378) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9372026936926361485336)))) (node (node (node (node (lf 1237135) (lf 6862963500321660567580) (lf 1237135) (lf 1237135)) (node (lf 1098981675520925860) (lf 134151224262668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564270233) (lf 78068681228302) (lf 14564270233) (lf 14564270233)) (lf 3195139)) (node (node (lf 13892722831) (lf 7527109338470707314718) (lf 13892722831) (lf 13892722831)) (node (lf 12684992669) (lf 141303217422446) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 1107975678353915926) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195187)) (node (node (lf 50029859659787) (lf 9150404811357684154414) (lf 50029859659787) (lf 50029859659787)) (node (lf 14430101703) (lf 7453115184498247565320) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574799) (lf 134153706717210) (lf 69826572574799) (lf 69826572574799)) (lf 3408241)) (node (node (lf 101716168319113) (lf 8043735281518988918842) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432137) (lf 639588114645499916) (lf 14027432137) (lf 14027432137)) (node (lf 9372058511608756486326) (lf 8781559997477323096102) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7527109330774125920272))) (node (node (node (lf 9740205152083120300036) (lf 7527109337371195686940) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 9076653869361651826838) (lf 945844441963970574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967399051474) (lf 747675606824828942) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326217)) (node (node (lf 3422740499) (lf 8855419026968287068190) (lf 3422740499) (lf 3422740499)) (node (lf 12819292319) (lf 134151559979046) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1125982378402398230) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 1302559) (lf 9298113871936450363438) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 7305586267904576503816) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762097385646) (lf 891803996690890790) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3187075)) (node (node (lf 11611185293) (lf 9298239990318203011150) (lf 11611185293) (lf 11611185293)) (node (lf 133055538446547) (lf 747674506507796492) (lf 133055538446547) (lf 133055538446547)) (node (lf 13946306041455445753914) (lf 1071965570347876402) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 9298239956233342550032))) (node (node (node (lf 122891) (lf 8043735265026314502172) (lf 122891) (lf 122891)) (node (lf 12416524441) (lf 134151224344598) (lf 12416524441) (lf 12416524441)) (node (lf 14832853149) (lf 1098987170259582990) (lf 14832853149) (lf 14832853149)) (lf 3424537)) (node (node (lf 30238650343447) (lf 9297978760649094119464) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564833) (lf 1157555959406379078) (lf 1564833) (lf 1564833)) (node (lf 16711999689) (lf 9076870023447705403414) (lf 16711999689) (lf 16711999689)) (lf 3342667)) (node (node (lf 270367) (lf 8043618185729653817398) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 909817293809729544) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 1071965573972082758) (lf 139104933028083) (lf 139104933028083)) (lf 3441023)) (node (node (lf 1071953480082833550) (lf 10805583898) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441748167) (lf 1098969577939058700) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438235534573628) (lf 9076707920249398837318) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 7600842268271616311320))) (node (node (node (lf 112711552966797) (lf 8855193846986918133790) (lf 112711552966797) (lf 112711552966797)) (node (lf 16778772667) (lf 16375881754) (lf 16778772667) (lf 16778772667)) (node (lf 14967070935) (lf 9224480000436622770190) (lf 14967070935) (lf 14967070935)) (lf 3522847)) (node (node (lf 14429905047) (lf 8855401018067335692328) (lf 14429905047) (lf 14429905047)) (node (lf 5704851461) (lf 1157562557281550418) (lf 5704851461) (lf 5704851461)) (node (lf 16846250187) (lf 909818389160312858) (lf 16846250187) (lf 16846250187)) (lf 3539287)) (node (node (lf 161631296618535) (lf 8855401025763917086774) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532684431) (lf 1107960283043086344) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537923154006) (lf 135256306122870) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6862900443329807499280)) (node (node (lf 11879686313) (lf 1157560353292206088) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 1098993767195230220) (lf 5973401673) (lf 5973401673)) (node (lf 140204578824383) (lf 1108019662308687946) (lf 140204578824383) (lf 140204578824383)) (lf 6862900449926877265948)))) (node (node (node (node (lf 1630359) (lf 7822203199355556839452) (lf 1630359) (lf 1630359)) (node (lf 65424633258023) (lf 1157562552583929868) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626341195803) (lf 134149948260366) (lf 67626341195803) (lf 67626341195803)) (lf 3285391)) (node (node (lf 26939175854093) (lf 9150422816960100646942) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341883) (lf 135250937389174) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 7453232285785140805654) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 85231410240267290920763402) (lf 7896044228741662457902) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101460473106039095304) (lf 5534662808028219293704) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1648379043718479918) (lf 134153975185434) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3506545)) (node (node (lf 3959808011) (lf 9371927876426256826426) (lf 3959808011) (lf 3959808011)) (node (lf 1728595) (lf 7453124193896525578252) (lf 1728595) (lf 1728595)) (node (lf 1693423836756377656) (lf 8781596026274342125606) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 8855274904083629555728))) (node (node (node (lf 11342651529) (lf 9297996768450533867548) (lf 11342651529) (lf 11342651529)) (node (lf 3825655833) (lf 141303619895310) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 8781397854696597929998) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 5570453523) (lf 9298239963929923944478) (lf 5570453523) (lf 5570453523)) (node (lf 516153) (lf 108862456250418) (lf 516153) (lf 516153)) (node (lf 2023655) (lf 1098987170796453910) (lf 2023655) (lf 2023655)) (lf 3211591)) (node (node (lf 52228882915343) (lf 9371909855430677545006) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 9076473698983914684424) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323012656) (lf 134151560003622) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947)) (node (node (lf 3288719399) (lf 9298122900026426048596) (lf 3288719399) (lf 3288719399)) (node (lf 134705007206611) (lf 134149814042636) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067163867) (lf 134153975185458) (lf 139105067163867) (lf 139105067163867)) (lf 5829873772398985314328))) (node (node (node (lf 614411) (lf 9150566931048665137180) (lf 614411) (lf 614411)) (node (lf 4228341811) (lf 91270269943834) (lf 4228341811) (lf 4228341811)) (node (lf 16980353229) (lf 1098989369282871310) (lf 16980353229) (lf 16980353229)) (lf 3195163)) (node (node (lf 47830836371475) (lf 7896107275837910876200) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548449) (lf 1157562556476244038) (lf 1548449) (lf 1548449)) (node (lf 16712081577) (lf 9224480004834669281302) (lf 16712081577) (lf 16712081577)) (lf 3195219)) (node (node (lf 1319071) (lf 7896107283534492270646) (lf 1319071) (lf 1319071)) (node (lf 100949364644900102929432590) (lf 1107975677414391816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641074869) (lf 945866983428735050) (lf 136905641074869) (lf 136905641074869)) (lf 6862873421732043227152)) (node (node (lf 1450033) (lf 1157503178686709768) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 909804095509250060) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599029) (lf 9076743949046417866822) (lf 16980599029) (lf 16980599029)) (lf 7527109335172172431384))) (node (node (node (lf 112161730035853) (lf 8043555122140730982430) (lf 112161730035853) (lf 112161730035853)) (node (lf 8389107771) (lf 137449758998554) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 909809593067192342) (lf 14967038159) (lf 14967038159)) (lf 3260711)) (node (node (lf 10330573028833030774806) (lf 9372026945722454507560) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 630789) (lf 135256306098294) (lf 630789) (lf 630789)) (node (lf 16980467885) (lf 1107976775717404698) (lf 16980467885) (lf 16980467885)) (lf 3408225)) (node (node (lf 12282355879) (lf 9372026953419035902006) (lf 12282355879) (lf 12282355879)) (node (lf 8781650092566125265038) (lf 1098987169856929800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204444672243) (lf 909818389160411174) (lf 140204444672243) (lf 140204444672243)) (lf 7379454313390888255504)) (node (node (lf 11289668611578937106450) (lf 725162012774154252) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5973385241) (lf 675618011176157198) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099197104318) (lf 1108019662845558866) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8043492070646436053020))))))
set_option maxRecDepth 524288 in
private def p23882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c641d5862b09761a141898187004a0caa375c075016514de1fe84470b3e0eec375872c8383070426dc54d1c91070630684db0c26183c4bd850d05ce0704761894c83831834308898112c21004309897f0716180c17582d9048a167c27184c3097a1cbc55c8af90c561c642a081c103aa246a26dc97b0c1a0b8416c8f0909b612ec2a985369e13153426d84ba8cbb18c432e4a9b83da15024bdc97b153613bc30682e105b214da54dc4b91dd925ee308860f12f612e42b28a9a92f712e4308860f05ce0b844bd8563042d25ee27784f10c1e18344c184a5093e0b8416c80c7106a09cc21c895d12f62b2608785af150114de137895d160a099456445358a6e12d429a4f07889e0a2c782c12f1e0719b4317874d0bb93c0602c832e9dff2b7c1aa8afc9dfb099472fc0bf1cbd3bee309860f09da142a77cc3a71def001c371870f0c392b06262852e8e6f001c01c86330c2919e601b86790c671cdc31946838d062b041864ef585d60b64010801b03a53bce10e8e1a9de30bac16c801d002e074a777c42107493bb6308860f1dd708542b24ee98c1a12142594ee788ae04d2772c2a104760b3a40dc1f702ce067240bc81704fe09ec40d4817902e0a2441f4ee3872e0caa334c66902653b8616c849f02a13b7e2a584ba9dbb1afc1864e8b83863a2a758c33506f5165635782ce87d71644758858f0aa20c541f5414d82be05322c8c591096e165276dc54f0b193b6613282048e1318c438448c58c561cba334c4970cd21d1c37f42a991b20aa4462446182c2118403b81348dd71d1c37547058c5e1c1424b4ed789360dea76ac31100451d463a987509da7197c326c7390c993b466b784231acd3b3e3a386a09d9b0e9409286e10cc31c943304ecb89de1442764caa3154a0bba763c1631d6a12ac17746a38e621a8a762c54f09753b0e0b38291042d3b0626784ba8297057c0a54ebf89de12ea75ec47d08693aee26184ba9d7308340c5816c9d6f1c3c347441388263ad2718c32f1c62069220bc163082e041a75ac163020d3ace0af82b1029518fe31f87390d9d3ac626684cb00453abe36886e09d5b1bec39f4eab812a3aa675086c09d4f384c3674ea5898e12ea74dc28b1d353a8e04a867d1d431c943204e9f898a12ea30cc6bf0c321b3c1974e9d897a17cc2cb45f18c0a17c274dc607089e0b3c09986af1d331d1c3344e97859e1c6c38e86b29d2b000c00081250cc6187c36983329d271b8439dc7250e751bd63a986f49d231c5436ec7530db93a3e7188e349d1b3a240d14e8b9cfe3a2671e868a8d2b08540b741ab8c521a540d5464f8e1e193a743c4251cdd3a1625782ed05d601d40574add95ba0c2a362c6fb0d893a0e1998e819c62069a73fc0570386069a73cce410cc1189e31386929ce71a44311c0070c43188c3104e71866638c47104e279c4e0c2a735c6270d053986341830f1583189c363496792ce13cc307860d05c20b64560854f1cc1394639c863e9c3739440bd4ac192ce13cc309860d1ce20b644b384f30c1e18341708ac11cd5382e309861109c6139418d8183061605dc56ec6c50df61a02560c34f1582259c3098611083639cc218836d1c162b7470d8af51cf2186435f830b063639f625e84e29cf3184430786df074a0ee4580854b0ac5386e27986130c22183c306821f1cf2186434b820504b6172c25b8531037a05ec34086230d8a386c1854e798c26184433d86bf02f20c2c0c1831b09d52b76705896709e6184c3088add043e39e473486970c3212f4272867b1cf7060c0bc4e798c1e183412d85cb0a962b62739c2d912ce13cc307860d094a127c1708e73086939de1d38e759cda0c3a560c96709e6183c30682e105b22b045618e738aa63982719c4bd09752b0656589671ce638cc1cf8a65094a127c20d8ac1086939ce27986130c1a39c625e852e95830d3c1b68ac11cdf0f2c1878e0d1cdb1afc39c86de9c67259c279860f0c1a38ca735c26d0b991b4639286d092cf183c30684ef12ce38ce71985cc9cd3087c102496792ce13bc72a854b159125a628e851912d1398e10f83cb1cbd395e1018e5d07491b9637d86e495e71c3c37149679cae13bc731854b0a9e259c5794e65866a142a4b3c17105b20b9c1188e0b094a127c21a841b0c26183c7328a7916022be4285833512ce39a41318e5e92cf2c04309860d0956127c1f48ad9079625dc4bc851712cd39a61e7801f14b1399e0e281a29ccb087c5804e6389de3952730c26d0b95382e05f8e0a9cbf0e9c1028e5d8dca1bec34e4e5b839605ea72ccafb06aa2b7272bc4ef0aa63956307860d1c66172a729c1791ca319ec30c86970409393e3098611095e12ac2608e4d865613aa725c21d14b518e639b86389c93184430783c10ac5391e387869a9c8b0cc4721c0070da23906392861a9c7f00f40584e3d9c2605da71dc1a50352143271cc4bf15f538de2ba89489c6b017c1984e3385c20b641364e318d2238be37d86d49c5b01741994e2b86aa38a6199830f1c4f38743674e258c2218341f0858c9c47098c10249418c2618344a089430a2e0cca710c05b034d387e34881a69c3b1ce435f468d8e4a1a3270dc31b09c538660e28e0f1c2f05ec70ac68b1c271ce433d4e1186aa0c3a707c05b038a069a706c0bd074d382e05d8a709c1313342c74a53817e02dc558822d14a5) (q (ReplayFast.packedGroup 6 0x1cc162828b050a0a244338951120e118403887950f720e240f28025005623fc40d8167004226ba039c60d0c22184c4e880a70fde092c20280610c1e274c30182ed01821244227844b10ce1e5403b8073120e1ee40f480c31dc22304078859e83cb056c08180ad0287195c398864481e3056c39787350c5618bc32286b10cb602a4167814301fd030e30686130fde12ac00d800f1dc626a4249802d13e5030630686110c26274405387ef0496101430180c1018600642cf860d0c22184c4e880a70fde092c202815b093e0bb417382d90e6a18bc32d80ff029e230406b822f030d03ae309860d0956127c17382d907e208dc4e580db030d030e060860d0c26029c3f784ab093e0bb416c8153118203ac0f280d9139603c41f8856d0c1a184430989d1014e1fbc202815b0c1e274c30180c3004a1baa0f2c60d0c22184c4e880a70fde092c202815b0c1e274c30184a5093e294407f86550c521d142ec85a90872291c21389ce81d7030407540f78c5e1bc2075c34b01d503c6309860d095e0bb41758317002a0c544dc80b113521ee4016808713bd03ae29b860d0c26127c16c82ed02a6230453c8a3f02722962060c60d0c22184c4e880a70fde092c202815b0c0612bc255849f05da0bac0698011002e007c07f80b10cae1ee431586b10e023b8446080c1092e11cc23789b913960dfc07b818705460b3c19581e5128e14ac27140c18c1a184c25782eb05da02c43dc84ab071a0cac4d440a780c2183c306861313a618444e88603095e0bb417587bb01d6004407880f3002e030446081870b22272c058886702ae090415183f908de15cc3dc844f05163a6c33480a713ed24260ac844f05163c0c78b46a98c621aa23a9c1c915691a963a986a48183030448447bb85d60b9c17082d90f763b1a484c60d0c22184c4e880f101e6061c2c889cb0ae62c023ddc6130c223c42375c24b0b36040c39a86b38e0e196a350c1e70a8118b655581c515ad030e30986110c1e183430184af09560bac17382d901860cac27184eb1e2a12d425e84c3097e142c40d81d50dd624bc35089d10f76254c4a4838b02ba07bc14285410e3618b43598ee50462061a350c4ab095e0cac25e84c3125e0b6417581d50c1a2b6420086a112120c744f381c513e11a86301824512621a82497c2d905d60754306892f1572071457c4f17851604ca78ac6130c22183c27184b50a191bf633786fc9e27195c39887008c8f18b432346f98c621be2788c0411e2103ae24f82ed05b203ac0a74f11807e13aa787c7150cdf1d4c3374f0d897a14c2785c57d1e131a5c391c7390e453b0e308860d1d853bee308860d0996163a775c6110c1a0b9c16c822f046215242658ec387ce1632726c67f1c8e0802725c19b02d9030e25584af0656184c308860f09d6138c4d784b71dd50306308860f018603042b54ae18ae6272a4f4c6110c1e18344ea85731399260624b859f118a1c0246cc215019200fc0b645378a6e23624a6c2eb05ce0b8416c8013003a3b1a29bc215129a14dc01089af0c26184425584af1c9914de309861105d60b9c0ce8536929b184c308860f129a260427149b39596392c55d49b18c261844275494d8c26184430780431299260625a850a8927184c308860f0926138c0638980935f184c30884af09560bac173819d0656130c27146a1850a08242cf86a10e8e1cb24d6c6130c22130c0c884e4931718c43254981896e15924bdc2cf0d6218ac397859e92f3180c396859e92c3184c30884c3031e1392498c2e705b2130c25f8ab9160208c4426c21f030d1e56498884d0c1e184c28986110f2a059c4a6c50b096a1392498c84d11b21e5477d816d031e2be430682eb05b2075455c81c512611e5630786130f2a144a46cc6130c22183c2b284b90a15213630786130a26018430689b10c0612bc24f82eb05b2142c77d84ef09e2236442680710f5a05740f7838f0a821c7c31786490152020c0ec837d126202244d648d98c1a183c4d98603094a127c17082d902b2113c14585dd0e9a18bc336813104e610e44c5810f135d1f76316871a8f2b0bac17081ba8d1312fc26189f713ce087c4f446878c621a22249c6130c22183c2b184b709c5123e1fe859e830f25ec30686111302184c4bf860f1306180c25584a5093e143428581870d0e123c24983f907fa10144bc89750fba0f1c06180c5106a159414585490bba0fb43a281050c521bac38b879503de150238cc42715c11a1e30686111302184c4bf860f1306180c25782ed05d61a1c41a8159089e0a2c18985dd058e092412587450e9a23643ee86290c5e1c5c336854102660e2c1c7806112c21e5402480b28d0f184c307897b0a1614343068611130225fc30186870b3e1cb439787350c5218ac31787450e32196c4a687dd02b6040c01286eb0f2a393e0f7838f0a812536307860d1306180c06180c112ea253422382850bb91a1e12582450fba03044a643138516113c2cf85dd0e5a07063a38744830f18340e088d90626061c34346eb895e0bb417586ea8d0f184c30885379c9e13920c3c60d0c2625fc0f68611130209243018025030e1a14343862b0c5a1c6432c8541092a0e2c1c7810312c21e5402387dc8627180c307860d130618444c0839f03822364124853712ea184c4bf81ed12f612bc255849307f210042a0897912c2) (ReplayFast.packedGroup 6 0x14fa1fec56108b617921fcc28b0bb50a1624382bd0c0217fc124c54f097e3afa0bec4970dfa0522084c2850c0e0784772810902f9076e0a284290df219da099c15d00ce1134099417f82b20a1c032813282fb181c22385dc820f001c73c811e814f15341e083b480ef125c78980fe807b00f430986110c1e183425784ab05d60b9c16c800f0036006400b832b1356029c0ea894b09c618b425f831d046e1a244c140438d0605e2020c4cb0aa2389201fc64b0d721b2a01ec60f0c1a127c16c82ed00ee00440a988c302ae004c00a8025008a184402089ab0716184c30184af05d600f427587bd007e07bc3f881070a7e14541bf81db0085041e307860d0c2227541258401008a0e2c30184ab093e1c6c38f871d0e0e1ccc32c86c90b3a040418f856d07a20fe203bc60f0c1a01044d582ed095e12ac24f82eb05ce0b6405887bd00ee008400f810702a61fc4461802d13be021405381db129501de306860f095e0bac17680b10f7a01043098611093e0b6427580a706fe010c0be81da8087183c30689bb008a252c28d84da808301dc188814f00ee124428a8311008a1834307817f0f7a0e3c0f7815d0c22275430182ed0956127c16c80250022010c020815312021fc44618249080a14fc38d871d0e6619642ce81010ada0ff20a7c4af09560caa03bc60d0c1e05fc3de89bb029e01dc77884db8c1e18344dd8613129614d40448a3a80ef183c30689bb09b6053c0bf87bd0c260bb4255849f05ce0b6408381530fe2230c04389df147600ac29a80771201136e0a78045070a1834307817f0f7a07bc0ae860305da127c16c80250022054c46180870a7e02ac249c71f07d71c1c324417f85da12bc1758e3e829f183c30680450c2212ac24f82eb05b2145428d894b03b625340bf801d002600843f8898307d6053a248c4af093e0c441bf448f83de0e3c05443fd81b20fe61f889cc829f0fc40a743158a920b0625f84ba857f0564783414f8c1e18344f4814f139903c60ad824b080a03c407f42458e9a0906383866c83ff152425d41e58c2618440f2414f81b6296a084c1c10d5d031606288631082046440340c5818a228c086899e820b130425d40ed81da09a41318acc81eb18c433b40ed9502099453240eb9d2e1502062c10f021622f204fc60d013e209a052cabd14c2028613481a4813f183c306894b12862b244944071821e2a02031c4ef0b990116306861305da01c425282e1008a04d44334045813e018c02280d300e2184c30684af094a127c17682d9029e2304085810d1342273c21c84350b8e392450c8ae9069a0d043ca40738e9218ac039409f8c1a184c30789d30516113c0ac86031e09018e307860d0c26274c145844f02b2180c0318f0480e71bb41dd40638c1a184c16c849f008a034c176814f1182042c4d0806305c20b6427b827280c7183430982d9093e011406982ed029e230403980450272034c09384ab05ce027c0318eb511b228fa031c6130c1a011405a8109095e0bac1768071015e1ee409c89fd00c6001c30e861f0d36042c09387ef0192035c10381ff145d027e06986130c1a0bac17382e105b2003c00d80191d8e1fbc06c80d701d6272c0c384bf0b1612ea039c60d0c260b6424f804501a60bb40a788c1027201c425782eb05ce0b8404f87490c56289c007801901663b1c0ce87b90fde23fc03989b0813f183c3068613013d012625784a506990116309860d0c1e274c14580450c521d14024409f93a60a2c024c44f0c061772023c15902650116306861302b218444e88655008a1fbc202824b01fd0116306861300922544396861113a2183c17382d9008a031452c89c307fa011c1208187046615242b1404785ce296416c860d0c22184c4e886030b3615b4119818709b60c52022c0710c1a184430984af05da0bac04f87b90166011402384ea813f1834308861313a2027c4e583f90dfe19c430789d3089e0564038860301ea0afc120818701da0414460846f092e052405280a113b503d6396860d0c2618444e8809f13960fe407a86af0c1e274c14581590c060b8416c82cf0b3615cc0c380ed11820a7413689a081eb0b1c30686110c262744301859e813f1834309804912a21cb430889d10c0603d40c38241018a123c4e140498d5e19c432a860f0c1a184c4e9828b02b201c430889d10c0612bc17682eb048a12443f7849309160fe420089cb1352027c07780f51182061c15182cf0292020c05787b9009214da04fc2eb05ce0b8416c80411d8d0126309860d09560b9c16081eb013e23fc0a48049118203bc75a45378c1a184c30889d1092610044d483f91396122c32a84910fde091435786710c1e274c145815900e2180c50080ef01ea23040c382a3059e05240f580a311fe01244ed44938c1a184c30889d1048a25e2248c24502b2101407f43158c1a184430989d10956127c52d83ed15c10b16398865685131ac416741e589821392078c65b0c5e1cd42cf40c389da14ba060c4ed0a6100f63088613095e0bb417580b1007a00ec27540a78c26184473e407785d60b640be81d280e707ac015860d0c22184c4e8824b080a056c30186570d0a1cbc08080d300e606142ce81710ada03aa039c6130c1a127c17682d90622006c4dc89df02a6021c46040718c1a184430989d1014e1fbc125840500c2183c4e982e705c2))) (q (ReplayFast.packedGroup 6 0x55c0ed462d8a3a18b2189c60706251bee28a872e850b183414246c982b23a6a078c60901e10fe630383f88d43182c350459f8c12167a098c159026104be0ac812e825b056409645ed8c0a17b22f7c6050bdd175e30385d6815b057405640a982ba02a229ec60b0a79150630585408207056c08140ff82b603fa07ec15b01f904060ad81008bbb181c2ee45d58c0e17522edc6070bb51ab638386c88ceb1c1c33a46258d5a189234fc6ad0d3d194e35686528c6f1ab431b46658df61992328c6fb0ca118f637d863c8db71c7436d46ed8e621bb2353c7310d4d1b663a386d88d571d1c35546638e1e198a31dc7250c7518d639c8634892f1c0c24b46b58e02125a30ac6ff092d0b3e35a82ce800f185400346258c4a001a30bc617000d05160ab8144828f055c0a340ab82ba02aa0a4c15702910e2e1c5858a885311e421444db8c1a136a1fec60f07f9123e0ae848e9037182c72747f1807a3b0a3f7c1611dcd1eee128881a8167059405940b182ca02c2057c165015d04d60b0813482a7057c0a946018c1a18022d3c6110b4d05460af81508bff18342ff45fd8c1a17f22f2c60f0bc907ee0b281fa88c30a5c2304709840a1a6c0d246b7859e125c38486b68d730b3c35c86b68f7308140d3869b9d6e1a6a3cdc3331d5e0e9a3cac3cb08421e540028e768f2b0f2c2108e2883bb02fc73141d783ae0b540ee459d80aa16723c8c54d09751d4e05f83a28e370e3c24b87030e3a1c6c7274745807a184c30884af0956138c4d6832a8e7b154c25d46d58b763ab436a472f8d620d5451a472791322634043879a8c3b18740034719958a087c57d470d813a024a365ce1d0d2d19ee01e8e0a8c8710941d245d984320f242e345719d4605ea25ac6fb0c850bb61e8830e81171094706403d8986022c260803c811712dc25a8e54807b0b8416c826f007a12f4378849f095e020c1bf82eb03a6184c308860d01da247449189251252022c28b85710e19022e01e86f10d9605ec33d87390d16022c56f835b15f9022e17082d904e60bb40418ee101161764134835b14d1022e37882eb05b2020c0e988830116069a30dc61b000d1c3625e8e388e171c3c39346fd8e1e1cf237cc7410b751b2e555835b15691ac636586b115ad1bc60e187528dd70c3c371ce1d0d151b2e1ac835b15a11afe3c8808511251ac61ab8ae48d5f1abc38c8a708d5f10942108a6c8d27129424f84388c07180c521407185b20b9c11882e115fa2ad457d8ac5043e09c453a826700e11a2656e817a8d0b1c9438646779c860cca336c05d084e0cca334cab5158a087452a465b82f6188600386210d0119662f487250e1a148201ec4bf098600f232ac05f1ce1133e1e68656807b00f426084b50c1a12dc30785cb0b92106c25e865504b6184c4b38a6115762aac02d84cf155e10c455880bd07960e9c371870f0d1e38ea267c355099d19564b38ab48c93192452589b304422a9a30fc5bb1d260e9a301c2d905ce08c451d8a2b148228bc2f4884c8bd70f4432b4573808a184c30689910a32265201ec4c3007906fe34985bb0d5a1d0201ec4bf05d60b6425e81d50caa0b84139803d065a0b9c11880ed0ae606fc301861f0bd62ad455385e9030e088400b8a4a8caf0c3c322c0070d7e1ce430b4603896a184c307860d1252249c2d58e65124117ae16c82e7046212d4309860f0c3e0714562821f1cca01c20dfc2d905ce08c4306853f0c3e06fc55a85e9008a265229fc6130c22183448e8929124a248c48585710a2e2bea0dfc2d905ce08c430986030c3e07140df8ac5043e061c4ac89550bd60e1429f8e9106b915ce55e85730c89195617082d904e612f430682eb148628ec0ec8a23098612fc1348a2b148207142f489288c971ce476e46499366087c1118a4c8c8b2a045838acd0176087c70d46418b563a0a2b9cafd038a2af22b7c5e90a41116e308860d08b615cc2b8856f122515ce306861108b6061c2b9893e8c631ce4385461f95f6071455d45c79cc205ea267c4b50c26183c285850d067e02960d4862e80e3183c0c389570b56256a01ec0a5094a127c21c82e105b209cc25e807115da2b9417582d9098612fc0ea803d15d501c62608071097a129424f843905c20b64139860d095e0bac1bc84cf0c62130c25f81d51cb2248449485e90c3d133e17082d904e60bac2ec8269098612fc0ea8a7d007b17a401e407180be12f417082d904e612d4309860f05d6142c286833f08c206a40d186910df61b5419780710b8e3bfa052c1bd05c20b6413984b50c26183c25e84cf00be142c286833f08c206a403886d50df61a440d285d9038a130c05244cf894a127c21c8aed14da2b9413481c5008a2abc26786318c1e18344c789950b56264a317c05f1c6100f6306803d128616bc494462d8a2e1e240438886899f12bc24f84c9099e0de2315c5ab0b622622314c9030b5a241204fce8f034901c619684a5093e10e471a832f0c3e01c4022c51d0a360112038c613013e145c49188230b6201c230fca75084e2bf22ecca7504d22bf22e6c0bd0749171e26781d48b3b02d409c859b812a001c72086408ab3156425d458b8c162a6a29bc51f065e38bc38844db88f61802248c48107d1116e48b8e371275113610f826502f60e7670a81a083f70e740fd80b088530e447584397872e114c25944018c16) (q (ReplayFast.packedGroup 6 0xa54320c45f0bc9120e241814c8c5b03a418786530d8d184e203861188fe0bba307c4310675183610e80b70c4205e22c2c585049d180e27984bd1dbd16461f285510765134e27e84d3097515ce2a78e9e8a7f150c25e8513057614ba289c4bd096b150c29944b388a611641da44af8a86143a01ec03d13250e5e01e839685df00f42594277807a0bba13ac27505a209da255c41b069e0cf21d6c3ad11751296086883e8343209c0d0449f8eb2100219bc3370975116e42588ab0216261a219c7f510fe043c43d43e384d2069a1d8c3d10446010a1d6c99d021621821d5c42704d21952175c05701250b9e25a809485c30d5c7138f0085b3087c2e341bf80be3a040ba40419c5e38d201ec041037a00f43098611095e12ac17582d909ca138c1708745065607540cd81bf069e2a1c33d8a8e85c33bd4020423780be3a0a0f2c0bf1cad030602f80c0837f00f4309860d0185061e0c18978829f13b425d40c191860cba038c139012901160df81a68083010427880448093072c0bb4041808213bc022c049007a12ea020c041154a0104024803d097613bc7768b048083053c010804101822b942d48693008a01c2076c1c10c2901062d482e105b209bc0a784a5093e03b40c380411542061e0c3860f05ce2b2c575826500be079411b8641124d07960e289611575061e0c382e703ca2c02173c049029e0b9c16c8efb0fe2258411741878b52053c252849f154201060208433008a2a4a076c049029e15b42f480ed0042061a076c5a9094a127c17382d9046603b41f18439076d03b62d482e105b209bc30684a5093e10cc07686af133d07960f2814f1dd6061e2b9818683cb00840a7404585ce01240a78efb05b21fc41178171007a1834308858d0792086402080c10c26183c02f81e515de2b0c1328a530f721c24102804503521a742898e2f06fb0cfc0ba41e580be108477e8ac5149a02e41d386e10da20ccc022894082eb017c19740498092184c30784b90a1a142c0a780c1095e12ac24f82e705b2006c00f801500423a140a98eb502ea154c02082330c92180c0c3862d03ca0eac487837d066a0c5c1d843ab830e007c25582e7002a3ad400d849f05b2054c0108613039625a428c8a4b062e116c4bb41e585b20b9c1198649030e154c30983ab075a079435f81cb0a32292c22dc7db01b222520f2c1870c1e246448a845b0b562c1a0bac4a5095605d41e3814f003e0b9c00a8eb50042184c30784b90a1a03343dd81e4846f184c3068237125101b6026806c846f145c49141758092053c06082e105b2152c2a4817504de03b4257849f05ce0b6400d801f00420df411b853e82eb15242a6854b0092053c17382d902ea2bd457b85e9003e008411b8649030d05d630786130972142c1a585490a96012428681a9029e05d40108573803e192229fc5730a7d05d60ba8acb159a2a2c2f489611dd6061a0bac2eb05ce0b8416c80bf0b22287c76481e512c200340c18abd038a014431081748b230994384849700ae006c4fe419d80a21c22024c6130c1e12e428681a90a16030401e804915ca0d2c50a819d158a2be476f854d15fa2bbc1328051017e1c220cec0c1029e008455a82190c22183438c866907ce1642024c0c10c1e184c25c850d009206dc54b4049865a184c30784b90092142a0a7c19d0182274456b8745156a1ac451d86110c2600f4271800f029d1ac635886f10cf506763088613007a139427189d1029e066c37d81c5033a2a3a37dc613007a184427184e50e8a053c0cd8a868c6f18dc363419d8c22184c01e84e505d60b9c0b8867b033a003c37d47598fba1d624efc4ef1dbd276e278834b0671275602881a293a313c401e86130c22183c25784ab05d60b84271850d0a161394195834b033606ea24bc05104ca1c22060c03d0c26183406042c782ba125c35a8647058a02ac1638102939f114421c49cd881e101c18c49cb8c8a0c2a4ddc31b09cd224e05d889293730d5419749b382d626c60b681a9040e250a449c2631125260e05f8982935f07042ca4925843224924d6ce73034926ae753832e9353022405549a1844202dc10248278352209a4cac21502d9264e14881f105dd26465088a0f05dd26365388a6f05dd262673981a29307087c100469b82da05ac10381a904021a6c0d14979840e05b24b3c70b0cfd256e18e8b26918b23142cf4959835205aa4aac0b9079e088c074495387720e924a8c199041f083c0b6472f81761cba461c8c30dad25360058b509297002c30d49499c8e18724a3c5cf0b960ae426d424f849e169a4a1c1a504731a6c101423584720b4c11a493f8176098c734493b88360cfc71a41db88d2076a498c41b079224be2a983b6924b081c100461986aa1864708491d8666245e75783a489d7169c27544b5896a1a42482c0bf1209241e77b83a2920b02e465548d9844605ea461c627034522f60e481a29147006c44cc01f1801224e10f87b8910f070c0bd48639c2e068a426c1c10e2d21060e181a2904f060c0b548238c461a741004747842205ba39cc00b16610a260f382888c7706f40d1406d813a002430d863b00d91cc613187088e5f098c10181a50e4b081c0d4816e8e3b13cc2638ede8d971b2c186464b8c96185a387c5e70aed1c1e2118e0c8e070d5c18747018afa0e9c2f3841b0ba11bfe229843683b7) (ReplayFast.packedGroup 6 0x31441c879d133a0a2c22785dd0e961f7440d899909fa13ec314808100ca285a099c06316060b7c25385e5010a12840af816105ae2b1c13381330a2a12f42a1817f084a18ac57880c5112a17f20bfc16502c220e43ce899d13320a2c22785dd03de0e3c426840082672c0c0428ac704ce0b7c25385e5094205940af816105ae17fc062862b10721e744ce828b089e17743a5874d0fba090440d899902fe04cc481850708b5018e0318a98892f01742118a1080c70214563824915fe0b9425685a705ae14ac25b80630a8613940c7849680c70b9425685a70a5612dc25082d70c02018c296818f09ca14140b5452d958e2bfc04282e505ae125e1188ab7043e098c24b452b89de128416b85d11c661802294c15f02c2217a24bc08502be05844ab888d021a20aa098c4cd0975021604289fd14ed04b61a08330810b04c409684a105ae02140a0c5fd025f13b42a18f0c810b04b4262812f14fe04c42768529092e057c0b285e714c6099444d85bb0f3a021439f8141144238bc4c7837314d6245419945298f7a2482097c12f14ed149e26281fe8a3313140a744978a8614c2096c4a105ae17fc09641d98aa20f841db414786e62782098c12d02be29fc25082e502ca0b7c17482d702c617fc2fe85290a4e14b40988a2103a6298c13284bb0aa2161c2c4898d004203e43938a67079a2912098c1bd09420b5c2fe85ff039e297c5318a7f04ca04c42938e3282630b940af82df05d20b5c0b185510b0e16244c680f9017e3bcc522412d94ee04b40af8a7f05ca0b7c17482d702c604bc0ec84b7097215242a68a6314f6263413280bf11361f944cf8131055611d42f4899914e60e3c12285310e2a06f43378147028a015c06b87b883b329fc096812f0a321ef40ec424583de10020ecc15f1136267c23a82ab026226640f7838f03b2051c33987dd0a8107660af889b05d20b5c0418087010a263c490852b03b104c60b08839048a240c2828507133a261c227828b00ce04c2122c1611072125c14380650a06267422781318bba09140984519825e04b42d78519097613ec27e8497120516be3de8a7e8a33267c4cc84bb09e213b45358a730a32145c11b412f825e298a226c4ed1c650ff62f4857c825f29fc09782e505be0ba416b83fd0f5a13c425d8e33062a130c5398a7b14be071422645ab89e20d2c19d4497835205940b08081140601a40328836825f0b9416f82e905ae12e42a4854d14c626342108a6b025e0ff60d483878d2a2972097c2d705be0b94174898d017e29ec19d834b1406125c110821f148a007452f412d85be129c53f8165107a16ac2f287a1025a298c0b285ab02be058417282df05d20b5c0b182650eee1e143af87670f461e3423485090a0a110c15582830b5e1e7c333812f070e029c06a80d70cd626340ce86db08420d0a096c2df094e057c0b08a7f02ca20f42d585e50f42275c0aa82e902c60ff453182650eee1e143af87670f3211a4284850508860ffc2d7879f070e085430a81bb1d320184096483d94fe05943ce87bd84ca298a3d0c7a114b91eb65358421014e26323d0c2df094e29fc0b285ab0bca1e5e0d486948b5f1e5c2d887ac8b571e842d785ab0f451e863d085b10f791ade05b86228d67066c0b545838b42139216cc3cb05b1127e1ab848f83860302167c359039203020a0c1bd02ca057c1a780990112288209dc49f0bdd03fe09d838f03de1adc167812b07d61acc247813901fd04ee0f7814102760b3c35980fe849f057c44d816105560a8c0628957095a128416b85831432093a2adc55d0ab603423e4c15f02c2227c086883c894b057c0b084a48f83057c0b081630f8204343e4485f90be042c45c48a18216113c45d47cd82be05840b187cd02161f122d6c15f02c216c42d683ac8c57057c0b085ab094b1294450445b82be0584315845a94470714449484180ae210250fc1c90a3d28662fe86030c0102ce0fc80b2942b015405d8624942302fc77c4a0f80b6189231fc359039618fa173c2e7034d280619d8391067927f6277854b0bbe173a4fbc3590ced27ce36b833293e31a643708203074a081c4f4c3b9019d121e24385fc93cf12e41db46138722154c2598553125e184c1da49e189ea0cf24e8c18f09cd264e18e89e292f305940b0807a92ef17cc560496980a2285a4b0c16502be0ba416b8099003207524a0c3cf1cbd24a607c801f07d1249e362830a9247245402d8051140605940b0834b00f52476533831d13c1246602f80571465245602f805b14d5243e2d085649187131444ac5510975199e09781450cde199a35ac9490409190e0b28163030600ac02589d8893706dc0b743f3863a0ec20a1c14301550fbe1f9849b07dd111604282a702910f7e1c484450d69054e243815282a33acc158815107be11f41db41b3817a190a0d7c1b5035e09da0d6c1ad036609da43fc4c309cd21ee27a8373067120fe31980368fe30f341d14395872a0dfe23c837e8fb70d2c0db807c8f371e6c3ed835906b636ca3edcdbd06ae36da3ddc2bd090e05423cdcc4d188e0d546244759831e09540b647458842247238cc19702d91bee04e80368de3063c0b546bf890a17fa358c4210f351abe218892e8d270d64199463f866618fc04a41f783ee0a3c13b467b831e19a626184e88cab1b9c1d1464980ae189214ac50d0a1e)))) (q (q (ReplayFast.packedGroup 6 0x1fc1cc807888b70c741864459867a2804308445588fa0532225c16302c20322221c3d905dd11060dc81b104ed10f62f3858e8877108c2e6443388460cc220fc0b90fe1104e70684ab061d102e1348e0e86c7114422c833a868f0d8c1a38338880b033407d803888030c3c25583a687f310c4120861306790f7e211805d1c890eb602f81a4871f060c0bb4389840a16ec10c85e70b2d0d0e21b80628627099c21281e485cf10c42d542bf86da276a15ec0c90826033a155c0b9079a283c32a429f9dee0e92143c05b0e5d0a0e05f89f084ff182c38d427d80ae0b9a13cc05b1125079e02d8a2282ff12f40bf412b83de04aa068c1e701a1027e02f809e84bb13cc2b9424f8c0e0afa125c4bf0b05091e2798976848b13b4289424389da14fa120c4f70c1d082e2a78e9c8413113c1fc41f1857a121a0a9c2bd02a507a6205858482ff150c272415586b6072c2e3413385aa0b8c117412b871e02a42498244825310f424c843a821b0f44186410b88aa179207fc1f103a503ae0db816a81a3146c20040c588f617fa056c54f1d7d021622785dc80c7018c068812901d6021414382830516240c4a7899d0ac214244cb82fb130d0216068815f01d6226c0b0808500c627f408680c5055602b40bf81630fca092c20281650f3a18240aa80ff120607a44bd40ff81a203ac0aa808502be226c0b2879d0252058c3f280ad02fe1824125816100c627f408680c50556101407f899908ea14142838133130e113c2ee838901d903ae09480ad01a205fc04287cd080a092c0758313026503ae04280d102aa02b40bf812904fa1f34125816502be042c3be816100c627f408680c5053e03ac09585030a0a22ac040806704d22872075c60903de0e3c0754129815a03440bf860900c627f4042816502be05540b0816310721db43e287ff080a092c08680c508ea04a413d827f04f2206443088290a1215844258857118a0f7a094c20902be058406887ff010a018c4fe810d018a11d441c829d015a05fc0b187c5049610140b2876d0c12055410581e903de04a440c812b0266141c2eb884b03820e242258614841718240aa897a8413057c0b0808500c627f4068810d018a20e43ff829d015a05fc0b187c504961014304815504ba16b44bd812982c205943b68839010a07a40f788190a0a04aa086c4a105ae04a2068c06313fa0214250815f02c20b5c068810d0b620314094c5ff0bfa043e2a48518821b0214068810f02be058c0b081190f7e02b4401824b080a18240b2876500c627f4250815505ae04343fc8389087e167c39987350fba1c1440d8467100203142a185fe821b057c0b181610f7e200c12584050b3e05840b2815f0eca1cb439981c10fba0824402850310362002068c0ad010a05940b087c10f92101412580d10ece043409488370b3e1cb439981c10fba206c41d8503094a082622085d48253057c0b087f708d205943b387c1049610143048155071210fc4c0410d82be058406887f708d205943b380850f8202b43e4824b080a18240aa841d021a20dc1c48980821b021420e815f02c203443fb846902ca1d9c3e080ad0f9210143048155021a1cb439a81c10e0a0e3c41d85030a0e129440b85dc821b02143e080ad0f92092c202859e81a302143e080ad0f92092c202860902ca057c0aa810d08861ddc06884a50252109c20f8209112e140c38d889c84130e2403386150db20d0a094c15f02ca1ddc03189fd010a05842cf87330fba206c44e85030a0a020444b843300d22872068c0850f8202b43e4824b080a0c4a056c06313fa0214172815f02c20b7c17482d702c602b410487c10482043422183ad018a04a4252862b051617543a486a30416034410a8ec88417057c2af88890486082a120c085041227f40af816102c60eb4062855b02be05843fb82ab08d205943b387c102c6129431584410baa1d0c3a587510fba17b42f7856d0a2a206c41d84df09ba13ec405420993fa02140b2815f02c2058c08781190eca1efc1d680c50b62119c14f8129100a09fc2eb87430e961d443ee85ed0bde15b428a881b1002137c26e84fb0fe504a60b181610ab502b603189fd010a12840b2815f02c20b5c05687cd025204ac30582410bfa031414f845b0eda07bc40d82090e421c5c0e0824f04fe09e4123886088b7182c04287cd02ca057c0aa810b04fa1df40f7881b0e421c5c35c81c10486222c2ae813311421772127c15502c2175c35c88610486091e2ae88288413057c0b0808513fa0eb406287ff053a1f340aa825d0b5a099c2ae8829048616547678208825302b403189fd0b4204a2095c15f02c2217408588b68253057c0b0808509420b5c2fe80c50f9a05940b1854309be1374025812908b600ac01887a68253057c0b08811021621d2056c06313fa02140af8161075a031405689990b4214a2056c15f11360584042806313fa0eb406284750c0a093c0b2879d02c61f9441c815503de0e3c40d871f0e420fac09488db09c226140168403015a04ac38241298056091c05681290d7114a60b2879d02c61f942a184df09ba236c27dc04b0056116e4fc89f50bd227ba1d6c4a105ae17fc2fe858109da07fa120c5a100c505fe0428529133504ce042815f02c20eb2031c06316060b7c25385e5010a12840b2815f02c20b5c09984f109da2b9c2ff842704d2) (q (ReplayFast.packedGroup 6 0x36b22fac5a100ba12fc05f8819092e0a7c34e83c90772164c4928766845f16842a784bf017e125c14f83c907723b6c2c987670bea09341174a518846017405f801514a2098c4014a5190c22da2525c0bf149621846d744a39d6a128c09a4a4b8846017405f82670d6a200c43ac01516d1129643a842300ba02fc528854914960ee43b384a5042a357243ac423017e21d40058a53130210f621e83b9094926064c08d5c94a7002c0068d5917d622e45bf487580ba02fc526887494a302fc6f382671006004c5bf4a4d8a92108c02e80bf14960ee43b382070c8a3654252c2670949292e05f829e90eb379c43a8d90948f3664343825d1be5290e10e805b04c62184005895916f5290610380ce947f002c6b38b89147708547254a3586da02fc1d2841b13c116de6d78b930016218221ec5a10a92099c21284bf017e06cc18986e10dce081c39d869f121e08142e98219087a16da517c00d009e1ad2515c00b16c117761338425017e01542ee44a58a921d9c49082070ba6080c25285b89017099c21280bf10162cba28fc51f112d289e2ef8eca9447087c4434a198a86138a4fcc19109cd27de1e58c9693e7177c28649f181f603e24f7c3a31cda0c3244bce1d1c260c2c44b81768b830cf42e0852e9097152c425419f883e2614340869d033e05ea4c2c987079a2614483478584c61e124c1c5690ac6081c2cc82011e1215ea3c6c21d04c61e141028d5b17021a640cd868d0f1a05aa233c4bf1d8907f61e5846707461b7c3738e130d3e07f44c149d78af60c6c2cc84e89377087410081fd0409267e2ab850c933b07140d041fd840e07f473d816c88cf0f2c2338e6883430e7410382030d2e1a64709868d034205da1cec16d02de060c0d4839d02ed266e2788d3893332f144ed8d46932f37542d58bea931f35047258b6a8927181430385b4883f1b14372849305ea107a4c4c37304890aae155898786020be42c342ab80b60aac4c2c2f50b5d260610a8e4b170525ee27a8526826313c4098490f8a92243a4bbc4f1062916260068588839f073c12249598e12253e0cd895892830ee435f49218a9216842b14917997e24564308d908d7f391c37e82030d7e16e2481ccc10c123162098c5490261236e1108940918b08841e7879e8143016c05048bb80a2017c5da89db19cd011e74c80469173066c07548b7884a108c6ec48ab8bbe142a328c6510c4522860db8694913f108c716489d837a0f8a44dc4a50b75225e0c189ba912709945fd488b83863192444c49b01d6160610381830b0119461e786510dca255408b83a690eb099c35a486180b6098c35a485f80162d7a42ec3cf04421874508864f1c8e03a408c89a08a3f14ec28f48578c42396a300c5df0c0227f2426ce131cb5212e2ef8568907b087c72d419f833e081241dc3cf0ea61e8e10e87a2907309944d04837886a018a415c051173d20a610e865b838a196a40cc00b0c45205e09c81248867108c48b84328d6b087435a481184ce1094405c05b1005201627f85689007252c30e8a110cc2391c30747ff8392069a3fbc21d0ba11fce02f82650d691fc628e85ba8ba309942e847e58842099411b433380be0cca3e6c26500ae19521a1c2d7094e0b7c13883428f9301644fb47c5852a05ba3e0c68102f10f8e02d83e28f7f09a473f473d89e61cf23dec21d0442368a3cfc05502721e7c30e453f80ae14fa3d6c42504ce182602a81390c1218723d3cd9909ea369a2e6c5cd0b191e8e36f86e71c261a7c0bc87a1830e260a2c2c00d0b091e7e32780e88f3b13dc19e47998d1a1e360d485128e4f1a443934785879e119c4d0477d80b2014c5cc47779a82152469f475d8a921d9a2f8c5f1029203d607a875c8e67071431186810d221cca3b6c4f71d891d9e2d085668ebf088c72d474d842a1d3434a46db8dc21b6c373474d82da06a40c18e8c8e6b0714399c1a3104e05da397c54b1aed1cb62d0858c8e4f1a741434721884e0cc238dc2651a011c1611181788c03172415986008dff084c0b746db8d1a1a7c14346bf8ba61afa36cc4f70e791afe10385688d471e5c04f468784c6087470c4673843a196a335c3590b39199e02d8e731c1d19567398e7e8c8b0874411463b801a2f22315c13904c609f22cec1c90b3915ce2b982048c5306a431d461380a22f7a29fc6230a7d18460e489888c1f049407182048c13198c09245ff84c6383a2f2c2b503a5177609c8ecc8baf087472d45d1838a386a2e6c59305721afa1fec22107f910ce02e84328a5301741ab852913e5171e13281a68a27016c28945b181c604922d7c645092516b6713832e8abb04e42ae459f8be61742296c52d0b2d162602786248b0f124c736841e830b061434387208b0b013c3114583809a188a2c0ce4d02f1024672880908ae70494332869c8ac33aac185455d87a203a22adc35b039204e413e453f8d222102298c0550c4514b62f3852088270874074864f0c9a1b0c36f84128a5739d41d1452980aa1892289c2630349141636386e70825140e10f804289f70f2c18644df863a0c2a255c2211e15129634f8740853f108c02e829e861f0f341874493879a0c32243c3cb061d103623c89ce85bb0cf419c84770dfd094e129840d1d6901e60b0816500f10a4e093812280ff0a4c148807f05ba0a4c14880b100f1119e72e83a280ff) (ReplayFast.packedGroup 6 0x3040e18ab28ca709b403146518002218a0fbc16d03ee05ba2b4c41b014d12560c7816c891b30ec61f83551871117e0b38568863f09a41328ce285970d3422f850c85870c1c18f413b892a0b2c161848d0a2e04ea31fc543097a139a2eec54d0ad116de2c187c082433b4c090423984c608e428945b3817a188a2c0c1c502ed15ae2ef84ef13fa172c23d84510869142649f805b1291140e05f80090a7d11760b7858102d504d606480cd08ba04d2252c3cb0a05125e228847b05dd118e02a80b5102d116622c8cf119d2108467344599da2109c2128d5e874f36ac67d84271b2d0d8e1b183a6883f18c42b7440799de17a467543ef88c604d2100c2010d2e38740864169831e13f40b443a7880e1162096c05302590c5e21085b283ff3a84386419f89e20c5c1f783a7033e261c00680b9060220ec0ff43ef862e02e43d6819f0016003408a801516190e9e18b80b9022a067c000800d0f5a2ef40e2874d177d0c5e0cf8987022a33940cf811500160aae00a8b42833f02e40cf82ab083e1a0434e89ba862302e44c242ab89e2067c05c85f506220c5c0cf80b900a20e9c0ffc3ef098a07fc15543ef8f5a2fb2155c2ab1bc90c5e0cf8115017217d400d80570bba307c2938c2086230c440cf80b9062e0e9c02885f4874f0e7c069856d07de05c411a83cf043a02e4196883b0f460ee417d83a7092e258c20d872b132e15ec10a86950b3214242b54317862204542db4311833e12940b880d30ada08d41e7821d017220ec3d182f5074e106c19e8311062e257a252c4c1033e02e400d863f0ce620a40e184a48c7f02e402880570f5a2e9c0ff8ba48beb18340c386448bbb0f3c1b680b9067a106c3d183a6894b31b418a8c6e833f129410e80b9033d100636386e7080110ce05e843284ff057413f45c980b218fa1fcc4f707f112d6303890881a30e14068434789ea0d1a252c115017e172425a84f50036129225ac115017e006c25284c706da12d445d8672896b06f425a44a5894a20a433981c3185d172608a8ce4872f0c8c1cb45b79a2e0c5468c44a580ae304a24bc21d0ca61a7c073c0e70ca2080221ec1c30f710afe0e18ef2855707fc3d68bea851f152c2778ec0845f0a3c13641318bbe172208ec1271481045605f82ab023a02fc08a800d00160c0417f843302620afc26089df045e047408a800d001602fc18082ff08660afc0988a3f00422952117c11d022a003400580bf06020bfc21982bf049208ba15fcbf11ac603ac0cd8b84845f08bc51f41319baa2fa44508d52822b04c40108131022a10f415f811d062622dc6eb8dd904ce236a15fc1310042045409882bf087b130c4ef42bf822a08bc08e84a51bb104c608a80bf02620afc52c8802862702fc14f82fb07bd0afe42e8131822a12fc09889df045e16842a484bf023a02fc49285f5057e0c4c4308b6c8627066c19284e8857f21846a1422f817e1e32098c115023a034c05f8131057e08bc5218d8a857f034c1178d52826302fc52688b7087a376208ac11500420afc08a8021023a375412484a4822b047405f81310ece0f3c08a84971b3104c608e8131062629445234313823a02fc5258d631b3237e43d68267145e2fc2098c0bf1229047605f82ab023a0c4c098800b060200642db82dd004226042ee8b288b6f00845bf4131823a008408e85b705ba04c405f80190f0a37a44628c5a8f0b034c05f842504ce236c48145b7823a04c401082bf817e29646f24131817e0aac0984257831e03aa098c4bf023a1db4189825700160c0400c8131165e17745c94257823a04c418984bf023a1db401080bf1bce20445bf411d817e0aac18980bf0b6e1e14006800b0602202c15f88750982047452a883b04ad21d658a87ad16c91e162db878510ba296c401485d817e29644aa45b7862602fc2db800d001625dc40542bf961e2d545a882bf0d0e2d6a405cb1b16d22d743d6c21d111116de4bb85b68f1b109421e45b7897e0c4c06980bf122e1db42db84170036202a189c01306251cc616e8d5886270c4c398819b02da1eb41808215004a005405f878d1b211eb610a8785817e296c3b347318626016c01287310602005405f878512b11cc61898015017e255408a8d368627004c02d84bf017e217418087ad033605b43b6816b040e06a418989771b5e087439847ad90ba0c040068025017e21d43d683a5083600542d58bc68f5b1b9c34f87ad043a388a43aca5d1ab12176012897701a602fc43a89168f5b0cb44cd831488130e6c204832a8ca3081c07d80cc882f02fc3d642dd898629aa12bca6b002a2db208ec00b01a608d408e898f042a350208ec4c1043a047413189df073e09d40948957084a108c6fd411d8982002c069839f146a29841dc80150d0e2e3c10a836d0e3a13d4066816d05ba0c6412b8416822b0f3c05f865110ba1a744d08115023a193436f8e0c900702fc53482631006366c21186090036310a401c26300b6130440184251b6229ae27b8ede900702fc4018a5294d302fc4304a65837a0d3c1224a35817e08741318687040a1a743728a35002a2e3a530c01516bd25666c98d5b17020874131895892ab21846c94115817e255408a885c94bb00545ae4a5b817e296602d885c90eb218443a4a55817e109413381b311b61b9c34f8205043a294e00a8b6a924b21846ce476790c2))) (q (ReplayFast.packedGroup 6 0x13c013834b09e20194533833d00d201ec009804f004e0d2c501800d1246205c0b2816314be019c18d804b03061834531407b809e13c440b83cd0fb229bc03cc4bf112901a6501800d14ce013c0138817123a019c1e687d914de12fc2a8833680cf205c491864b016e298a032c02702ce013e01384a7096201e41a64027809e0034005806500ce28144ec80270d65019e0b281610fd1019603d8653009e00344bc80e11409013e40b82df05d20d0c0ff8061009e019409c806703760384329807a80cb01ec1a1865300f60d0c02781ff09ee013440b88030c2e394416b82df05ca0ba44c6833906760d3c20d8241079a299c1b68a73039218440498095035201a406c806484830b5c16f82e505d226345088a62809f07fc03d8343102e0b9416f82e905ae013c510801b10f62584028824114ce0d3c40184cf1319013e0ff804f102e02d403d834309ee090419c834f06ee28dc00d8ad30c4a1b1c185831d001e27b21bbc817022a0ddc00d8a2c86ef205c08a8377079a2afa1bbc34300f613dc19d841b03fe013c40b80b51df107fe03d834300f2280c0ff881705ca0b7c17482d700b60ddc4fd801b10f625841208a0b069e133c4c8437783fe19141bb841b09d501ae103882280cf01ac033406582c2058c3e1816502c61f4c032876080d705940af816100d61fe4032877880d705940af816100d601a43b243a989a2158a1a1c07b004e289c386802700f612b425383c70aa6135454c4273884e1402033c16502be058443e87f500ce1dd2137c6231c3d07fe4bc8817016a280a06bc4ed1d4902060ff861a80f701ec0408979142d0206040807b102e02dc16f82d704de018c491841b001a29dc13185010d6a28f400c8ab681032b1c03dc34305be0b5c13782730a22207403d8079140501ee0b28161010201ec50e4081902e02dc031841b02ca058406b81a901020ea434e873f1342080c2dc8a1b040e174c48743a99246106c40b86651032118c4ec800f13f5035e40b80b700c6248c20d816301421c243488665024a035c07186230fbe1f8c17e83a90fc1144603c8a0884e70b7c16b826f0f96205c13980631246106c40e883714fe003428885d30b721adc39f451180c20b7c174878509e2144241bc27300c20b7c17484f10f0a2074031841b102e14442e988370d2a2a8a41bc0b70b72161439f482984c6156a40ec26304ca29fa40bc64514ae112c5244803817202d453747d98c8a29141e88a7a8c87190c01b47cb88962a22341c68302f51e8e46688eb011a21e20eac1d51cfd135675f84ef0a1e13540b540798f4601e2329c2df05ae10c4329464586ee1f2c0af816102c61f643224279838609e23ecc01d0fb21f2c17282d7046212fc2a884bb09e209ca3ecc7cb0aa61f6475f47e9804e02023ecc7cb06ee0b940af816105ae058c26184bf0462191632280f88faf0d542d647cb895a12840af81630fae1f2c49447d7897e18261a1876d0c111f2e17282d7003a08c23c3c94904051c360b0816301950d0e2508342804f09cc30485530e1a009a3b1c15f02c61d8c3ec87cb01c61fa23b1c76312be0364447476381b6035c452470d89863afa328c18f09860602321c6350c2d0de62a8851884db21040eace15110d009e1bb80270942129c139843501ab13cc2a98e32804f200c0db84a1096209b41bc896112320ba416b81d5035205940b080270ca2035456a8ab31472284c1ab81c30c85035632882e905ae07540b281610ec6035451489fb038a190e40e80670f0d035617482d703aa05940b081630392068c40e87d70f0e1a2c0338e1d1c26281c50581770c860c6c1854027894212c41bc816502be058c5068acf155a2b8c519835b03961f5c3c38885004e027406a88168ca31c3451882cf15a9009e0b2815f02c62b3c5568a3306b6072c29f87d70f0e2214328802701ae205e4f58011149d204620d825b013d09b626082d709420b7c253826d00c610e421a880b8aa63afa304c4a105be129c16b860890070ba416f81bb0f4703044bc476386aa0d6451846458752032a139c4a1094e10e4139460984da20da280c0b50c1113ae50489ff1406098c304444b842a112a018c0310ec5059e16f82d7066a194a060c0c105be0ba428085070c8a1e8c0dd8167095a0b942588803098212fc19584ea900712b417284bb09ca169c2a880e08f470ba416f8785837626540b3c1670895191606086448ecf070c0bb464585d20b7c0dd801314762b1c55b8969142e003472582070022123c52b40c1836e0302139c06305be0b5c139449f9ce60282247c0b70c8903862568161094e058c22580cb042a0f1a060c0c106962a42060c1a9067e128425884a7065a0d340db85010a0e03840108a8d00321d9c512837b06ae03040de84c90a650dde16f82d70ca5038625384b1065a0d342838501036e06a419f82d70f0a038407f8377069e2a142478a2486ef14cc2638a85144a127c54640e1894e12c4196834d036e06a40b2815f06ee003c04c81bd002e006c54289e3151a292402f81a300160c7434586911c3a384c311830d01c205ea1bbc33f0962129c196834d036e1e141bb834f067e003c4f18a8d00be1e3618e85ac8f0b0cb4250816502be12c417482d703aa1e1404c801b06f11e160d48767952a0b3c512470d8e1a28e451481c506aa0302386c357059e) (q (ReplayFast.packedGroup 6 0x38c11e877b0ff622cc45881ef0d9115762cf88ef11a621c4071855c8b3f161c2f687550eb6070433a84d511f2235c43c87a311d6038c080458791f6240447688ff102a0fd430380ed870a03b22aec8f510e223240fa88e48a230fd41fb44eb87f603b226ac4470ba90fde30384470c2a07042ea421782ba0fdc10b44998932114c30044d181c6034215dc2bb0079133e0b1834c830b08f40b98184896703a42298ebc8963114c23b80d883ef03a44fe85f903ed12b62688ebe8753152c27784bb09de177c286854b07510c6626583e1063112ae05e84230f91104644d89a0878f0dac1b080d908220f1a20fc3f90392107c345446d8aa20eda01dc0eb00761f6a225c31d06aa272a164c00b001a2ccc1648baa85df150c0c1824a85bf085406742c991723222154c1c31d122102150c5811c2a0c22129c21f02f105561e8822302a909361e58e76842f0e3430a4201905e21542ba885a83eb0a9c164402b83c600ac4d4413188d611b4476412585520a9415088ce8063049401887a4824b00bc01587e6824302d433340e98a9613bc09840c3897a030a065c37505dd03261e583a2818f13cc123853903ea179203fc44b001603a400c8b23003a2cc403f8b430192031c0108b5516a612ac5af855107660f24266812480ff112c19b80c9001603a400c807f003a2cc45a9820700422d540018121042e095412880cb16be0884100831b0cd1032e005844b01920cdc074801900fe0074090821704aa2d4c5918b31019600845aa84cd0aa2164c1e48b43024b002c092880b16c104861e082df06ed03a6225800b00422d54001800116b200744c28b3081970074064824d0432112c19b8019019601fc10b40cb8896002c0648b53166212b45ac80191646000c00083c106ee029c1e4825308362d0c0658139024e048407444ad801604545a1430d84c608da08fc2ff060210ca064c44b00162d0c5a9801d166204545ac80c9079203961bb8b5c8193112c0058b5316860074598811516b20064591813900422d540018001024a2d840b28b570e061b0436186610c9e039407d80c9024e098c08f4125801604545ac84ab16be04e4001800104ce0c3409284ad0ab62d6a186c65f1c3a0be418644ad8836109c0598b568957002c08a8b590272000c1e882210aba18b432683570d2e2d5c4d0816504ce2d82108c211018112a610a84948897095c22544a7842a0f042a6856704b20332225c021003a112c005800d092a1bc4261820703522c4c250880b163912860018001092f09944a1444b801600345858b15000600044c28b1888871bc40c789b083f713b44ed834b036e1f6c1b981fb0a1d11060ca816a883312a476b441580b21a4a048c04d013a024430b426b8d5609aa039c0730bb5103623c839101b1100e20a85a681cf02dc3278e4701cd0ff625f872c87f3015c3ff43ed86ae0c2a1e3c551076a0ecc21583d901b10ebe45e839786b60d7e371830a861307144ea42ed86b20d0478042df84a6032a166c2ed07a21b0c38583fc816713d419d8551096602ca113c0b9099d056e11e8173044d01de0ad844900ed06161c5802f03090b2623a808d0a3a17c2068c0d1011a0a9c18442a3870a146c0688e9106bd04061518473029100b6016823f08060402163c2bb0bf9050e27685e105bd040e16382c9059a050c081438782ea017c72143778a9a0f041d9408585160212076c159089e03b4104417d88e605f212cc25908323ad2144c60b05110a3614682af01810dbe05f80bd1a090d9e05f80bd1a15030e2a180c286c70d540e282368687017c431433780160034587433589562682198c421017e09943a283a50dc21a3439d87f1034d0c26787814884bf327465383cb194103d612f847504c609940a280f50bd90bbe1b380d885d30d0421942e58d22199409142df8a86142a16bc0bf040509de68f8d25084234c2138c54f09e6167a120c3b3081a0eda119c31d0b0d07fe05f805906ae1ac20fbc28d0181009e0138362835f009c24b41ad804e07da0b3c027072d059601383f882c7009c2204161804e06b20afc027035d00f6013803c81c3009c77440d9804e0bba060c02704ed02ce0138551067a28041db836f088501ee03a80b280d301641ab89ca80cf1894363830880cb071413740638c461a744d0404f88420cc2025ce2f1371009e027802705be0b5c02584f10982019425d80670aa609c40318335075e0c62033c0650096130402780270c8a12b425080d907da059c18c40658636013c013834b00ce0cfc40b8065016a248c31286bb06060ee4386406594ee009c06083868097009c060807b02d601ec02780270696012c5058065030603640c7806915b501ee0258a8c80d3205c05a8aa90b0a088c3e0404b809e009c1a5881700ca02d449180c102ca058c03386250c2e1b1c709806901b21acc03d831b0096060c0c88a9f0e0a2a1203dc817021a2a7a034c04f09e201ec0708315096212b4195864509420fc44c9806881c301ec54c40d9809e13c406c407b9246019402780270696019c278844b00f6036625f84bb0aa2182203dc4b1095a0cac40b80b50c2e384c31286c70c8a1284172816502be0fc42d380690cf60c744f289f511b2088c1e882ed037a1e7c1a7809913b901a640b864505ca0b5c119876280cf009c060800d0016281435989d880cb) (ReplayFast.packedGroup 6 0x11240ac803f0516082411e80730e86122c1fd866f0f1e223c222890c80f7152c2ef84ef0ac6248428580850b4a00ac09d80d9068a01ec2e7403f8c0e0a2c104874b0e9e1f7435c858b03c607ac3c44031815608243a1874b0cde1f742c58082805f02bc07688470ee2219441280a9106500ae2a5844d0bbe2484277803f005603a42408600805700fc2a585df0ac6212c12a83a9052213bc28585a51242021403b803d00ea12ec261844d0462135c0828125005a16a425884770b8a11841c083e907e20e7c069802f006204ac0558449011a03bc04c83bb0de61bbc4c587dd0b161edc4a2802b0fd902661ff83fb0fd5023604c808c815726944e089730f6602a449b408d82b2112404681ed02621c7c07b83bb07f624b40ae87aa811b22fc4d387b7128a274c153808707f618140be403181a6113c10487430e921d2c33786ed0fba00c42c580830776122c1fd87a9125611144534083936a22c44b8808d0f6100c6158822e805f034c0ab80ef05620544060808303be00c4429886510ce21143b788590f8e11c41fd802f088e040a018c5410e2a1c7c38b875107d6070401884d502b604aa018c769006202aa0adc86910660a9423885170bdd055e04c80af01da04ac3b8886502ba2092076c5d509aa122442c884f103e03443fd40af8e861d2c33787dd0b16214c41888010ede02360438100807f177c277850b0a962484042844d007e0d1424e860100f70ecc21a403f8a96177c2b1884b04aa0ea4277850b0b4a24840428077007a01d401f84bb0986113411884d7024a00b42d480d908ca01ec057847b085e11841a6806102c606c414d8157037603b40464157896a181c10084d5088e02343a581c1030a1f741c582170edd02be2ef84ef0a16152c2b185a51242021406c80e90bf208bc1d4407b8a961134142847d01d101d61cc81f900f601d400780ae807f212c2a585df0ac609541d4803d09de248425d84c3089a08c426b850b0b4a021403b8125005a04ac0ab80d908ca00fa0abc5df09de142c2a585630b4a2484042807710960ea4092802d0976135c12a84c3089a08c401e812b020a0e0424e83450c0208e42e2809902ae27244a2897d117e274c071857503e9055e0f6815b0a821c7c356815702bb146c0448215185d04ae4d1896b12661ebc05489b6807f152c2ef856309de12ec26b850b0b4a24840428077024a00b409589a70f6e27244e0894507f60e0c01781eb01120b0c01f80aa8257152c2ef884b09de158c12a89210976130c226823109ae041428585a5010a01dc092802d0256056e3d587b50f261e2c18381730a36363a095c1ed02621c7c35687150dba0e140958157926e24f449683f5005e0b0a095c3850a3602241ae812b065a07ba09dc5cf08f6172a098c3850a810496277854b01c3136425d40858a96113414440778722103407080e8805b152c2ef85630b4a2484277850b10960ea414882550b52049425d8105089a130c26b8231051204ec2e580e9007a1184258847707020e641f880d3026203bc15880c103be00b404288f31202238c46b88130fa218141fd823f11d611c403b408589aa0214407402d8e921d2c16287dd0a8223843e78783005a235209dc5a9050a0aec24080d907e20e041cc80d308c204c6098848902761c5c0e085d511d611cc43c413b827611cc3c0881b11d104ee43b86a110d504c6098880d11ba1e0447488e511d6113c1fd827e826304ec09888fd119a034443c413b90e2232406888f0826304c426a83f70e860fec337886d118e11143bf41258a96177c2b184ef024a135c25d41258a96177c2b185a5124213bc28583a91096095431f8289024a0d1406c842f03ee27f416a822e824b152c2ef884b09de158c12a892110fe18fc118850b075216a411c815b07020e6409282bb026204ec473887311be23bc47c8473055904ee09d846b08de21ba09dc13b0a2223ac47e88e3119a1e8c18382a28277234c43888c911ca1344478413182ae05743b9412582b60e0431f82390a96177c42584ef0ac60954490887f0462142c1d485a90b9600f42308125027604c42ae83530c0e0e342ba880911a213ac469438d8b0e23d209dc8e711f6237c47788f911ee04ec23882ad87f60fda0adc63f09ce08e415685df09de142c49082890a96212c2b1825510fe08c426085a5075216a406c846508f6172c230803d024a15741a6806100ea02641c688e710e6232c47b879b02b603421c6c353096a20542ba880886a724042ba88d6855b18fc2ef84ef0a162484144854b1096158c12a83a901d227f430082b3093a133a144c4ef0a96126211cc5df09de142c2a58285076612ca118c947055a08c201ec2af007907be030834c830b20b42ba884882b7088405b8982829302ec11c40ed87ea13543a187510cde1a9437a85ed030a03b40ab80e302920fdc1e9815b06a624d2076c607100e230407688ac830b181c4b6883501da25fa054c1ef0309023626a84b50e962144410876b0ffa210c323808d03c60e3405441bb85220954060829b051206ec45789bf137a25bc42a81570c0e02140f6823d051626ba144c59f047a174c2f6885b127227144e1828b02b61a9c0ac82888ba71d543ab81c10d4e056c40f8209126d167e4ba8891122207d44b241bb85220954060829b042a06ec03080750b3e20bc25a89728b3f))))) (q (q (q (ReplayFast.packedGroup 6 0x179c18b404586de0e34022839f008611641cd8ce519da1524678831f06c61134675439b99e20e6c2a48cec87370e6c67143a9817e0c7c71a86d315e6254c35f439b897613b467581570733007c63c436f871a0dbc02240c587c203140ec436f99d2010c2a88cf1089a33ac0e2836f19ca0d54130868b03ee338a1b7cceb19e2007c1b78c78871b02b40224351817e02e463e4331838a0d541304325877200ac6764289840e0b5a130c6310a3d04a61aa8794811b17a4198404599de092c192839f0252010c6708cf108b20e34672879507960d441aa8ceb069e33c42a184ed048a030c0de85e703e20b1c161808d00be01144e388b504c214f47878288871b33c467182910036304a192ccef04960c94670438b837a0a160d48284864b0c946764385837a060c097817f0bce16642bc4325808633a4678854d089a33ac0e2832506de31e400f8ce502f60d541c1c6590cf90dbe0ab8ce2864b087c6714229867e08a215cce1304a5092e4ef8cec81cf088407386c28087347c02184a919cd06460c883250c7d08a60d4827e83d70f2c22d41e980121892021c04319ce392c10a8d1e81a3087c4118623040e1a040b6818304a5010e68f8ce71a0a07ac5a48cf70a92010c05f84bf0b420dbc0f48d11063a08cc4f78c7f079205442c982b9045203440f780c10a8e092a0f4c5a1097e15241c18043017e07a21c1c219043a164c1f38c7e86df0ee41cc42db85b60af20f5c0431a4234141b78d1f19ee2d240f583831a22002c2a58d230f9a006c60d41eb870607ac688438399ce010c18e8385094907ae10f81e9898211344ef8d1d0ba2348a0d7c4cd0aa21644116846d035e165a021c0431a3d06be23d89cf0b8612ea041c1af062a170c0a8404380860ddc68d40439a0a07ac68d838d07ca31fc05b804319ce020c1c18013073607a41c5439b831e194400c81bd1836015c34d41eb9a360e341c183d90086339c009818f03d50e36021801319ce0e0c6888d210106010c1e48b4908b61b0c385857b0b320e2e261818f09ca102433d40839a3e339c0218d1b0a9a020c266818f0de2168427484d30495020e68280431a42088400e8c7e808733dc68f8083097e34841c18d110792339c682821f07160c74021838583062652041c3c919ce341468d83851a420f9463f821d0b420f741ec8383071a066c1cd84e9077e020a1cdc3851a42339c1ccc2150eb90e366888b4903d60c740c18042870b339c1e48d051a36153425d83831a220f0410f8385071728ec5a44385863a116c02186c303061c2c2bd859909ca13e42b143839a0a346c2608d1f064e1e442768d231a3a007c63f8157004233da1c0c20d0e310df609580c30b321c3a1b8c21f043a33221b6c2650386308a1b2c551076a009c236435d899209aa1a9c1c904dd0d3626585510b1a07b4236434985320fba11cc36504710d1625b84b90a650a4e2658551078e1732067c293019d0cc60e282c28463130476f41f5858a13c4118833906c207d2193c4c1101509ae2a6814e83b701640e18343110e07542b8827b0d020a747178623066605d4234843f028a076c33880bf04d50c26006800b16150b96006800b16110b5621280bd04d2022c30f86e10bce1a3444e853883eb10b40fa42c586920d1406c42bf84ca02dc15f42c3844623644b3857c8577015c02d8c128563002c5ac4167964e070c5b1415d86da091406185430562059c163810102b9059e1b680c3056213d44f0833901ae059c2bf812a85630db423d89e08317071470b8308831306240c580c08427084c06042ad82d605b40d4820709410a9e1e58702854b016431142a3843e098c01641af8aa20ecc1db84bf062a054406285a1077a148c0d7832709c50a7e1ad86eb07f10a6e1ab87948523087c13281d4851b02fc145c3cb08010946128828c851311cc0a24285848a09fc1a7837c84ff13b4257425f869621ea12ac057038638f430b423f86b2072411b4231940208c419d423986e20362118c34901b108be134841e842f016c0288bba80e301540384209839218aa100c26308c507f610c852c83f31a341fc41f780be171a0fac42b01b103162d081510b260ae406241ef81a206640ca80c083db103c0d741eb8b4212fc12584e907360caa0f1c05f0661077e2b5802a838302ec28441bb816e19ca0d8c0b510c102460048090820312dc0804185817216ba0bec0bd07bd05de05e829e82c70174390415d89ee3a920adc057075d056626189d082af02dc3fb41518a920ff209dc057117904c602f81a2825712f450c4103817e07f2080c4f50b8103de05d857281df02dc3d640ed816e1ad2068c2130bc6243a057c4bb0aae142a055c67902ed02a602d80bb04c60b9471040998176098c137408d88fe12042974087843e08846514085838a3092041c32701b101ee12f807b1b260f346d1407b879e0f446c640759966087c66d407399a2087c657403f8446373a018c41b1c5500be0068bca805b015c21e402b8056152c2ef84ad0ac500ae42583a90a96177c2b1825509de16a428589210b4a021403b8125005a12ec082844d0986135c118802b0b9e172c09d82850576136c06c807505360e0403d849107e20e7c0698461005e00c4224803f025601cc1dd86e90dde19bc3ee858b117e25f408080870f6d01ce24583fb1152269c068892c807f) (q (ReplayFast.packedGroup 6 0x15341604343829e088c25c854d03860d0c142c54305090dd6106816c864301b405b82a50d02087444342c38e521a040f64045864e0112062c4cb003e032c0624045808a0c841ba80c4808b0114613806d008a0dd402c801f1a9e35446a58c8b0bd2088c1ac81cb0586215c06f857086eb0c842a680d6808b1304022806d003e0dd46178c3502ae3002022c4c106ea01b402c801f065a0e0c10e8044870711bc6494045816e01121bac26b06410c8e1ac81cb070620f2190c3211a99037620a85c90d9e0374426432180da30c400f8059192a070c0dd404590ae03b40b88d7504ce01120f6c22311b20e1438241338d020874306817b030606f431f817f025e091419185a706ea0b4c2fe40cb8aa212ec1f0801503b20ecc22881331daa032c29285a309c504ce0ec855107c20ecc18c832103da0d342cb84dd0266179429a4389842205ba1a9c4270cda099c3698e470dfa0e22160c14f1b99021e132823e80db00840368087003e326c05d8c7a850b06a43e24087804202dc05a8cf280db0c9c043806d003e326a043c0d300da1194679406d80420c9c03680870aa2007c1608ca9180613b4132827387d6328a043c06d00be007c30d868d0c4a1b5c6548c03194e09943f981f707d606941c5808680db09cc00a805f0c4601b42a88519050a1c9c60a428580be187433186250dae0cb414283a70cd61c6c1f542858402105467d406d80be186c34686250dae0a1411087f300da3112142c05f1b6209940fb8353034a06f41428da880db017c3f9882316da081c24d816f00da2f6a139c32704e50db6260873c86a3098c1b6429382ba0a4a063c5f3018d031625f80c48107020c236424b8176092a128c0bd06a107ee27789f2807700ec0fd41f383e60942063c4c5018d026602d80988897002c2254469817604a2139c01f004211a4196812904c630946a18273191111be64c8c97180209941ac841e88d70a140d2435384ca017c05b83530fe608846214469803e309c6458d5108c6338a232cc3719363624231c26904e510fe02e80bd087d11260d4825b08910cc625f833088c312fc130445b9982097465e4131848a04c413f444f89de289c4f9833f0a7614da224c9fd1276289a0bac35700b2150c25e81c3112e1a2c36781a3045205d2223c53b143d0c3e25f830e888b100c31f443f8c4a1b5c44f443d86b23c0221ac3550775104e05d80b51809103e3108704854702ec02a82a2881b12fc40544098d8a0fb208cc0550386046c1f7826f023219da187c5a102a217642c7428380e23aa41874237824e1a34141411b8386046c72880950222044c11b411b8d161b3c08d8e7e880f02f4211852887bb0d6c0e582608237046c19942a384c619520efc54b03bd055626089de80c305940aa8ce902aa0a8c030800f09ee0ac420342a382aa33a40aa8c2d00c213dc05d82a307b9101e0e083dc80c305540308ce887bb119c6b643a189821b620aac3a102aa005c2034155874210246728c1307ba31e467684f70c060c54675815519dd0f761d083fb07420aec2048ce500222d0c18e800b1826272c325835b07960f72204c3a1003e101e63c819f19c50ffe681815d1a110ff605f80b919150fee05f8ce287ef071416c43f5907e1af21f7c0570386166a1f5c05706a50f1e0288b9687430e7c1d08061078e0fac00781150e710fae1cf801707410f1e1cf8061017a016c0e086230d2217fc1ee43bd822a32321d0c3c700c202ec27b83eb07ea0ef41d0846707dd0fd608a800b1802004459143f1992600445ad43ef992e002c0088b5e87d702ec27b805b04c60e8450785b30a0a1a4434e83c90bfe081410c8e7f185e082c61943dd89ee119c6b986031aed0f1e0308115078e002c1ee8b55003e2cc21e3c06101760fac1ef82a3078d0fae03080658176016c03243e9801a00445d443e782ba007c64943df9852057461743c7878e153c1ef815d1ae50f7e6ad825d1aad0196131806487bb00540088c8c87b3153c39743c789ee0ea608284671ab501861d483c700c213dc1968d49133216ac1a78467083639bc6a743d39a9e0c546a643c7875213dc6a480bd178a162437384671a9e03241dc802b1a990ea66a284f7046235321d0c3a90d3e24fa067c0bd07720e8406740f9826e03e21dec3cd0272104a1d4c3cb0a090dbe265876c8203150c1b98100854f0a9c26584c51a290a9e69584c71a3100c6053803106ed04a602182a70251076e10f81da864b017c155c1c503750a9e25e84c1097e130c6708cef19ca33ac67181c500be0d5410f868902f60bc44d5424b817e02dc6404031879200c20f1c5430a19073e210867682530aac094839f0086092c22c8cf119da338c2a4810f075233ac17d81e282530ef4155836f008633bc1538cf1053604a43ca8c1319d60d3c0e742a787960c9467187530dbe38741538019182501b61a081a900d904c60d481bd02610ef6672802106dd0aae67482ab06de008402181af0aa231e46728ce3016e0ef41dfc01300fd0ef602f8013089a2d0c2258cea8777195c4988676835f0f940d743af8aa23afa1bec34f06360df21cdc54d02090aae674880b19da010c6788ce906de0aac672835d19d60d546788407063e15a41c6c6d506650aae021801f18f233bc02f8ce3063e02dc4d0869d10320aaa1b7c04519c103162a880c4862f) (ReplayFast.packedGroup 6 0xadc2cb40df819601140ae802101be053467f8d2b1a66055c686414d8196008406f804502ba05346e68d871ba609a409080150411053605a8055008a05740a686230d02054c24e85d71c0d054e2458da8829b04e4069823504ea002c529821d029a098c241888c81bf0c14022815d01960084069823503ae0b040b38321037633cc1ff81ed0446070c02b81531226037c42b41bb864e070c02b81ba864f123c6804321801600541a68b4f057e2d1a0b3c021019601140ae8055016a059c311868106420c9c0e188d8864f360c2408d88864302d402a826300c5059e09c82c1008a0574065802101a608d40eb827500160c9c00a8b790642059c111826912150c9e069823504ea08840a6c04504c622340a6845506d6279c19e42c1808a0f5c1ed81f483db343c67983ff0446070c2f4891a81970e84022c045058207b4630801f181231241938c630042032c61d815718b90c9e160804503da318426583ae83db0b0402281ed003e30220f6c2c1008a312411080b7064e318c76c86971c261c8c1b68c5d004207b461d436d858201140ab802118750c9e1b680450582312462e802118761a1c02142c188e212441608327002a130402284ac8197008426080ca895b12b415f826b1b7d12b65c48dc100ae070c00581ba89231244238c04508e2007c6564471808a0e6400a82c1064e070c25784ad0006002c2388b70895f00540228b891b82002c256c099008512460228015064e0b0402b81c3095a002c2578dc109223412257c057057e0aac6fa44ad97120afc5b842c180420114160801f193d0b060108045064e36746bf80b7002a2d9c00584c1091e11f46cd82c11b2d1286005800d162d12260068bcc890309a41f54399808a0e640ae8d47073205740228c2b0732057402284810732057402280211a72122415f8d6689130db41cc43df84d204821ccc39907be122223fc4f109750f7e6a6839b89e20e6a1ccc02109120c9c1cc8d751a7a0f9c18282bf07bd0e661cc8c25186a055c4514399894211fc15f83990176007c00a87390f9911fe06b847f003e3222250cd430942129600f8c9889431a1c678449d80aa099c076448b8176122a24cc40309c9124605a826904dd123e05b826500ae018a245c26307d512260108327008a351c6158d391ace0afc240c01f191d11fe05b847d84ca0faa1a8c00b16ad0d360058b448633002c5ad4241965a2c943438b20818b070c0d04045864e005423e832d018a15441f083b303b209044e78319093a0d3427080eb018a01141f0835088fb011406283e100160392239c70903521172238c26503410d461bb800b001a2c6a062c01f018906460058b5282c7002c13c8b5e818b00540628163008a002c58f4163802a058c0628045004206441a8846f80162c9a1a8c0ef05c906460058b2482c703140228003065a04a40c88c25184e30d461982671cd20bfc34e8e2f02c506461968351018a04a46138c351866099c21384110bd206446174351818a011406ec00b1645031602280dd018a00540058b34818b005406e80c5008a0d441d3846580162cfa1d3c003043e11740d4826c86a3037402280210591037600a80dc8413002c5bb40dd818a082406e84a716e90d0e005800d16250c860058b628413005410480c5008a0c8407783238016003458e4321857e0822161c00d161908261048015008a002c03f8b6c829f002c0a74209802a011410480dd00fe2daa104c0450002088405680dd008a01fc5a2414f801a01fc58840dd80160112062c0c51916037464c8291192d03760108c88818b031406e832d1a9635446a78359045e04a206ec0c5008a0cb406e8d7506b203de104812881bb000419681290272099c21380ad1d2a08841ac8d7281af008400a894c818b0314022800b01ae00545a940d7898e09ac15f8d78815b04e413380ac818b011400580c5032201fa062c01516a102b621380f680db087c22e404581ae132c05680d7003e011406e806d02e2031460640d7864e035c00f80dd00da01146028c0b181e304410f81c50267385c0fb40d781ba011406b854d003e3032022c05f01ba0b0c0998c4d00da034c02282ed029e188a176c6810d221cd2099c34302650b0e02f8045016e17d40364133864e034c06e8133016e053e2098c1681bf037c440413380da0374099814f18a23134111805f0cb5053e02f81bb06a203b2099c4c7029e153403680dd026607f605b8c4e8267017c31181fd0c4604ca0fec2c318a1072e26580ac81bb0c9c03681710396031406e801f196603740e5801f03fa337413281d9083608fa0fec0dd003e07f466a41cb803e07f406e806d008a0c8465a8cb719620d640e5856f0e221c4c7178e6b0092060c07582ed17590c860fe80dd008a01b419084c10a9a1e4434a821507822012190ccd519ba0c8c66d41fd898e07f4160c551029d07f6263826b03fa037400f8cb283fb131c13581fd0176037400f8c8283fb01b406e82a50d02007c5118cda81bb0c84160806d02e20e9c06281fd03b2106c06e8dca83fb0a9438880590aa20f8426581c31b960d640fe885688a318340c1816d040e123a1d3c059008a01b41d381c30e990e9e03682c106420e9c05a8d0a874f0a943408dcf0ebe372a1c2c53f0707209c12a42c185820d0e2a880d68583011403684c706420d0c6e784c70a2a))) (q (ReplayFast.packedGroup 6 0x31e418e805b0176026450789cb0a3a1be2072c5e9034e106c01384b90a9a039419e41a7882216ec63c87410176283a013c3b7076a13c40134065803201920b1cc9702ae35020a2c4f106c903961a782cd19290236046804b0022005c005807f032203745a1894d02c60f9407240a39a9e33bc2458c3281273544678848b1869023600880d3011a2d5c18e801718560d6c02b81c91396056c2b084df0d823a8434686850126069c290809d0146044413d829d08ea05140d58670811b007400b8321063e02345a98ce3184e34d418e83970815023615d80850176338460981c505220d6c1fc808d19dd021623e808504dd0c861908d5100c234d2190c06500c22d446708029184901966a1806519e10b1e26186d885270d6c20f4261898611fa0c2c3c9053d0236230868a809706140258d69058e324c1888057001e30ba025c185058e0234130805f06aa32446a480131a76071410e832505ce1a2434082f3009509866af8c911a92004c1d48d3a811b0b1c1d581850526023402f832100be0d540fc83110592071416c8c97097e098417f835f8d9e26e2046c35f1a8e322c69a83cd00c23544046836c86bf0e8c1af8311191e0b241cc81c500c20d6c64c82d904ca325c0d384bf07190e8e02b83990746003c61543a3833e003c6124399801e30021afc1d5062232546478977192d0c861888c8a86270f2c1d186df1c3a384217ac35b0cad0b1e00881848527004c0c241d58c4a1b1c1e584fb05ea241a0c2c1851ad20c641498ceb02ef07540bb4293830a35a41498c93073233aa149c1851ac206145ad83191ad2352c675831d017e283c36384fb1ae635c42a486e700b61874131801d1a7a01846ba8425062506160c2832d06aa017c1638129052601fc21f8b59192202d422542c7830a0074149c32d0252017c1498b5916a60c845a8429380160d54225843f07b90a0e1aa81f980be272c1788386830b07e40c28d5f16ae04f4647800b075d06160c28b5905623244674831d016a0a4c61680191a7601841ef8d6e830b0d7c0c2800b0e7203741418b42830b0aec1ea80bd058e0614141831d16450f565a18c79075f0c740c2439980b60c421afc01906be0e645a9811516610e661af805b07fa002c18e83990ada0f521afcc7919c6067c67041f983f2357c5ab800b063a0ebc00b8c2a83f3005c15d835f16b230b41588ce9063a0d6c0e4830b0ac20a4c360811103f10d7e1ed83e116a62c8c5a1826306b6122c1fc82f906bd0f8618e800b0576192c1e5801d07a900a60e4835b0916098c1fc868b1c3a394401443dd817635221edc0bd07f50f5630d868d07aa338c69a8061081635421eac61b0d1a0f541eb8061038a17fc67883d9863e09ba1ebc9771a7d0f566a085ff19dd0ebe1ad8057139602fc6a342c78e722cc4600831d058d0eae1fe8d49016e32421d4c06102ae35ba1d3cb5316c22d440ab8b3087430144188439b84ca03f21ccc18513ee192a1c6c3dd0d150db66a689771a9d0dae5b08b2308fa2d4a1b1c3e508d90d36134838c866b108411f428386b6072414142eb9d52024a014c30b00520baa193cd6705223592040c00901010c86131842306c50c361868128847308e43ce4313928206ca173c1c502f50b2e1e8808c858f0d6c02b89ca858b02d424f422f86b608ba161c35b090d0b061ad8a1e856f39b406442a3801e2d52149c35b00aa272a13ac4f104720b1419c4273862a35aa133c543059609fa12cc32d04830054022812900422d6469d800b008a0a8c00d8c2c847b1884511423584ca0312112c0bf03e9086e1188c3084130c141ec83a883db09940f641f594460e9c31041f18e9a36fa0c3c5b7030e208a0f6c21d08e5076621e8e2f05d9075e08f831283ab0bec0be40ad8d3e39ac3d0825280e71ef40398ca080bb017410e80ac837737dc0f38df2832700345e1416780160b0a022c01b0089054e05a8818829b0eac094414b84ca098c643413f848a0b1c061413d80be045e02d804281bf10c43ce40cb832605aa024c0b5025a162436b4045803e01140a680cb009201140ae8c1d0196012460b8bff0042011460a83a102ae308a065c049004201140ae80df189a30dc60280cb18a6005423783de81bf01242098021008a05741cc80df18de30fc605811718e2099c4d0869d0b0a03bc5d14117808a05741738ba3001a06c206fc0490826008411a813f027a0054024804502ba16a413a824101be055c62140df84ce16a42f489a101be104434e8117103104fe0248021008a04f41d08687188904f660781e7180503f62f4833481bf08842f4888d03e22572024c045029a012401080df0196007c6428c8718fa0a4463d4049808a057401081d701be032c1cf830504ea054c2b684cb07c2154400f814b01fa326c6588cb70386102c134891f11060754345813f027a384c1ea80490dee08f4354822481fb132c2a8801f07c2052c2b68055008a05740eb839f060a02ec131816703861ee404c891f1106086410d800b027e164c1ea86f70cba03f43ea801504b1059e164848b1945054e00f80cb04ea01140ae802103ae037c1cc823502a6326c65b81c304d2242c1cd807482a702ec1318153018a329a0a9c263017609e41648272829b1544265847e81bf037c26583e10aa2011406581d9076610ac2168293139a07d20a5c7bb0296) (q (ReplayFast.packedGroup 6 0x81410182190476054c05083e309260a040de81810306325405d85310d220f8c0e380a103c2015430e8663091e04e41008a9d16be041c20e8595063a06bc02340639932018c6bd4083877e08b4059808308d2009c0ed8d6f1abe015c1ab838704ca08a44d641db84ce0074647822f1931020e0ed80b3004e13d411682751ade0074648848f010509d601384f504ce09d418a801d192909d6133802709ea1924146801d192d09ce1e886cb1341099e02b831084c33a1c1e5834f05a908b60598027029a0efc11680b304c2357c013812901762854363854306ae009c264806909be0c6c4fc8b58845b0efc0598261025202fc0598261004e045450a86e704ce153c2f982730b42054470483c9045a1c1c64742738246358a133c013142a1b1c05f81231aca07ac5ab426184c20b746b54261877e02fc16e80270992004c3b6826719de19241304267942a35dc130c6c703d62d72091c35703f104761318123023a080a12cc02b077214aa11fc35d186108ce363872b046508e62a184ed04fe143414a864105320b6a119c3cb090e0df427d422f80b20d5c0e741b986b60d5c6f9410b84fe142c0dc810a844f132427a84ba84370d6c26f40e784660ee41e680e703d5025605f80570c2e394432487130d8e0d6c0e483eb0586089c29080f50129019e1ab806684130c745a540db86ae19b2059c01301b600845aa8c2919ca0074646800b1a8a02ec6ae826508fa118c24784170a02058c6a98d5b1aaa106c05941db817602fc67441bf869e0d12067c05f1055022e0d980cf011506be02681ae81b706fc06d8d44837f00840df8c291aa6076c1048d55029a00c66ab8031014d08266a9814b19c907de27783590392015c22781a902760b3c345833f0c62111c45541db804235620dfc0210e6106be04e8642835706a413341a7816e02fc65d418580a226b20b1c0271aad054e2a68eba829b132439e414b884602fc01583b908660e9419f86e10f32289a0a2c02b07860f1413a842f047104861e587008237017c235411980b602ec73985128147028c6a44113804e3552086c3d113ae0432088c49909cd03f60af850e81ef13bc10440e589de086a06dc28f1a99028e12c8d5e811b0bc44dc40898682021e02987d6810b0be4185408384e635b2040c4bf09cd0196026808080970f4407e4027804e352c0328027009610346b98083185e02140718d3d04f204a2042c06101c634f2041c00f081a35cc18c80e31a7a070467540678d8e137a032c0271aea352c0328c2f00ce00941f882bf002634f2033c31916b60c740418d73010a015c13287cd0c46185c1378d3d0d3a18d40de84cd1db2007410c8c930302060c39b803701b6022403340838632020a042c0bb19d5020e1488d3d091e00746494065804e35d46a58065001e099418c8017192603b400c8d3c80cb016c675402985e21a22013c04b004e00a4032808d0106021c0e4805f06aa0cb40428129027201c42b08e5105e60d7a043c32d1916021c094408580be0d541dd81210109020e02f832d1802309c05b843501ba04a434380e480cb0234014802700be012c05180f70506019404181c906aa044413282ff037d028e0468029004e012c051811300be020a089c3550392044413281f7037e0bc43458e1d07d904460a58c988147300461380b7077e0a0a049c113022208fa014c029011a009c1aa832d0096024c08c8c27184a028c0e2836308360c3208cc355065a04a40438d35023200440c840a3984e30cc61281e70251024e02580e30051021e0188263030a24ba018c32d083608fc13181288053009c046804b00520044069835500620d8c20d83330d9e387426f8b2316c2021c5a94031806206444a680dd00162d841488b5e8063017c1aa832d0506024c0188c3103920532049c05f186a35446bd8d430236076a014c04b004e02340088355065a01fc0948093035e00a4051408d804e012c00b800f00be0cb400c8145011a1ce40c8894d0d0e04a20a2c05f01ee112c1d340f780be00c46a680b719290236196812906aa020c05d83ba810700c46a640298bd2109c1a64027809602340138c8f0052002c5ab800f18560d6c6a380f7185500a60148c2b06b6167409440298052020c6a340e38986202a041c083001e2d5a041c0b7063a04a409e826302a6252c325869d0cc20f24497841b0c1d00a66a38d6702ae006469c4027811a012c013816500520c140b1800b000600040a2835b0392020c0a5831f053e09f42ad80e30f72338a0a5ccf110523542041cc99191631e40a5822f053e325464b83c90105058e03f8022828b2c8c0098065980230d46138157184900a60058165001e006439c8b61129a055c0c84027811a012c01380290576019404980610d5e0f24042812105ea03960098c24810b322c63c848b1801019615d831f00ca04841f58c2700260212032cc8b18f2300405d847c80530234013804b00ca00a40908165028a106c0724121816a02dc67140e581260c7c15d836b0c46186c1f5831d0d3a19846138c130c9616c476c40299662322c63c802918010196013804b011a028c0b28093063e0a4c0728c26804f012c046800f02ca009c6458d5119c60c7c09080191a69009e0b28065063e0394013855102c5009e0b2806501ca009c20d81a702ae058c13083d682c700640b141a79662) (ReplayFast.packedGroup 6 0x21e66a8087176103d61228485025d03966558bdd16de36dc05c80090e6503761a7824281b3108471a40d784ca2672067cde119a60ec470140c784ca09ca059c1a903060aa2057c05b0589028e02b823c814301740d6408f80ae033a03bc04d1a7501760cc8374809b006402340318a9a38ca017c54d089900b6017802d006230b42a68045014230a2019c4f51c6500c60168033006230a4013802f09e6011c2a1802b03f622ac1e183c500ee090c07f8244806b047c0bb4033805a011c61280331856309c05f819f180200d415d802f005a00c4614802703aa25ec619403580220372019c02d186a00cc0238c25006230a42108035186607746134035805a00c4614802f021e009a019c02d04ca309a018c02d01ca00b40238c25006230ac613819f114500c60168c35008e309402f8c27002a099406e80ed113100be618802d806200b40178d55008e34ec0198061014500ce0238031005e34ec0168d550066357c0ae8d691ade35546a48157003e020a019c02f006200b46aa832d014500be026802d008e00bc69b8035006634e402cc4f7046100ce0198d37002a253415286910c921b5c38e8d3d087a04ec19f81a9144d013601780471a8600b469b804d1a72057469e80591a6a035c23e4059805e011c019404d9a86015c5418421006634d400a8265129a0a9430e89ad04de1fcc34e873f15e60b5c2dc81091ddd00d6017804c806702f4670402f805a00bc01980611aa6351402e8ce4806700d46ab8d5d1a8a02fc23e82651cfe1a4471786e500b200cc6a940359a8a02fc28a8d5d0f9a099473f86911c5e1b9402c80351aa5016605f84211c6a0bf4777402f80b2023c0178061002a02cc06381f7015d031e030805703ee351c05f823d01ed02ce03080571a96358418c81c3017e186c137853f0da21122048c2fb1ddd016602c8091015e00540c8819f003e1ce2057c01506a1024602c83db0122015c0e183d88123359c6a8819f09490166047801501220f6c02c4091832228ac13280ae80b3016431286d70122108420a87cd1a9502466ba80911aa102be51583350631023e017860302ba015c018808f1ace04a422c80bd0f7e1a4434786650dca391c0d983b9023a351a047c15d015e04a400a808e815f05740bb812881230d640e1805907d60c94152823d07de1c4407a852080bb070c2118263015208dc73f402f805a356401780611ac600bc030805d002a04a404784ab1ae101760178061002a016402e812907b6108c0478ef9003e32541e78d76811f075c0c8405d84ba00be0168d59005e35e41968129003e325402e8d4c805f00bc6a640358066067c1f34033817e35740cf87cd191a002c0088b54805f358c0168d59033e007c64a402d8062011c019802d1a7600d4030802f1abd00d669d8d49004e00d40ba8d5e80d30b8417f8068806b35bc013897b052235b2016c047005a34d401a8357012200b40198047017e023c6a083cb04b1023e0198091006a009c2f980bf06ae00ac1dc808f0a55024601680471a8634d401a8357004e011c016829b1a8213143bb80bf03fe0f241a98ce0806b00b40238d35008e00b401980911a8202fc02b81d5006a261c6444091804e25ec69c402d805e00b2047c3c902a100be0ba8026805b00bc0308d47005e0184019854b004e13cc05f808f1aca087c511802d0d0219fc12d86e50e160482047c02f008e00cc0e1854b004e13142f985a1061e163c1a780c6805f00cc047802f1a8e009c25e84f50976353c2a182331cd6189c3b38841030606a44cf817e805f0c9c05f802709ea12f42a1802f068e0d2c2d589db028602bc20d8479069e0364271824d065235ec42f87cc805f02fc0138057005e189411987cd1af500be2448291005d023e0198027011e25ec6a3408f804e023c6b3826505de3a2a047c97b004d00ce019804d808e34fa01bcce1022a322201ac011129900ce0198061008e041a019c0311ad6011c69f8047020e353405f8027006213d46bc844d0166155402b810b066e0afc1f440078792086400386330c363a8404e8033060e00dc01a817301f603e404740338432013400480070c660274032809102e604dc4f880328217188c340810b069e030c122857f037a0e3c0bf410b8c2e150c26289cb0636225c09581bd0afe04ba083cd3f004e05d46b140e7809a137c04e82ea81b713d446140b38a860d2c08585aa814311340134031808a011c05080271a6e009c02280b31aba01846a98d4500623562059c045073e02cc6ad8d5906ee35141f282bf010502ce02282911a890286023837901aa13b425e87911a9a34fc6bc82911aed020e6488067808a323202ac003056e13ea023c04700aa02cc013835d1a99015602380551a8e309c05983bf1a92101c6714055808e352461380b307b60efc01384f500ae07541e94047808e0154059823f004d01560238055185602cc616805f003a0c4460040558166009c27a8047003a004c6008b23063a01546168165186a099413988c31865015601384f518620c540738c32808f0efc1168047010602cc00980550251018e36b838a80ab009c50a86d700c6036c02a40639ace019c5b0405586ba358a023c3bf0166009c04180470aa2089a023c083045a02cc00e8013008e33bc678848f18f1011e01384f5099202ec02a853104c61a4434e873f00c6)))) (q (q (ReplayFast.packedGroup 6 0x5de1348427013d0496073804281ff00a46fc40e7817a127a031c0631b8a36fc047c0351a15018e01480e7011e38046f68bf71bba00545c5806301ef02ec6924063801a017c13280a903d226b413780631bf9023e01480bf011e03dc5fe8beb002a2c6c00587cd00362e9207bc0bf068203dc132842101b2027c36981a91c8e0a240b740f7805204ac698408f817e37545f8808f001a188c393804281cf00a40738e011bda2fdc132808d068237f4276817518ce01a4122834f06d206ac31740e78052039c01a8bbf005200d405f812106821b5c13b8e3481cf02fc6fc8bf104ca00340288085135a37cc0d4816f09da150c14a409789460af203ac1250077276c04b87da805300a40b2803a807f01d410e803e81c30f0416f403b805203540708029008a00ec2778db90052119c01d80451a2e378c0f38de481c300a401d84ef08ce0272055cdcb011a36fa04ec13d013a02346948e05007a372a04ec0f7008500f610f80fe8077154c1e080a70d2a265410a845f0ace16fc0704029807a00a40bb803b1b6a05746e1818b030d00ee014803d0316061c6e18137007a00a40bb818b030e370c01d8c4b03862f8404e8b730702097427b84bd1dbe150c0cd844509c90276006831d01ce02741a780ab030605b40b5820d0486057a0c5c05b1a0d05de01e80291b76017c0bb8db5030e370c38e8dc4830f07140c0c74d1b8905de01e8029011a370c09b808d1b8605d4625403d807a00a400d81551a1602f40818139802a2dd2081c00b070a313a01ec029007a36e434a8995042a06a40db818300da2f746238137054236da01ec03d005200d40468103026e3422081c05d00be0cb405982150e9a01b40de81c502063132059c05f189e05d46e581d905da0bc4204403d805200f409b84ef01660514007801708ce36e46e58dcf16ea32cc0e283cb063a088c34140b39b7a36fc0e286950e9a06dc309403d805202cc092803d1b7200f42778467027105ce31f840302fd04e66278be31b9e015c006836703a9047e6278be316ea372c0e1811786b6039a059c0291892015c0e181f08163005407589db0fb606541b080b080db05b4059816e805300a400d802902aa01b463380fb1a4903f6006800b163101b601480fd0396045c0aa80eb030606dc00d80bf00da09546394117802a02fc00581b702aa01b45c840fd8052045c00a832d060a023c09c80bf023e188c348869d05da1c9c06882a713be03f208fc11f02cd04e60e58028822f00a409c81168287015c604408f8036023a08bc0bf002a045c27b815d00360dbc118819f0286015c60641438286002c23281f5163d045e00a801b0396045c1b880bf02e6002c31188230d02081c0b6818304a6010c08a8cc882e72e1c0fa8b2a82a3015c0288b948287188c34082ed19ae288c605413b82c205aa09cc01f005104ae2c28726824b00ec4ed87db072a16aa090c051001a1892050c0bf0749019636d843a805300a401ec995042a152c2ef81250ac900a60148137007a00a425e84f30a2a0174095876d0976150c01d8121018604bc1a781bd00ca344c62a82791bbd019605f819f00ca02845ce8c19001a0702050c21f042e09e40508bba80cb316422d8bed002201945c0403d805204dc01e8029097a13cc02e812b0eda12ec2a18121018604bc1a781bd112e1a5c6ff821f127e1a2418d863f03360822095c02900ba05c412e81030276090c20c85a702fe04ac0cd8393065500f60148137005212f4279805d007a1db425d85430242030c097834f037a225c16c868b0d2e03f61438d2e807b02fc014805d02e2150c08181bd007a03f409d8243069e0b6409c413b82be11040e9413998e605d46fb40fd89e6091c138834f083610a407e413780ba028c2fb815f02d605bc0ca8210824313cc2fb85bd02be143207ece7701fa0f2415a820a8207150c279812f01ea09142fb837b072203f2051c069025d02860068186807b017415780a103e600f40b5406980ba07440e6815f071100a601480691bba378c0518dd5033e005c65f40a38146345a054c00b0e65028e0e2842304c617fc11b80a880d300a403480a31bfa05c400b807305ce19f434685ff1a4902361aa805f05da1b14717808d0615028e27780a3020637cc0cf8017015a335a081c0bf00be3814081830103a9028e05f84ef133a098c0518043033e005c64280ad817e02b414540a386aa017c0fc82ed0d8a38bc18582f3137101a625f876d00d237f46f6833106aa017c367832f05da0bc44934069897e1db403480a3006a34a2051c4bf0eda37cc034c0bf133a098c0348042810b0034028873280d30cc41aa805f0d9e07e417f832e805300a427b8467010a315c02b8068810b13dc233808518ce02fc639821f08ba06a40db8c6d03162e92042c4f708ce02146ff8a230d0219f4362868d1bfa015c10d8e67129e2e2a042c1c3017e0214090821f02060f2c05182f70d05048627b84671c09021602b835b05da0254362808480530484014824918ae017c034cddd044a3792014c121049200a46338c6d18e60d541fb402980be0d5c0e180691bfa37fc0ec821f005104866ea84ef08ce317c0e18ded1bee06e416c4069817e048c17c8068823b0e0c281410b838a222a084c05117e1041e02d80ff84c602ec23940fb8176098c06240f985da342207bc1bb1b7d) (q (ReplayFast.packedGroup 6 0x60028073094e01140008db90072001403984a7000200a401e81b7047202aa01ec039000a01cc2538001007a2dd46df8be3063a023402f83411b9616b422680690a8606fa031c4f100f100e601e800500e6129c000802909e2018c03c8dd11b9632cc1658dce800300f400280450002005c253803901de32fa01cc005007a000400b84a70052022c0778cc7036e08e40468cd480030014022808700e6000401c8cbf0362345a000c005010e01cc045806500f200fc000408b800a00a42788079007e041c5a6831d1a6234bc0638c82810f1a5405380e1036a1fba039c017007901b6021808d09da34a2000c02900da02dc000845100be0422036cb3d17623374663831d00a60d0409985ad14ca021a032c02900ca02dc0368001800207b41914065967a0c74032406d816e13b403680291bf2035c6f9406d80be1142032cbb1198e13b41a080868083002c18e89ca807b00f40028045005201946dc8029000a019401e8041189d019634a80a706ee038414b84770fde115c03284388083015c0e1803d0e9a342c02b800503861d3402e8029016637446df826900ca13c4745811f00f2010201ec005007a0f0410a8377094e03cc066403d800a0114036805f007a345c07d8c56807b00140468073183e00f4639837918d901ce04680fb02ea34a2036c07300da019462f407380da307c5d280bb025501b6002802901f6010c69884f1052201e46974041830605ca012c21d1ca5001e04b8134800b0094020800502ba001c036801b189501b66e18057030d001e0128041000a006c0ae810b0052001c10a806d073a099463540078036007c0394005800a003c012808b000e312a045c005001e001451d802500520044039cc671c020afc6674005804a01040028db516e6001c6258017195e37144ca818307e625dc6e3400780ae070c0c04005804a01040148007002e00146f08cbb034e09940ab81a11bb606f44c440058082005c014808b0d2a265410a81a9030601d407e8171013e023c4bd807302f219f433f868d1c8e00145c6831d019d00161328ed9000a069204fc1c50542224c1ce408f97ea00ec666408b808200a400b8e0104ca018c04580b7199d022e4ce8dfc800f00940038c5500ae070c3a68ddc800f00940208029000e1a544ca82150352060c03a806d174231ac02882a104ca31940d2897b0d160ae46344007808201d40128c67004a03f4014805708a22e2c18e80f70386015c31187cd0c961a045fd8cd3000e05ea01cc00d00162c52012c025132a0104045819b042a126c01c899503061a540d48215068625dc036809f003613c405180a900c6023a054c0b9079a100473581210e0a2f92051cbad0542018c658409f980a2e6c62880b900a2103a01cc215093625dc1a1801701a626540c18695035208540368b2717363144028874d054206f4626815d188e256c1e581eb0d7a1b0c09786330e16179c01c80f10aed022e0128995033601040128215013e126c0cf80bf132a060c34a81a900520c2412a89770146006c278808b017e02b40688051175d022e66f808b1765028e0a880d1181d027e01282150082126c00b80bf0d2a06a410a802900da0b940518977013e014400f8b9c813f034404f40a3802e085403682e5017e1a540d4802912ee13c4056809f98ee2e9c045c26503090196058807480770144228402580760194008800f004a32cc627805702720c446dc4065808200ec0078029017e067c0328cdd046a3032032c01100770104032808b19662dd404f805700a2313c01d8be2813f02e41888103003636e2047cbdd00a20392045c01716ea0d9c081406580820194020808580ea006c0584065833e02fc03280171762018c0428cd480cb02fc01484f100ca09945fe8b9318ea0c8c08e4065818a0b945d28b2f00a202a44d6828518d9018e03489888083018c34a81b70082019403186950352023c0458be1068205dc683408b80c60104032808f0d2a06a402f8265034a1a2c709899503060aa410a805d1c9603f404f8ba102be094c2c08bf901162fd204fc2151c96017434a81a900be069434786fd0d2218f44ca8183068205dc317806f069e049c12782bd0b6a179c00b82a101863192047c04100c61a540d4802917f600346e481191a4d01060328063042a392c34a81a90082023c1a1805f013e039c5dc409f8842017c1a0812d02ee1b3436986d71c5e18e437e862700de068c07c824f037a0c5c097408f8842017c13280bf013e069434886e5012101060318065042a392c014832300822f9c1a0817d1a1d01060148063042a392c19180650d2a017405f804100be2f045a7834101520e1c69680dd02bd01960318695035200a40328bef1b7637c40288265034a1a2c709899503061a540d482150542094c6f58def097a243c3ae84ff0ab1019603186950352085472584a1011e01945ef80510249019613280430e4e1b6c3328064811f085472580290d2a06a4250899517e637045c48051017e140c05480d118c637d46fd81ef011717ec0514065827a022c021406380ca371403180ef199e349407d801718cd019603280ff00c6126c103808f0842099405f820303ca1a7471782fb01b103fe03280630936081c6df826505ae1a643468e7f18be03bc00b8cc680cb00a470080ff00523744698804180ca1c9c21182fb0081) (ReplayFast.packedGroup 6 0xec5ed8d431142000a04bca3b16d9007e6c480451b4a0c146808115003e02ca04ac04d1a6d024e0628cc4810f02cc64d40838002020a03ec2d305c6074c061406f9b22228469b406d810a34da015c02b097a01f2015c39f017200ac040819280570e7c001802b19f601b467d8cf3012a0514011406d976e077c046812904b60d041aa80a50d2900ae001802b0772277c036806f05d20232037c9df00de05140118087097e36a2037c30500de0514045c695015a008a036c00300560ee45ea808b00da0232045c313097e2f62036cbd5000605140118095179d014e6e58be31b7e2dd4029806c8103000c51d814e80fb277c00140719d72044200ac0090df500460538d7c8007000c6d080811b0a34fc03e80111b2200545b4800b00e2008c152872719f901c6038801180fa000c6d080111b4e022c04980971b5d024e03e808b0246008c0088da7026e34fa045cd3f001a002c5eb88b916d101f603e8daf0022369c046815d1b221e9c00184bd1b4212ec12e8dad1b0a02fc04381010045021e02b805480fb361413280031b4202fc0468d3f00fa2da4005808717ae01440324087810a34fa03ec0031b4202fc69f800f0046015c04540039a7e01f40068bd70006021404640038022369c00180d51b5d000e03e800b16d234fc6c28003010d01f667e80111b4e03546d78d3f1b0a02ec06c40119a7e33f403e808d010a2f5c00680110046072404c8d848023004400b8ca4802301f4046808517ae0144006801109ee119c6d680931b220c4405a85eb1b420d3c06f40938036008c00a8b69001636142458cfc80fb017c0508b6900fa02bc6c8801b012501f60508b690016024c19f834117ae03ac0db807d0306026c00d8d9106aa0c741fa84de8143003c049c09316d2028445c8bd68143024c5b480230682253c167409380460d640e4805f0142364418e844b0ac2024c67e40a18046002c0228da1095633f2008c011004636bc00b8ca50142002c67e80b501b23612038c01b1b21004600880711b42020605e8cfc80e301146c8835b1b5e03241fc841f0d1636b470e863104360c2c1608b69063614ec0cd80808023072402b8daf019a36840228d9106b6032413783f900161a2c5b48e51002233f40388ca4819b07246d780cd011a0d643f28d84819b36bc0668b69010a2f5c00680cf8d6602b60d480ac819b002c1f580c984d233f2050c00f16d1023669c80439b3228ec5b380431afd022e0cd89b28087002c69c869503520464021406f804e34da023c0470952035a036c341015d016675c815f019a05aa01cc54b1d75008e06b806f00b2311401583b9019e30f461b80231876309401c80750836028437086d1025a2e64045848d066500e6612806f18720164622802b0772033c61e8c37017e008c61d806d011a2c945cc877d05ca0c7401c406f80b205546224059804630ec01680d7019e30f4210805917321df40068341025a1b34369863915e6085434a81a900de30dc09389e90141016645080d6804713c406b83151886008c06e80d6804730dc5928059060a007c059802301ad016600580cf187a02fc61c81eb063a1af4361802d0c662bcc06b8995042a03240c183b90809008e0678c3d01a60f3c0118c3902ba016461f839b1889008e182802281bb28ec01640d980b601a206bc0d901a303440108c5681a3034463380d71882011c0c780eb003a2e941d08c0c81b3310406bc001186103460688c0d1862000462084c3031e004c0758b2f00fe2e9418e805103fa272c32583d118e615441bc847f18da0d5462f40d19862000400e8c40819f3104002802c810f392c35982070352021a030c00100c100a606d8147085a00a2065c18f019503360c4815f0e8d032e0bf875902e503160008c9f00262ce418e80c4818f072408b40c58002327c0c7816b035200640ad8c08818703d40a040c1800200b202ac1d505f20c0402a40b9817202ec05f8cf8817333cc05e8d80816732740598c9f194a02e402c8ca881730574651804519420b2405f826507d6006c60140b399120b2464e8ca50166055465440b380be011465080b1817e01a2057c3550f1902b602b861081570cec1bf833881532f4c2c18c3c814f000401980a3803600b2019c0010066351204fc02d00160a8a019c001004e027c0518d4700c213d401984bd1aa2149c2a68d4f1a92098467140a3813e000401384bd19c600d41358d48813f00046a6409d889a2cea04bc05f039e1894311834f0dae1a44098833f009d023e000812880e7017c039407581d20acc4fe406d80ea01b2046c95102c204ec0b781950425022e27985df036e078a043c05f092d01b60af86ff00d901d60cb820e807f015c01f407380a22fa2036c0c102be032a034c26500cb1e1c39289ac807f016c1e3403189ea00c201dc3410fad00e61a086250d760c0a014c373027d0016070803f11420d22000c001117200140438039000200a40328cb30d6637445f18d0b035200340574039807222e40004039800a011401c8065010e2fac65f800d007501960088000807300140438001070200e4032803d0139019600286b31c9601e40d48207029201b201cc005008a01d40008005001e021c0088038807f0f0410a85dc807300e4000838100521acc01e81a9007e09b46368c0d02ae31d201ec19b02e500e627880790009))) (q (q (ReplayFast.packedGroup 6 0x3e00280010171002e005804d0149002e0058005005a013403b8017006d003602f86911c5e1b94048804e8017002c00280a7001a09040048d5f00be044c016800f05622d640088041069e09140de809919d1004600280bb19d100360518009004a001405380611ade0994016863b1792014407680171921002e00680a3001200440538115001602fc02d80551aca009c0878d628017001401384bd014e00b4030802909ea0dcc43d8453086e11ec29c81bd0132002c00b800f1661004601380a7011e01840148cf1083609940ee8ced12f633ba006c32d006a023a004c0050012003405380451aa9003604a80098012011c5f58047001200042548bd080130024008800d000200240018039003e00040048031011a00340018341084209943514039800200c4046814b19e900260068013001100360028ddd000a00042548d8c801300242778039009202fc018804700e6019c68b4009809202fc00680090062011c03984a900d2379a024c4a91b7100365b7800516fa02fc018804700e600345bf84c300d2277c5c140478002095c0374031806236e425480110063011c00080490096018c018805b00cf098c2214031810a059c018406396ca33d4002802300ae363439385b3001202145e8404b800a02ec05f8d1280930254024801916c90126024800b010a001402580191b1a02c400f404b80a200c45e84049828a00646c84047801e011c009802300ae004400280131b1a02fc69b819b1366098c67a4047801e030201dc00500fe0134023824b009100c60268019092a081c00e803b0096015c018404b809a0126411862304321a44021404780ae0342022c001005a339400b83bc807700140d389051b6900ce132826919e500c60288b9c805f029c6c14025810a00c2002c005016600bc0028025014100160268005007600bc0228db8805f00bc01d8032807b00040404033816600bc012c025002e00b2017c02f0066013401e8dcb031e130c2a1837900e100f60198005009900ce0228033012e34d2017c0450066145401380970a2a009c022803d09e200bc0c784c302a63ae4088801902d6141c2a280aa807b1454013803d000a36fa01ec515004e095c28a8027007a00145f1403d80be14540448341063618641e48013004e014c2a681530cf605641d9855f02d100ee00e802580760efc012403b807600f435b8691004a01340c780430432009402680af00d605b2021c6510c521bc201ec02500ae0064023402f8aa2133423f4025807600bc0128001008a339404f8042805300b40a38026804b00bc0148024806300b412f802680530184000802d0052009a017c025005e02b4018803b005e009402484f10096031402880af0079012e1968bd5018e0994025807917b1012604d8024806300940178085000600c4013402f808a00940368025005e00ea01ec00d00d100be0228bd1001a0114062826500a202bc311869d1342018c6c9402580760114012802f011a34dc01e8cf5008a2f44024800900cd01260228b6504c62f4405780491b2608844a7819c809301145e88049084e09246ca406780be02bc3118726807b0094022806f005f00040128045013e011400080251aa6017c01d821d015e022c3f9816301aa3572012c03b005e00f4000802701aa35e40008027097a087405782651db2386c01286970d3a1a640de81831c3a1c8c717868d021a046c1bc8d64807b000401e402f800600bc03e403d805e009a01dc0b7007a019c01d8c8e80cf02dc01e8067015e013400c81430186332c06a8092807b021c0418047015e00f4041807f00ce19243638057013a086c23e82c71681027601e808300fe019c02680af00d2027418e864b07921abc66e803119b102765a085530139021e00c80838106000c0008c94810700c4033807d800a009a033c045016e32e465f8067006232f2033c045016e32e40b28083010e00f40228b37001602bc661826507d602d201ec0b700ce02f401e802f198d00f6064800f01b600c4009803d01aa01f2064c031192902f664980010026328a033c0bd00ce0004009808680cf019c05ec515004e02f400080130591031e04680c582ca007a05ec0af001e02f406780010026008a05ec515004d02de05b80c7018a02f4057805f00d203240718cd8819300bc0a68cdc816f031c05b80af0505031e1df80c5817a000416480b7015e000c01782831945030e0c782ad00d102f605b8027005e325205bc083010e011405b80e3198502de0418087009a02dc03f818d055902de0418087009a017c057806881070e7c04140b58032301a057c0af000202dc05d80b518f6063c4ca8c82816b02bc00e80b3800a000400140af8176011467280bb025202b6013802d02ca00a2052c0a71a6902860228010813700c40014097800a000a045c2ab014d010e0d880a680770004021401f9a86000c04b809b1b56022c046803b003d022e0018d43011600146d2408b9a8613c404581051b2a02145ed809b1b56014406383110046005c654408b8006350c005809b1b5615346d28d89017e02846ca801b01150286001854d1b4a362405f89771b62350c04280a117b5026e0018d43097a13b43c88da5013602344bd808502ba36c45ed8d951b1202fc51d8b6d014307ac36385891a01026e04d8da4803f007c6ca409b806a340201dc05f063a) (ReplayFast.packedGroup 3 0x192006c0bf0002023400f8265001a1e5c1d64015800200d467940118002000c450803c801f002c008808509e200f400d80090002000c18a8025001e008c02b89950162060c0cd8bcf16c6361c18e80150c6e07aa007c00100060c540128005001e0024000801700f6100434f862500a22f3c5ec883917550096002800117a6014434a81a91b02099405c89ac803700040ae801b0046009c0078024804f000400d802300ae057401380b1005d009e000801b0046001401980b907d500960028d8108fa367a008c00b0002000c00f8085007a13dc2a58011020a0022008c005000202e4042802b19f236040a280a90e4d)) (q (ReplayFast.packedGroup 2 0x1fc0c784c30de2008400c8009007e001408880cb0a8a141c27e80ab0076014a002c0050456010c348862304a2092c6e240038936001a000c00b001e00140088001011a000c00688a10d2a01745e981a902be0d0400a801f02ee33e200ac00503be204403a400d800a0004046805f002a02fc00681df04b6) (ReplayFast.packedGroup 0 0x580010026007412b8eb900b20b440018215040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23882 : (runProg 6 (evenMask 217) (s23882,get4 s23882 0) p23882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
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
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s23882 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5069,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z6040,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2259 48),(R Z7054 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3262,(R Z7831 u58 58),Z3262,Z3262⟩⟩,⟨⟨(R Z299 u66 66),Z5223,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1530 32),(R Z6348 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2433 112),(R Z7300 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3505⟩,⟨⟨Z590,Z5417,Z590,Z590⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6704 u58 58),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u118 Z2770 118),(R Z7422 u77 77),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3760⟩,⟨⟨(R Z984 u81 81),Z5706,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2030,Z6854,Z2030,Z2030⟩,⟨Z3030,(R Z7581 u89 89),Z3030,Z3030⟩,Z4791⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5109,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1376,(R Z6110 u77 77),Z1376,Z1376⟩,⟨Z2312,(R Z7080 u77 77),Z2312,Z2312⟩,Z3325⟩,⟨⟨Z357,Z5266,Z357,Z357⟩,⟨(R u32 Z1577 32),(R Z6396 u18 18),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2476 112),Z7325,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨Z640,Z5537,Z640,Z640⟩,⟨(R u116 Z1850 116),(R Z6733 u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7466 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3832⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5749,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2084,Z6894,Z2084,Z2084⟩,⟨(R u116 Z3080 116),(R Z7615 u58 58),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4857⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5147,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1420 32),Z6164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),(R Z7104 u58 58),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨(R u74 Z497 74),Z5309,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1629 32),(R Z6500 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7368,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3645⟩,⟨⟨Z740,Z5577,Z740,Z740⟩,⟨(R u34 Z1931 34),Z6778,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7499 u18 18),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3872⟩,⟨⟨Z1155,Z5848,Z1155,Z1155⟩,⟨(R u74 Z2172 74),(R Z6945 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3143,(R Z7711 u89 89),Z3143,Z3143⟩,Z4910⟩⟩,⟨⟨⟨Z247,Z5185,Z247,Z247⟩,⟨(R u21 Z1481 21),(R Z6300 u77 77),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2389 112),Z7150,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3445⟩,⟨⟨Z528,Z5378,Z528,Z528⟩,⟨(R u96 Z1651 96),Z6604,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2674 116),(R (R Z7398 u18 18) u77 77),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5671,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2004,(R Z6805 u18 18),Z2004,Z2004⟩,⟨Z2991,(R Z7542 u18 18),Z2991,Z2991⟩,Z4742⟩,⟨⟨(R u32 Z1203 32),(R Z5970 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2229,(R Z6985 u89 89),Z2229,Z2229⟩,⟨(R u118 Z3201 118),Z7781,(R u118 Z3201 118),(R u118 Z3201 118)⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z6058 u89 89),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u112 Z2273 112),Z7060,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z310,Z5236,Z310,Z310⟩,⟨(R u32 Z1534 32),(R (R Z6358 u18 18) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R Z7307 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3515⟩,⟨⟨Z620,Z5520,Z620,Z620⟩,⟨(R (R Z1787 u3 3) u33 33),Z6713,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 Z2780 118),(R (R Z7440 u77 77) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3764⟩,⟨⟨Z1016,Z5723,Z1016,Z1016⟩,⟨(R u48 Z2045 48),Z6862,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3038,(R Z7587 u89 89),Z3038,Z3038⟩,Z4822⟩⟩,⟨⟨⟨Z154,Z5122,Z154,Z154⟩,⟨Z1396,Z6118,Z1396,Z1396⟩,⟨Z2318,(R Z7086 u18 18),Z2318,Z2318⟩,Z3331⟩,⟨⟨Z377,Z5275,Z377,Z377⟩,⟨(R u32 Z1581 32),Z6414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),Z7331,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3579⟩,⟨⟨Z679,Z5541,Z679,Z679⟩,⟨(R u116 Z1864 116),Z6739,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2831,(R (R Z7483 u58 58) u77 77),Z2831,Z2831⟩,Z3856⟩,⟨⟨Z1095,Z5785,Z1095,Z1095⟩,⟨Z2110,(R Z6918 u18 18),Z2110,Z2110⟩,⟨Z3105,Z7628,Z3105,Z3105⟩,Z4864⟩⟩,⟨⟨⟨Z187,Z5156,Z187,Z187⟩,⟨(R u32 Z1431 32),(R Z6238 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2361 48),(R Z7120 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3397⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5333,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1638 32),(R (R Z6524 u58 58) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2614 113),Z7375,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3658⟩,⟨⟨Z749,Z5585,Z749,Z749⟩,⟨(R u118 Z1958 118),(R Z6785 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2921 113),(R (R Z7515 u18 18) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩,⟨⟨(R u21 Z1164 21),Z5858,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2189,(R Z6952 u18 18),Z2189,Z2189⟩,⟨Z3152,(R Z7717 u89 89),Z3152,Z3152⟩,Z4926⟩⟩,⟨⟨⟨Z263,Z5192,Z263,Z263⟩,⟨(R u21 Z1486 21),(R Z6316 u77 77),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2405 48),Z7156,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨(R Z538 u3 3),Z5393,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u96 Z1655 96),(R Z6620 u58 58),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z7404 u18 18) u77 77),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3707⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5683,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z2013,(R Z6815 u58 58),Z2013,Z2013⟩,⟨(R Z2997 u114 114),(R Z7548 u18 18),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4761⟩,⟨⟨(R u32 Z1215 32),(R Z5988 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2236,Z7001,Z2236,Z2236⟩,⟨Z3222,Z7796,Z3222,Z3222⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5083,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u74 Z1350 74),Z6076,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2280 112),Z7067,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z322 u3 3),Z5251,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1556 96),(R Z6370 u18 18),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),(R Z7313 u18 18),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3524⟩,⟨⟨Z630,Z5525,Z630,Z630⟩,⟨(R u67 Z1798 67),Z6718,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7453 u77 77),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3824⟩,⟨⟨(R u116 Z1025 116),Z5728,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u112 Z2058 112),(R Z6881 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3048,(R Z7602 u58 58),Z3048,Z3048⟩,Z4843⟩⟩,⟨⟨⟨Z161,Z5134,Z161,Z161⟩,⟨(R Z1408 u89 89),Z6134,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2338,(R (R Z7092 u18 18) u58 58),Z2338,Z2338⟩,Z3339⟩,⟨⟨Z404,Z5294,Z404,Z404⟩,⟨(R u96 Z1601 96),Z6424,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2485 112),(R Z7349 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩,⟨⟨Z695,Z5558,Z695,Z695⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6765 u18 18),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2835,(R (R Z7487 u58 58) u77 77),Z2835,Z2835⟩,Z3861⟩,⟨⟨(R u118 Z1137 118),Z5813,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6929 u58 58),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3121,Z7632,Z3121,Z3121⟩,Z4885⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5166,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1450 96),Z6264,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2375 112),(R Z7126 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3428⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5353,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1643 96),Z6572,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2659 116),Z7381,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3665⟩,⟨⟨(R Z774 u77 77),Z5649,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1978,(R Z6793 u18 18),Z1978,Z1978⟩,⟨(R u113 Z2933 113),(R (R Z7521 u18 18) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩,⟨⟨Z1194,Z5870,Z1194,Z1194⟩,⟨Z2209,Z6962,Z2209,Z2209⟩,⟨Z3157,(R (R Z7731 u58 58) u89 89),Z3157,Z3157⟩,Z4950⟩⟩,⟨⟨⟨Z287,Z5201,Z287,Z287⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6324 u77 77),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2409 48),Z7169,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3462⟩,⟨⟨(R u67 Z546 67),Z5399,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z6642 u58 58),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7410 u18 18) u77 77),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3713⟩,⟨⟨Z936,Z5689,Z936,Z936⟩,⟨Z2018,(R Z6831 u89 89),Z2018,Z2018⟩,⟨Z3006,(R (R Z7561 u18 18) u58 58),Z3006,Z3006⟩,Z4766⟩,⟨⟨(R u96 Z1229 96),Z6016,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2240,(R Z7013 u58 58),Z2240,Z2240⟩,⟨Z3236,Z7802,Z3236,Z3236⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5097,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1360,(R Z6092 u58 58),Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R Z7073 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3320⟩,⟨⟨(R Z350 u69 69),Z5262,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1561 96),(R (R Z6390 u18 18) u58 58),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R Z7319 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3557⟩,⟨⟨Z634,Z5530,Z634,Z634⟩,⟨(R Z1812 u97 97),Z6724,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2796,(R Z7459 u77 77),Z2796,Z2796⟩,Z3828⟩,⟨⟨(R u116 Z1030 116),Z5743,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2071 112),Z6888,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z7609 u58 58),Z3052,Z3052⟩,Z4852⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5143,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1412 u89 89),Z6154,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2345 u77 77),Z7098,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3372⟩,⟨⟨(R u1 Z421 1),Z5304,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1605 96),(R Z6440 u58 58),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2515 113),Z7362,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩,⟨⟨Z735,Z5571,Z735,Z735⟩,⟨(R (R Z1920 u69 69) u97 97),Z6771,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2839,(R Z7493 u18 18),Z2839,Z2839⟩,Z3868⟩,⟨⟨(R u118 Z1141 118),Z5834,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2136,(R (R Z6935 u77 77) u89 89),Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7702 u58 58) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4900⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5174,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1458 96),(R Z6284 u58 58),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),Z7143,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3436⟩,⟨⟨Z519,Z5362,Z519,Z519⟩,⟨(R u96 Z1647 96),(R Z6592 u58 58),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2663 116),Z7394,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5659,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1993,(R Z6799 u18 18),Z1993,Z1993⟩,⟨Z2978,(R (R Z7536 u18 18) u58 58),Z2978,Z2978⟩,Z3884⟩,⟨⟨(R Z1198 u85 85),Z5954,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2218,Z6969,Z2218,Z2218⟩,⟨(R Z3181 u58 58),Z7775,(R Z3181 u58 58),(R Z3181 u58 58)⟩,Z4992⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5206,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z6340 u58 58) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R (R Z7293 u18 18) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3498⟩,⟨⟨(R Z561 u73 73),Z5406,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6692 u58 58),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u118 Z2762 118),(R Z7416 u77 77),(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3741⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5697,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2024,(R Z6838 u89 89),Z2024,Z2024⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7565 u18 18) u58 58),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4775⟩,⟨⟨(R u96 Z1241 96),Z6026,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),Z7020,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3253,(R Z7816 u58 58),Z3253,Z3253⟩,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6042 u77 77),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2260 48),Z7055,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,Z7832,Z3264,Z3264⟩⟩,⟨⟨Z300,Z5224,Z300,Z300⟩,⟨(R u32 Z1531 32),(R Z6349 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2434 112),(R (R Z7304 u58 58) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3506⟩,⟨⟨(R Z591 u10 10),Z5459,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6706 u58 58),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u118 Z2774 118),(R (R Z7435 u77 77) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3761⟩,⟨⟨Z989,Z5707,Z989,Z989⟩,⟨(R u48 Z2035 48),Z6855,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,(R Z7584 u89 89),Z3032,Z3032⟩,Z4795⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5111,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1380,(R Z6112 u77 77),Z1380,Z1380⟩,⟨Z2313,(R Z7081 u77 77),Z2313,Z2313⟩,Z3326⟩,⟨⟨Z359,Z5267,Z359,Z359⟩,⟨(R u32 Z1578 32),(R Z6398 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2477 112),Z7328,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3566⟩,⟨⟨Z643,Z5538,Z643,Z643⟩,⟨(R u116 Z1852 116),(R Z6734 u18 18),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2815,(R Z7467 u77 77),Z2815,Z2815⟩,Z3852⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5766,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6897,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u116 Z3086 116),Z7616,(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4858⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5151,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1425 32),Z6168,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2352 48),Z7105,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3388⟩,⟨⟨(R u74 Z498 74),Z5312,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1630 32),(R Z6508 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7369,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3647⟩,⟨⟨Z741,Z5580,Z741,Z741⟩,⟨(R Z1948 u54 54),(R (R Z6779 u18 18) u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7500 u18 18),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3873⟩,⟨⟨(R u21 Z1160 21),Z5849,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u74 Z2178 74),(R Z6946 u18 18),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3145,(R Z7714 u89 89),Z3145,Z3145⟩,Z4912⟩⟩,⟨⟨⟨Z258,Z5186,Z258,Z258⟩,⟨(R u21 Z1483 21),(R (R Z6306 u77 77) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2390 112),Z7151,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3446⟩,⟨⟨Z531,Z5380,Z531,Z531⟩,⟨(R u96 Z1652 96),Z6614,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R (R Z7400 u18 18) u77 77) u89 89),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5674,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2006,(R Z6807 u89 89),Z2006,Z2006⟩,⟨(R Z2993 u114 114),(R (R Z7543 u18 18) u58 58),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4744⟩,⟨⟨(R u32 Z1206 32),(R Z5974 u18 18),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2230,(R (R Z6989 u58 58) u89 89),Z2230,Z2230⟩,⟨(R u118 Z3202 118),(R Z7791 u58 58),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5077,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z6066,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨(R u112 Z2274 112),Z7064,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z315,Z5242,Z315,Z315⟩,⟨(R u32 Z1535 32),(R (R Z6360 u18 18) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),(R (R Z7309 u18 18) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3519⟩,⟨⟨Z621,Z5521,Z621,Z621⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6715,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z7441 u58 58) u77 77) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3820⟩,⟨⟨Z1017,Z5724,Z1017,Z1017⟩,⟨(R u48 Z2047 48),(R Z6866 u58 58),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3041,Z7597,Z3041,Z3041⟩,Z4824⟩⟩,⟨⟨⟨Z158,Z5127,Z158,Z158⟩,⟨Z1404,Z6120,Z1404,Z1404⟩,⟨Z2326,(R Z7087 u18 18),Z2326,Z2326⟩,Z3333⟩,⟨⟨Z378,Z5280,Z378,Z378⟩,⟨(R u32 Z1582 32),Z6416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7344 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3591⟩,⟨⟨Z680,Z5547,Z680,Z680⟩,⟨(R Z1866 u98 98),Z6740,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2832,(R Z7484 u77 77),Z2832,Z2832⟩,Z3857⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5788,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2112,Z6919,Z2112,Z2112⟩,⟨Z3108,Z7629,Z3108,Z3108⟩,Z4866⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5160,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1432 32),Z6244,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2362 48),(R Z7121 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3399⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5334,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1639 32),(R Z6528 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2615 113),Z7376,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3660⟩,⟨⟨(R Z771 u77 77),Z5586,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u118 Z1960 118),(R Z6786 u77 77),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2924 113),(R (R Z7518 u18 18) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩,⟨⟨Z1167,Z5859,Z1167,Z1167⟩,⟨Z2203,(R Z6957 u18 18),Z2203,Z2203⟩,⟨Z3153,(R (R Z7727 u58 58) u89 89),Z3153,Z3153⟩,Z4927⟩⟩,⟨⟨⟨Z267,Z5194,Z267,Z267⟩,⟨Z1489,(R Z6318 u77 77),Z1489,Z1489⟩,⟨(R u48 Z2406 48),Z7157,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3455⟩,⟨⟨(R u67 Z543 67),Z5395,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1656 96),Z6624,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7407 u18 18) u77 77),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3708⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5685,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2014,Z6816,Z2014,Z2014⟩,⟨(R Z2998 u114 114),(R (R Z7549 u18 18) u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4762⟩,⟨⟨(R u32 Z1218 32),Z5998,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2237,(R Z7006 u58 58),Z2237,Z2237⟩,⟨Z3223,Z7799,Z3223,Z3223⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5086,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1351,Z6086,Z1351,Z1351⟩,⟨(R u112 Z2281 112),(R (R Z7068 u18 18) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z323 u3 3),Z5252,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1557 96),(R Z6372 u18 18),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2465 48),(R Z7316 u18 18),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3525⟩,⟨⟨Z631,Z5526,Z631,Z631⟩,⟨Z1799,(R Z6720 u89 89),Z1799,Z1799⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7454 u77 77),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3825⟩,⟨⟨Z1027,Z5730,Z1027,Z1027⟩,⟨(R u112 Z2061 112),(R Z6882 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3049,Z7603,Z3049,Z3049⟩,Z4847⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5136,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1409 u89 89),Z6138,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2342,(R Z7093 u18 18),Z2342,Z2342⟩,Z3351⟩,⟨⟨Z405,Z5296,Z405,Z405⟩,⟨(R u96 Z1602 96),Z6434,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2487 112),(R (R Z7350 u58 58) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3617⟩,⟨⟨(R Z697 u10 10),Z5564,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6766,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2836,(R Z7488 u77 77),Z2836,Z2836⟩,Z3862⟩,⟨⟨Z1138,Z5816,Z1138,Z1138⟩,⟨(R (R Z2133 u73 73) u97 97),Z6930,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7697 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4887⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5168,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1451 96),Z6268,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2376 112),(R Z7127 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3430⟩,⟨⟨Z512,Z5356,Z512,Z512⟩,⟨(R u96 Z1644 96),Z6574,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2660 116),Z7382,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3666⟩,⟨⟨Z775,Z5651,Z775,Z775⟩,⟨Z1984,(R (R Z6795 u18 18) u89 89),Z1984,Z1984⟩,⟨(R u113 Z2936 113),(R Z7531 u18 18),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3881⟩,⟨⟨(R Z1195 u85 85),Z5871,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2214,Z6964,Z2214,Z2214⟩,⟨Z3158,(R Z7732 u89 89),Z3158,Z3158⟩,Z4957⟩⟩,⟨⟨⟨Z288,Z5202,Z288,Z288⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6334 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2410 48),(R Z7170 u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3464⟩,⟨⟨(R u67 Z547 67),Z5401,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u34 Z1725 34),(R Z6644 u58 58),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2718 113),(R (R Z7412 u77 77) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3715⟩,⟨⟨Z941,Z5691,Z941,Z941⟩,⟨Z2019,(R Z6832 u89 89),Z2019,Z2019⟩,⟨Z3009,(R Z7562 u18 18),Z3009,Z3009⟩,Z4768⟩,⟨⟨(R u96 Z1232 96),(R Z6020 u58 58),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2241,Z7015,Z2241,Z2241⟩,⟨Z3248,(R Z7812 u58 58),Z3248,Z3248⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5100,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1362,Z6094,Z1362,Z1362⟩,⟨Z2295,(R Z7074 u77 77),Z2295,Z2295⟩,Z3321⟩,⟨⟨Z353,Z5263,Z353,Z353⟩,⟨Z1572,(R (R Z6392 u18 18) u58 58),Z1572,Z1572⟩,⟨(R u112 Z2473 112),(R Z7321 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨Z637,Z5531,Z637,Z637⟩,⟨Z1818,(R Z6728 u58 58),Z1818,Z1818⟩,⟨Z2797,(R Z7461 u77 77),Z2797,Z2797⟩,Z3829⟩,⟨⟨(R u116 Z1031 116),Z5744,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2073 112),(R Z6890 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3075 u58 58),Z7610,(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4853⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5144,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1414 32),Z6156,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2346 u77 77),Z7099,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3375⟩,⟨⟨(R u1 Z423 1),Z5305,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1607 96),Z6444,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7363,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3641⟩,⟨⟨Z737,Z5574,Z737,Z737⟩,⟨(R (R Z1922 u69 69) u97 97),Z6775,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2840,(R Z7494 u18 18),Z2840,Z2840⟩,Z3869⟩,⟨⟨(R Z1142 u85 85),Z5837,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6937 u77 77),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7705 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4902⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5177,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1466,Z6288,Z1466,Z1466⟩,⟨(R u112 Z2386 112),Z7144,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3437⟩,⟨⟨Z522,Z5368,Z522,Z522⟩,⟨(R u96 Z1648 96),Z6594,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2664 116),(R Z7395 u58 58),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5661,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R Z6802 u18 18),Z1996,Z1996⟩,⟨Z2984,(R Z7537 u18 18),Z2984,Z2984⟩,Z3885⟩,⟨⟨Z1199,Z5956,Z1199,Z1199⟩,⟨Z2226,Z6970,Z2226,Z2226⟩,⟨(R Z3182 u54 54),Z7778,(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4998⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5211,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),(R Z6342 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R Z7294 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3500⟩,⟨⟨Z565,Z5407,Z565,Z565⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6696,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u118 Z2763 118),(R Z7419 u77 77),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3756⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5701,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2025,Z6848,Z2025,Z2025⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7566 u18 18),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4777⟩,⟨⟨(R u96 Z1247 96),Z6030,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2253 48),Z7021,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3255,Z7817,Z3255,Z3255⟩,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5071,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z6046 u18 18),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R Z7057 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7849 u58 58),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z308,Z5227,Z308,Z308⟩,⟨(R u32 Z1532 32),(R Z6350 u18 18),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2435 112),(R Z7305 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩,⟨⟨(R u74 Z593 74),Z5501,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1765,(R Z6708 u58 58),Z1765,Z1765⟩,⟨(R u118 Z2775 118),(R (R Z7436 u77 77) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3762⟩,⟨⟨(R Z1014 u52 52),Z5712,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2038 48),(R Z6860 u58 58),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3035,(R (R Z7585 u58 58) u89 89),Z3035,Z3035⟩,Z4802⟩⟩,⟨⟨⟨Z141,Z5113,Z141,Z141⟩,⟨Z1383,(R Z6114 u18 18),Z1383,Z1383⟩,⟨Z2314,(R Z7082 u18 18),Z2314,Z2314⟩,Z3327⟩,⟨⟨Z360,Z5271,Z360,Z360⟩,⟨(R u32 Z1579 32),(R Z6400 u18 18),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),(R Z7329 u58 58),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3572⟩,⟨⟨Z644,Z5539,Z644,Z644⟩,⟨(R u116 Z1854 116),Z6735,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2816,(R (R Z7471 u58 58) u77 77),Z2816,Z2816⟩,Z3854⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5772,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6898 u58 58),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u116 Z3092 116),Z7617,(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4861⟩⟩,⟨⟨⟨Z184,Z5153,Z184,Z184⟩,⟨(R u32 Z1426 32),(R Z6234 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2359 48),Z7106,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3394⟩,⟨⟨(R u74 Z501 74),Z5328,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1633 32),(R Z6520 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2612 113),Z7373,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩,⟨⟨Z747,Z5582,Z747,Z747⟩,⟨(R u118 Z1953 118),(R Z6780 u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7513 u18 18) u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z3874⟩,⟨⟨(R u21 Z1161 21),Z5852,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u74 Z2181 74),(R (R Z6948 u18 18) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3147,(R (R Z7715 u58 58) u89 89),Z3147,Z3147⟩,Z4916⟩⟩,⟨⟨⟨Z261,Z5188,Z261,Z261⟩,⟨(R u21 Z1484 21),(R (R Z6308 u77 77) u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2401,Z7154,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R Z534 u3 3),Z5390,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u96 Z1653 96),Z6616,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7402 u18 18) u77 77),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5680,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2007,Z6809,Z2007,Z2007⟩,⟨(R Z2994 u114 114),(R Z7544 u18 18),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4751⟩,⟨⟨(R u32 Z1209 32),Z5978,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2231,(R Z6990 u89 89),Z2231,Z2231⟩,⟨Z3207,(R Z7794 u58 58),Z3207,Z3207⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5080,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u74 Z1347 74),Z6070,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2275 112),(R Z7065 u58 58),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z320,Z5247,Z320,Z320⟩,⟨(R u96 Z1546 96),(R Z6366 u18 18),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2460 48),(R Z7311 u18 18),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3521⟩,⟨⟨Z622,Z5522,Z622,Z622⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6716 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7442 u77 77) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3821⟩,⟨⟨Z1018,Z5726,Z1018,Z1018⟩,⟨(R u48 Z2048 48),Z6868,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3046,Z7598,Z3046,Z3046⟩,Z4827⟩⟩,⟨⟨⟨Z159,Z5128,Z159,Z159⟩,⟨Z1406,(R Z6126 u89 89),Z1406,Z1406⟩,⟨Z2332,(R Z7088 u18 18),Z2332,Z2332⟩,Z3335⟩,⟨⟨Z379,Z5291,Z379,Z379⟩,⟨(R u96 Z1599 96),Z6418,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),(R Z7345 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩,⟨⟨(R Z693 u10 10),Z5549,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,⟨Z2833,(R Z7485 u77 77),Z2833,Z2833⟩,Z3859⟩,⟨⟨Z1133,Z5795,Z1133,Z1133⟩,⟨Z2115,(R Z6921 u89 89),Z2115,Z2115⟩,⟨Z3109,(R Z7630 u58 58),Z3109,Z3109⟩,Z4875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5164,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1440 96),(R Z6252 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2363 48),(R Z7124 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3424⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5338,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1640 32),(R Z6532 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2616 113),Z7379,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3661⟩,⟨⟨(R Z772 u77 77),Z5597,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1972 u98 98),(R (R Z6790 u58 58) u77 77),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2927 113),(R (R (R Z7519 u18 18) u58 58) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3878⟩,⟨⟨Z1184,Z5862,Z1184,Z1184⟩,⟨Z2204,(R Z6958 u18 18),Z2204,Z2204⟩,⟨Z3155,(R Z7728 u89 89),Z3155,Z3155⟩,Z4932⟩⟩,⟨⟨⟨Z270,Z5198,Z270,Z270⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6320 u77 77),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R Z7167 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3456⟩,⟨⟨Z544,Z5396,Z544,Z544⟩,⟨(R u96 Z1657 96),Z6628,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R Z7408 u18 18) u58 58) u77 77),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3710⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5686,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2015,Z6817,Z2015,Z2015⟩,⟨Z2999,(R Z7550 u18 18),Z2999,Z2999⟩,Z4763⟩,⟨⟨(R u32 Z1219 32),Z6002,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2238,Z7007,Z2238,Z2238⟩,⟨Z3234,(R Z7800 u58 58),Z3234,Z3234⟩,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5087,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u74 Z1353 74),Z6088,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2285 112),(R Z7069 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3317⟩,⟨⟨(R Z326 u3 3),Z5254,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1558 96),(R Z6386 u18 18),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2469 48),(R (R Z7317 u18 18) u58 58),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3528⟩,⟨⟨Z632,Z5527,Z632,Z632⟩,⟨(R u67 Z1800 67),Z6722,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2787,(R Z7457 u77 77),Z2787,Z2787⟩,Z3826⟩,⟨⟨(R u116 Z1028 116),Z5731,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2065 112),Z6885,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3050,Z7604,Z3050,Z3050⟩,Z4848⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5137,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1410 u89 89),Z6140,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2343 u77 77),(R Z7094 u18 18),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3352⟩,⟨⟨(R u1 Z417 1),Z5298,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1603 96),Z6436,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2511 113),(R Z7351 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R Z721 u77 77),Z5565,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1899,(R Z6768 u89 89),Z1899,Z1899⟩,⟨Z2837,(R (R Z7490 u18 18) u89 89),Z2837,Z2837⟩,Z3863⟩,⟨⟨(R u118 Z1139 118),Z5819,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6932 u18 18) u77 77),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7698 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4892⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5172,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1452 96),Z6280,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2377 112),Z7138,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3433⟩,⟨⟨Z513,Z5359,Z513,Z513⟩,⟨(R u96 Z1645 96),Z6586,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2661 116),(R Z7392 u58 58),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3668⟩,⟨⟨Z777,Z5655,Z777,Z777⟩,⟨Z1989,(R Z6797 u18 18),Z1989,Z1989⟩,⟨(R Z2942 u89 89),(R Z7532 u18 18),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3882⟩,⟨⟨(R Z1196 u85 85),Z5872,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2215,Z6967,Z2215,Z2215⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7773 u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩,Z4968⟩⟩,⟨⟨⟨Z289,Z5203,Z289,Z289⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6336 u77 77),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R Z7171 u58 58),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3465⟩,⟨⟨Z548,Z5402,Z548,Z548⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6648,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u113 Z2719 113),(R Z7414 u77 77),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5692,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2020,(R (R Z6836 u58 58) u89 89),Z2020,Z2020⟩,⟨Z3018,(R Z7563 u18 18),Z3018,Z3018⟩,Z4769⟩,⟨⟨(R u96 Z1236 96),Z6022,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),Z7018,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3250,Z7814,Z3250,Z3250⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5107,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1374,Z6098,Z1374,Z1374⟩,⟨Z2305,(R Z7078 u77 77),Z2305,Z2305⟩,Z3323⟩,⟨⟨Z354,Z5264,Z354,Z354⟩,⟨(R u32 Z1575 32),(R Z6393 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),Z7323,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨Z638,Z5534,Z638,Z638⟩,⟨(R u34 Z1822 34),Z6730,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2807,(R Z7464 u77 77),Z2807,Z2807⟩,Z3830⟩,⟨⟨Z1036,Z5745,Z1036,Z1036⟩,⟨(R u112 Z2076 112),Z6892,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3077 u52 52),Z7611,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4854⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5145,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1418 32),(R Z6158 u58 58),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2347 u77 77),Z7100,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3378⟩,⟨⟨(R u1 Z424 1),Z5306,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1608 96),Z6448,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7366,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3642⟩,⟨⟨Z738,Z5575,Z738,Z738⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6776 u58 58),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z7497 u18 18),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z3870⟩,⟨⟨Z1148,Z5839,Z1148,Z1148⟩,⟨Z2165,(R Z6942 u77 77),Z2165,Z2165⟩,⟨Z3132,(R Z7708 u89 89),Z3132,Z3132⟩,Z4903⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5183,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1476,(R (R Z6294 u18 18) u77 77),Z1476,Z1476⟩,⟨(R u112 Z2387 112),Z7148,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3439⟩,⟨⟨Z524,Z5374,Z524,Z524⟩,⟨(R u96 Z1649 96),Z6596,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2671 116),(R Z7396 u58 58),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5662,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2001,(R (R Z6803 u18 18) u58 58),Z2001,Z2001⟩,⟨Z2985,(R Z7538 u18 18),Z2985,Z2985⟩,Z3886⟩,⟨⟨(R Z1200 u85 85),Z5958,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2227,(R Z6983 u89 89),Z2227,Z2227⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7779 u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩,Z5001⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5213,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1522 32),(R Z6344 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3501⟩,⟨⟨(R Z586 u10 10),Z5413,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u34 Z1730 34),Z6700,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u118 Z2764 118),(R (R Z7420 u58 58) u77 77),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3758⟩,⟨⟨(R u67 Z968 67),Z5703,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z2027,Z6849,Z2027,Z2027⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7579 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4779⟩,⟨⟨Z1255,Z6032,Z1255,Z1255⟩,⟨(R u48 Z2254 48),(R Z7035 u58 58),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R Z7827 u58 58),Z3260,Z3260⟩,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5072,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1307,Z6050,Z1307,Z1307⟩,⟨(R u112 Z2269 112),Z7059,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7851,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z309,Z5231,Z309,Z309⟩,⟨(R u32 Z1533 32),(R Z6352 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),(R Z7306 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3512⟩,⟨⟨Z616,Z5505,Z616,Z616⟩,⟨Z1770,Z6712,Z1770,Z1770⟩,⟨(R u118 Z2776 118),(R (R Z7437 u77 77) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3763⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5720,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u48 Z2044 48),Z6861,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3037,(R Z7586 u89 89),Z3037,Z3037⟩,Z4818⟩⟩,⟨⟨⟨Z152,Z5114,Z152,Z152⟩,⟨Z1385,(R Z6116 u18 18),Z1385,Z1385⟩,⟨Z2315,(R (R Z7084 u18 18) u89 89),Z2315,Z2315⟩,Z3328⟩,⟨⟨Z372,Z5273,Z372,Z372⟩,⟨(R u32 Z1580 32),(R Z6408 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2480 112),Z7330,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3575⟩,⟨⟨Z671,Z5540,Z671,Z671⟩,⟨(R u116 Z1863 116),(R Z6737 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2828,(R Z7473 u77 77),Z2828,Z2828⟩,Z3855⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5784,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6899,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3101,(R Z7627 u58 58),Z3101,Z3101⟩,Z4863⟩⟩,⟨⟨⟨Z185,Z5155,Z185,Z185⟩,⟨(R u32 Z1430 32),(R Z6236 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2360 48),(R Z7119 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3395⟩,⟨⟨(R u74 Z504 74),Z5330,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1636 32),(R (R Z6522 u58 58) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2613 113),(R Z7374 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3651⟩,⟨⟨Z748,Z5583,Z748,Z748⟩,⟨Z1954,(R (R Z6782 u77 77) u89 89),Z1954,Z1954⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7514 u18 18) u89 89),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z3875⟩,⟨⟨(R u21 Z1162 21),Z5853,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2183 u98 98),(R Z6950 u18 18),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3150,(R Z7716 u89 89),Z3150,Z3150⟩,Z4917⟩⟩,⟨⟨⟨Z262,Z5189,Z262,Z262⟩,⟨Z1485,(R Z6314 u77 77),Z1485,Z1485⟩,⟨(R u48 Z2404 48),(R Z7155 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3451⟩,⟨⟨(R Z536 u3 3),Z5391,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u96 Z1654 96),(R Z6618 u58 58),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7403 u18 18) u77 77),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3706⟩,⟨⟨Z920,Z5681,Z920,Z920⟩,⟨Z2009,Z6810,Z2009,Z2009⟩,⟨(R Z2996 u114 114),(R Z7545 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4757⟩,⟨⟨(R u32 Z1210 32),Z5980,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2235,(R Z6991 u89 89),Z2235,Z2235⟩,⟨Z3211,(R Z7795 u58 58),Z3211,Z3211⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5081,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1348,Z6074,Z1348,Z1348⟩,⟨(R u112 Z2279 112),Z7066,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z321 u3 3),Z5248,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1547 96),(R Z6368 u18 18),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2461 48),(R Z7312 u18 18),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3522⟩,⟨⟨Z628,Z5524,Z628,Z628⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6717 u18 18),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7443 u77 77) u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3823⟩,⟨⟨(R u116 Z1019 116),Z5727,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2050 48),Z6879,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3047,Z7601,Z3047,Z3047⟩,Z4839⟩⟩,⟨⟨⟨Z160,Z5131,Z160,Z160⟩,⟨(R Z1407 u89 89),(R Z6128 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2335,(R Z7091 u18 18),Z2335,Z2335⟩,Z3337⟩,⟨⟨Z403,Z5292,Z403,Z403⟩,⟨(R u96 Z1600 96),Z6420,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),(R Z7346 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩,⟨⟨(R Z694 u10 10),Z5550,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6745 u58 58),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2834,(R (R Z7486 u58 58) u77 77),Z2834,Z2834⟩,Z3860⟩,⟨⟨(R u118 Z1134 118),Z5810,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2121,Z6923,Z2121,Z2121⟩,⟨Z3115,(R Z7631 u58 58),Z3115,Z3115⟩,Z4881⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5165,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1446 96),Z6262,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2364 48),(R (R Z7125 u58 58) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3427⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5339,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1642 32),Z6570,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2617 113),(R Z7380 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3663⟩,⟨⟨(R Z773 u77 77),Z5603,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1977,(R Z6792 u77 77),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R (R Z7520 u18 18) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩,⟨⟨Z1193,Z5865,Z1193,Z1193⟩,⟨Z2205,(R Z6960 u89 89),Z2205,Z2205⟩,⟨Z3156,(R (R Z7730 u58 58) u89 89),Z3156,Z3156⟩,Z4948⟩⟩,⟨⟨⟨Z272,Z5200,Z272,Z272⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6322 u77 77),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2408 48),Z7168,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3460⟩,⟨⟨Z545,Z5397,Z545,Z545⟩,⟨(R u96 Z1658 96),Z6640,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7409 u18 18) u77 77),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3712⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5687,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2017,(R Z6830 u89 89),Z2017,Z2017⟩,⟨Z3005,(R Z7551 u18 18),Z3005,Z3005⟩,Z4764⟩,⟨⟨(R u32 Z1221 32),Z6014,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2239,Z7009,Z2239,Z2239⟩,⟨Z3235,Z7801,Z3235,Z3235⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5091,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1355 u89 89),(R Z6090 u58 58),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3319⟩,⟨⟨(R u67 Z333 67),Z5259,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1559 96),(R Z6388 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),(R Z7318 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3555⟩,⟨⟨Z633,Z5529,Z633,Z633⟩,⟨(R u67 Z1809 67),Z6723,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2795,(R (R Z7458 u58 58) u77 77),Z2795,Z2795⟩,Z3827⟩,⟨⟨Z1029,Z5733,Z1029,Z1029⟩,⟨(R u112 Z2067 112),(R Z6886 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3051,Z7608,Z3051,Z3051⟩,Z4850⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5139,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1411,Z6142,Z1411,Z1411⟩,⟨(R Z2344 u77 77),(R Z7096 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3359⟩,⟨⟨(R u1 Z420 1),Z5303,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1604 96),(R Z6438 u58 58),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2512 113),(R Z7352 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨Z724,Z5570,Z724,Z724⟩,⟨Z1905,Z6770,Z1905,Z1905⟩,⟨Z2838,(R Z7492 u18 18),Z2838,Z2838⟩,Z3866⟩,⟨⟨(R u118 Z1140 118),Z5833,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6933 u77 77),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3128 u57 57),(R Z7701 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4899⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5173,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1456 96),(R Z6282 u58 58),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2378 112),(R Z7142 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3434⟩,⟨⟨Z518,Z5361,Z518,Z518⟩,⟨(R u96 Z1646 96),Z6588,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2662 116),Z7393,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5658,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R Z6798 u18 18),Z1990,Z1990⟩,⟨Z2973,(R Z7535 u18 18),Z2973,Z2973⟩,Z3883⟩,⟨⟨(R Z1197 u85 85),(R Z5895 u77 77),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2217,(R Z6968 u58 58),Z2217,Z2217⟩,⟨(R (R Z3180 u54 54) u58 58),Z7774,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩,Z4971⟩⟩,⟨⟨⟨Z293,Z5204,Z293,Z293⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z6338 u58 58) u77 77),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2428 112),Z7172,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3467⟩,⟨⟨(R u67 Z558 67),Z5404,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u34 Z1727 34),Z6652,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2724 113),(R Z7415 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3724⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5694,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2022,(R Z6837 u89 89),Z2022,Z2022⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7564 u18 18) u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4773⟩,⟨⟨(R u96 Z1238 96),Z6024,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2247 48),(R Z7019 u58 58),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3252,(R Z7815 u58 58),Z3252,Z3252⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5108,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1375,Z6100,Z1375,Z1375⟩,⟨Z2311,(R (R Z7079 u58 58) u77 77),Z2311,Z2311⟩,Z3324⟩,⟨⟨Z356,Z5265,Z356,Z356⟩,⟨(R u32 Z1576 32),(R Z6394 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2475 112),Z7324,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨Z639,Z5536,Z639,Z639⟩,⟨(R Z1843 u52 52),Z6732,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7465 u58 58) u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3831⟩,⟨⟨(R u21 Z1056 21),Z5746,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,⟨(R (R Z3078 u52 52) u58 58),Z7614,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,Z4855⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5146,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1419 32),(R Z6160 u58 58),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),Z7103,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨(R u1 Z426 1),Z5308,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1628 32),(R Z6498 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7367 u58 58),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3644⟩,⟨⟨Z739,Z5576,Z739,Z739⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨(R Z2865 u52 52),(R (R Z7498 u18 18) u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3871⟩,⟨⟨(R u21 Z1149 21),Z5841,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2168,(R (R Z6943 u58 58) u77 77),Z2168,Z2168⟩,⟨Z3139,(R (R Z7709 u58 58) u89 89),Z3139,Z3139⟩,Z4904⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5184,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1477 21),(R Z6298 u77 77),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2388 112),(R Z7149 u58 58),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3443⟩,⟨⟨Z525,Z5376,Z525,Z525⟩,⟨(R u96 Z1650 96),Z6600,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2672 116),Z7397,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2002,(R Z6804 u18 18),Z2002,Z2002⟩,⟨Z2988,(R Z7539 u18 18),Z2988,Z2988⟩,Z4740⟩,⟨⟨Z1201,Z5960,Z1201,Z1201⟩,⟨Z2228,(R Z6984 u89 89),Z2228,Z2228⟩,⟨(R u118 Z3189 118),Z7780,(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z5003⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5217,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6346 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R Z7299 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3503⟩,⟨⟨(R Z588 u10 10),Z5414,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6702 u58 58),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u118 Z2769 118),(R Z7421 u77 77),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3759⟩,⟨⟨(R u67 Z979 67),Z5704,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2028,(R Z6853 u58 58),Z2028,Z2028⟩,⟨Z3026,(R Z7580 u89 89),Z3026,Z3026⟩,Z4789⟩,⟨⟨(R Z1275 u17 17),Z6038,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2255 48),(R Z7053 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3261,(R Z7830 u58 58),Z3261,Z3261⟩,Z5068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23882 ok23882)
