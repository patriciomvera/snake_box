import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s25127 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7895963151853741735960) (lf 2113540) (lf 2113540)) (node (lf 1062946280693858444) (lf 9372062994310682837068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531274456747122708) (lf 7748326140072920563720) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1144052860663447738) (lf 1071972167954841682) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1216014783430770703) (lf 8043735265026314502172) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104465954168998) (lf 891801246301208588) (lf 104465954168998) (lf 104465954168998)) (node (lf 9224371956933029675162) (lf 8781713105571002810380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 84628054252200188107210772) (lf 9372080983420424912926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 141297311465494) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 909808496508747796) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 1319069) (lf 9371864819434403758126) (lf 1319069) (lf 1319069)) (node (lf 119860593524939) (lf 141300532691014) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773485231) (lf 945847186716246054) (lf 140203773485231) (lf 140203773485231)) (lf 3539327))) (node (node (node (lf 1630359) (lf 9371909843336049639448) (lf 1630359) (lf 1630359)) (node (lf 131404458746023) (lf 9372026973210245202010) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426781003799) (lf 8707809033486695284744) (lf 65426781003799) (lf 65426781003799)) (lf 69827243729007)) (node (node (lf 44533509398537) (lf 7895981169550786134046) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 1157515273717448718) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 675618017350172686) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 1270064576834289691) (lf 9298059825442386935848) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105533) (lf 909817295487451172) (lf 2105533) (lf 2105533)) (node (lf 132506789159081) (lf 82471291338774) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 30239724216359) (lf 9371864822732938641460) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 115459526410322) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 1126010965704917042) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6346391609265000529936))) (node (node (node (lf 11342651529) (lf 9150296715071022415900) (lf 11342651529) (lf 11342651529)) (node (lf 11879702697) (lf 1157506477221642248) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 7748299120674179547148) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 10182836931263069331460) (lf 7896026205547059920926) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 137451571470490) (lf 141296774594574) (lf 137451571470490) (lf 137451571470490)) (node (lf 14967038111) (lf 7748524301755060109326) (lf 14967038111) (lf 14967038111)) (lf 3457321)) (node (node (lf 85837127663781805736280076) (lf 9371765739143089799212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167279687) (lf 1157554857747251238) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727060930605) (lf 8560235090792355086362) (lf 68727060930605) (lf 68727060930605)) (lf 3309935)) (node (node (lf 57727112241189) (lf 9150548930943806783542) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 1157562559026380908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16913465556) (lf 7748542346939895201862) (lf 16913465556) (lf 16913465556)) (lf 7600842263873569800208))) (node (node (node (lf 9887797121270329483268) (lf 8043600157037493141532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416622757) (lf 1071945231127920648) (lf 12416622757) (lf 12416622757)) (node (lf 67626072694811) (lf 1044912086343630860) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 47832447049751) (lf 7600977379558972555294) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 747686058896179222) (lf 16980091053) (lf 16980091053)) (node (lf 1826977) (lf 1125977980356444174) (lf 1826977) (lf 1826977)) (lf 3424565)) (node (node (lf 52228882882575) (lf 6863008546213539004462) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012103) (lf 141303082745906) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399170220) (lf 1071946878650040356) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539321)) (node (node (lf 8560118009301034107016) (lf 9372026955618059157562) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448521) (lf 7748272096877392019464) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 945866980341727306) (lf 2039929) (lf 2039929)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1409392645) (lf 7600842268271616311320) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 909801896485994504) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 9224444023316650246252) (lf 2072701) (lf 2072701))) (node (node (lf 11745353871) (lf 9298140883638609985564) (lf 11745353871) (lf 11745353871)) (node (lf 3825655833) (lf 1157552656979132428) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 5534689832924518449166) (lf 8389369947) (lf 8389369947)) (lf 3277077)) (node (node (lf 119309428007061) (lf 7895990182247599030312) (lf 119309428007061) (lf 119309428007061)) (node (lf 499761) (lf 88521021210650) (lf 499761) (lf 499761)) (node (lf 66528037642281) (lf 945837293527777300) (lf 66528037642281) (lf 66528037642281)) (lf 3293515)) (node (node (lf 29140078370853) (lf 9298086850338686091310) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1157540566511796298) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 909835981346619442) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6420151563962208682000))) (node (node (node (lf 13745036271621) (lf 6346391615862070296604) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071953480082833550) (lf 88520082333708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441748167) (lf 8781695088973470040072) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186097745982)) (node (node (lf 82209907429036952849055752) (lf 6862972508620426952734) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450035) (lf 141296774037518) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523604059) (lf 7748371179367729233934) (lf 8523604059) (lf 8523604059)) (lf 3178789)) (node (node (lf 119857371906203) (lf 8855364989270316662824) (lf 119857371906203) (lf 119857371906203)) (node (lf 1450145) (lf 1157554857613033508) (lf 1450145) (lf 1450145)) (node (lf 1080992019110232232) (lf 8560235088593331830806) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473761)) (node (node (lf 100617059377319) (lf 9371783759039157452854) (lf 100617059377319) (lf 100617059377319)) (node (lf 61029271330887) (lf 1157562557281550418) (lf 61029271330887) (lf 61029271330887)) (node (lf 9445818464106941382832) (lf 115456640434226) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7379409277394614468624))) (node (node (node (lf 110511187435657) (lf 8043537106642709839900) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 1157515273314795528) (lf 11879653521) (lf 11879653521)) (node (lf 14564384969) (lf 7748308127873434304524) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 117108525703317) (lf 9371765731446508404766) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124061) (lf 747686058761961492) (lf 4094124061) (lf 4094124061)) (node (lf 778329) (lf 891790799464349710) (lf 778329) (lf 778329)) (lf 3260715)) (node (node (lf 8117288054694580748428) (lf 9371846803936382615596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893181639) (lf 141298385207334) (lf 13893181639) (lf 13893181639)) (node (lf 1639378441399271468) (lf 9224434971037418749978) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3441009)) (node (node (lf 89464347826477860678565896) (lf 9372026953419035902006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8781650092566125265038) (lf 137449758998646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16913170612) (lf 909835984299442246) (lf 16913170612) (lf 16913170612)) (lf 9371765723749927010320))) (node (node (node (lf 112711552966797) (lf 7822257242551085383708) (lf 112711552966797) (lf 112711552966797)) (node (lf 846777897163456660) (lf 1125988426656464904) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510733439179) (lf 7748524300655548481548) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 10671562903) (lf 7896134291938117009438) (lf 10671562903) (lf 10671562903)) (node (lf 4228341807) (lf 891801246972297238) (lf 4228341807) (lf 4228341807)) (node (lf 2105561) (lf 738671706104954900) (lf 2105561) (lf 2105561)) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 9371765740242601426990) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638143177) (lf 17247944754) (lf 15638143177) (lf 15638143177)) (node (lf 62129856700463) (lf 891802894092255268) (lf 62129856700463) (lf 62129856700463)) (lf 3391869)) (node (node (lf 1417261) (lf 9150512912042392404040) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 666607514997129224) (lf 14027432081) (lf 14027432081)) (node (lf 1153058409375531192) (lf 8781713139655863271498) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 8043483061248158040088)))) (node (node (node (node (lf 1171593) (lf 8855256894083166552088) (lf 1171593) (lf 1171593)) (node (lf 3154436111) (lf 9372026966613175435342) (lf 3154436111) (lf 3154436111)) (node (lf 1810645) (lf 1071931485487251464) (lf 1810645) (lf 1810645)) (lf 14020102025499227553852)) (node (node (lf 1187857) (lf 6346436652957855711262) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 88520082243596) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 7453151216593801478158) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 1269787) (lf 7379517376979811090472) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 1157552657918656538) (lf 1564861) (lf 1564861)) (node (lf 1621357445551554600) (lf 738672805616582678) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490125)) (node (node (lf 1315075283132653572) (lf 9371909855430677545006) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14832738507) (lf 1157555959674814538) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762097385646) (lf 1071965570347876402) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7895891089861657165840))) (node (node (node (lf 40133852274697) (lf 6862900449926877265948) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 141302814277665) (lf 3288719377) (lf 3288719377)) (node (lf 972895731106496662) (lf 639588116256112652) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445881521099197104318)) (node (node (lf 7674638256168252850312) (lf 8043564129339985739806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254873627) (lf 1157536164438687758) (lf 8254873627) (lf 8254873627)) (node (lf 8523604047) (lf 909805195020877838) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 1286173) (lf 9372026945722454507560) (lf 1286173) (lf 1286173)) (node (lf 14295867593) (lf 141298384650278) (lf 14295867593) (lf 14295867593)) (node (lf 16846266603) (lf 1071939182606008342) (lf 16846266603) (lf 16846266603)) (lf 3211625)) (node (node (lf 127005875314855) (lf 9371846809433940754486) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 127554154315880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974899) (lf 127551268519986) (lf 974899) (lf 974899)) (lf 8043492064049366286352))) (node (node (node (lf 1155085) (lf 9297933718055750565916) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 141296371384328) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 6125057699778824273932) (lf 16711885001) (lf 16711885001)) (lf 3285391)) (node (node (lf 116558702772373) (lf 7822257243650597011486) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094009373) (lf 891801246838079508) (lf 4094009373) (lf 4094009373)) (node (lf 1056857) (lf 8707809036785230168078) (lf 1056857) (lf 1056857)) (lf 3391789)) (node (node (lf 1302559) (lf 8855364991469339918380) (lf 1302559) (lf 1302559)) (node (lf 1035945575865450695) (lf 141300532297778) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104396091597) (lf 8707610890496253411364) (lf 139104396091597) (lf 139104396091597)) (lf 3539313)) (node (node (lf 128104447402149) (lf 8043699252721969889338) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465169) (lf 7748263089678137262088) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 945864781318471750) (lf 8121147447) (lf 8121147447)) (lf 9150485859658302554128))) (node (node (node (lf 112161730035853) (lf 9297996768450533867548) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638307680295) (lf 1157506477490077708) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003676356811) (lf 909804098462236684) (lf 138003676356811) (lf 138003676356811)) (lf 3244301)) (node (node (lf 14429659287) (lf 8855401012569777553438) (lf 14429659287) (lf 14429659287)) (node (lf 8523341879) (lf 945838393777602582) (lf 8523341879) (lf 8523341879)) (node (lf 9445732885817342951584) (lf 945837291111596052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 8855274920576303972398) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 1157536168196784198) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 8781596025174830497828) (lf 132507192090799) (lf 132507192090799)) (lf 3506557)) (node (node (lf 7315234829) (lf 9298239987019668127816) (lf 7315234829) (lf 7315234829)) (node (lf 6107603027) (lf 8559955857719852957704) (lf 6107603027) (lf 6107603027)) (node (lf 69827377979451) (lf 1126010965705277514) (lf 69827377979451) (lf 69827377979451)) (lf 7379409281792660979736)))) (node (node (node (node (lf 1237135) (lf 7896125281440327368728) (lf 1237135) (lf 1237135)) (node (lf 61026049777679) (lf 9150666042126304673878) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587207) (lf 891787500929466376) (lf 48934106587207) (lf 48934106587207)) (lf 16980599021)) (node (node (lf 26939175854089) (lf 8043537107742221467678) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622761) (lf 1157506477624295438) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 6051207674188580175886) (lf 14832853197) (lf 14832853197)) (lf 3490073)) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 1157562553523453978) (lf 2105535) (lf 2105535)) (node (lf 136904835915977) (lf 909809593067388950) (lf 136904835915977) (lf 136904835915977)) (lf 3424597)) (node (node (lf 11544101029) (lf 9372062977818008420398) (lf 11544101029) (lf 11544101029)) (node (lf 15906513101) (lf 1157552661676752978) (lf 15906513101) (lf 15906513101)) (node (lf 62129722695761) (lf 1044946171204288562) (lf 62129722695761) (lf 62129722695761)) (lf 6862891436130552741904))) (node (node (node (lf 9740205152083657170948) (lf 7822131141761518780444) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288670225) (lf 1157502079175065608) (lf 3288670225) (lf 3288670225)) (node (lf 8120901719) (lf 8707502790911056789516) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 29139004497941) (lf 8043591150937750011934) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222637210) (lf 1157552657113350158) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070927) (lf 1071934784022134798) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 33537051025421) (lf 8855220876281263800364) (lf 33537051025421) (lf 33537051025421)) (node (lf 1736908) (lf 1157540564095877158) (lf 1736908) (lf 1736908)) (node (lf 16846250187) (lf 9224110711864247484442) (lf 16846250187) (lf 16846250187)) (lf 3342701)) (node (node (lf 1384489) (lf 9150512902146787754038) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1157555961956515948) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582613) (lf 1126029657402867762) (lf 16980582613) (lf 16980582613)) (lf 7600833256674315042832))) (node (node (node (lf 42333143965709) (lf 6862999529118679597084) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 1157540562082611208) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 9224110704167666089996) (lf 51133398212635) (lf 51133398212635)) (lf 3350935)) (node (node (lf 1237015) (lf 9297996769550045495326) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1157554856539291668) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 8781695092272004923406) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 34636696870927) (lf 9298122878036193493036) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259986953) (lf 141301337702450) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416012) (lf 891802890870865956) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424633)) (node (node (lf 8560118009301034123428) (lf 8855419042361449857082) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965257) (lf 5460875831733246869512) (lf 7583965257) (lf 7583965257)) (node (lf 8523800663) (lf 1071965570885075014) (lf 8523800663) (lf 8523800663)) (lf 9372026932528314974224))) (node (node (node (lf 43432789811215) (lf 7600977378459460927516) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 738678858970333196) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855771) (lf 945832895481266188) (lf 138003407855771) (lf 138003407855771)) (lf 3293455)) (node (node (lf 13745439023113) (lf 9298140884738121613342) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 1157554856673509398) (lf 12819325103) (lf 12819325103)) (node (lf 15638257863) (lf 81371779710996) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 270365) (lf 7600959373956556062766) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 1157554859894734918) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 9224434976534976888868) (lf 140203907735759) (lf 140203907735759)) (lf 3408255)) (node (node (lf 103915460010125) (lf 9372081006510169096264) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631469267) (lf 7748308125674411048968) (lf 14631469267) (lf 14631469267)) (node (lf 140204713140459) (lf 9224416987425234813010) (lf 140204713140459) (lf 140204713140459)) (lf 8855148807692109463576))))) (node (node (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 9372081008709192351820) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14564368595) (lf 6125057697579801018376) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663316666) (lf 9224444009022999085138) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11745239183) (lf 8043744272225569259548) (lf 11745239183) (lf 11745239183)) (node (lf 104465954168982) (lf 909815644810723340) (lf 104465954168982) (lf 104465954168982)) (node (lf 9224371956933029609626) (lf 1062926485793112076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 6420241649148895789096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 1125988427595989014) (lf 516153) (lf 516153)) (node (lf 1071984270166769830) (lf 8560235087493820203028) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3162443)) (node (node (lf 1319065) (lf 7896134300734210031662) (lf 1319065) (lf 1319065)) (node (lf 128656686547147) (lf 1126008769299300422) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203773452495) (lf 91267384360998) (lf 140203773452495) (lf 140203773452495)) (lf 5756068777307456864272))) (node (node (node (lf 1630375) (lf 9372026936926361485336) (lf 1630375) (lf 1630375)) (node (lf 131403384938639) (lf 9372063014101892137072) (lf 131403384938639) (lf 131403384938639)) (node (lf 65427317907479) (lf 8781596009781667708936) (lf 65427317907479) (lf 65427317907479)) (lf 69826975227999)) (node (node (lf 82208726765350394861289480) (lf 8043555122140730982430) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33539064487963) (lf 747686058359308302) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353181) (lf 9224047654872394416142) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 102815008792731) (lf 9371846801737359360040) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 945846092506480676) (lf 1515697) (lf 1515697)) (node (lf 136904835670185) (lf 7748542320551616135190) (lf 136904835670185) (lf 136904835670185)) (lf 3375457)) (node (node (lf 161631296618535) (lf 9372026952319524274228) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028197556295) (lf 141301337997394) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 1044950569250865202) (lf 132507192107241) (lf 132507192107241)) (lf 6420178585559972954128))) (node (node (node (lf 13490135177) (lf 9297870667660967264284) (lf 13490135177) (lf 13490135177)) (node (lf 11879686313) (lf 725162012505718792) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 666609718583787532) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 10182981046451145187332) (lf 8043600158137004769310) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 137451705688218) (lf 1125988427059118094) (lf 137451705688218) (lf 137451705688218)) (node (lf 17114587343) (lf 8560181040999756775438) (lf 17114587343) (lf 17114587343)) (lf 3162411)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 1071947981584711718) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129722466349) (lf 8707809043382299934746) (lf 62129722466349) (lf 62129722466349)) (lf 3342703)) (node (node (lf 57727112241161) (lf 9298122883533751631926) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 130852689199214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16913465524) (lf 8560199086184591867974) (lf 16913465524) (lf 16913465524)) (lf 8855220860888101011472))) (node (node (node (lf 9887797121271134789636) (lf 9371765730346996776988) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416622741) (lf 1157555955245629448) (lf 12416622741) (lf 12416622741)) (node (lf 67626072629275) (lf 1062926485121548300) (lf 67626072629275) (lf 67626072629275)) (lf 3522821)) (node (node (lf 1252047977422454807) (lf 7896125284738862252062) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091037) (lf 1157516373765963798) (lf 16980091037) (lf 16980091037)) (node (lf 1810641) (lf 8559964871516177481748) (lf 1810641) (lf 1810641)) (lf 3359031)) (node (node (lf 86440483642843358226989070) (lf 7600878309163263246382) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13490512009) (lf 130852689133618) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 90167872733220) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 19998818348) (lf 9150503904843137646664) (lf 19998818348) (lf 19998818348)) (node (lf 16174948559) (lf 8781289765007005958152) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259286072) (lf 9224317903835385970762) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 6862891440528599253016)))) (node (node (node (node (lf 2483134469) (lf 7895990173451506008088) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 9371909873022863589454) (lf 3288719399) (lf 3288719399)) (node (lf 14295916693) (lf 945830694041829384) (lf 14295916693) (lf 14295916693)) (lf 68727732019261)) (node (node (lf 13892837519) (lf 9371927859933582409756) (lf 13892837519) (lf 13892837519)) (node (lf 8120639543) (lf 1157554856002420748) (lf 8120639543) (lf 8120639543)) (node (lf 6241869853) (lf 6051198666989325418510) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 8855220874082240544808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 466993) (lf 141297579343898) (lf 466993) (lf 466993)) (node (lf 62129453998121) (lf 9224317874148572020756) (lf 62129453998121) (lf 62129453998121)) (lf 3342667)) (node (node (lf 24741763391493) (lf 9371873826633658515502) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928551710733) (lf 1044946175029739594) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372026984762366017710) (lf 945864778902454322) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 6715299469142098378768))) (node (node (node (lf 40133315338245) (lf 6420178592157042720796) (lf 40133315338245) (lf 40133315338245)) (node (lf 1071961176731410574) (lf 88520216551438) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999917878962176198) (lf 1071931486024613896) (lf 999917878962176198) (lf 999917878962176198)) (lf 140204578824415)) (node (node (lf 97316511015053) (lf 7379481342685233922078) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341787) (lf 891801246435426318) (lf 4228341787) (lf 4228341787)) (node (lf 6376087583) (lf 8707601871202370748430) (lf 6376087583) (lf 6376087583)) (lf 3195173)) (node (node (lf 981886983952629915) (lf 9150512894450206359592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 1157555957124677668) (lf 2105521) (lf 2105521)) (node (lf 1117020816129196200) (lf 8781596017478249103382) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490145)) (node (node (lf 11745435815) (lf 7896107283534492270646) (lf 11745435815) (lf 11745435815)) (node (lf 61028197523471) (lf 1157554862176436328) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818463007429755056) (lf 1126015363751493682) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 7526983229984559317008))) (node (node (node (lf 110512261177481) (lf 6862963500321660567580) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 747686057956655112) (lf 16174686377) (lf 16174686377)) (node (lf 14564368585) (lf 8781325796003048243212) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 117110136316053) (lf 7379535385880762466334) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107771) (lf 1157516373631746068) (lf 8389107771) (lf 8389107771)) (node (lf 778321) (lf 7748542316153569624078) (lf 778321) (lf 778321)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 7600977387255553949740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023060679) (lf 1125991177113255974) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873101) (lf 747687701452734500) (lf 132507057873101) (lf 132507057873101)) (lf 3457393)) (node (node (lf 97318121824421) (lf 9372062982216054931510) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092016033906830) (lf 141304022384758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555109834932) (lf 8560235114981610897478) (lf 138555109834932) (lf 138555109834932)) (lf 8043618164838932889616))) (node (node (node (lf 94568470151309) (lf 8043618171436002656284) (lf 94568470151309) (lf 94568470151309)) (node (lf 1499191) (lf 725157614727577612) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 8560181039900245147660) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 100615985504407) (lf 8043708244528061857822) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 1157533965952270358) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 9224110708565712601108) (lf 1777825) (lf 1777825)) (lf 3375425)) (node (node (lf 87421577519247) (lf 7527109347266800336942) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270217) (lf 137449758998578) (lf 14564270217) (lf 14564270217)) (node (lf 69826438094895) (lf 909817292601770020) (lf 69826438094895) (lf 69826438094895)) (lf 3416479)) (node (node (lf 4094009381) (lf 8855401035659521736776) (lf 4094009381) (lf 4094009381)) (node (lf 16174948553) (lf 7305577260705321746440) (lf 16174948553) (lf 16174948553)) (node (lf 2056315) (lf 9224434997425697816650) (lf 2056315) (lf 2056315)) (lf 6198817661073102192664)))) (node (node (node (node (lf 1237129) (lf 9150404799263056248856) (lf 1237129) (lf 1237129)) (node (lf 7449468967) (lf 9372062995410194464846) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 74774709944328) (lf 14832803989) (lf 14832803989)) (lf 14020102025499227422780)) (node (node (lf 9346855575561) (lf 6715371534432717832222) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 1125988426924900364) (lf 8120639529) (lf 8120639529)) (node (lf 6241755165) (lf 7748299121773691174926) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 32437673631771) (lf 7896026211044618059816) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 1071945232335880218) (lf 1564857) (lf 1564857)) (node (lf 1621361843598065704) (lf 8707601875600417259542) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359055)) (node (node (lf 1315079681179164676) (lf 9150666020136072118318) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 15906480331) (lf 111061479899210) (lf 15906480331) (lf 15906480331)) (node (lf 9372022478413690945710) (lf 108859570569266) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 8043465042451602014224))) (node (node (node (lf 40134926016521) (lf 7379409283991684235292) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 141303082745889) (lf 7583703087) (lf 7583703087)) (node (lf 999917878962077846) (lf 7305550241306580729868) (lf 999917878962077846) (lf 999917878962077846)) (lf 1153061708313116862)) (node (node (lf 7674638256168252833928) (lf 8855220868584682405918) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 94905178124558541550665754) (lf 945844441963970574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6375989279) (lf 945833992576712718) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 15944730714125) (lf 9372062974519473537064) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228750536) (lf 891803996489564198) (lf 14228750536) (lf 14228750536)) (node (lf 15906726091) (lf 6125057707475405668378) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 15503532199) (lf 9371864823832450269238) (lf 15503532199) (lf 15503532199)) (node (lf 131405666967755) (lf 141302814392424) (lf 131405666967755) (lf 131405666967755)) (node (lf 1007699) (lf 1126027458379579442) (lf 1007699) (lf 1007699)) (lf 9371657637358869921808))) (node (node (node (lf 15944059559941) (lf 6862972507520915324956) (lf 15944059559941) (lf 15944059559941)) (node (lf 3959857203) (lf 1157533965012746248) (lf 3959857203) (lf 3959857203)) (node (lf 14564270233) (lf 738667308058443788) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 116560313385109) (lf 8043618172535514284062) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107757) (lf 909815645347594260) (lf 8389107757) (lf 8389107757)) (node (lf 729121) (lf 8781596013080202592270) (lf 729121) (lf 729121)) (lf 3457325)) (node (node (lf 17044242358287) (lf 9371873825534146887724) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 111061479538738) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 8781397866791225835556) (lf 139104396091565) (lf 139104396091565)) (lf 3252619)) (node (node (lf 128104447402121) (lf 9371864826031473524794) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448841) (lf 8559919828922833928200) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 9224317901636362715206) (lf 69827109511255) (lf 69827109511255)) (lf 7600977371862391160848))) (node (node (node (lf 918828892453732493) (lf 9371783744745506291740) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 30239992635415) (lf 725162012774154252) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003676356763) (lf 8560235083095773691916) (lf 138003676356763) (lf 138003676356763)) (lf 3293453)) (node (node (lf 118209782161559) (lf 9371909846634584522782) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 1157540563022135318) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044916484390141972) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 9150422825756193669166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181424653697099) (lf 945864784204152902) (lf 181424653697099) (lf 181424653697099)) (node (lf 140203907735783) (lf 945846089620799524) (lf 140203907735783) (lf 140203907735783)) (lf 3539325)) (node (node (lf 59926403915789) (lf 9372026963314640552008) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 666607519560531976) (lf 6107619411) (lf 6107619411)) (node (lf 68727731871803) (lf 8707908153360427843666) (lf 68727731871803) (lf 68727731871803)) (lf 7600770210677578252312)))) (node (node (node (node (lf 1368207) (lf 9371864807339775852568) (lf 1368207) (lf 1368207)) (node (lf 61027123585039) (lf 9372026971011221946454) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641470535) (lf 7748542312855034740744) (lf 52232641470535) (lf 52232641470535)) (lf 16980598973)) (node (node (lf 44531361898505) (lf 6862963501421172195358) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622837) (lf 725162012908371982) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 7453160223793056235534) (lf 14832853149) (lf 14832853149)) (lf 3522841)) (node (node (lf 1270046982769180699) (lf 8043618178033072422952) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548473) (lf 747687708901818404) (lf 1548473) (lf 1548473)) (node (lf 128108608430249) (lf 945838390623223830) (lf 128108608430249) (lf 128108608430249)) (lf 3539285)) (node (node (lf 12080971941) (lf 9372080992216517935150) (lf 12080971941) (lf 12080971941)) (node (lf 14027432077) (lf 1062964971585765458) (lf 14027432077) (lf 14027432077)) (node (lf 62129722695729) (lf 1062960569982206002) (lf 62129722695729) (lf 62129722695729)) (lf 7600761199080276983824))) (node (node (node (lf 10268844169) (lf 7895918118056491204636) (lf 10268844169) (lf 10268844169)) (node (lf 7583703081) (lf 725157614459142152) (lf 7583703081) (lf 7583703081)) (node (lf 5973401625) (lf 8781289767206029213708) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 46731190542357) (lf 6863008537417445982238) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705696443) (lf 1071945231530573838) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587355) (lf 78073244827662) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 51129237069837) (lf 9297942734051098345516) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 1044926383820439590) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946570) (lf 945840589646479386) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3211631)) (node (node (lf 26940786663461) (lf 9371900852629469298742) (lf 26940786663461) (lf 26940786663461)) (node (lf 131406606491851) (lf 129753177571436) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980582581) (lf 130849803452466) (lf 16980582581) (lf 16980582581)) (lf 7895981161854204739600))) (node (node (node (lf 42334217707533) (lf 8043591149838238384156) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 1044923633363648520) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978075) (lf 891789696731332620) (lf 67626206978075) (lf 67626206978075)) (lf 3416479)) (node (node (lf 30238650343447) (lf 9371783745845017919518) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 88520619114516) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 1044913186795225102) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 52228882915343) (lf 9371909854331165917228) (lf 52228882915343) (lf 52228882915343)) (node (lf 12101532535098593320968) (lf 127554154201138) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1135039063399415980) (lf 909817289648783396) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3449251)) (node (node (lf 8560081976655523119240) (lf 9150566947541339553850) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436416017) (lf 6051171642093026263048) (lf 5436416017) (lf 5436416017)) (node (lf 8523800631) (lf 8560235117180634153034) (lf 8523800631) (lf 8523800631)) (lf 9372080975723843518480))) (node (node (node (lf 43433863553039) (lf 8043699236229295472668) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 1157515273583230988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 9224317869750525509644) (lf 138003407790235) (lf 138003407790235)) (lf 3375377)) (node (node (lf 31337759301653) (lf 9371927861033094037534) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 1071945232067444758) (lf 12819325087) (lf 12819325087)) (node (lf 15638257831) (lf 7748524305053594992660) (lf 15638257831) (lf 15638257831)) (lf 3227975)) (node (node (lf 270361) (lf 8855337970971087274030) (lf 270361) (lf 270361)) (node (lf 129207314784459) (lf 1071965573770756166) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735727) (lf 1071946879187402788) (lf 140203907735727) (lf 140203907735727)) (lf 3441023)) (node (node (lf 130303739076749) (lf 8855365009061525962828) (lf 130303739076749) (lf 130303739076749)) (node (lf 14631485651) (lf 8559964864919107715080) (lf 14631485651) (lf 14631485651)) (node (lf 139105067032763) (lf 8781713144053909782610) (lf 139105067032763) (lf 139105067032763)) (lf 9371657641756916432920))))) (node (node (node (node (node (lf 1409359877) (lf 7895981166252251250712) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 8855401038958056620110) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832804051) (lf 738665109035188232) (lf 14832804051) (lf 14832804051)) (node (lf 1135045110511911098) (lf 1126015363751788626) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 13892722831) (lf 8855419025868775440412) (lf 13892722831) (lf 13892722831)) (node (lf 855785096552431766) (lf 945844441829752844) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869909) (lf 1071933685047869452) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 84628054252200188107194376) (lf 7379481348182792060968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 1157562553255018518) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 8707809040083765051412) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 1319057) (lf 8855364992568851546158) (lf 1319057) (lf 1319057)) (node (lf 128657491853515) (lf 1157562556476244038) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203773452463) (lf 7748524314949199642662) (lf 140203773452463) (lf 140203773452463)) (lf 5829855753602429288464))) (node (node (node (lf 891803995751956616) (lf 9372080980121890029592) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 855780697969049742) (lf 9372081028500401651824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65426780905495) (lf 945830696458010632) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634747998)) (node (node (lf 82209907429036952849072140) (lf 9371720695450234617886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 1157516373229092878) (lf 4094124059) (lf 4094124059)) (node (lf 6376087639) (lf 7748326143371455447054) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 120407194837147) (lf 9371864816135868874792) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1044925284308811812) (lf 1515681) (lf 1515681)) (node (lf 1117024664621465800) (lf 8560199059796312801302) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408225)) (node (node (lf 161631833489447) (lf 8043618185729653817398) (lf 161631833489447) (lf 161631833489447)) (node (lf 43435743043599) (lf 1126015363751493665) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014928) (lf 1062964968028782642) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 6715326490739862650896))) (node (node (node (lf 13490266249) (lf 9371657643955939688476) (lf 13490266249) (lf 13490266249)) (node (lf 11879686289) (lf 1157507576733286408) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 6051207673089068548108) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 10182981059645553156100) (lf 8855256897381701435422) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124085) (lf 1157507577538592788) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 8707754993589701623822) (lf 17114587295) (lf 17114587295)) (lf 3195179)) (node (node (lf 86322065875085) (lf 9150485875051465343020) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393167559) (lf 1157555957258895398) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792233005) (lf 945840592062660634) (lf 68726792233005) (lf 68726792233005)) (lf 3375473)) (node (node (lf 57727112224777) (lf 9371909859828724056118) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781587041621250719886) (lf 141303217045614) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138555109834932) (lf 8707773038774536716358) (lf 138555109834932) (lf 138555109834932)) (lf 6863008529720864587792))) (node (node (node (lf 95118293082253) (lf 7379535384781250838556) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058213) (lf 88519813808136) (lf 12685058213) (lf 12685058213)) (node (lf 104576584825608357357961242) (lf 1071933684510507020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 1252047979033067543) (lf 8043699237328807100446) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564735) (lf 88520752775190) (lf 1564735) (lf 1564735)) (node (lf 2105565) (lf 9224065672569438814228) (lf 2105565) (lf 2105565)) (lf 3391803)) (node (node (lf 86441664234464075638292494) (lf 7896026214343152943150) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15638077641) (lf 141303216980018) (lf 15638077641) (lf 15638077641)) (node (lf 69826572574799) (lf 1125990074983792676) (lf 69826572574799) (lf 69826572574799)) (lf 3219847)) (node (node (lf 19998916652) (lf 9371864833728054919240) (lf 19998916652) (lf 19998916652)) (node (lf 14027432137) (lf 639585921796259848) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 8781695125257353756746) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7526974227183351070744)))) (node (node (node (node (lf 2483200005) (lf 6863008534118911098904) (lf 2483200005) (lf 2483200005)) (node (lf 3288719375) (lf 9150666037728258162766) (lf 3288719375) (lf 3288719375)) (node (lf 1777877) (lf 1044909887320375304) (lf 1777877) (lf 1777877)) (lf 68727731888189)) (node (node (lf 13892968591) (lf 9372026939125384740892) (lf 13892968591) (lf 13892968591)) (node (lf 3825639449) (lf 1071945231396356108) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 666610813532012558) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 9150368779262130241576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056825) (lf 891801247240732698) (lf 1056825) (lf 1056825)) (node (lf 66527500509225) (lf 1044916485330108436) (lf 66527500509225) (lf 66527500509225)) (lf 3391821)) (node (node (lf 29140078338053) (lf 8855401021365870575662) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124504285802504204) (lf 1157552661139882058) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855513644349823500462) (lf 1044943972181000242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7526956208386795044880))) (node (node (node (lf 40133852209157) (lf 6641539521041959993372) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715618958) (lf 88520619204628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191327264458147414166) (lf 5460875833932270125068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204578824383)) (node (node (lf 114908697059469) (lf 7600842271570151194654) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959840795) (lf 1157533965415399438) (lf 3959840795) (lf 3959840795)) (node (lf 8523604055) (lf 738668412133474318) (lf 8523604055) (lf 8523604055)) (lf 3227941)) (node (node (lf 119859250954395) (lf 8855401018067335692328) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105505) (lf 141298250989604) (lf 2105505) (lf 2105505)) (node (lf 1117024664621220008) (lf 945838393039405078) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3514795)) (node (node (lf 127005338443943) (lf 8855337975369133785142) (lf 127005338443943) (lf 127005338443943)) (node (lf 61029271330831) (lf 1071984265468428392) (lf 61029271330831) (lf 61029271330831)) (node (lf 1007735) (lf 1062977062656868402) (lf 1007735) (lf 1007735)) (lf 7600770206279531741200))) (node (node (node (lf 110512261243017) (lf 7600833263271384809500) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 1157516372826439688) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711885013) (lf 9224047653772882788364) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 117110136348821) (lf 7527109338470707314718) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 88520618557460) (lf 4094074909) (lf 4094074909)) (node (lf 761945) (lf 8560199055398266290190) (lf 761945) (lf 761945)) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 9371864818334892130348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430052551) (lf 1157562554328760358) (lf 14430052551) (lf 14430052551)) (node (lf 132507057873069) (lf 7748380198661611896868) (lf 132507057873069) (lf 132507057873069)) (lf 3482023)) (node (node (lf 101716168335525) (lf 9372080996614564446262) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465225) (lf 5460866824533992112136) (lf 5436465225) (lf 5436465225)) (node (lf 8523817079) (lf 8707809067571555745862) (lf 8523817079) (lf 8523817079)) (lf 7600959357463881646096))) (node (node (node (lf 112160656195725) (lf 8855274910680699322396) (lf 112160656195725) (lf 112160656195725)) (node (lf 31339772796967) (lf 1157503178955145228) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610245066955) (lf 8781541968785162420236) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 118208171548823) (lf 8043735266125826129950) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 909815645481811990) (lf 8523341883) (lf 8523341883)) (node (lf 2105553) (lf 891794094777843732) (lf 2105553) (lf 2105553)) (lf 3408193)) (node (node (lf 122606218076303) (lf 7600896323561772761134) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638012041) (lf 141304022384690) (lf 15638012041) (lf 15638012041)) (node (lf 1648379043718479918) (lf 9224281854147646013476) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3441021)) (node (node (lf 3020201997) (lf 9150548940839411433544) (lf 3020201997) (lf 3020201997)) (node (lf 14027399313) (lf 7453151213295266594824) (lf 14027399313) (lf 14027399313)) (node (lf 8523849851) (lf 1071967769908330570) (lf 8523849851) (lf 8523849851)) (lf 6420178589958019465240)))) (node (node (node (node (lf 1368201) (lf 9371765728147973521432) (lf 1368201) (lf 1368201)) (node (lf 4228243471) (lf 9372081009808703979598) (lf 4228243471) (lf 4228243471)) (node (lf 1745045) (lf 1125974681821003784) (lf 1745045) (lf 1745045)) (lf 114852675792889672121417788)) (node (node (lf 26939175854093) (lf 6862945487022662680606) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639513) (lf 1157562552583929868) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 8781316789903305113614) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 50029859676187) (lf 8855256902879259574312) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 88521021767706) (lf 1564849) (lf 1564849)) (node (lf 132506789404873) (lf 8781388851895389683734) (lf 132506789404873) (lf 132506789404873)) (lf 3539279)) (node (node (lf 1315079681447600132) (lf 9298239972726016966702) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13758980237) (lf 141300801126474) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1126008766681628722) (lf 1974385) (lf 1974385)) (lf 5829873768000938803216))) (node (node (node (lf 40134926082057) (lf 7526983236581629083676) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 137449759055994) (lf 3288702993) (lf 3288702993)) (node (lf 999917328870719638) (lf 7748272099076415275020) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105473)) (node (node (lf 1220629) (lf 6862999530218191224862) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 1157540562485264398) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523603999) (lf 1044913185855258638) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 33537051025429) (lf 9372080988917983051816) (lf 33537051025429) (lf 33537051025429)) (node (lf 1671368) (lf 1157533967026012198) (lf 1671368) (lf 1671368)) (node (lf 16846282987) (lf 738675004639838234) (lf 16846282987) (lf 16846282987)) (lf 3342697)) (node (node (lf 15503581351) (lf 7896134305132256542774) (lf 15503581351) (lf 15503581351)) (node (lf 114912858300559) (lf 1126027460996972648) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007667) (lf 1071986461069115442) (lf 1007667) (lf 1007667)) (lf 6346436645261274316816))) (node (node (node (lf 42332338626565) (lf 7600842270470639566876) (lf 42332338626565) (lf 42332338626565)) (node (lf 3959873587) (lf 909815644542287880) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 7748371178268217606156) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 116560313417877) (lf 8855274911780210950174) (lf 116560313417877) (lf 116560313417877)) (node (lf 8389107741) (lf 945844442366623764) (lf 8389107741) (lf 8389107741)) (node (lf 1056849) (lf 945833994992893966) (lf 1056849) (lf 1056849)) (lf 3506477)) (node (node (lf 34636696870935) (lf 8855401020266358947884) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535120453641) (lf 141300800766002) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057627309) (lf 747687706016137252) (lf 132507057627309) (lf 132507057627309)) (lf 3375481)) (node (node (lf 128104447385737) (lf 8043708259921224646714) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 630578722541502472) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 8781695123058330501190) (lf 69827109511223) (lf 69827109511223)) (lf 7896125277042280857616))) (node (node (node (lf 1171471) (lf 8043681221830785957916) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 1157507577001721868) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 8707809035685718540300) (lf 138003407855819) (lf 138003407855819)) (lf 3211535)) (node (node (lf 14429708439) (lf 8855419026968287068190) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 1044923634303172630) (lf 8523341871) (lf 8523341871)) (node (lf 1917158) (lf 1062930883168059412) (lf 1917158) (lf 1917158)) (lf 3522881)) (node (node (lf 1318945) (lf 9297996778346138517550) (lf 1318945) (lf 1318945)) (node (lf 181425459003467) (lf 1157540566243360838) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507192058063) (lf 9224317882944665042980) (lf 132507192058063) (lf 132507192058063)) (lf 3359103)) (node (node (lf 90673421238059478307602444) (lf 9298276015816687157320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410953392339) (lf 675614714251886600) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523833403) (lf 8781695129655400267858) (lf 8523833403) (lf 8523833403)) (lf 7895918115857467949080)))) (node (node (node (node (lf 1630351) (lf 8043744270026546003992) (lf 1630351) (lf 1630351)) (node (lf 91277957943850287122137102) (lf 9298276023513268551766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003847) (lf 909801899438981128) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513899808129212)) (node (node (lf 26939175837705) (lf 7527046288075924013086) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416524441) (lf 1157507577135939598) (lf 12416524441) (lf 12416524441)) (node (lf 14832804045) (lf 7748308128972945932302) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 1270064574955225115) (lf 7600959370658021179432) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548465) (lf 1157516374705487908) (lf 1548465) (lf 1548465)) (node (lf 136905372803273) (lf 1044917583901769750) (lf 136905372803273) (lf 136905372803273)) (lf 3424599)) (node (node (lf 12081004709) (lf 9371765743541136310324) (lf 12081004709) (lf 12081004709)) (node (lf 15906480269) (lf 1062964969438281810) (lf 15906480269) (lf 15906480269)) (node (lf 111225898279995991998988336) (lf 1071967769371164722) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7895909104260166680592))) (node (node (node (lf 11342585993) (lf 8043492070646436053020) (lf 11342585993) (lf 11342585993)) (node (lf 7583703057) (lf 1157503178686709768) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 639588120819515404) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 46732801155093) (lf 7600878300367170224158) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 1157555955648282638) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038159) (lf 1125977980355887118) (lf 14967038159) (lf 14967038159)) (lf 3408169)) (node (node (lf 51129237020685) (lf 9371729710346070769708) (lf 51129237020685) (lf 51129237020685)) (node (lf 1468220762757857351) (lf 1157552658723962918) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941613) (lf 84670314594330) (lf 1941613) (lf 1941613)) (lf 3244399)) (node (node (lf 31338833174565) (lf 8043744286519220420662) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439694991) (lf 141303082827884) (lf 122609439694991) (lf 122609439694991)) (node (lf 16711852213) (lf 1126030756914511922) (lf 16711852213) (lf 16711852213)) (lf 6715398548333900709904))) (node (node (node (lf 42333143932933) (lf 6863008536317934354460) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363464596172608782372) (lf 1157552656710696968) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232909840411) (lf 909804095509250060) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 47830836387863) (lf 7600959365160463040542) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1125988427461771284) (lf 16980091061) (lf 16980091061)) (node (lf 1827025) (lf 1062927585304739854) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 52231030431771) (lf 9372026947921477763116) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 141302814277682) (lf 14027399367) (lf 14027399367)) (node (lf 1080994218401956012) (lf 945846087204618276) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473785)) (node (node (lf 8560118005452542083208) (lf 9298140900131284402234) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7583965201) (lf 639585917232857096) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 8707809069770579001418) (lf 7986667575) (lf 7986667575)) (lf 5829873772398985314328))) (node (node (node (lf 43433863667727) (lf 9371864809538799108124) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 747686058225090572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 8781695091172493295628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408145)) (node (node (lf 48929945346069) (lf 9372026940224896368670) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325179) (lf 1157555956185153558) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 891794097999233044) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 270353) (lf 9150485876150976970798) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 1157555959406379078) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507191861423) (lf 9224443983734231646244) (lf 132507191861423) (lf 132507191861423)) (lf 3473791)) (node (node (lf 846773498580074636) (lf 9371927886321861476428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 675614718815289352) (lf 1744981) (lf 1744981)) (node (lf 138004481663163) (lf 1062964968700084306) (lf 138004481663163) (lf 138004481663163)) (lf 6346436649659320827928))))) (node (node (node (node (node (lf 2483101701) (lf 8043555118842196099096) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 9150548944137946316878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 891787497708077064) (lf 1745107) (lf 1745107)) (node (lf 1144052309766652090) (lf 1126027458379694184) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 113810124972175) (lf 9150566931048665137180) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 1157540562351046668) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 1125976880844816396) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 84122774184073) (lf 7600842277067709333544) (lf 84122774184073) (lf 84122774184073)) (node (lf 499769) (lf 747686059164614682) (lf 499769) (lf 499769)) (node (lf 66528037642313) (lf 8781596016378737475604) (lf 66528037642313) (lf 66528037642313)) (lf 3244363)) (node (node (lf 1351717) (lf 9150512897748741242926) (lf 1351717) (lf 1351717)) (node (lf 128657491869899) (lf 945866983227408458) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203773255855) (lf 945847189132427302) (lf 140203773255855) (lf 140203773255855)) (lf 6346364587667236257808))) (node (node (node (lf 1122313) (lf 6198817663272125448220) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 9372081032898448162936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 103367511432038939215151126) (lf 9224317867551502254088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072136) (lf 6715398556030482104350) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341811) (lf 88520215904270) (lf 4228341811) (lf 4228341811)) (node (lf 6376087631) (lf 738668407570071566) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 102265185861787) (lf 7896134297435675148328) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105529) (lf 1157552658589745188) (lf 2105529) (lf 2105529)) (node (lf 1117024664621465768) (lf 909809596020375574) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3440993)) (node (node (lf 161631833538599) (lf 8855274924974350483510) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197556239) (lf 1126015364221583442) (lf 61028197556239) (lf 61028197556239)) (node (lf 9445818464107209818288) (lf 1071972167417741362) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 6862900443329807499280))) (node (node (node (lf 92919001391241) (lf 6862945485923151052828) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 738678858701897736) (lf 16174686381) (lf 16174686381)) (node (lf 14564384981) (lf 675616913275142156) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 99516339658901) (lf 9150404802561591132190) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124077) (lf 738678859507204116) (lf 4094124077) (lf 4094124077)) (node (lf 778333) (lf 8781541969884674048014) (lf 778333) (lf 778333)) (lf 3244331)) (node (node (lf 121506572230797) (lf 9298059827641410191404) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 91270270599206) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639371844329504812) (lf 9224317877447106904090) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408241)) (node (node (lf 89464347826477860678582280) (lf 9150666024534118629430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125297806) (lf 1126030759531855982) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16644735156) (lf 8781560015069509140550) (lf 16644735156) (lf 16644735156)) (lf 7896026197850478526480))) (node (node (node (lf 112711552868493) (lf 7527109337371195686940) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056213) (lf 141296371941384) (lf 12148056213) (lf 12148056213)) (node (lf 104576584825608357357895706) (lf 76973733199884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707)) (node (node (lf 1252047979033116695) (lf 9371864810638310735902) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341815) (lf 141297310908438) (lf 4228341815) (lf 4228341815)) (node (lf 1810593) (lf 6125057704176870785044) (lf 1810593) (lf 1810593)) (lf 3473723)) (node (node (lf 86441664369572614550798350) (lf 9150404811357684154414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14027399305) (lf 10805493810) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574767) (lf 7748524313849688014884) (lf 69826572574767) (lf 69826572574767)) (lf 3375485)) (node (node (lf 19998916654) (lf 8855365006862502707272) (lf 19998916654) (lf 19998916654)) (node (lf 16174948557) (lf 5534689829625983565832) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070709319761976) (lf 1044946172144058442) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 7895909108658213191704)))) (node (node (node (node (lf 9592469058911473827845) (lf 7896026202248525037592) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 4228243495) (lf 9298239990318203011150) (lf 4228243495) (lf 4228243495)) (node (lf 14564368533) (lf 1062924286098292744) (lf 14564368533) (lf 14564368533)) (lf 14020102025499227553884)) (node (node (lf 927837191354318991) (lf 9372080982320913285148) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 1157555955514064908) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 7305577264003856629774) (lf 6241820701) (lf 6241820701)) (lf 3326231)) (node (node (lf 7969822190145161560200) (lf 9371729708147047514152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788214909369626001440) (lf 945844442769276954) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098120) (lf 1071938083094380564) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457357)) (node (node (lf 10773132750418941878276) (lf 9150548926545760272430) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027432139) (lf 1071967772794011722) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762365821102) (lf 1062958370958917682) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7600743184681767469072))) (node (node (node (lf 22541666230281) (lf 6715326497336932417564) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 91270270689318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917878962176150) (lf 6051171644292049518604) (lf 999917878962176150) (lf 999917878962176150)) (lf 1153061709118423230)) (node (node (lf 7674638256168252850316) (lf 7895990176750040891422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254873651) (lf 909815644944941070) (lf 8254873651) (lf 8254873651)) (node (lf 6376054815) (lf 891790796242960398) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 119859250970779) (lf 9150548923247225389096) (lf 119859250970779) (lf 119859250970779)) (node (lf 9445588753034933305504) (lf 91270270042150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040960235) (lf 1044917584841736214) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 12282306727) (lf 9150485880549023481910) (lf 12282306727) (lf 12282306727)) (node (lf 100948774286038799349235726) (lf 1157555961688080488) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 974931) (lf 1071984262045827122) (lf 974931) (lf 974931)) (lf 7895918111459421437968))) (node (node (node (lf 900812294652559497) (lf 8043555121041219354652) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 32439284441139) (lf 88519813251080) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368537) (lf 7748326142271943819276) (lf 14564368537) (lf 14564368537)) (lf 3260675)) (node (node (lf 98966516727957) (lf 7600896314765679738910) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107765) (lf 141297176690708) (lf 8389107765) (lf 8389107765)) (node (lf 761937) (lf 8560235084195285319694) (lf 761937) (lf 761937)) (lf 3375405)) (node (node (lf 8117414157133615890572) (lf 7896134299634698403884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14430101703) (lf 108862456250418) (lf 14430101703) (lf 14430101703)) (node (lf 139104127639725) (lf 8560036937906308562980) (lf 139104127639725) (lf 139104127639725)) (lf 3506545)) (node (node (lf 92919941079177) (lf 8043681238323460374586) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965263) (lf 630578717978099720) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 8781596043866528170054) (lf 8121147479) (lf 8121147479)) (lf 8043681215233716191248))) (node (node (node (lf 112161729937549) (lf 9150422815860589019164) (lf 112161729937549) (lf 112161729937549)) (node (lf 65424767508503) (lf 725160913262510092) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003676356819) (lf 8781559983183671934988) (lf 138003676356819) (lf 138003676356819)) (lf 3178765)) (node (node (lf 12282175639) (lf 8043744273325080887326) (lf 12282175639) (lf 12282175639)) (node (lf 4228309023) (lf 945844442500841494) (lf 4228309023) (lf 4228309023)) (node (lf 1712289) (lf 909808493555761172) (lf 1712289) (lf 1712289)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 8043618181331607306286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 909835987185123398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648386740299874350) (lf 8707809048879858073636) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3473789)) (node (node (lf 7315234853) (lf 9150666034429723279432) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 7748299118475156291592) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 9224444004624952574026) (lf 69827377979483) (lf 69827377979483)) (lf 6862900447727854010392)))) (node (node (node (node (lf 1630345) (lf 8043618169236979400728) (lf 1630345) (lf 1630345)) (node (lf 7449468943) (lf 9372026969911710318676) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 7748524298456525225992) (lf 1761367) (lf 1761367)) (lf 14020102025498287898684)) (node (node (lf 44531361898509) (lf 7895963155152276619294) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 725160913396727822) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 666610818095415310) (lf 14832853205) (lf 14832853205)) (lf 3473689)) (node (node (lf 50031738724379) (lf 9150404808059149271080) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 1125988427864424474) (lf 1564833) (lf 1564833)) (node (lf 132506789404841) (lf 891795194289471510) (lf 132506789404841) (lf 132506789404841)) (lf 3391829)) (node (node (lf 99517413531813) (lf 9372026949020989390894) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871693) (lf 1126010968322555978) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 945866977925742642) (lf 62129856946281) (lf 62129856946281)) (lf 6420169578360718196752))) (node (node (node (lf 9740205152083120300036) (lf 7600770212876601507868) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703085) (lf 725156514947497992) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 8559928838321111941132) (lf 5973401673) (lf 5973401673)) (lf 1056895)) (node (node (lf 15944596496389) (lf 7600869293167915466782) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001528610971) (lf 1044923633766301710) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070935) (lf 1062927584633176078) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 51129237069845) (lf 7600842279266732589100) (lf 51129237069845) (lf 51129237069845)) (node (lf 1736904) (lf 909818394999078950) (lf 1736904) (lf 1736904)) (node (lf 16040943819) (lf 738675009203240986) (lf 16040943819) (lf 16040943819)) (lf 3178861)) (node (node (lf 1035927981531660455) (lf 8855364996966898057270) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532717255) (lf 1157562558757945448) (lf 131405532717255) (lf 131405532717255)) (node (lf 679987) (lf 129750291808306) (lf 679987) (lf 679987)) (lf 6420241635954756255760))) (node (node (node (lf 24740957921293) (lf 8043564128240474112028) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 945844441561317384) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51133398278171) (lf 8781388846397831544844) (lf 51133398278171) (lf 51133398278171)) (lf 3326211)) (node (node (lf 954862087519273109) (lf 9150422816960100646942) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107357) (lf 1157552657516003348) (lf 12685107357) (lf 12685107357)) (node (lf 106390194915959185433296928) (lf 9224317870850037137422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359023)) (node (node (lf 52228882915351) (lf 9150548925446248644652) (lf 52228882915351) (lf 52228882915351)) (node (lf 48933166964745) (lf 115459526115378) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127393965) (lf 9224119724561060380708) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 6789194545579406164104) (lf 8043735281518988918842) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436448785) (lf 9224002615577585745928) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 8781713137456840015942) (lf 66528440148023) (lf 66528440148023)) (lf 9371864802941729341456))) (node (node (node (lf 25840603766799) (lf 9150485866255372320796) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 725164211797442572) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410684874907) (lf 8781596011980690964492) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 963870386419859607) (lf 9150566932148176764958) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 1157552657650221078) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1071938082557018132) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 270367) (lf 9371783754641110941742) (lf 270367) (lf 270367)) (node (lf 181425459019851) (lf 1157552660871446598) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507192058031) (lf 9224416962136467374116) (lf 132507192058031) (lf 132507192058031)) (lf 3383707)) (node (node (lf 97318390243469) (lf 9372062992111659581512) (lf 97318390243469) (lf 97318390243469)) (node (lf 14363033811) (lf 7453160220494521352200) (lf 14363033811) (lf 14363033811)) (node (lf 69827243499579) (lf 1044950570190569554) (lf 69827243499579) (lf 69827243499579)) (lf 8043492068447412797464)))) (node (node (node (node (lf 1368215) (lf 8855401009271242670104) (lf 1368215) (lf 1368215)) (node (lf 131403519221927) (lf 9372081014206750490710) (lf 131403519221927) (lf 131403519221927)) (node (lf 47834326425623) (lf 8560235080896750436360) (lf 47834326425623) (lf 47834326425623)) (lf 2089087)) (node (node (lf 44531361882121) (lf 7600833264370896437278) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 725164211931660302) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 8781325797102559870990) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 1270064576834273307) (lf 7896107275837910876200) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548449) (lf 90170758414372) (lf 1548449) (lf 1548449)) (node (lf 136905372803241) (lf 1071939182068645910) (lf 136905372803241) (lf 136905372803241)) (lf 3359067)) (node (node (lf 1368103) (lf 8043618184630142189620) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1157555960211685458) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225898279995991730552880) (lf 111058593857586) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8043483056850111528976))) (node (node (node (lf 13490069641) (lf 8855148809891132719132) (lf 13490069641) (lf 13490069641)) (node (lf 11879702701) (lf 725160912994074632) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 666609714020384780) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 46731190509573) (lf 7822239229252087496734) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004373065261210) (lf 88520216461326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587351) (lf 7453376396575170412558) (lf 17114587351) (lf 17114587351)) (lf 3424553)) (node (node (lf 85837127663781805736280084) (lf 7896026213243641315372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179225630408775) (lf 1062940782329954342) (lf 179225630408775) (lf 179225630408775)) (node (lf 68727060930637) (lf 1125984577425653786) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 22542605918217) (lf 8855401025763917086774) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 1126029660020228204) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980287669) (lf 137447141720114) (lf 16980287669) (lf 16980287669)) (lf 7379481334988652527632))) (node (node (node (lf 42334217805837) (lf 7896026204447548293148) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363464596172608667668) (lf 1157554855733985288) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 50033349713947) (lf 945832893065084940) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 47832447000599) (lf 8043681222930297585694) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 725164212468531222) (lf 12684992669) (lf 12684992669)) (node (lf 2105567) (lf 1071934784559497230) (lf 2105567) (lf 2105567)) (lf 3391797)) (node (node (lf 34636696838159) (lf 9372080991117006307372) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564270279) (lf 129753177489458) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413930401964) (lf 1062939679261081636) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506553)) (node (node (lf 8560118009301034123400) (lf 9371927876426256826426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448525) (lf 7453124191697502322696) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 8781596046065551425610) (lf 69826975031351) (lf 69826975031351)) (lf 6346382606463792283672))) (node (node (node (lf 1216014783430656015) (lf 8043708243428550230044) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 855785096552431766) (lf 88520081686540) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191345281055680184474) (lf 1044912087283597324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440913)) (node (node (lf 84626873552489231146975240) (lf 9372062969021915398174) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17114325167) (lf 88520753332246) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 7748542319452104507412) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 1319071) (lf 9371846805035894243374) (lf 1319071) (lf 1319071)) (node (lf 1053962173398221003) (lf 108862456643654) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203773485263) (lf 1125990074984349732) (lf 140203773485263) (lf 140203773485263)) (lf 3506559)) (node (node (lf 1062952877965025444) (lf 9372026965513663807564) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544200349672429731860) (lf 9224047651573859532808) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663447770) (lf 9224435001823744327762) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 6715371531134182948888))))))
set_option maxRecDepth 524288 in
private def p25127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c4ce84df065a0cac193832106320074010834d02e63acc57c89c51192037440a4f078046077a729c331137505c6320863f139a0b5424a864513920f7411e817d0c86272c31a832d0bce1d5c3ac865b0cba1a7c33f87270282029426b811102b601d40b888c89353267431f8643139619144e48641139a0cac19389a90a0a142448c8e5314be07842a0853f128226cc0cb85cb8662172a77fc63f0c8a272432089cd0a7e267419583211516016c10189409ca718fc32289c90c86272c4d48509008a24624d4c9a91377190c32085c09353267431f8645139219044e68331136614fc52f836d175526764d4863f0c86272c32286410ab2267421e84411e0e26ea4cecf0d016a394c29e863f0c86272c32289c90c82273431a84ed065a0cac4ce886302f2125416a8f0b0c2e0c2c14982950ed21dc448c88150cb619843a386a30b42050c1ec83dd00a226c43e4804d0165267678680b50c8a19044d485590ab6394c29e863f0c86272c4e486351e1e179c3ab87590ebe196c32e86610ed21d2434c899d102a05ec08280271dfe1f24788c23d07ba16824cec6410c7e273431a80c9018e26ec4ce848d059e185a787c295051e2054063899c9e1b191432089a90ab2156c31f84e5065a0c84786886300d2053a786ce530a7a18fc32189cb0c8a272432089cd0c6a13a41968327092a0b5430b8f0b0ed20c2c14982950cb6246440a8747021e168402683d913613c2e16a84950bce185c3ab8f098ed61da277fc4ed065a0cac77f4f07866226c277fc0670165394e4d4863f0c86272c32289c90c82141c4d88efb0ab11a6e332869a9353190c320832706423c0472989a90c8a19040fd8efe93533874780853109e614f431f8643139619144e48641139a18d4272832d0642053c431849505aa185c3b4865b0e8e17044d483310ac226cc0cb83d5123208ec28485a0935318fc18c8321057626a432189cb0c8a27244d885250a0e3c165ae82af176d3c0e321864104ce170a780c6430c8210542e04eff873a158277ec49502853bee19885c08b232a2c0f68b288b1f1644279858e9df313a419683271def042c009810e8ec72ee41098b408cd31d8c3344ef58c8218fc2ff8ef388f238a2778c6bb1ce339c41a04eef86560c64011801d04493bb61958319003e00641124eeb8486065c0eb48519dd60b2c16388509dd7212c16988709dd33b1c3774ee79d8a050a766c4df0c7e3b320b8c31909be05c2772c41501a53b8e1fb847e9dc30cc406a4edf80f601e43f64edd847e080a76ac19704d10d7e1f084b91daa0d7c27883791db7112c19c45ab8c8a0fac2d54ed98a3613d276bc6450b553b5624b849906713b4e3f98077101125e6376830e91bb165c2b6435f87c20d7c27848ab91ba01ec03c88aa91bb237403b89789d7b3af41874ed1832e0782767c19700dd0d7e1af83c29d9b0f0c1e485370b153b2e332872e9d9306a413f4ec78cba1d62762c4d70d3e1dac3924ec383560892760c53709e93afe3b587168e57198439584d68e230d2401246d5892215140fa838d0daa1cb43884ebd8dd61dd63bb87748d171d943454ebb83be008c1b74eb98a62157a75bc41501a129ee53d8a79065d3ad612182d9032e07f2759c1831d4a13a41974eb18286097c3508eaf8eb61b82756c3a5067d2b2e5648acb065d1fae0bf81830fd53aae29a8ea09d53101c1fc4e4586e639140f24ea78a6a13fc27a410d8306114c0864ea58306043233ac6750eca1c12751ce130e093a8627e84f49d370b5474d4e9f8ea619da325c6f90c961c141b94e9d8a6a13d274dc639092a0c3c0a186ed1d331dac34f4e978c7a167c74ac30f0e961d343784e9388120fe2748c76b0e8d3a3e26b871f0eee1c8a746c7770e253a2e36187378ec61cda744ce4506e93a1e1088e859c921b140f14e8384ce0672740c6b70d1b1cfc3464e7f8c8a190431f899b132e14fc4c046fd8e421bf273ece4d06ed193632680009cf70ddc72281e69cf308440f34e678d521ac2366c6450c86399a32cc6590d9939de36586558002194e32a86529ceb38f419f4e738d760d0c738c6590dfd39be3b286749cdb191432185250a4e0d4c0dc833f1cd7068c37e87210d7139a61a98334938f1914321850b0a1a271a733c50b0a1a2862383c7530e0d39961ca83389cc70654730c6a90d8538860008e2103291a1e3b18686823f04cc08f4e5f8b622e8a4dbc56b0ace26da72ec01303bd396e10981e29c6b08640d34e299c6a190431f8e290c0139665e283a31701395e0998009018939561398b008d531d8c3544e5384d2170a337c7630cdd394639f86da9c9f0dd4726c0010e0e392e3a9864c9c93384c0d14e478bbe2662509c5d7142538be38483769c5719143208e2f1c55391636587098e421c2271ac6410c7e14e47148e350c05390e1d18e4186ee38fe1a18e3d9c361c1271dc407067138e63218641080e170271bc1e903c538d627284df08fe190c3208e3307ea1702719c40707ed38c61938319050138be32286410a8615144ca4e2d972a16c45aa4e2b927614fc49c4e2986320c8415c4e2784f20692712c1931c470004710c6a90ec6191a70fc13300c5387632186410b85386e3b286f88d8f1d4c3634e198426383470bc1a71c2b1b14709c7650d6538461d183429c1f084c57e4e0d8426079a705c213175d) (q (ReplayFast.packedGroup 6 0x3a627484df065a0c9c18c80e91d4a00440b941678d4a059a369c7770d49033632286410c7e03343698a248f67143449840c98a12248a063c6430c82032406385c48ebb175c50d470189ae179c76387268da7150c4af46d1933615a450a46cf84ce033c020819a819b191431f80cc8d7b0cac19383210632005400f8eb28d0b1914321852d0c7e288c411893113e6143401a8a5c8b232da472a8b48819b14fc2a2895c80cb0194066863f0c8a27fc3208a030b221504380894c8ccb179c36f876b0ead16464dd80cd16c20194594863f0b22268412d841515b116461938321082a09a2154c36d0669074e322864309f6074c293425d8cca1a1210dc65d0eb2179a0fac32b00ca18fc0668641140619144ff8321040e25342a08590824b00bc52e40658c7e019449286430c8a0cac1938319024a229429384f7044e0a044c0817103422d242d88b30824b190c31f8a010c8a27fc03289250a122d742d88bb280cb086c02881870c7e190c5008641140619144ff863500ca27941ec8507024a25340cb8e1c824b08dc2a082d303ea168474886d080cb086c02881870c7e1904501864513fe0194013804b0fae05f411e83dd015219f432d86d1024a26840cb894d0a820b4c0fa41258c7e0194026881b009604943eb423b803202c2032c21b00a2061c321863f1402190450184e9065a0c9c12e87d700ca21f4038849505aa065c4d0828f02d602d405c823a82d705e4758406589da0cac19680b100ea086c0288187019a18fc3208a030c8a27fc31a84e909ca0c9c1908065129a08dc2a082d31466297c0fa86cf0da60674333865f04ce1a943b7810f15b2052c30b881b01f204442638af902ca05ac473425d84360244767863f02fa086c02881870c8628043208a0309d20cb419389a1059e0a3c092881b021e02d412f86e10cba1a8412e8efd10f90976321864101921712092c6430c7e2804147864114060b3c32289ff047a05f40c3863509ca0cb419084450d7a02d405c887d02961ecc32d86df0ed20974092830f0dde19743ac875c824b18fc3208a030c6a218c4738123024a274c4fe82a90912184a431c63f064e0c6417982ef130205c40d58eed04fd1ece321863f14020a3c31a87570ebb179c28283cc8d7b190c31f8a01088a0a3c3208a03059e19144ff83dd047a05f410d8051030e18d426f832d0632097c36f865b0cfa1a4c37680a502020c3c03a80d902be05cc473421b819a0cac190820304350f3627684e906560c9c0228eba843718fc3218a010c8a27fc10d850713ca142449283cd0fae03343208a0309ca0cb4190894d0a822a2c02b887d1d06053a1e6c4ed065a0cac02580b284371ecc452863f10c626840c3864314021914272832d0642099c0a7887d079a2494296852709ee0a4c31f864114060c84272832d029e21f416a849502f213a4193875d0fae086c013802f0477043c40d421b8c8a18fc4ff83dd04761904501863506560c640e486bd0d7e196c32e87690cfe1bbc3a48617014e0c3c2cf8075043608b473f475d8c8a18fc4ff823b0c86280431a84ed065a0cac05980270092072440d86c1088a197c3ae85e6879b18fc43189a10f6603343208a030c8a27fc276832d0656065c0ea894d01660f343eb48a58c8a190c27d81d10a4d218e321864104b2170a3e4c5ad0c251ece19080cd065618fc32289ff0c82280c5d58541040625323a3c601176d0336321863f140219144ff864106420c642b080cd1c3a156427985311d6a149c49282bb0a123c144e940cd9c3a014432086450ac207ec29e863f0c860c9c19085590a6214cc2e0874710fa0334134474b8d3e1dac34947478c7e1904501863509ca137c190831902f2125416a86170ee21984351814102220afc24189d3022e27f2386c65f0e951c06195832103fd0f3609881e90a82015c0398a8a810f03640b880db010e02d414486450c86190431f863509ca0cb419083cd120223f447f85071e16179c4228759029e19743a485a1046e08f445280650f650f3606c84df065a0c640b981710022006c5288a4d04ea299a1adc5e706b61d743a68700810f191431f84df065a0c641ec83db079a23f43ec8a11010e05ca1eac32b064e00440ef41718e1a18fc32289c90c86272c1ea89b10a0e11041ec8641139a18d4274832d064e170c0b88941046e150416985a10e8e1d2432d865d0ed21d6430b85e7092a0a544318815019a3bda0b8c9190c86190432283d50a4a170c27d852d0e1a267431f832b064e0c847758197004e081c0b88815019609a20b8c0510c7e19144e4864313960f544d8850708820f6431a82950bce1d6432e817102f619fc43180650f9208f4054417180a218fc32289c90c86272c1ea89b10a0e110432089cd0c6a3c2c0b8853f0f92019c4d949198c7e19144e48641139a267432189cb07aa26c42838bab0a7e26cc2a089410e1a11041938321082a26a4028806700d21f2443181710b860a4c76a8918935318fc32289c90c86272c1ea89b10a0e19044e6899d175615044a0832b0642080a386c33707ab13b44d4802709d23c341b785050c7e19144e48e5313660f5432089cd0a7e124431a8eff00a20e34386870f0cb6197c3a3876f0b420c2430b4eff8c7e394c4d989a9004e13b4196832b01663bfc3e44f0d8c7e19144e48641139a394c4d9853f1352) (ReplayFast.packedGroup 6 0x24c475a895c82d7191431f8049009a1f6411c8930812b1bb435386930c8218fc3228a2505aa05e401d8643144618d4276832d06560a3c28d882302d6132421c8441143627cc33280ed01e623f40b882ef061e05a403a80af0fb2025432f466586560c9c190831900863aca04ac6450c7e13a41938305047202544988169009a23f40768ea48cbf18fc3228643144605ac22089f30872286c26486930a36208c14786ed0d4e190451282d502f200ec31a8a7501da03cc47e817105de0c3c0b48239013224c40268a3882d718fc322864314461a4c28d882302d602d477c45c5808e012406442d38e4a1a9c320863f0c8a289424a81790076190c511863509da0cb419585d702e203ac47e84af09ae059403a8097015e1f620b5c63f0c861914511828f0c6a1d5c2f386930a36208c77c816b0c82190c12c83270632197c2e2840b05a605c435e827e8cbf141431f86430c8a288c12c8131007613b4196832b064e041c05987d900b207d477080c9003e077a0b5c5050c7e190c3228a23051e190451282d5092a00ec195832714e229d40b58107030e28e40f081c51261146e1478179088a02e408043a98e9a1b02169c63f0c86191451184e909be2c04217875c84370c3c08186ef02cf1d6c34a41238dde0c3a063c5050bcd02862f38ee9061d00ee31f86450076208c05080c70032006c0418085132e163c0918e0f15c5048e31f8645014200ec41180c7003a006c00c80f0818f18fc3218645144613b4196832b0162004c00b8015007e00f4064852d01e22bda050c63f0c8a1f6405084df00220c64196801302e623f400a80170076208c1958225132e01dc0788a9c8147191431f84ed1d9a163a050c0a10c7e19143ec803b104613b4195832701de028c4f9803107b6031c091816703be06ac0d98ecd05a5059e322864309ee1492091ca3d14a6191431f84ed09be0f2453183ab1421031e00c801b01e22912051c0a1024618fc32287d91e02190c511803b10460a54222817b0c6a1394196832706420f3428280c700ea006c0518a1107a20ea44cb808911fa12cc10d8305046a257477589a30172179c44687550296199c0888166843718fc322803b104605ec028821a875318fc322803b104605ec02882310437086c05240a3818e01d405083cd0a0a18fc322803b10461f64091864314460a54222817b00a218d4045808d11fa265c17982310436029405184cb01f205a435286670eaa179a10dc63f0c8619145118295088a18d410d867e818f18fc322803b10461f6405080ef09da0f3428d832b0632031c1698ec31d990b4e050863f0c8a1f643218a230076208c222817b00a21904512863514220a9c4cb858f00f608c455e8aad014a0ea41d186811562197c1ca872900ca124426b42a786560c6476140ef8c8a18fc32184df065a0cac193831900420074011817303be23f427c80ef0a4a286c1a480dd142201e454e40a18c7e19143ec803b104605ec0288931005e08e4050868502be197433f80a901460f4403a8a110692031a0afc239005e18fc321864514460a54222817b09da13a434a86bf020603640af836f0a0a071c0cf80f082bf191431f84df065a0c641a4801d142228f40b9807911f9028631f86450fb224c411c803b104600bc3218a23052a11140bd80510022004c00b8015014202a433f865d0d2a03c408140a18c7e191427680a0824718fc32287d902be048c1eb83db00ca394c4f9415f9e0218fc322803b104608c411c8235132e24c44ae81ab0cca2904009801701e22b12091c63f0c8a1f647808643144600ec4118295088a01444dd8031005e27cc49883cd0a0a19944ae806b06421394196814b0c8218fc3228a2505a6190c511803b10460a54222817b00a218d42f3875902be2b3c32e88fd0dde048c18782a713c119960138327065618fc322802f1262272c0eb8187006227cc1e685050c86288c14a84450c6a272477589a30cca097a4e5c6450c7e137c19683190036007c0d58a9902e6265c03b88fc9393190431f8645144a1394196832706420b5416782cb111a268c4f0814b1dd6048c00d81ab11fa2a6403b8996937705ec08280a913671a543ad867e82bf05ec3ac875f0cba198433f86ef0d320294187815f020103c6322863f09d2137c193831908660a1450d80df02e103be322863f09da0cb4195834f002e0d3450880b113e61f6401880791479031e31f864509da0cac19680b10fb2028626f83d107ae28440328395078500ee02886410c7e19145128643144618d4276832d065600ec77c80e9002603bc0788019018e02d447e8171143602c4446817705160bbc21c84af0bae1f6424a82d51d363b9c0508a669363085c5a249a9857e2782371c7770dc5031e0638ef880770cac193832106323acc02886450c7e19045128643144613a41968327021602d4020804301d200ec00889310a5a032447e87d9052628c457b8ab90472057c0a98e9b1622051444649a1890217ac309499d8a7a185a4c0c179022a12ac7628140929b107c50d49418e5a1a62492ce0b1679248e59a821316f924665bb8b8d07462eba47fc2d50285239e5ae85b717311ece29280450a4d0326322863f0192141c3d940c98c8a18fc06489f290fb0cac1938ed0824b1424092486389da0cb41958085015d206e26b86950eb61c9a3ebc65f0d01))) (q (ReplayFast.packedGroup 6 0x289416a849502f202ec074c13f0d42197438c8400812b18fc322832b06320c84193804701b23acc41184ed065a00ec05987d901220334510847709d2137c07480f1005e24c4077842d012a286c06e88fc81e318fc32284ed06560cb401d80b30fb228e402c833103e903a631f864506560c64190832701b23acc41184ed065a00ec05987d909d2137c4f98685006203bc52c842d129a294a066c04701b218fc32284e909be0cb418c80cd094e12ac2528a1111fa286c0b983b908650336320863f0c8a289406689e10be603c2066c0cd020d025626f80d906320cb40b986450c7e03a400e801b0129041e1908319057503c6048811106e2190431f8645144a0b5424a863508ce1c7c33387670c25033622a86410c7e033204bc10b1045024602380d90c8a190431f84df065a0c640b788fd0122288408a80971632033629c85fe812f190431f8645144a0c8418c85eb0be626a2048c04701b218fc32284e9065a0c9c04880498092208a048c63f0c8a190c51184450122190451282d5092a05e40638a17017604fc3508b0b0cba16dc38c83fe812318fc322831909be011c06c832d02de23f408989e1012e0242063c63f0c8a0c6426f804701b20cb40b788fd09d2037450d80af87ea10ba04bc321063214e415f40918c7e191418c84df008e0364196816f11fa054c01d832b064e0c8404b809100ca0e0c43187d900b229b4008801b1d6628e40eb80c7104502461b886450c7e0de40488a10812f011c0a980d9026200ec2748327012e29b40998a99015e1b3c75240af8c8a18fc02384ed06560cb401d80af0fb2054c53680530002193c32886db02662a6408981311046033c06d825904ae2aa204bc0d90c8a18fc195832706420c64008801d00363acc04ac0f11045024631f86450632137c02380d9065a05bc47e815702a600ec276832b064e0c8404887670ed21db4333865b0cba1c4c39280950022006c0598eb303ae1f64411893102be1a1204ac6410c7e1914512849502f200ec3218a230c6a13b4196832b015e29b455087d900160f4400084d7075e195c21c84411ce1024631f86450c82289416a84950c6a139426f8e391341011e320863f0c8a289416a84950c6a011c32d8769133a024401d86450c7e0cac19383210632081c4ae8095012e07bc53d4097812a18fc322803b06420cac0488207012d025631f8645008e196c3b48641144a0b5424a86350c2d0246023865b0ed2190431f8645144a0b5424a8635133a024404a80470cb61c5c320863f0c8a289424a803b0c86288c1958321019a0cc450b843d080202ec411804d04060662066c0470cb601943b486410c7e191451282d5092a00ec31a832b0642185c10180cc8123024419b40f3873e033403240918c7e191404880b5020e03cc4d180b91df2208a083c0950c8a18fc3218a23019214b40098af681e7011c32d87690c8218fc3228a2505aa125431a819712ba184c30b84070bd6011c32d869f0c8218fc3228a2505aa12540bc84e509be0c8418c82bb13c217cc5108481022207c40a04091812a13b4195832d007618fc3228641144a12540bc80470cb61a7c47f864314460b5436f81870136268c04880ed8fb203ae00880ae812f07c44ae40918c8a18fc0488057012e257204dc28f04bd025e0cb804f01963be204ac6450c7e011c32d8095142e13b4195832d007602cc3ec87690d3e190451282d5092a18d427483270c2e026c05a810f104602e44d180970662019402c80cd1472065c063c02f1261025e31f8645065a0c9c27480b5021e208c05c89a309da0cac01d80b30fb227cc3428097032e015c4ae409b8c7e1914276832b065a00ec05987d90c82289424a817911fe01640fa833113e6105431f864509da0cac196803b01661f642748327021e29040188822812b18fc32287170c82289424a8643144610f420086450c7e13a41968327016a02ec04a40978c7e1914276832b065a00ec05987d90c82289416a849502f213a41938143147202d40188095821e208a023c6410c7e191451282d502f200ec3218a2309da0cb419586930eae02544d180471046111414a81030202009c05d80b3142e1f640178031126227cc04b8187032e257402b8235066201941eb86d4812f18d41958327018e0782023c047065a0c9c27480499e02042a023c757007618fc3218645144618d4276832d065603b450d8439012e1f6405985c5020e011c02489310a5a0a4c5448ad70bca04cc16940978c7e190c3228a2301da286c21c87250d4e1904512849502f200ec31a80f306060a2c0b88ef901d6041c47e84af09ae05a404d8097147103ce3ab863f0c8a02544d18643144603b450d843901e61c9437686a70c82289416a849502f200ec31a832106320c3c77c81070bc6175c0b880eb11fa12bc17584d713c20ae408882d302ca026c51c40f38c8a18fc1938321061608e411a893112ba065c134863f0c8619145118635020e05ac2f340ed8c7e191404a89a30eae1bb43208a2505aa05e401d8643144618d4276832d065603b407988fd02e20a2c177830f02c6041c06580b3142e1f6421e8239046a179c498895d02d7141443e41638c7e191404a89a30d4e05e401d8643144613b4274832d06560c9c087816b09921f6402380af0b8a14b403a8ad7151204cc0b144c98076191431f8239046a) (q (ReplayFast.packedGroup 6 0x50e321863f028515a650585671409050e0a185690baa174c4b245698c7e190c0a181710bae264228dc7650e75139673981a689b3141c49744c99c722e8a233c42308832f2c2d88b6c887b13b4274801106dd10e65a08bbd04ea2d82211c5ad0b6a2da21e7c5f70be602ca1e6cbb907462de21d7c38906e90d6e2f689dc86072e7c2d78bc485a715943e1807911650a9e49c8565126d0a4e31f895309da0dc4272839f0c8a252c4a889370ace2a3c1c58bb8851f2a541c58bc085173a240f242698012018211dc56b0ad200ea0fac07900f622c20e4c4f309da137c0b184fd078505be45587cc82d702040b2c0011c9619da0b1c6450c7e0cac18c858f0b1213fc112416182f202ec148810482bf00c411a80571375053e2b683730e121d020a1c9671c8e263a09fc3e5093213c209ec63d0b3d0496119859c821706040a7410789b213741cf40f3889212f41f084f081e305f402c8493028503be77881a481db191432184f906c21492075c293039103a61ca806c81971cb434140b38c8218fc3218a27007618d478080cb0a0a3be4412817b052a11142f387590eb619fc3a480b300a203a401e87db047a0f742cf80a90ac600c401789f9126a03ac50a82a701d903ae27684df06920f2201ec6450c860cb4276832b016200fc01e852c81d302cc02886410c7e190c5138f011df2209414a80cb0a0a18d422285e70eb21d6c3a4867f02f600ec03a80cd0fb6020c042899b142a08cc1e785690b3d033611e83dd014902ce320863f0c86289c7808ef9104a0a5406585050c6a11142f387590eb619fc0bd803b065a13941938321029e223c05987db047a0f7406680e900ea006c05280a700ae0164018802f12be280c4fc89351dd6172a074c03b0c7e190405987db047a18d43218a271e023be441282950196141422285e70eb21d6c3a483dd0b3e158c27684df06560c6407480eb0042007c1e4822d0da103b62b4899a81d703ac0498a9901f22a72075ca7101f229d2074c63f0c8202cc3ed80cd00760f741908f0109ca0cb40a7888f0c86289c77c8825052a032c2828635088a179c3af872d0d321d643ad872702f6137c18c8a3d14722904081813d01b2135c0b981611201033601d823d0c6a190431f8643144e3c0477c8825052a032c28284450bce1d643ad874907ba167c2b1867f02f60cb427684df06560c640138017002a004c00880a702e60f241168901142a01f44cd40b3865a13b419580eb0165032e780832d0c8218fc3218a270076137c19383191df220940668015002600440b98901019627e42838af701b609fc4e640cb819a004c00b86410c7e190c513803b09d2137c0228e39126a10b428480ca819b18fc3208f011df220943218a2700760cb427684e9065603344fc83cd06de24d400e812501621f6a066c63f0c823c0477c88250c86289c14a803b0c6a0cb4276832b0a0e033456b803101f21f6c11d8af6819b0f64283844106b5032e5bb8b9915ee107c50f409b8c8a190c27684df078e0f0c27b83490a49025e0f78b26812b125447f86170ee2024639686a280930124445887302322112024c04911b604544ef4087810e0ac41568b6c810f2c641578b0a80cb3a542d04049822e044c47d404785620792020c4fd0b1100ee31f8645065a00ec272832100822234780814e808300ec31f864509da0cb4195832706420c6402380d9009202cc75987d9104601040328059147203e47808a70808313b401d804109ca0e7c29e863f0c861914511832b06320c84193804701b201247598823052a111419680b30fb2190451282d5092a05e431a84e909be38e430b87690cb61c943ab85e3085e286c2108423150e296404f84d68093010402380d90c8218fc3228a2505aa125401d8643144613b427283270632009c0488a17009202544118445052a025c04d81f506620e7c4f9853d010e031e00a8284813713b4195832d007618fc32281790c82289424a82d5004e024450b80490136050402c80ec81371a8c33087710d3e196c3ab863f0c8a009c0488a17012a208c3208a25092a0b543218a23088a0a5431a87c90bc5025e0bc80ee812b0124020804701b2190431f8645144a0b5424a81790076190c511863509da13a4272832d06560c9c190810b019602d44d1813f0d421a8c32e86610dc21dc404d8617030e14f410380f28093011c06c86450c7e13a426f832d064e0c64088816f11fa045451080c700910246020804701b2190431f8645144a0b5424a8643144618d427484e509be0cb41938319087a0244088816f11fa0454510848308fe17ac1f786130eda197438c83ff016a02ec04b40918c7e190c3228a23087a1904512804701b20b5424a817909d20cb419380f11046042c05a80e88083011c06c86410c7e191451282d5092a190c51184e9065a0c9c0488111012a009c0668a1701e2208c020810a81e310f40bc8295017603be082874b027d010631f86430c8a288c0668a17087a190451280950122044416a849502f204c431a80b5027e034434f80410086196c49880c90eae0a4c2f340cd812a0244322863f019a288423b804701b2191431f84e909be0cb419383190022005c0b9842d11fa286c06e8823082a042a04ac6450c7e024408880ef012a285a077c63f0c861914511832b06320c84193804701b23acc41184450c82) (ReplayFast.packedGroup 6 0x1cbc26b46cd8e52135a35fc72709ad1aee39284d68cc71c8c26b430f8de60c3a323c6f1061d003e331800e8003191c00046578cae0002324c64900011ace32281630c7e1622053c17d014d05a60bb81688ad314e42b440cd82fa0332355c63d1e21028e0b180a281630614058414b8302052a0a4c181029105360c0814c82e705fc0b945a98c8a16a22d3c6450b4d169632285a4821f060c08746338c7e18ca2f4c6430bd118c631f86308c5f18fc317461d8c821872351c75b0d7d1a0e18784d71d961bd233cc6eb061d199618786f70de90f2e1e283cb1b7e16dc70243cb8b6616d46d443c58b5e16c42d68daa845f0f2c26e83c4845308a418a822e8cbf16c45a8417189be13b41e48bc5157a1a140b8465d82e208ec0a1464f8eee1b5a196ce1b0d5505c60b886430c7e0cb22f2c68507462ac22e7c64f0001172e320863f0c0115a6320863f0e75142e3908678887b10941a141b18362032220dc5af16e90de60cb85c282e3190c31f8281142605c2140c5d30bbe26e20e4c64503920a04286850913cd0a063228643141a142c4f441b1836213620b1ce3902c506c62ef865e82c710f403a84f30c8218fc195831902c613f4280822d0362105c37c828103720de40a18b491746068c35987650d8a39e415086010e2d0de60b185011c610a0621e81630a0213f437c807506320cac11684f909e60c9c1bc85690b962ecc2e783a7172a0e1c20d8bcb05021cf45b482af0cc91716321863f167a2d242e785e50b89173e3228643120e261c28489848b9715a41bc843d02c6140427e86f9036201d418c832b045a190c31f85cb0bca173c4cc45e58c8a190c2e985651325172e321863f1316174c4c345c580762664284890e8ad30de421e81630a0213f437c81b1082e01d418c832b045a13e427986410c7e0e841a3826d167a2ecc0a1826b034e1aec35986e90eca1d0c362856f1cf2188415087468363058c280832b09f20c9c0d8801703bd106e23d8e28836310f40b1850109fa1be403a8319065608b427c81b10696106a0d8c43d00ea140418c832b09fa08b427c83270d0206c45d9441b84da239a1bcc16309fa0c0a0d8c2810285058e0b181b1003e1a520d8c32b02c613fc18c843d00ea08ac27484df085613b41e4841b06f206c4181823b0756050c5c0437989be13cc276843d00ea058c27f83c909d210ac19583190456106c3428641070613ec1bc86431df6136220dc4ff09f61914321863f140a282c5038569178a2ebc2ea8509136a06c4493437996ee0eac5d7432d8d46282a138c5c5178909b632186828393191432185ca82c710f403a86430c7e18d427684e909be0cac193831908560a040b18503079208b428286f902862e045a48b6917462f141d5898312c6262c4c38419083609b413887170bca17ac3ac86270eb61dea0b1c319064e0a0427484df085610f403a84f30c8218fc19582250392058c39e8601065a1b34367821102860de41578b68865b10f403a832b0632089427b8327050213a426f842b0dbe1bbc32e81df0e5a0c64193828100ea1914321832d09be16440b989bf13821b54283804b1355197618c83270502136432e871f0b21197632286430cb91cf627986410c7e0c8418c82bb05721cee23d85fe8d9b2e143668bca8d9f1b3c5a4472d86560c9c72e471f89da13a4009836e8e3319143208a05141215044a746df89ee191431f81430b1e2e045a48bb307421c62368cb3507562d12342c6df0da22df2341c6830d0a243428389048e331914321898d131e0d0c2848e6a8e2f16cc5e547138c8a19044c2854113111be610889b08d9f2cd420e8b3889b3190c26c86ce8ddf084459e46ed86861b8670d86c48dbf0e9c1d58b708db72cd413c8aea8dab1f1c03b88c08d9b10745d445c596fa10745cf44d98c86171436684d88da30e945c846678cce2f12367c5c513da142448f469f8d3e1bea360c7530e791af623183768d07191432186828d4f069c329c0010ca61ae2352c00b03211a7e3a9873d0add1a665e2842515f91a5634a869f17011a5634c86948ad3191431f856913051a8e4da85d5140d1a863228643143217544df469f96ea10845754699883a109457945c58c8a171221ec43d0c7e13cc32084670bfe18041908319057211e400d86988cb7107c33b443d88ce1a7c00e84f30c7e190430085ff087a1a841958319044e191427684df064e0c8414082b908f60f0400c859102e226dc32d89631cb22e52350cef5060519861d082090b1d10f627e84f70c7e13cc32085ff0c020c9c190831905020ae423c843d07aa239c32f80190b231984571859104ee2cc234fc4f308ce3bd434ccab50b6e2aa234acba3083e2c022e2c92d0d9a27aa064c6430c7e00ec06485c50a1627da340c6450c861a02342c5090a1625f2341c993121614344bd4681931e2424284898c8cef0d0c21cc0010df21d94324437986320c9c14084f30c8a190431f897712ea25c44b085ef12de0de42ac896b0a7e10e2333c5b116c9199632286430c7e25b44bb897312e225842ea85651789197e32286430cbe271c4d68509135d19862c8827504f22b9a32fc6450c86245448b8507122119764df89130a12270232dc4e909be0c9c18c801908660a140a146518be217bc73d45cb925224ac283891c8b8b190c31f80c91265167e21282771369)))) (q (q (ReplayFast.packedGroup 6 0x2eaa2b2cbbd03de2cb22a2c0b30c8a19042b289888a1f1f6c04044c98bde236a220c395070508ee276832b063208ac26f83c70476106e10b871286070d4c064423b8712074e10b87c883930e240b186450c862af43e483730df21c0c35481c9175e22940e985271656298c0dc8722839313b426f83c70076394c0e440c9874a019e73a83728077243c4c68e39047638b401d86430c821704322864109da137c03383c10606165c0648a0f13ce151419889fa819339641d1841a80cf019c1d086b30a6a0f2a033c1630c8a18fc1e5853512ea08242c5403b9c5a08ec282816309da13a4033836f1c7213d421184410a6a0c0c2cb803b0192078c36286d50a36143c46e85cd1cb1032600a801112a5019e0338643047619042e180c909922e02033c23b0c8619042e180c9099238b432284ed09be019c2cc89f10bda16242b183a30782279a2ccc23b0c8619042e180c9121e0cac19085970a1216644a3897b1241166626485ed0b13058c27a897d1795019e48786450c861904195832113de25144fa85990b2e166c10185ed0a7e01444f1806900ce21dc3e8849505aa184c3b3876f0eea1f5c31280a5095a192a264c64309d2137c2ec85cd13da10ae71c842a8193243c31f832b064203244bd89488477058c322863f08ce08ec29a858b0b1208241d0897516aa3bd42db8b88847708ec4a684ed09be0f043338e2d099239641d1865e8993243c3228643141a165c4c6423b8476132472f8b58899316bc4c0423b84760fbc264497d8a6a2f1211dc94d06a6141419583271dde263c11d81c912fa03242ec834f09b10726282897f039108ee322863f074208ec2c7801d0046264637c8abc931f14144bf826c931b2ef42d88b609317173431349878e5a1aea4a6c5070076108c0b185cd129a2f2c5ca8b8106b2299c27a8e690a6a0e245e28e59029e085c0088ac0929b058c28384f5007617342118353179614d45e2894d09da137c00e83c6929b14144bf8eef129926062db8b6892ff0cac193897d802e3c1a3a2c7450cc3191431f81e30cc20dda4bdc19703fd25d6320863f12e925de0e081a292eb17fc3008455054239ea4b9c1cf033125c629784f48f931f241b9496d8036089a2e5c77d0b3915a619083190b9615a415c496b82a602024b3c1c10349258610c81a2921f119c298816309e9231678486ba902338bc36545658aca26523a2c3cf03c90d8e07686430c7e266401d832b064e1424283890f06c625fa306c81101ba2312119c02303ad049611981250e8a1d3c3a887750cca1cac306862892bf194c0d2495d874e0e8c5564953842e084c55249518cda1bfa153c6450c7e0a9a3bec70d0ef908ee11d86450c8618fc4c985651331253e29884f4854f253c153893c929f08ec322863f12a2159c4a9494d84da08ec0e443d580360f5249cc93914ba07045264939837e071459e49378a660e0a49ac7710c2d0b6e0a4814d05b6034a499c2df040508a60118228853b013414e810e9263112c2238350925f11e41fc492d88720cfa495c3a306e524a657b8af5065d249e3098f0912f1247e671800517f5150e36087070d8e0e9c10b854303c5247673b81e4922f19c432649158a46171a488c4f709e9243623c83fa8e9707a43a5490b8486080a08ec5cf0d3a0472484c2d9047e0cba483ca87150a0cba482ce7703c524062d5824b066a0f9c76b436386c6077a47fc2470b4d23f676385e688cb3a3c23248e782a2039a459c41d0681223e75e8628911b0a640ef45ab8b56092c1238198911709840cd47c98f921c2a2a1c3730a8615b232cc6590e8521f61fc83f7085211aa439ce2303211c761d2871d067d0ebe22a83ae90c7101c19b446f88aa105c1fd446b88d611bc27840ab815601aa422c0050b9d209614181b69047165c2884147825206040a384f08fb7142c36547d986da0cda3e6c279034d1f2632c81e28f8706fc3914777842e078a3b5c0070ca91da610881a68ecb385c0f1475d9cc2078a3adc0090ca91d6622a83748eab07bc0ca47538422078a3a6c35906811d260f487490e9706e40cc47498712150c19a83530a211d1e1d28e3f06e51cfe07c800501ca1a342e742b7800a195a15ac2b5056d1cf629a86070c0a18b430d832e8e7709840e6819a87d30fa405842b7856e0cba398c2a103c91cbe3ab872d9e12184a394c0050ca9018604980608e4f07bc392c1c50e47001c0c846ad84b21ab40ca47218126000c326867100c11c7e395877e8a9307c41c585488c970e9432583408e3b0dcc38bc3530e2b0e2419a470f8c92386c1a046f78e2a0ec237ac14502591bce1d283428d9b167438686cc8ad7105419c415f87b6057a169c56b05a502560bc80948de318e478546ef891626022f2c5630bc91bae76f8ed28dd3058c7364161887e0582092c63d02491a86350803a8bcf18ec2f3414182f20502313c6370c4d18a631b86288c4b18dc31245e38c76178a308c6390c2102a60be80a8814b05f405245a18c7a1682082c17b020904060bd810081ff05ec07f410382f6040a309c6390c25185e31c86168c1f18e430746158c7218522cec63d0b39003e37b800e8caf1ba432b468f8dd21a3a336c6e90cd919ce39086728dcb1d3438746df8eb61c7236bc76b0dc91a7639f869c8d131cfc34446718ea619c236ac7650e6119ae3b2866a89af) (q (ReplayFast.packedGroup 6 0xf4059858f01360d3c38881df050a021c1088ab903622b02043cb3d03622d2201ec03b002e3bbc04186450c7e0cac193803d01da2cf40ef829304da0d242c785c5168900f601e81e903c61b14709803b002e3bbc04183210656243c0ff8327010e077c04482930346069c1b181c30bbe299a044c6cb14ba1ca47818ad6810f00f40f481e30d8a384c0b186450c86028a01dc083007a00ec0448019010e082404b40a38a4e06e40d1409783d2078c3628e1306560c9c1908319012e2cf449481a704f22eca04bc3210656243c0ff81630c8a190c3208170810f022400c803b01060c84195890f007a07fc0f481630c8a190c320863f024a025c2c5858f0a6a022c04386fb01462ddc0b8c3790a4d028e0b186450c86028c292814386a60cfa051c32b064e0c8418c8929087a2eca043c03d03d238b4363870703ca19841508455025e021a04bc1251c5a00ec05181630c8a190c320863f09da137c1e08097124a248c293852503720d4c0a1833f0df61b1c38381e506ee0a8422a83cf0c062d320a1ce0f0426197a04bc6450c82025c4c44125807638b40b186450c8618fc1d0858f1232149c29281b906a6049459a89231d0904961d186668147243c322863f17562de405183a10b1e0f32051c64502c6190c2928353121e2d0431f86e9067e1d8c37d858b0a6a1b1c383874517810226041803d03d238b448781630c8a190c27684df06560c6411283c3014602cc0f186c50d96386c70987090112149c29281b906a619442a2895d012e0cfc5bc40978f9214fc4c24089807638b45bb871d1571020e190832b121e00f40ff81e91c5a13b42748023002a006c452803b16ee0dbc55c83a50106082438a87c8810700ec5bb8e2d15720e944878bab09da13a41b780a3175e08ec19a403d921e13b426f803d01060224011803b0786025c0cc88a503562ae45d580a30d0a106c5d740978112008c01d801f010600f40b186450c8613a426f80970a4e06bc0d58433014613b426f83c303b219740b84089810600f40b186450c8618fc1958327063208940448417024a075c29380970076008414281d9028606c405983490b1d0766487856483af058c322864306560c9c0eb82a703b104961958327033218940cc808901060cac18c8225007a243c27684df064e00ec1e180a3016604940ef823316f22ab434287128467020c1958319044a028c0598089082e0a3c36782710bca1ba2092c32b064e0c8418c801303aa24a45bb842517650226092819903720222092c083007a058c3228643046600ec09287b3012d0a9e022852484670cac18c82250c8a18fc01080170466049414980b30b1e0d3c38884d8852709b41a686808167254c4c8408986560c9c0cc86250332020c1958319044a38b4487803b014602240ea8ab917562ddc4928e2b0e8d0226041832b0632089405184ed09be0f0c0cc832703be02cc149864502c6190c292835306560c6411280a31c5a243c044826b034a03bc35a8b79155a150c5be408986560c6411280a31c5a05c410980888527243c5a08aa50da21c62147c32b01060c6411280a3121e058c27a83fb1de614ea059c4e909be10aa041c03d02c6191432184e909be006c00e8019002200ec092819903720f54041852506a610cc48786430c820c9c18c828505261a84153828f1682150405985cd14390a9e1938319050a1a84487864116f21b6c2a089c285272d245c0828f8b2203ba092c1630c8a190c1958327012e075c29340898c8a18fc0a18b4917021ba41d0858f1cb1020e00c801d0c1500f6716890f02c61914321832b06320a4c0cc803d0036007400c801107aa14940928209044e0234044808303c61acc36585350e120a9c20b869507ee0fec198845500de0dd4211828e854f13a41938ea50c8618fc26f82a7086622844ad8957100a24fc06d85d516010a9e193831904fd049601e8011003a13a432281630c860a4c0cc83d50a4a0d4c19380191d4a00ec00d81b90c7e192c15385630b16163c29a808b010a13a426f8327063210cc14281250c1738e434a41258c8a190c320863f0c6a22843dd895b12b2255c4aa8805127e05dc17b84b507ba08f422282951d2e036c092860b16090a9e27684df0782248c1538667968a2bf432fc69901de09e45e2464b9c5a13b426f81e30d8a384c32583c1054e19460d18b448c9718fc49e86411276243c0b186450b16163c29a83a10f9219447158bc0807b0a4c0cc832b064e00f40118625802e03b40ef429382c6191432182930c4a00f455080231dde005c1198b1d1492149c1088b270386240a312c1630c8a190c195832700360074008803b03ae149c593429382c6191432184ed09d20cac193832106320a4c00d801d0032004401d8ea503ae149c1b78939125229743fe80f915ae166e20a83368527058c322864309da137c1958319007a008c0108eef002e08cc0b980b10a4e24e444887b5120601dc5528a3d03931f0c0038e22807b38b40b186450c860cac1938321063200ec01e80a3041208940d58eed03c6149c49486c515722ddc5d98e1b074a10f201ec4ed09be0f0c01d8e2d121e0cac18c859b04562af45d78685007a0a4c0e4806e8bdb277408988888bb307c43e4459b89da137c1958319078e08ac15345999d8e1afa2c4c14500e108ce1958327002e08ca04bc90f012e) (ReplayFast.packedGroup 6 0x604332830f0e36024407880a304be13a619888ec854714e427a425f891e1002050c715064a06140bf817503020ca40c1883d0f3e0bac0508889054616ec2dc885b01ae2204162828d017a10fc51684af10921c4c442823d0246059c757810504be009c018818709d221d2257c02f0472190c08242a389ce0c7c0c080a1111218740bf883d05d61c542778329110e0a5422285271dae221430485f9095e0b1c16282a3109e216c2e888490a122d6a2e8c31f065225ea257c181030a1e7c1ee823d088a0a5431d81750cca19e418787610da6193c06585e70b8a141c43a85d1030206143cf817f107a13ac27784b3095e056c43f8883014e0d14013836e8ba3138418b86330ac606040c2879f047a05fc41e83250ba2218435f885702d201dc10e80d9033e0a1235fc58509e918260c081850f3e0ca427780a111121c544438295088a149c76b8885047a18ec0bf883d05d60d6c0ba8049096a0a9433287811315149e0c088870c76139c18f861d02fe20f417581850f3e05d427783290a0a0de42f385a70ec2221411e8665058e0b14427885b0a7e181c279897b0a4d14fe27083170dd102860bf8181107a0bac0c2879f0e2a13bc30482cb0d7e221c14a84450fa2180c29f8505014208d4118823d109e215c442857b11fd028622282950c7205d4050453f8c120a5422287d10c0618e40c081850f3e13840ba84ef06520c5c76b8885047a0f74332853f1d2e1fde2b186328a7f1dcc1ad861103020ca42778ed7110a141c43a877302fe0d6c29f80a30c260604246833111011f4631c8181030a1e7c0bf883d06b613840ba84ef06520c5c5df862f009212d43e885051dae221411e8597111d1f460c08639030a1e7c0ba87d1110a08f405047d182fe060441e84b509de0ca42d385630c5223f43bd46bf8c121c5427583250d7e180c3e885e88fc316f444047d186b606040c2879f02fe20f43da8a69006200bc43a852310911ed600880131586054c58146df809e00bc53446bf8c12138418b86330c5e14d4302427b8dc609ea1adc4e1062e17ac317835a884f1afc36f84268bc705d42f147b3830a05fc3d3823d11a91d8e0bf818111ae045443741b182fe06040d8474582fe06040c187e3022a1fba2f1c72b0ebe178a39ec0cd02660402391c887022623da38cc113092a23e238ac17f0302060c3fb81130fd11c4e27783290a3e3b5a1adc17f03020d6c0244711814e1f5c323435b89ce0c7c2f5861d0e0617bc1ad470382fe06042fb85f103ad17be0bf81810bde06c60d888d88ae30e5422083850ae209c419a444f85fe1614319419183da0642087c44f021d1be610b856c8dd318bc1bc86328db71034208826c8da30e4c1c244d3874e086426945759cc60792287c50f03cd131629886190c09126624c839e87c715d41f185a887ab131431742c387be0b0c1fd83d507f1100e20183368d9f14dc1c344b9869e12e41c2452989f20d8429446b38b6e2d4a352c1f30d491a862db8b088d3306140c0806c8d2b16dc5a7468f8b662a4a342c18502fe0ca418b896d011d1a060bf8183137e23c406d881e8ceb05fc0c189c511e6036c410466782fe060c3f980df11d119862d78a908cbf16bc55f465d883a107c57f4651962e16b458a464b9cce0642322c185030201aa321c1670245190616a86128bfb17f431a463f8cd2000231ac31f062e0aea312c0b904ad187e0c28183037200bc0278a368c1729fc2d88a908bcb07ec0ce4089892e12dc04445df8f5e036c3c84205966e09e4576420184020c7410245d7874a19da21ac23d07ba04f2218c295088a040c4d980a6852f10d426d843082d301dc179816884830a5c12081a903bd171614a85e28b230e5419a458b83ee07e411d457187720e0a2b4c537077e0e0a2aec55d0acb15941d383ab1b1115966ce83a51b21157665c8caf074632c22a2c451089a0cda225c339070a0cd422584b9092e0f841364449896e1122250c5970a8d042e250810a8a83067414c819887d70fac2d4452b83320b640cd451583a20662278c61f0c0d13b607c803889d3148c0f044df88ea0fea224c449027d13661d3837689a70ddc33a8080897b074427d852a88d72c1c0998ac888cf0aec093443d89e6157c2ad83e70b5110ae2048339066e0fdc1fc836b096e04fa211c0e70686106e34786fe87ab111c25e826c879f384c70d83410bae06921e6c27312bd0b7e16f814a815f111c05743798a6a24421b1c4cd09a2134c2f882ed124d0a1e173828712f10d7e24a8f091d3218541588140869f0e4c49b42e185c2155c30e432f8a9a15c42d3432b9dae169c30e85151d390b7616e84f50a6a1872193c47507090c861ce8334863313dc2d1858c8587126424e83f8848b01c4036824501610b062d1855c807700ec48442b580761cf20a3c03b028d0a9e01d887c852700ec235428f80760ad209fc03b027d03ce01d80f284e300ec1af426d807613c211dc03b065d08ce1608311058507662ef856e807700ec23385390ad1075e2f688f88363045443841718d5206420b1c3950551049617b862881db20ec06d87e6816720bc06e87e0814721ec472811313a1026e23c8128812f20a44518117113502261fa847e810f01e403b87c88107109413c80ee807b224c48980dd0ffd00ee322863f06560c9c18c8083007600847778017003a))) (q (q (ReplayFast.packedGroup 6 0x5d40c0831f09ce060c08a84ab0f3204dc024863702d221b41ee80eb0c3a181c29c81550ec616e42dd886910b2035c242843f017a1aec5698ebf08be0ffa0aac4e7063e03ac30e81370c0e14e427981850302028408a879902d221b41ee817f009218dc2558745052a1114179832f0a0e219410e8181014204540b4886d02fe04dc02485cd02a90cbe0ba8b8b0bce11642cc42f38bc206140c0879910da0f740ba85050a4a179c3af872b043b121c2428867066221a2075c0eb030a060405081150f3205a443683dd02fe04dc024863709561d141ad81750362180c2448bbf178e165c5da821d0ec60a542228700843b06140c087990f6a29a4018802f10ca148c42340eb830a060405081150f3205a443683dd02fe04dc024863701d612ac3a2835b02ea0c7c27385630c521dfc167861d036212243958445043a1d8a167c5350c0d08763bc8f090efe05d40c084890c261cac167843f10b216f4434416982fe060409b804901d6061405081150f3212ac3a2835b09de0ca40c185a71dae158c282815d0c52180c3bd8ec702d21d8c389851d0dbe211a0b4c295088a179a09bc1850302028408a879906b605fc2778329026e21b42d38ed7065e15e4429808f00ee0de4561413781d6028427584e1064a0c5c09b820702d218143b141698ac606140c081150f32214c03b83dd047a18f4255874502ea1114179872b0cc6135c36c874f0da6097410e813d02d2029c28480db034a00a432942f3830206140bf831f09ce1224242845710e221a430e85f909ea160c04784071565081e27083170c6504de2708317026e18ca0aac0a10e8a111414a8185030204543cc83dd0c7a12ac2f141378b021afa075c1850302028408a87990e8a05fc18282f702b2055417982ef0092214c42e832f0dd221b43b183dd086200bc2588846814305fc0c080a111a604dc4ec80eb05ee0bcc024832f12dd03ae0c080a110d605fc46984ef065204dc4ec85a71dae05742f682d5092a158c0c1881701d6276c2228295040e06143e5835b02ea12cc02484b50c521dfc3c0872b0cca0f4411889d50afa25ba259c4ef0652169c0c287cb02fe234c0ba832f0af225bc4ea823109660f443414125896a0492120c72f0bcd057618f84e706f2187209bc1830142205c07589db088a0a54103818110d606143e5817f11a605d418f8329047a0f7409b8101059a0b4409a8139133e250c4dd802f12f6246a09bc183102e06143e5817f11a6060417b815902aa0bcc1778049086225bc4d2853f004e00bc120891a820305741ee823d0d060c3c09b813b0196250406681530201057611e815d02b6055c18780cb12821cf2075c2070142060c40b8181030a1f2c0bf88d306b6188c0758291051a246c4cf87130dd2276402483dd096a060c40b818110d605fc46981750b7a16ec4eb85ed091e10fc4c34207814205fc469835b030213bc194863d0c6e18e451a89d9009217b42fc85a70ae613d2075c0a10c86188c0758183102e060443581850f9605fc469835b02ea0c3c4bc89411e12149c48d802f02c2081c4eb45278142190c31180eb030a1f2c1ad87130a4e0f744ec464382fe234c0c082f701e1188e0c080a110d605fc46982cd05aa267c2dd85ec8a4f060c40b818110d605fc4698175061e25e44a08f09040e275c247843f01761a0c0ab810089a3250406584430c11081e2dc85ed092a184a075c1850f9608e411e891b0e262762050c35b030a05fc0ba87150142044c16487b101d61344266843f0886111447688df11ee081c12f83a90cca08e411e88990c8623d21d4c17f051a16f445c425f82fe1dcc2dc864e840f05fc0c082ed01e31ba402440eb82fe028408981850f620b2438a835b030203c444c802f04720a4412f80490c4623d41ee86e911ee142407580a911fa19fa075c291047200bc0bf8181063e0ca402880570266025c08282070d2e061c1d480ea895f0a4411c802f061e12bc06585268c4706140bf87b102ea13bc19485a70af20cbc475808f11620f440fa82e914561c4212fc715052206140bf81130f6208e401782c902ea13bc194863705da12bc332830f02661e0406580a909960f7431488f50ac6169a078c17f0142044c38a835b04be03c414a828d11ee22e438988f5086b05fc0c081130dd201240c287b107ba0b24275832502ea16ec2f4871911f2180c2828bc90c261dbc3b8870d0e56188c21a46e989d6138419283170c0b1ba42f440f18142044c0bf818101e20ba417382ed1162230c02484b1835212c438f858109c20c5c302862e8e3f0ca418b82268963138418f84e7062e18742fc86bf0c650cbe27783290af6169a078c0a10226097c0c2817f0f620d6c0ba8181063e13bc273832901e208d4118823d012e22c447a832f0b4e190c2b1857d0af6237c47580490c0e0f6c258861d0c521c6438f40f18142044c0bf80f111721c540ba825f0592199438d87730fa216fc476848f080103c60ba80a10226097c164812302ce1c5405c80f10209100605d84008fa30284164811306b605fc38c864f8c2623e2321c4ef0652148476b460980620f6c2e8c1050a4f04cc054425f82fe18f431d88f50e2623da078c17f0142044c0c287b10e2a0c7c27784e7065200c446f80f10c7a18e447a832b11f103c6050817f02261c540c287b10062237c05c82c902ea) (ReplayFast.packedGroup 6 0x6143e58183102e0c941948027005e00c448d89cf07ff065c76c81e086b7185c1eb88c480cb08f41ee8064820b06040c2879f10d6074c0228235047a213c2a9840081e315442f7409f82fe06040e98045098a115c05e811501de01242548637030a1e9c245874502ea060c2dc85bb01ae234445a843f01760a3404f40bd83a6115c3a28045098a14f40c2817f02ea06040c18799106203bc25580490c6e0d6c2dc85bb01ae21a442c8485087e0a3405e809f95ba118c2308ad307fe14cc078871b1d7e29bc34d86bb013e04121adc17f030220c417b84ab030a1e643a284eb064a060c0d885ef0912183c3b3876f0eea1c3431485630bd21414355886d0a3e14741ad884688af011426281d30a7a13ac192818502fe06040c1811702321e543ee80ef009217dc25482ed08ae210c16586110ece1dbc3ba870d0c52158c2f485050d5620fc28f851d06b6209a22bc17f030606043ee85b90b76035c41c882d087702f456e440182fe0604442811311e90ec60bf818103a6138418b862f009213ac19285e90e2a01140c281830b46147c28e804f072e0cac01780350f9d0e5e0bf81811092044c44c436389d60c942f481850f96060c40b80450b46147c28e891b06b7013c017832b94d229943108a6085eb074c17a89da83af074c0bf818103ad0bd60bf81810e450b760e9817f0302269445d811510b90b3e02285310c0e138418b894f09fe18ca103c5311221074e02284c502fe06040958650838f14bc488416986520c5c11284ff045505762778329062e15dc2d484fb044d055611e859c827b08f41ee86cc81e30e5c1c240ef89c20c5c31740eb83aa0662022c17f030204ac0228b150b622c22066c3a703a5028605085f30be223ea050c4c911a501160bf8181063e139c1ad80a101d6046408b8045019a158c0778049059e0bb430e862910861de424482cb0e5903be05080eb0232045c066818102fe03c441f84e1062e18bc29a84f5030206140bf879507ba08f40c187dd09d60c9427b84fd09fe16142c185e91056023c41b884100f62afc5558ab71546141c28483cf010619240148430819b138418b8633019a13cc0228181014203ac08c818502fe045c3ca80f1107e0f7411e863d03061f741ad8175063e139c024860705da18745df8bc71086165c24482cb0c262ed43b8877309f613e4395866516962e0c21d844305220a2407740cd808a060405080eb023206140bf81170f2a03c441f83dd047a18f40c187dd06b605d4066884309120b2c30987710e5610fc2228839108216f4374882d00920a341b140cd808a060405080eb023206140bf81170f2a03c441f83dd047a18f40c187dd02ea0c7c273861d019a16ec2df8841107213d414a8445090a17e4395804905da0a9418740cd89ce0c7c30e8045030202840758119030a05fc08b879501e220fc11e863d03061f741ad817509de0ca418b882d058a0a3410380490c0e0bb429c830f0cca032c3c086290ace20ac1158075019a01441cf8203106a016c04b4045814206040bf84e1062e12a40248633030202840758117023205fc2538837095201242738583008a0b2c162884305ba20b2022c0eb0142046408b817f030212a402484a7106e161c41582e90ac6060c3ee84a510761ba44208295030a1e54078883f07ba08f4275817509de3a5c28285070a1220cc4138345008a0dba078c0a101d6045c08c817f030213bc19485a701e212a425380490af220da078c0a101d6046408b813d01e205fc0c084ef0652169c76b815d10860b2c244863906b605d44c3413d82fe060c0c087dd088611144198169108103c6075817f0142046408b818109de0ca42d38ed702ba210c16586390ac606143ca81830fba0d6c0ba84cb07a20f6c41b8833027a15f40b48049105621041768231052a223a075c0a106b606140bf817503020c7c27784e706521d1407588310f4e071c0788763052a055426583dd07a20f6c46a88cf1196169c09e857d0656158c02488a903620bd411882d5111d05560bf80eb01421d140c0883101e21d8c22281c7091605d40aa804909520bce395875f048317342e2415589c20c5c31981c701421d140788763088a05fc0c080eb1062122c0ba82f30e561d7c14a84ef0652055476b85050bcd05560bf80eb0482233c2b181c701421d140788763088a0604418848b02ea0bcc26b869b04ba198c7468295030a1e9c27584ef0f660554304832f1196009c1b7833b09fa0ec403d88a90b0213d2197c69b04ba1742179c0a102fe03ac25388cf040e09062bf858309e9055628280eb02fe02843a280f10ec6111414a81811062122c1ad815d03620b54120413d89de0ca42bc85a681e3071c0bf80eb01420604179813d02aa12a407841c782fe03ac0c084ef065218f431b88d5009214fc76b413d82fe03ac0c080a10e8a13ac192843f0886234446586e900920cbc2f481690f6605fc46a82f3030a1e9c19483170a0a148c44a802f052202a433f80cb0d461d3c0e3813d033e158c2b3822711510cbe0bf81850f4e06044188059066223320b4c4ef065205a2179c17f030a1e9c277832907ba0f6c46a88cb02d3147476b4155814205fc0c080eb1062122c0ba872b0d761dc475f80a102fe0604075883109161d141ad817f030220c432088d90b7204de20088d081d702843a2818502fe)) (q (ReplayFast.packedGroup 6 0x1a4c78480a50c2902760a9815b1036040a04cc181030a1e7c11c88490462215c11a884f03061fa419284ef0652009c018809d013221d429081e103be16a40fd822314d502560bf818100e620f40c187e9030a1e7c43581d3008a0c9419480a10176054c0518307058e0b14427885b0a9e16ec17a8445012a040c013802f006221241ff8874812b01140c08073014202ec03a817f107a06143cf807710ae01e443f812510d6028c162885b0b760bd40e982c7109e154c2008049026a056c04a82eb0a7a1a4434b87750e1a04e42d08509072d028e0bf818103a601cc05080bb00ea20f40c2879f00ee215c03c887f024a012431b815310d60bac0c187e902ea040409d82f50146048c0b38103087e16e4440413b888a0a5410d412586520c5c2c3822a820304d40c0807302fe20f40c2879f017601dc42b81d302b601d4050886b05d6060c3f4804509c205d4017884902020bd431d82950cf2048c3ba8ec7024a14c409c8049089e13d209cc18106520c5c31386290baa158c43081a9045904d60c0807302fe074c09a886a81770604039886b03a605fc05d81358bd603bc2fa804881770604039886b03a60a940c1818100e61fa405081850f3e02ec0178849006221d408082f5052a18ec435817f107a009c175804509d60c940ba84ef0652048c76381250a623b641b781df0a0213d2092c183030201cc3f4810105ea11140bf81d301de17142e680488203060c0c080730fd2011426285bb0b72216c44080d7087502ee0508095030201cc435817f107a0bac0c2879f008a05d405380cb01760bd405185bb098a216c51a82c5061d02ee0c0818500e61e7c04a817f107a060c3f48325062e10c406c80db05062182051c183030201cc3f4828d0b76216a050c095030201cc0e9817f030a1e7c0eb80a1092212340518881020202ec09280a68177060c0c087e9030a02ec3cf4125814a0604039886b03ae0b2c022853d026a19f2080c17f030201cc41e81850f3e0ca418b807500ee215c1158073030205fc41e81850f3e01e443f807710ae074c0808049014a025443580450a7a158c2be81250b96100209acf090c2104060c0817f00e620f40c2879f09c20c5c09a887f020201dc42b85870e3e0b3c318410180e606040eb80a1091a22040bf81d30922028c43582cb0c72025441e82eb03061fa40c2879f02ea040209ac18100e6075c050848d110205fc0e98491014621ac1658639012a20f417581830fd206143cf817500f2040637482f5052a191c3eb80a7017700c419888748143075c05080a58bd6138418b817f0302074c0eb807310d617c4317804881430604039886b059618e404a817f107a0bac0c187e903a6011429e81750c2a1dc43b98665052a0a3417a885b0dd2012425a872b087e1f8204ac18100e621ac0bf883d05d6060c3f481850f3e074c022853d02ea0ca426a84cf07ae0f741e880a3080221fc2aa854b0aa2075c42880950c2a1dcc3328291052a212417a851f061902560e984e102fe060418b85eb0be201242bc863080e7074c04a80a500e60aac0504073830a05fc0e9809502261ec402281810c7a18e420088f90aa2154c472807300b228a2052c18502fe074c04a81130f6208f42008045030208d404b854d046222c40ae84f4814305fc0e9809502260b2438a817503020284266843f088a23b417a86e907520124332825f0b721c0a050c17f03a6025408987150302028414a828d05ea22e437480490b76180c38183b1086a1002050c18502fe074c04a81130f620b2438a81750302191c3328979061e1b94386877309a2237c05d84af014a02843418493091e13a405140a183a60254089817f1132237c0c287b10592011429e84ef0652131c080859d080214842d4813503ae185405085790af607d44754135830a05fc0e9809502261ec4022853d0302154c2a8809711ca015c1c6410180ea05fc0e9809502260114270818109de0c5c2b183ad11d60f241a2834711de12b4024894f0c6102960ba8095059225e405d86650ee6191c38687d7030a05fc0e981130f62011429e84e103020c5c09d80a5098e015c02c80970146155c2aa81d7080218540aa85eb0142158c31840bb830a05fc0e9809502261ec416480450a7a06041eb83dd014610042a8855503ae025c02b835e812b074c022818502fe05d40c084ef0652060c46988170f9604d404a80bb05ea18ec22284c501de012417b810113b204e428285a90a5e0b344ea830d87c613d2166c17503a605fc46981850f96060c40b80bb05ea18ec2228095026a060402284c501de012417b810113b212d429e83d100f204ec11a89430aa6075c24a872b126904ee32386830fae04ec05241398c7614f437885e713ba1d842a98665046a250a05dc1d30c86025409a81850f96060c40b817f11a6011429e81750302131407780490c6e02ec4ec823d02021994266843f0ee6275c30b85b913b902ee0bf818103a6011426280ef06c6012204ac135030a1f2c0c1881702fe234c0e980450a7a05d40c0830d052a0a3417a899f0dd2012425a85bb0b7a075c4eb8495087e02ec30b80950ee2015c02c872b1286028c1ee855513b104d60e98045060e0c241688139059a04d416a8943133e27742a989d908ae06143e583dd0306205c4dd843f088a275c2de82f488af250c022854f133e) (ReplayFast.packedGroup 6 0x97a15ac655055a0ad2180cd15077e326217ac42504ee108a179c47b070d0bc6006825b03250bae69d82e18b62351216fc5b51c050b7612d81ef055a15d2167c5b11bed06460038190859b3574165c5b11ae50b1e6ae85b51ae90ad636581e4855707bc152c6550d961d4a14ec1ef0ea50a561d08676843f003410f429184e6259a143ce1b02f909f615681e484bf16bc6d8425d8b5e36da120c5b7047316bc6b142318b623322116c5b7195d088e65a85b119b5087e12d8754843b08742d885b519c1087665e85ad1975086e65981f58b6233520f0ccb303bb16d466b41db8b5e16dc65d41d78b6616dc65e41d38b6e329a0d8c45f1cf906b66e985ad1ba102662b6809912ed06a66fc85ad1bed0646711872682fb107c1a141678b5e35a20b0c41f068101c620e834280d701ac1f4807082bf087c0db415b865a0cfa0aac2df00dd033e0c18181019d04f610481b68277084c4bb4139892e12741c241378cda1cd205cc47501720b0c1c3413588be393a092c481005d01960be806482470b14143411788960e0a082c02f0569040e221815e8203002c0c840ff872612e2030c00300c103c629986d081df077419181da818f0da420140bd8a5e0c62057c4b7015d02ee0f881e2817314e419340a586020f52051c49f05c10286229829c813f0f3c289409d884a0d0204cc6c10d69025e11f8224812b07ec0cc4073998633641d18ccc8093040c13e86e30d210116279838f066a0f841c1402f82fe06040e9809d009201cc0178119022e011404b8095094e20dc04c894f01dd026627083170b0618ca04bc5eb01dd02560e9802f055605fc0c081d3013a012404a8073005e045c0c181190fba11140c287950c76011429e84e1062e027c3a880a1012e0b1c11a8099099e12242438843106a154441f87f70b3902663b9853d02fe05d40c084d70c2a026442140a1830206140bf879502ea028426b83d707ba20d42aa883e814305fc0c080a2813f02540e98073005e045c0bf8183030204643ee8295030a1e5431d804502ea028404b809f0147122424388430aae20d204fc1d3030205fc039802f023205d404a863b022e06143ca81830fba0a540508097013a012422280450a7a138418b809f1086154c41f87f70279028616382350cc9027e04a81d300e600bc08b817f0306060408c87dd052a11140c287950c76011429e8175059618543328771047a08d4395883f012e0f5c2aa8834813b02540e98073005e045c0bf8183030204643ee8295088a06143ca863b008a14f40ba85f709520bb404e884309120b2c30a87710ee61cac33283d707ba08d441a883f0aaa025a04ec02f05da01cc04a81d3022e05fc0c1818102321f7414a81850f2a18ec022853d02ea02742438485106a20e42a88557107e025c16380650a0e0cc4419409d808a074c039802f022e046404c82ed095217dc04a817f030606043ee84450c7605d43318775131502660c0818502fe1e541eb83dd106a154441f402f812a18ec03981d3008a14f40c2817f02ea06043a28445052a1314017811509161e9c07780490952027401883db013e02643958309046a1dc430b80970aa606c204ec07302fe06040e98045098a00bc08a80ef009212a40c287a7091602543a284450c7605d404e83d705e5027603981d3005e04540bf8181008a131407780490916025404e8744813305fc0c287a702ea23543d983dd013102760bf88cd11961114050875706623afc09b402f83a601cc3a2818503021e6404e803110ca087403981d302fe060441881850f321d1402284c501de012417b84ab012a0a54222863b02ea00bc050875f0ec21cac33283d707ba219c43685550aa22142050c445048100be0c081850f32074c0398745013a00c4432802f108e011411e8235046221b442588530a421534051409d82fe06040e98045098a03bc0248073106212ac0c28799012a1d1414a84450c7614f40ba80a5017221b404e8309046a212c2aa855310ce0d6c0d8409d830205d43a281850f3205fc41884ab017221b417b809d07ae02840788866817308f41ee809c814b06040e98045098a01cc243845908b6219c1c98b9681470c94194802703be06b427a409d813a135c12e80a6814306140c087990a7a05d426783d710ce15542a88851036219943b98614813f00c41ed8099865e135a04ac0a100e6074c04a811502fe045c46b848b008a14f40c084ef06521314077809f009206c425485ef05aa185c3b3877501320c143d986290a3e158c2d44099812a074c0398117022a05fc46b809f03620b5424580450a7a185c3b7870d014206143d384eb064a17a4282851f0132168446a40a180e6074c04a811502fe045c46b81830fde06143d3848b008a14f4192817503020c5c44a8291047200bc26280ef013e01240d886370bde0b5430b8a690eda1dcc0b3866502c20bc446882dd0b7a22d405c80ff01b2031a04cc3dd07b6235428e88ca812b01cc0e980bd02fe06043b18119108101ce0e984eb064a06140c0807310d61e7c04a8239047a2124200809905ea147c2f44099808a01cc04a81d3030221ac0c2879f047a100404c8239109208c442b830b02fe20f40c187e9064a0c5c22280a10206036406d8ec910c102860398095020a075c0c081850f3e08d4427804503a621ac11e84010aaa21ec24883090a7a))))) (q (q (q (ReplayFast.packedGroup 6 0xe94599875304221b2c38480870f461e5c065837508aa04540948b0c819707a41c486991502017415240878ea61b2c3848211074a05fc0c080791056021c1ba838900b21a64540408788aa0a9402985e7150100c60f4811302ae050c72287c906e6021c16482e90422083438287071666386c01880530c9900c60bf81830dd60cfc517818502fe05d40c1835300620f6c52580a9009e032c0cb830f051a22da0a1c157030605fc37581e907121a6402c8a7d15021d4c10886c51c36384c0a1415782fe060442a8077106d044e0f4818502fe06043e087ad0f360844599811307121a6453e805d02ad044e0bf81811c8a0a840898127160d055e19a8353125901460fe815703f61384277800f07821a141948317044e07a40c2818100a217441028b7b16862aec54683a50422172a102c5d106520c5c11381850302181c1028aa314d6084c2e5c85500b21f02102c329062e089c0c281810306085c0f1885510121f0436280591c36384c53e8a810287068c0a1861e80a3138427783c100a22e3a0abc31f0652080c0c2818100da0e2427084ef001e0f043428317044e07a40ab8b7b171e172c55d415789c213bc1e08051019a17345554051830a05fc0c18b6f166e2abc1d58219054a20243e088ad0eca00a406d8a5500262bb2007c6130c0a3aac19283170c26008413f831f057200bc22a83290c2a080c0288205067607f40c381e9030a05fc0c084ef03062e3c5a18b6316262bec2d3827d055a09cc36586c90f8a203445d885d134e1c2432a8e5107ba00a40a981570c4a0ddc00786f68c2b184c3028205129e13f45b185b11785184e10281e90c2618545a18b630422078c3628e130aa62f0a30bc9630f7a01e445346158a9a3aac2b146138a9a0074308c65f156508160f4820500420074308451389c20c7c27383170a2518465518aa71536084c13987648c1f13840bf818109ce04a44a7847c8ac71384273847d0bdd15360bf8181063e0c5c04d8466878f2a8c5538a9f093e2a6a169c6b3170d081627785630652008410285a911fe13e42a684f4840b0c5c27085630c66085c2778075078e0ca4113832502fe060c1428205101222b44b180db15fe2b8413a8ae4840b0c9418b8285030a05fc1d382d3172608144b4460982a605fc33388bc8c0f0e8c1d38aaa896720440f143078a6212ca0ffc211060d07f60ff8329063e1a640fe460589c2139c24185ee83ff0ca418f81ff073a07f2289c2b90a2518062db85ff8b622e822fccb230b6e2c7a2fbca570b6e293a2fac1c503862c6a2f9c02f063e0c5c15c412194fe29cc53b82ad024105be0c2817f02dd17c610881a28bdf18d401740cf84ce033a0b7c8ab02de1efc03e87a882df06140bf816e8bdb1154150802e8bcf13ac270817f063e13bc18b802f028e0ae22f1ce4d06e5178610985d58eba1f0a2e8c5cd16f6033455545cd8b962aec551821307461f222e5c3a5019a1f241088b428b8b0ae4017440f881e104c13645bb853e090c0ef45b98a8a17a22d1c2b1055e34d2279c4f30ab1167612189328107070c1ac80828b33084c0d144978c3214c426286010976125c23f444b8896078a2c3c501052d161638686e6889311241fb445183a2066a14dc5c90b82114414d85e88b070d644964449866e0ce422483f88b0316bc61e457f89f213d22bec1ed054915ee133819a87030f841c04039800a00e2032c63d00c913b600284ec817314e405c40ff8a6603fa2bcc2a102a204ba2bac6190bfd15ce27d82a28aaf07540cd45558c323ae22a9c2750ed106c61d181b0884714e421142f38a720bca0bdc2790ed105e62db83d0818705e40bd80c28aa31ae44b0454f8c3215622a5ce490c9114fe29f85310a66368229fcdb90a72366a293c45f06ed149612480b08a47194c71a44b38c3212cc262451f8ca61da228ec2751c69039607c80e48a2711fc01745078b6a378a15ec5b5184d049618b84e7063e0af409244e98b6216dc6c344e38b6e100226ac15309aa173a090c1530242173a26bc5af1b75135634680e6870f14e41c3438189c613741f28481070113462db85b31b79132e10986550d721b2c26544cf8b6e0fa2266c2130997078c3a581a2899316c46124485890a365a263c317064a0a0a25cc5b11af512de6d085ad1b3d12ce2ff84b185fa18ca257cda7095b16c470044ab8e6e0002254ce030b5a3802253cd630b5a359224fc2ad04e6386224ac213092709cc353449187a2362a247c5b70b62374221fc1c1087d12362d78ca0891716dc21d44898b6e07d2242c5b11bc1116e2d88d6a88af16c46b4444f8b6232b2225ce8b0a8d11160f781e28887085c0f3443f8ca6258221dc5b11bf910e61d38dce886b16c46844431842225da211c47b0709100e2db8d8e880316bc6c143ff8b5e34da1f4c5af1b3d0f8e2d98d9487ab16dc1ea43d78b5e32ea1eac5af1a790f462d78d92879f085c48243c98b5e325a1d8c5af19f9048634e8120875b0ab470643a983de09f201cc35901f2070c01c4135871604d21cbc3a51cf90e360e0887286c70e9472040998b2e026212bc2ad04ad0d7e0bc817b01810d6e21c8160868f1c2c49543458ce61aba197c1f100c50c9e0f881e48633002c0f68e20861b3884185c6cb04a60792184c29103821ac435482f08203070408043078382192c4bb43058b6e) (q (ReplayFast.packedGroup 6 0x28dc00b8a81083e101c542405d82260814192817f03020c5c02e8005146e005453e8a7f04fe09cc41780bf117d01760898325063e0ca418b8a6f06c2241c2108a9080ab044c275818502fe0604277800900060154198805d069a0dbc00a80d706c22b3431c8ac881af044c06b841b95a2107c56a40d78302060c06b434d8302060c00b8a3f01af099c06b405d840a131a02ac18502fe060402e879500aa20d202ec18502fe017402987aa81cf193c31d8009069a0d4c089820509d61384277842d06de0d8400a8acd15a22b2413983410836039a327c647040a13ac270864b000a28dc00b84328c970c9418f8329062e190a323c113040a0c940c2817f062e060c3d787f5005228dc00a8a7f04fe29f413988c08bf317e40058317064a0c7c194800d0c8729bc1b086418cc2241a2fcc325063e0ca418b8a7b00122b1c1b085f88c7706140bf81810f5e014c41d40c181f2211434480c08c7309cc41780530f4918de45780db101518d608e863100b2017e02f87868c6306140c08183023a1f7c02d87828237044c2e7869d023518960f7891c8c431894310411d8302060c08e87e48bdb2b542db8acc823b06140c1880300ae1e3208dc153023617b408e462983d21552312c18502fe0604312883500ae1eaa312c18502fe060402f805b0f29188e0c2817f0cae184c385820906ee0e840474621830a05fc0c0889d105201643d0407d80fa184a30fc18503021f4c4a5805710f118760c081830fbe0164401461783d2247230ac2170c2739dc0f3460f8a5e3a8208ec1530239182658382b116950486102812114d5181e0b486768c0b003c0cc416582ca01fa286c17f0302143409445d988ee1762300c81301ba27022e5c0f70c02172c10c8b128c0306140bf80f70c12054c2e5807b0f4900b60c2817f03061ea40168784822708140894097812e2d1a2fdc2050cba05a457740378c7e00da2fac6a1161d179e1d385268bb305fc0c081288ba32c345688133150117362e685f5167517360df81c31649081610280868b9706140bf86168b3f1e743dd805f0fa915de2d78ab282af11541ba83770742055a012c0251cf1144e1c4838b0aaa2d7a286c47704d711ec1354205840a14345ab85af16cd1436102845500422d3c27b8a7f0a1a2d4c1b08acd00120e5c00c8aa68a1b081423a8b6b040a16b45b344f7830a0604279c0e908cf003c32242b9863e0c5c23a802f0a9a0ae21edc25b1cad0b261648a3e86c306040c1840901a10ba61c983348593000c53742bb89f613d2146c3a300cd0a2e1b0833684d704940bf8181063e0c5c233420d89ea14e4289412589c20492102c5b50b6218041028bc9080e38cc1fc841708aa11d45c9836300322afa102c02116fd07f60028009146d05be1c582110bb1055e0c2817f02ae05bc0fe805f0f4201f43db41fd830a05fc0c0879700fa1e520b7c17f0302016c03c80591051055e018805902ad00c60c281810f72017c3cd400f801e006c0184169883e10945d0415d94aa03e4569414389fe25c2067ca9b14761cfc54b4031801e007c0078023062e00c419480cf045605a474e40cf89c213bc1e18317064a0a0c01881fd001e005419481a70286033c27f85350b1a057476b860f0a25050e27584ef06de13842198317064a0a0c0a18a9b14762a9c55f8ab704ee10941ac89aa828705bc1d28a5502862e2a0d3c1d109f606da0b7c4e109de0f0c275843302de0c5c192828302862d6c57a859f176105be18b83250506293c521859f14c9033e27084ef07860c5c1928283169e2aac5bf8ae916f6033c13b821712c5057627584ef06de218a0a1c4eb09c213bc19d835907860dbc0b741159026203c2e9881482272b942d88afe81ef09cc13c8b66819f033c5b7860716f5033e1d283ab171d014606e8676806b1d4c012ce150ed1003e0128019001e2cbc2d88b46806318142a68562801f003c0188b4f0b622dfa018c02500620144043803502fe060409382a108aa07a40c2831f06520a2c0f283890d961a64384820306ee14bc1d0808f019e15642bb84f4819f0c7c18b85fb057500d604380250022003c018805103fa13ac270832509de139c19483170c0a11fc29a84f509ee077c1b785e9050a10cc0cd83f7019e03dc01a8adf055a2b9201ac183084a09e440789131356270401a850d14b503de5b382ad1629033e22a81e9030a05fc18f8329051607941c486cb0d321c2410183770742023c0ae85bf09e5025e1398b668063009400781fd030a05fc5b780190062082404783a1002229545768097019e2b4a04bc2b7000a1bfc33b817d082e38cc5c34031804a2cdc00c8aed1c6e1b1470981a704e62d4a012c031155e2cdc10881e903c600c45578b370422003c5b78317012e06140bf81830d8a386c7098769034609ac0dc811314aa009407b8417068200d40198788822706140bf8183009e0d4c009834115da027606f80e10fd900c600784e109de0f0c18b809700a207f40f484eb02fe060418f832900622aac08983890d32080c05e8339066a0d4c1b78089013a07941508126813b1b1470d80131536027455f4089863e0c5c2e284e109ce0224719847e822707f40078317012e138427783c3006207a4043845505160a840658a9f055a2a9a065c17f0302049a043c17f030204a42f9403183d206140bf81810062) (ReplayFast.packedGroup 6 0x6040c187e700b2206202dc02b0226037432b86ff06790146016802b0226188402e807900a2016a018c20509d61384277800f07861884018807908660176089862100ba03740c281810b3d01f619d805f805a1154043405d830a060c08e805f0c61015e02984230bdd00f6029817f030204a401e800f0056115402b82a100ba158c32b870b011200ac3118b8680bb00f422a805706c20044150802b00ba188c541405d80ae0a840078185030618d4089802b0c46057202dc11d00b61872018c1810c3e00c402d80591099015e0658052807b014c21185ef08aa15a4089802d00a61a141d085d90056181a016c02d007a2d3c016803d082e014c2db85b516e624345c140558056393402b403d80aa05fc0c08053082e049c0948329062e008c0078017040a0c942fe827f0afe077c01e819901ad015e1bb8a82805b00b402ac50d00a500b602a805302fe0604016809b003a1a545b9402d80ae017401685ec80bb0d8456685b115b5015e02a8053040a13ac2708057169e16dc5b984331219015e05a8113040a005c02b80cf154e09dc55f4057802e003c02b82a10c8a017202bc02b0cae1c2c05a8053030a05fc047847900ae01f41bb861300f61ec202bc11302ba015a047c02b0226192434585f701f2038c169807d8cae1c2c03e837680bb00ac32b870b001e014c1948317005e11e40448b87150a01740ab40898b6e2d4c53f851306e9015e02984eb09c206140bf818109de060c0a387e90f26201c02b8a8280ab01542a6805280ab1384273847d0226081427584e1064a05fc18b8183085e207447780db050626f2029c4eb040a1384029843309ce015418b831f057e00bc719848080ab13ac10284e100a610cc02a84df0bea0154029802b0226022415c809717422dfc20f80b30d960a540c0818501d22a440bf808f069e082405d8bba812f015404482b9022606040c280e9005605fc04b8169016619dc35c86cb0742023c1a7820900361f3453e80bb167d025e0298055057202ba044c4eb040a1384029843300aa06040c280e901c2022404b809d06c202ba04bc11302a606040c280e906e200ac212811b0cee1c3c26a83a104de137c1a78097026616bc05b409782fe06143d781830fea0c7c194810304062282044c11301c2054c0c0818500aa03a4275820509c2014c219802b02fe2dfc548808906c205a426a87af0126299400a809681c30154275820509c2014c2198abf09be15da05fc3a506e502260158a91157e2b6c099811a80ab022402a85f2815f16bc5b9409d80a600ac58685d102362aaa02ac4eb040a1384029843309ce3b8a029c31f062e1714029857f1d42015201ec0bf0079015627084e700aa120c0298205013a02bc27a834b066d027627a8329064a005c280809c80ab014c00b820509d61384192832900aa11d42178ea101c2140427c809d83be0272070c05508ea083202ac01d00a60c5c27083290c5e015427e83b70b260176011822480ab1154092836109c20c5c317801d030206140748205064a0a0c00b802b02260ca4115802300aa017410880f70f7a25a409080930655014e18b8205064a0a0c0c280170226060402980e9003a0df429c853706f608a4092833900460d8405780550b960172029c4e109de139c241847f0a62119c02940bf817e044a06bc5cd14b6291c0e08a4a807b044c0bf8183007902fe05f80e101be1faa05fc11302fe060c40080db112d02761928317040a0a1427083290c66089c0fe8529017e045407380d70ace027208ac4eb064a17a418b84e10c66044c08a867512ca270448985670a122eb208ac4eb064a17a418b84e10c6605fc08a88a71192231c2b385d31785045627583250bd2044c0c180dd0c0204543ff8509176102fe089817f030602fc306868083fb13bc19485a70b5203b627c894e813b044c0bf8183013a18da06bc11301ae2d0a073c11302fe060c33a80e101be1fea06bc279178502fe089817f03061a0407080df0ff10276089817f0306027205bc325030a060418f8329062e2e1c0748906816700ac32a405d862e0c7c15f8113064a0604194818314fa2b2c525846b0c1203e43f14055840a0f1c55d4053893238ea016c18103063ada015c4f7005600b402980090016000c563804f148d014e0168a79001a001c5378a37009f10543ec402d862e0c94016804f06c20c7c1948641005a013c0018361005a17da027c1fd059100b60c2818306da0754027402b840a13ac270802b005a00240018053147e005c2198009000628fc00b8ad10226015402e842515b501760048003147e00541028325062e0a1402e40538226081427584e1064a06140bf8181062e060c1b08283085e015402e80dd0166014c3c5405d830a060442f80530f8d0156089818502fe06040c180e101da014c2ef402d805a2a0400b8a37000a192a016c325063e0ca418b8643000a28dc00a8a7d0676044c10284eb09c20c940c0831703060a145488433084a09e442f80b7101d00ae02a8337005600b40048a37002e101c02e402d805600b405f8a3f06c217da05fc337080e005c089820509d61384216863b0b36106a016ca6f146e0d8400b805c805705fc0c1802d005200ac3f8405d862e0c9418f8329120e044c10284eb09c210b4540841f0c8d01562fc8325063e0ca418b80e700aa190c02e8113000a))) (q (ReplayFast.packedGroup 6 0x704128c6551c4a1ae4128432783de08442228e610f850bde0df832680b7101c17b805a864f194c2cc4325871218a216dc41705b50136133859b009a3b92072c42104f203947408e26863f38441d1869e863b34e42d68d36862f105c719407380e60c5c6f283a51ba90c5e1d583a71b850c462468c9c861f07bc0f68c6286130e742b5430782d2130c18342ff8b560cd214cc53706fe0ecc14c4053880e38cc0298332853f0ed414f40f988d203e216cc2d904050bee0a8850e846f08dc63a81ed1add08de0f8823685f307bc74342f786ba0cda178cdfd1c02165c6fb4173872205ca174c39906ce0cd2173c407044d0b6e4958e3d1c21038e21d8da48083010416d83ca808301041db84fd12621b3c23683f501c5010616d83b709fa14dc17384dd00820e0a173c3f908da11a401e842907ed01061f3804085c716bc66e42db89fa0a8a16bc25b06310b4e1098e171cb507360e581cd0061090e30d85c281e7090c07942d18b5a31e2164c32d0e990b1613a82ad0049094612881a485870eac3768442858316c463042bf9c663aa420b845506c50ae632b870b06ee11bc33b429b871212ac25040bd817a0ae41d0829a857314bc16042a78422152a093c1f1089503de1c5813300120cba052c0a5024e04bc24d80f6853f0ef401e429b87120dca14cc3bb00790a563ed807e8527001c0058bce851f0a3c6d584631b2d0a3e22f84611b410a260e0800d1c460bc2142c1ed071905fe0f7817e85070e9c0bf427f854213c213bc35903861b5404f41c5986a07b46544193838a001c0c94271892e089a024c2890091038e1db80e284530a641144107896a041a074c39d03f603a42f2404b87da012c29241a384220e940d18ea306e503a60cc8339066a16fc2b0855f0a5e03a2137c1f30f8507f60fe81ed03de30e2136c31d029509ae1568612849f30f42d88c30849716dc6b842478b6e33da11fc3bf05e508f60e08c7e84770e944964185838207b40c2423783de3152090c63d05ce048211acd2d04ea346a02cc05907f508ae25f84b0844f089c30c85c10a620cdc28c84f480770be401d422984863b42113c61905360cda112c2ff007508566c58d671b9633ec1848d84841b16c46c54205846e0f642d041fd985e07c465541df87263b6c17441d187260d3c07f8339066a0f8400740c1800a03020c2c5991c2a396a0c1c275034900be30c83350aaa00bc2ac41818c32156a0bfc2170eee196446e417d9a1216dc67c4175837e0704614410785ee189a02ac05508e2041a0b9c38f0079046e29c84410b2239941f0811a82d314c42ba415d84ce3a0c2bd85bb0b8d038e29b84fd06a2038c1c1415b871215520abc45f072d039e26080e6828f07442bd41418b5e304a09fc5b7182104ae2db8bdc824b16bc5ea41238dfa1c2438e4121858a093c09186d7056504761ac84ec823714e403e833108e20e1208bc39d0551042e097812905ae042a08ac77707561b8419f411386b2056c39240fb866a0cdc1ef800e8083163407d8040815b02b4036410d881624ba081c2db01a103f676e823f062208aa07dc2ff0c5d03e620283f881ef12ec23e40f3853e00c2074c24b0a420faa073c2fb02e5010e021810c81c712741f2803c814f0f7405340e1869e03c402882e881bb0d241f0836e81b714dc1ca805c81af304c2d78c0a819f07bc3e440cb837e001c2a540b983da002c48240b78b6e318205acd4d0b6e352a059c5b71add02be2db8c52814f08f405340898812022204ec4a305c6052a04bc365066902462038088811f351c1578d3a801f003c2074089801e1122043c00f017101f600786da80f3003c2b84077801e162a030c00f0585017e007842a80bb003c08b403b801e00ea02dc00f054d0166007829280af003c1474055801e04fa029c00f01e501460078270807b003c1364031801e08ea017c24707d500b62de852c801f06040c284f3001d00ae1a28060801f00b4007802f0056195c385838900a605fc0c085b716a600c41ba402d80a600b415080ca805b014c0bf8181007a026c016403d89ce003c277802f073e00ac02f86570e16182c1c485ef08aa0dd4089802b0caa1b2c35c833b0c2607940f68b210c0a06e401e81431726389c59b403d89c213bc1e08685171e085c557402f80a6176401e82a104d600ba01ec00f0726014c2ec802b0caa1b2c305803d0c16017c00783930056044c32b86ff0caa1b2c029805105e60e840be40518b660c9c5df403d864e2e6a018c455025100b62ff8b56801f00f40078e3b0c21003e03e803d0056044c0168a81001e0144542841f0062175c5414051950228a4029802b022613840c2817f030213bc0c185d906c20f0c5418a6f074a015432a865708aa1b2c385812b06e60a8430981e500ee1e3c3cd805b01fa0b441e986ee801f01f40168a81145200f402981110056044c270818502fe05d40c084ef030601442ec8361001e0f0c5418a6f074a238444f80550f5a20dc326823505a2121c74f814101021fcc048821501f60c3a028c07d005a2a0401e8113040a13ac270817f09de2a14216841f00620f0c54183a511d100c602984230d1d00b603e803d00a6081427584e1030a05fc0c0831f065200c42ec8057085a1154016805104060d3c1d0805d0bf6238c41d80590f5d017619a8353030a060c02d85fb0f22) (q (ReplayFast.packedGroup 6 0x2147558de906fa3792046c6550d96005c046837b0afe14d464083a918c9023632b870b0bce0d8c045c5b718110186020800f00c2022c62d832918d5022e32a86af011604d4201408b9b8a0df46e1406186f201840458c6c80c3195c38580608117371c09a8dd680c3179c2918dc904ea3622020c0410436010403085310c1e15fc257843f0a460d846d1406198d2362c0008687044e0ff420a83db19f5010600780410b02195c385838300c2179c3078c650b623212030cc710b623172020c1db001e173c32b869d0e16010403085e708be044411382710c1e1054150811f048d018632a86b901da183c0308085887e366428e8de680c336742d88dec80af30242d88c1c8083173c34e804108be04441138271082a0a8408f83b0808337242d88d88801f021c057800f0596003c0578d5c806b000c0498359038600da007c041030a010423d82f30846018401a83a1047e02bc07d80f1001e31dc639809918e9003e057804108f60bcc211806101f600d411f80f1076a169410082370202067c00880ef00160bcc1de842302e611ec0308389076a08fc0c7800f011a022c042824d025e04a402b81310212018c06986710d5903ee020847b05e6108c030803507720ef411f8101015e077c0b9836901f600641d0810b02a2063c62482f518f1063e16b818e83bf31a46e7800b0426006424985b11a5901060438101008202bc1704101806a02bc08082f3084611ec11f80611b4e084c1ca80b918bd04060438041015e34ea01ac1010069074e1558da4806b02bc0e982f3084611ec030803503be071461a800b0caa0c2c18c41df815e074c01a847b05e6108c030821106f60e4c63a84450d8a384c2a98c78805707cc015826e806b11ec179842300c232cc62f839303da36a41938035002609e411a41d3810e02bc0208c4f06f63292057c0af03fe06161ca842282cf363c6038d9103de1782096c2a5075607bc032c213054a05ac32b82a70c9210fc29181eb05de1d0c0de8e6f0df2019403f40af825a059c057807503be0bcc211823f07420e4c00c81850b6e314c6b080030426093a0c2c3a103a608f462b8185188908f61d086550cee1b2c20f83011a2607c472d41d38cb63442057c12d015e04b40e981df08460e4c17983a108f6059c0968211047a000c2db824f9abe301405d80130d8a0a1c6884167849e04b40ef82f30772059a127c12d015e077c09685b708460e4c1c48ca71ab2357c0f88721002e301211ec2110c2615e40b541df825a077c1ff4185842608f2096c12d030908f6139841f09c904b60ff81ed0016108c1c4864d0ce2018c09886550d9611ec398812c83ff077c1ea416b842205aa0efc3ef0b6e01040e8c2391ab9026610980988277324c1448cce820314e402840b1848a09b405840418236010205bc2110d961112020c041016e021c14c40b7830a010602080b70276021c127800b03a2195435786cb0202368c1d48df2827707b402080b7010e07fc09d875b03be1b2c1038e5b095d07fe0e881df8016195435786cb002207fc2d883a91bf9063e6838213017102de02080b7001619543578101060902de00586550d9607b472d85af0c9a19c43578011016e077c70f823d071206fc2b4818f04b636ea05bc00b0caa1abc2db80b685330dcc62f424f83da002c32a864d0d5e1b2c33881011cb6340c6fa83851c3d08f61bc81ed1cb630aa111c3791b4d07fe6d2826f1815077e1bc8d0e816f07446db826f009e304a020c24f008202dc61b8c31051230b42c08399186902de00586550d5e04041114041849e0104108837b016e07044bb86b50d8e084406582a7001a017c1568e7880bf2f3c0ff805f187d02de0438c728083093c020821101960dec05b89770d6a1b1c22285af1906253c108833b033e140c11e800d058225dc35a86c70b5e11145ea8c4319060e4c17481df0672104c007847105310b061608c7e847b0a9c2d7823c873311d4749437d83821a92127c37d049e0df41cc808704350e6629c837d0016244403c437f97ba09bc65b437d86fe0dec10880cb07320df420387d8873331e41628c5e86ff0dec0c2437d979e0b145ea41858b6e05d62d78c66827710d4678409f8cae192439a809e80f3195436585af19760eb466f404186fa01e4151837d003a0e641be84f90082061409d800b000e049209dc6550d5e1ae436581750382040409d82a7187505d60ba82a70b3233620bac1bf02ea0dfc5e94399802e0df21c7c5af19b50e161c48568870716dc62d437f83da396a1bec179030908362db8d8d06ce32ba028c591072a11040288384830b0a8c043818504190dee005857c86e716c463c41ff9b46317c0ff8cb2830b13e427e8079030a002c003801717a106160c282cf095a10fc00e81f4830b368c6d3818518bd01e629c807886cf070415343659b2237641628cc686c706fc3b58550864f36941938c0a86c309d46fb420d810e08346e841ff801607b40ff434d87460d321aec415044d0d461ce802e868f38cc1a38ea8869b39f41f986768697147c2ee85db063d019e20a859b06720d4c1c48066869310241fb8e93068f105c22a8e4285d70f5417542c985921c92175c09105d50d161d182b8867b087c672433383e60722195c1ef06550cc60f681c8865f2544276432d8cae0d1a195c2131cb61b1470989768653) (ReplayFast.packedGroup 6 0x117c00e80bf002200645fa841f1c860de4608403f801e0bac01f86570e160fa406985af00af0de46dd403f807e015c1e8403f802600fc0088012807f016417b803e80b30074603403f803a3642017c32f02c100960088c088027003c01282eb002600bc006800700b601e402c805f007e07d202ccc9117b2018402c80910b6e04ea02cc0590b6e324a03cc05b005e00340058013004a0bac616810d0b6e30d202dc02f0026003c01282eb00b616dc03c85b1019e378203cc211024602ba02dc02f000e0034009803f0b6201e4042805b184902165f58089182d01e6006801700f100be009802505d600bc04285b704a207040678cce810b02dc0178013001e009417585b7010a033c66540858caa1ae42d8808505520de41c4832d19bd02de0178013004a0bac01f85b1016e016c66a40b7819e3302042cbe5037e16641bc8cde80f337440448cfc80c3323c00b8bd880bf051423c890d01361bd407a80e6807f16dc009402f802600ae108861304aa147a009c02505d6004c006802b191a0f5c0868cb28057003c01282eb0026001c006800b005e00fc02f802b00f2018400b8c0d03820be41ae8c0e80f3051410883a5010a115403c86f480c336340e08e8705f207a46c7804f873a1622015c04f00c200ac6034061882a0a2a02fc007001a002c030817500bd0186149821100160aa400b838918b6068c1d2818b0f9100fe1088c5d1812051402780610d6a1b1c2228d9b06420e7401f806c805f33bc61f8be9002e33b405b802f02461ae205bc117024602dc67a407982520a8417d40138026009417581db019e32ca009c3670026009417580791b46033e203892e80f3004c12f40658a6215540c083890b2a053a010c2a1098a0ebc2aa401386f20194010800f004a0bac009833b0aba01e465c8cb7042607bc06785d507120aa45ee40798a0a084403c82ab0bd636946da890d082e042c379407985560972009c065002632e46578cb7042607bc22286c30d521f0c00b8bdc8027019403c801300b6005c19340139b1e364c08481670026345a03cc3d1002e16bc6dd836318250196007802505d60084103806507ae047c659406580ca04b403c811f1b4d01e6298821900f204bc6d4890d082e0b0c13f831e825f08641a5407988aa11e426c80791b5104b609684d6823f11e448684c5045605a2076c5950df10196298853d0afe15740328d908043003c01282eb023e243420b8cb10bd608440108d8901da366c14e86c51c360d0c1bc856481db362465885050a7a071c6ce855d02160d0a010c0ed0042366c68c8d9f021304240bd411f801e04661f48d9682171bec74f86c70d820eac22187770df201fc2b782ed03d61aac2c282b2820f1df408341099c2a0a72080c3890eb20fe207dc3d7196503be0ed821a81a70e8c29340c7899e121205fcc07009e33b202cc2a9018e0de41c4839b192a0b6c02c40258122009203cc0790e0902a61d282b8805f10c46794025804a086c01281da80570e940334025805e00ac00380a9004a0b146124025815200bc015800f004a034c10882c5055a02140f3845d08b202fc36540d3805e02a416280171ba10096156802504e6004c69140a9805e00ac0038c0b001e00ac01780a91b2e03bc108808508ba116406940ef805e02a4007802b1b2e084404280af04220e9437e850b0de6020408c85dd0049034e05f80af8d721b2c05785f0817f0e9437e850b0e121bcc756896b010202fc1e9843702ee109c0098af0815f062c0f140a9805e00ac0038c0b002e362a017c02b005e02a422f8085874a084404240a98b6e023600783e8810b12cc1bb818b0e0a384c2f8402f805e3aac0bc40578a6a15fa017c02b000e015c0178365002e04fa02bc00f010a001c00b8056810b37241628d88805f16dc22f80070016179c10c83a709a61c140a981591cde384c28d807f12c238d42b683dd037a06ec05485af04f619ea015c02f043600ac007802f090a0e941088e7d02d60464309407984320e9470d8e130a361bcc0ec8e34805f00bc0ed406188623662017c00f0056055c267402b805e00ac10d402f805600bc108826b03a500be015802f042209ac1b38da2805f14c42bf821104d6362a015c061005600bc11682e30b5e3aac66d832b19bd00be030837900f100ae0158061010a08b41ce85311d5600ba042c0ed045901860308085011902662db8d98811b1954365829d0caa1ae4108897704d636b2042c0850caa1b2c14e86570e16179c108826b06f236d2042c00f0caa1b2c14e8d9b075a0de46f44061801e0184106808508be195c3858375064a0a92042c6550d961ae410889771b320eb43078de480c303b40bc40418b623722015c04100c200ac6608cd1010a005c5f04085866630d2015c0610082003c042808d013200ac62f832918e500ae057838b0056005c60f8329181502be6ed81c11c461a9204ccdf3087e3aac6fd408d802e15f45e8836306f231da042cc691b9a02146e583291b1502160078dc1071600ac60b81f306da362c710825b0b3633ea030c041001e018404286550d96023461883a91871023632a86af002e16dc1bf4085997e30cc09a8cc480c3010400786550cae1ae43858061011a026404285e71d5631f41948c64810b02147558c6e8133195435c86af01323aac09a86570e16179c2db8db48133)))) (q (q (ReplayFast.packedGroup 6 0x40620381011c75025e1cd8096819f0904166400f801e358425c800f801e04bc09c8011019e356c15f8ca6827304e409780cf069200941a24139801e033c6ad4133800a02ca097c0cf03a1045e27d894e819f033c1a3800f08b503e6001809302c902d674f8e6f0df61c1438e40b38bc61c5c496400f801e358412585b5010e35f2007c00f0166014c0e840b3801e014c067400f801e02d404880b280fb1034208807d01e30a7c2388386816b003c05a80cf8b6e0b2a05dc5b502b102d62038e650402021c0448135080e399407c8149046616d418e8ceb18b20ab409981f11095003e0078d5f016a02ec0f8814f18a502ee2cd8353022a006c65340b5816a0e5408d8e3b0176359205acd5f040202d46b2808703a102d662981f1016a02ee2d98d5c816b17ac6298ce9026a03e411985a31a6a0524099884a801f02d46a98d61001e033a05ac0bb1a9603c40978ce7022e014c05a412f8ad610542cd8089072a1f641a98d4d18a2300c001870f083a355208bc1171aae35542d780871a99045e157811718a20e5471d8150822f35440f88009123903c605d8d4b01e2014c0a840f18176352c0788ce70b6e02246a640f1817635446a78d4b0b6a355c08d8c5103e200246a8865505361b2c211827d1a6502ee00780bb1aca03c46bc8053027103c6109800f01e215ac1ca8d7f18b209d40f882d281e305a467540bb801e02ec02983ca817703c42da82131abe045c2b5859b01120e546b183531aba314c45986e10175045e1098ce9022e168c09d861318a6058c0124117826a0742078c213001e03c420a83391cca0e241c981531aee35e408b8c5881e30dc4097800f02d6014c0a9816701e105ae1b8812f0426003c0a98ceb1af205a609d8c59072a16dc71d8d7482cf003c09a81598b6e35d20a9c3710b6a04ba0a8c5b71a9904e66ba85af1afd01c61d5807081ff0eac37c40f18a6603c2029c39301f2014a078c39301e203fc24081390671053e20a8e6480a7014c1a74145875624b209dc75b0d9602ea09ac4771d5104be6ad8d4b001e129a096c3951c7502e610b80b882530b4463d4127800e1dac186411f8b6636ca027c267009d045e2cb8126821b253c1e5410b80260f2a084c0911d560f2a07bc091079503d62748d8081cf07bc02340e5922e03da069c2b1088503462da8dee819f16d46be40cb855a185205fcd5b0b6a35b204fc2af0c29026e25b85b50b6237c2041c083000a00245e7408397d2000c61f4025804a2fa40038ce8804b0034012406180c22f6c0068bd880c3001c0028c8a80b7016c5ea800917e5016e00180051885016635c86cb0999013e02780d480af0a943a582a6809f066c2ce819c809b01342bd4013830e004a012c0051809007600e80130595007600e8013047100766ae8013809e007402b8059004a004c1678007001a022404f404f803a001c006800b00b2004c02780910136016c06c801117a2017e0a284150b36035406882630085013e02f82eb003a015c009800d000e013c044801100322f9a02fc2eb003a001c02b80590026013c02dc01100322fe2027c27305221ad435b86c71ca209f40c68256803b015c02d82eb003a043402f401d80ae007402d82eb00c2016401280130032013a02fc057004a016403082ce809f0cec00085b10d0e37dc486892f088e0ff4686825b018a04c402f8432803b013c041801300c20164012810d003a372a041c05700b60baa027c0130032009402b80610106004c05f82eb0caa1ae4065809f0b9e1a340008687125e0ff4486841704b616c4062804f1a5d032e0df8183079a34ba05fc2ad0caa1b2c0f280bf04b606241e68ce2817f195436e826b04ae0684128408380c2015c02c8025033e34a410a84951d5637d2030c32900af024401280591b46018402b80130022302c0418da8813f00445f8409b80222fba030c013003a018405f80570026032c04481c119da1ca435c8e271b25015e012809b1a3a070402b801300222fd40038359013e348202bc0570025032e0088c0680c301640308012817f0094009801d1b190236298835080b316dc0098059000e16bc0088c1280b3023400986550c921ae470d805903820a141c68e2703de02fc20f874d06b60d4c63380110642303a05fc01d1b25026e00c8012811b004c2d780858032348202cc02504bd015e00e80191a2d00860f48020807f135c6d34025807e033c012404f826209cc473809a804b00940098011009e132400381bf079a032c109801906f234aa027c5b7004b004c0078025003a013c6cb8d8b04460e8c033404f8026004402780070281013e012808d007e004c008801d0032050402783790b36019c1a983a306b6347a027c3310392316c0f4804f010900960098011004a00340038be8804b009400980111816072406581ef042636940e38da6804b009402c85af069a015a02cc0130022006400e805919da345c0df80e51b250096009800f19de00640128d19037e03946cf40b78b6e1322057c5b7183502160f7801d1b1d017e239816d025100fe02f803f05d6004c04880070022302c00c8bf9093e0de4611407985ce37a202fc091007e0bac00980110caa1ae4365805f00b6088a030c01d1b15017e2cc83ad037e302a02dc6550dba1b2c135825104fa06840c48256807f16dc00782eb002600fc0068007004a) (q (ReplayFast.packedGroup 6 0x2240388013019e067c03c409389b603c2046c39b0159021e1d180590dfa1c2419f8717125501e603c8415009a057203cc4150b3615ec133891480e302241e540679a3e107c6c84065882a3a0c2b582670146172202fc0030125014e1338ee48083006c00340218422195c30982a50e160082019c2411a9a007416340258b66381a007c1d703c1001e0198007004a329c020800f057e356a019c007004a35740038239004b0094003844e804b00cc00780250082001c15f80be801f0104003808f001d00ce00380bb004b01040038ea7001d00360ba8c5e801716dc1b94007802a00cc003800b001a2f72005c0330016014c0128293003e017a029c0910082014c1d280330b6e019c0b440538066001c021800700f202ba019c0910066014c659805300660f5a030c4d11b4d014e020803300a6018415f814300e20f2c1d2894f09f601941ac811303d2056c064406580ca36ba030c04100a60afc0b3804100a600cc030407198160d34608406181ae01c41a684d680a7002c0298407026a24bc04d4053801600cc02983cb00c20462029c0530795020608b8c0a80e336940408da680a700cc00580411d4e035c08c857302360bcc02983a1061e044a029cdaf010236b2019c03300a6101c005892f0439014e0198488808f06e409e403381220104005803300a616dc1d281110bc6011c73e40538082002c01985b702220e942f183891cfa1154038864d0bd63a9c2b580531a0e150c6824053874a178c73e848700021a1c32a86af04b6087c1af8dfb18422e740294071898a1554150861680c311ec179808f060d00ce02085b700c201c4019814305bd00ce3248e6f0756085c30a809f125a01fc1298c2700663892038c5b700c2195436580710952023c6ee81271bc501c610b809f088a37fa030c6550d5e3a9c030835d129e13ec046817704b60592030c6af00c2377c6118dfb0ae61c9c6fa40618d96085c22280e280a7192470d8e11047612941ab835508c9011e24385b50bae08ec6138ba7174a12941ab83d308c9010e2db82bc8017002c0218025000e022406b404385d6002c0208043008e32c40388cb30c9a1b1c029806080e306c432a8cb90d96014e27f8ea712e232f40738cb6808f002c02180fb17ba000432686a90d8e014c0968cb703fa1c9c0238cb50ae632f2021c0410086195c37f886306a60c5c1a040438082002c0218071051e0e5c08c40719d4e01c46ce81571b4d01c632a86cb042e185422282a104e202a2021c04100160f2c043857302363a9c021807102c5010e0218da6810f195436580870eee011c6088ea7182902a66cd81571b4902060f78777022a0204361803302e1021e0f780e1181d02061d58217052a1dda021c6550d960dc410b80d30172111429f804280e3192473786570dfe19543a086cb0756085c0a280d30eee03fc0388583088a15bc0408107040901861a28cb880a336c42d78da28087014462f400b8086001c175800b001b0184044817e8017010c003800d0082002c0438407011238ec19b8bed07120c0a043c181010e0c242db8168810f001c05483a5010e0ab40f783a91c8a1b2c1c487090672149c20a81688153001c05740878b6e3082005c007001a002c0438089025a2f32043c079010e0e5473285910702105420880b102aa0912043c007001605aa03cc0070016046c092404385d6010c04880ed0c9a1b1c1d485b719a214c475382bb056a02340e240438082010c17580870caa032c03c80a90d960ea406881430b6a37aa03cc6550d960ea406580a91d4e01e2043c04100860bac32a86cb07520ab406586570e16021c08181e7074a05e40ab82b5041237fc6138e0303d202f42c18df88207054c043c6550d960ea40658087074a178c0ab82b5071207a42aa8ea71bf5021e06585b71d4e377a021c0430206000435480870b6a0224029814e8207010c32a80cb011e1b2c1d485b500a6021c704408f89fe3b02021c0e1008605b42db8d4303de064448e8d410ae6023a021c01f01c205442cd84151cca0ce41c8810300860c6c131814d01a9054632a86cb0b6e032c1d48dfb1d4e16d40a841838b6e16c438e8de082d716d45eb4125824a05aa0c0c5b702d505fe2db8be082fb16dc2564179874a1af20bbcd0717de340c1d5858281f30eac07c4127855e189208bc5b3182903b62db81dc808303dc076804101220742076c041004632bc08b84fb01da049c4a78d8e824f36240f783d11b163a9c6c88565042e12cc22a8ea8822f008c02081271b16045c1738d8e824f008c0bc4117804601040768d891b1a32bc0f782831d4e3642076c023008205e40438d8a8083008c020845680cb14c41d3821700ca07a43bb80cd0d8a0e2428d80ed0a9d01060118231004601042db8015022e024460b8dcd0ed607bc36583790eee373a020cea7008216dc0938023012202340bb404182fa008c0204127804616dc093809118d1049e01181ed002a16c40938c1882ef372c6e78dcd02ee05fa0bec023010e123a049c093006d05ee2d8817c82ef10e4660416d8b6e30020b5c00b000e2f420b4c00d000e2fba0b3c4ff1d3a0f2a0b2c19503da31cc0c98bd082c736bc6dd8c65182210740f682c882b316bc64341538b6e141a0a8cd0b1bfe0b746d5414f9a920cf469f41498b6e12a209cc1ad0b6e0f8a097c2650b91) (ReplayFast.packedGroup 6 0x327a037c057079100b66488bdf199a00b464d4055808a01040cd81b900561144018805500d201bc0388359013101c62d78d2700ae3402037c0410056022a034c031074a16bc06487470166107c48f835917f901560488045006201040cd81b90056114403483a5019202cc0378c0b17de307c5fc85b100a901be048800506b2340a034c0911bb633fc60d800d1a450196020802b08a20ce419b839b00460dbc2a285c6806301042b584151d06099c018806901a901460f48229027a078a00cc0a1021e0cda001c01b0046005404880190082000c28a81e901de02441e783cb1d4e00fa001c01900060114026c091009a03ec048806506b200f2026c09100a100660488003009a01bc00c4003809a0054001809102f601be002803c80070244001804501de0f2c32b811b0dfe1c2c0c14003809a06bc04883cb012216dc020819903d23a9c0378015000501be04880678b6216dc07783cf1c0101360208147009901960488145047600fc04780c680b302441e580590c3617a4226812e80c7008c022405f8e7616e2026c04d0061014e06687170229013e271809101e901160488044809b014c2b5859b009a114c1cd836e800f01040d38221000d00c620a8063009d001e00d800709fe07340af803080bb085c07c404380ba06640cd852b05b23b7418a8824804b006c01740218372003a00bc7210e2e017a007c00f0272005c02180250041016e02d8002801b0d6402b400b8016003201fc17d007d010e021808080c70d740324061800203d202ec3230636080c2a0405984ca090a02bc4ed000a18fa02ac0410372073c61280050c9219ac276835900463742022c48f092100f605b80d6807334941ac8bf6806b052403040178352005c08f402f812203ba016c359005d00ae0e7819a804b0d6402f401d803a16dc012800103a2042c012401d89fe03d400e8da9000235cc00985b51c090076000801d07890096012802b09fe13a2015c4ff0801009627f80f4804301740944009872a1644025806e80030024000812d02360f2a004c071001200ac00c40098056000401a80f7008a02440068009007900060108091000216dc0388434804301c4000801999f202442d78cf0802f16c40128df680030064000801700f2001404440198002024400b83cb01ae3aac00284cb007d000600080118122031a000c001002203dc00c85310c3202540fd855b0a2e253a00cc02d00420062016c001002200e400c8097005a01542db85b10125015604380ad056e16c4615403980220de407b401180320044010c091091d0046010801900020244074848b002216dc1674011802202a4244402180e2006404880b7000a16c402b85b70071006600080f7003200840748379012e36440168085180d008600080f70042006201ec05701f500860748379012e00b41bc808700423042016c0eb03aa155c3ec836d11fe00b2010c08706f20adc0568dbb0b5e028a00cc0190122124200cc00101ee006401e80e9012200840438cb91b6a02a46d7402181d2016407d82110042015412e8062807b006407b803d00ce035c2ae813280cf016406b800503860a9c07d403d857e029a00cc011010e026c32b86ff015a00f46088da71b5e1d3400c8066807b000407b809b0b9e1a240cf80710cae02b4385807500b200f40cc819d04b2223412480ab00de04c41c480c506ea0fc403e8c0a807b173c34486550d961ae432b87350e1602cc1d0807101d217ac0f481f903c62474104820b054202bc1898261111603cc0dc89010b8e170c0d2858f07fa1044206862b007a0e6c04680c3066a04c404e8353018a04440908510815f07dc082807708aa18b41ba858f07120bfa04dc005013502a610880550041029e5ee82b7015900861d280208147021c6d3406381d2369402a80111965015609180628043068c3a587c88003000401583e90122365a000c001004216bc00480350056015c0088cba804300ac0ba4001805600040488d8a800300040538009014602bc32b80a9006a01540108cb2815f369415f8cb6815b1c2c08040a98e1604041e540a78122317a04fc5b7000500060158035004e027c04885af0b66319c053811907160002053c00918cd027e01580911b16317c6cb809f1966028e008803480c71b2c39987490ea500060f882a50cae0394000813b123a1ce4337820f0a92151c031826905aa029c15986d70cf9027e1d2816e812738040438dd0810b0014265407d8c9209dc01c4003800601f45f7405b8b5e016a03ec00300122f4202ec5b302b100ae2d885b700e200ac0488084808b0a8c29c804500ba01f41c88093013d01561738e3b080e0cdc1b5805507f100ae048803500560044244409f86720cdc1b58172810b31e40048d08806b00d4042809b828202446054085806a01e604880b680b30de4028403580f201c4041803501ee024432a80591d5600fa01ac07100f2020c07b809100ae01c432a8059007e19241bc849100a203ec006803506b209dc1ad808480f301e403885b701220224001c00500063102044c109011101e62db807101ee01e404480050006024462040898b6216dc048865500b2380203cc5b100e20de402d80570b62016c2db8091007300043348dd119aa37dc684803900f100d6000866919e2369c1bc8da3007200d468d8019196501e600c8d2c80e3))) (q (q (ReplayFast.packedGroup 5 0x1ac098801700062f840028c9280070244011801f052e010400180070a2a017c02283a502461d0401f8091042e15b42b7898305020bc200bc0910046007c020800712e60a5c01880450332067413281cd05ca1cec00c82590006067c01783a5016a16bc00b82171306258c404807f083e10640148048802f34c461580c11a1d0056048801f0082001c4b9803100b600360118041000e25cc0188045033206e428a8649016619ac1d18073074a2f8c64a811d193d001e0318091000e005401e4007801a13ec0138007002e006c02640178036024400381e9001a007403340078122009c003803100b50036048800700620054016809f005a00ac012800d000e07a4001801f120a0f3c2da8209036e06e400b8c4b1d3a3132016c02b004a003400a800703d200c40018083003e311c4828047002d00ae00680150056007c5fa402b812200540188025001a001c04f80150cae16d437f870b0e3a007c5fb82a317fd00360068e9d01ed003600d809101de0244086807501b2001c020873b000603f402181a700b2242a003c09103d2010439d8003003603a403b800d032e008c0038353066a0cdc2c88389002a16fc2de84bd005606dc27a820900760894110853b03c6180c36584550e120dd4063402b812200c4020801f0e760d4c19b810f066a0e240228003003a161c0da802b00720c44048805300d234aa015c22f008a00ac01782170756258c40480df130500ae048803e800f0244011804503d2009408a8055008200340cb8023008a07a40128115003e001c39d8077000606dc104822103c61b1470d85af02c234c2003c09100820034011804503f21cec03b801b03d200c40018015005604540168007095d00b6048802d003a12ba016c0910082065c0db805104421b2c6838729184500ae048821a801b024402081f90e7601dc074801b03d200c40cd8451005606e4032840d0822003419a83530096008c0368045003e03740a58035022a00b46678be11926334464e8823026e0472016c041033606cc0dc802b08a20cd41a98031003e008c02285af022a006c01b802d074602cc5f2800500de322201bc2a303ad00d60488041033606cc01b82a301b600d201bc0910062010400f819b035606cc011804508a203a448081b90056006c038805719a6341c01b8c2280af01040cd81b90056006c018805680e3024474e858f05fa029202bc247027e015c01b8c9e80ab007401f4037800a2414496807b006d00360488041033606e40158451003600c41c483950046007c022805500e2333c5f08c93001a3272038c01b006200b4095807106b20e3a038c0310b660a340378ca31d4e) (ReplayFast.packedGroup 2 0x664001801b0012002a002c0910082001c28a800300360664004897300460082001c0910082008c0038199037214544b9800301d2001400d894f001d001604880030082001c0cc81cb0a2a007421e86190795000e001809102cd000e04880230082001c0cc81cb12e600c400f801b045e06ac008800d002a)) (q (ReplayFast.packedGroup 1 0x2001c003009d000604880030066000c00084e301220184001c091000a3a9c00d8041004601140038973000600f401f805d01dd000e0488041000e) (ReplayFast.packedGroup 0 0x2441e580030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25127 : (runProg 6 (evenMask 217) (s25127,get4 s25127 0) p25127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h67 h85 h89 h98 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u113 (R u98 Z2556 98) 113) 122)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s25127 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4946,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1144 u85 85),Z5815,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6786,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R Z3153 u121 121),(R Z7828 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5173,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1408 u89 89) u123 123),Z6066,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2344,Z7027,Z2344,Z2344⟩,Z3395⟩,⟨⟨Z588,Z5312,Z588,Z588⟩,⟨(R u96 Z1608 96),(R Z6288 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2617 113),(R Z7270 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5558,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6596 u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2828,(R Z7581 u89 89),Z2828,Z2828⟩,Z3886⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5046,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1192,Z5865,Z1192,Z1192⟩,⟨Z2205,Z6864,Z2205,Z2205⟩,Z3222⟩,⟨⟨Z372,Z5216,Z372,Z372⟩,⟨Z1466,Z6116,Z1466,Z1466⟩,⟨(R u112 Z2389 112),(R Z7066 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5380,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6370,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2673,(R (R Z7351 u89 89) u123 123),Z2673,Z2673⟩,Z3756⟩,⟨⟨Z941,Z5624,Z941,Z941⟩,⟨Z1977,(R Z6646 u123 123),Z1977,Z1977⟩,⟨Z2866,(R Z7711 u89 89),Z2866,Z2866⟩,Z4769⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5070,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1232 96),Z5964,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),Z6910,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z480 u9 9),Z5252,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6164 u123 123),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2434 112),Z7138,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3512⟩,⟨⟨Z695,Z5453,Z695,Z695⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6432,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2749,Z7468,Z2749,Z2749⟩,Z3824⟩,⟨⟨Z993,Z5695,Z993,Z993⟩,⟨Z2024,Z6688,Z2024,Z2024⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7769,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,Z4818⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5133,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u122 Z1348 122),Z6014,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2314,(R Z6986 u89 89),Z2314,Z2314⟩,Z3337⟩,⟨⟨Z531,Z5277,Z531,Z531⟩,⟨(R u96 Z1560 96),Z6242,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2476 112),(R Z7172 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3566⟩,⟨⟨Z742,Z5521,Z742,Z742⟩,⟨(R u98 Z1847 98),(R Z6516 u89 89),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2786 u114 114),(R Z7518 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3864⟩,⟨⟨Z1041,Z5749,Z1041,Z1041⟩,⟨(R u112 Z2061 112),Z6741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7801 u123 123),Z3052,Z3052⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4971,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5826,Z1148,Z1148⟩,⟨(R u98 Z2171 98),(R Z6831 u89 89),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3158,Z7845,Z3158,Z3158⟩⟩,⟨⟨(R u67 Z343 67),Z5185,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1419 32),Z6080,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2351 48),Z7037,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3417⟩,⟨⟨Z607,Z5334,Z607,Z607⟩,⟨(R u32 Z1633 32),(R Z6306 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2646,(R Z7276 u123 123),Z2646,Z2646⟩,Z3668⟩,⟨⟨Z894,Z5564,Z894,Z894⟩,⟨Z1924,Z6604,Z1924,Z1924⟩,⟨Z2834,(R Z7697 u89 89),Z2834,Z2834⟩,Z4737⟩⟩,⟨⟨⟨Z152,Z5058,Z152,Z152⟩,⟨(R Z1197 u85 85),Z5879,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2217,Z6870,Z2217,Z2217⟩,Z3235⟩,⟨⟨Z379,Z5224,Z379,Z379⟩,⟨Z1479,(R Z6128 u89 89),Z1479,Z1479⟩,⟨(R u48 Z2404 48),Z7088,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3488⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5393,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6384,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2677 u114 114),Z7377,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3761⟩,⟨⟨Z967,Z5662,Z967,Z967⟩,⟨Z1994,Z6652,Z1994,Z1994⟩,⟨Z2891,(R (R Z7716 u89 89) u123 123),Z2891,Z2891⟩,Z4774⟩⟩,⟨⟨⟨Z185,Z5083,Z185,Z185⟩,⟨(R u96 Z1244 96),Z5976,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2273 112),Z6925,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3319⟩,⟨⟨Z498,Z5257,Z498,Z498⟩,⟨(R u32 Z1522 32),Z6182,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2457 48),(R Z7143 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3522⟩,⟨⟨Z719,Z5472,Z719,Z719⟩,⟨(R u67 Z1798 67),(R Z6444 u123 123),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7482,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3828⟩,⟨⟨Z1015,Z5704,Z1015,Z1015⟩,⟨Z2028,(R Z6710 u123 123),Z2028,Z2028⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7774 u123 123),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,Z4848⟩⟩,⟨⟨⟨Z293,Z5141,Z293,Z293⟩,⟨(R Z1354 u89 89),Z6026,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2326,Z7002,Z2326,Z2326⟩,Z3351⟩,⟨⟨(R u67 Z543 67),Z5286,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1574 32),Z6258,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2482 112),(R Z7204 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3613⟩,⟨⟨Z749,Z5531,Z749,Z749⟩,⟨(R u98 Z1858 98),(R (R Z6528 u89 89) u123 123),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2797,(R Z7537 u123 123),Z2797,Z2797⟩,Z3874⟩,⟨⟨Z1095,Z5765,Z1095,Z1095⟩,⟨(R u112 Z2071 112),(R Z6753 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3103 u123 123),Z7808,(R Z3103 u123 123),(R Z3103 u123 123)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4998,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u21 Z1160 21),Z5834,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R Z6835 u89 89),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,(R Z3180 u58 58)⟩,⟨⟨Z353,Z5193,Z353,Z353⟩,⟨(R u32 Z1430 32),(R Z6094 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2362 48),Z7045,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3432⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R u96 Z1643 96),Z6328,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7309 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3677⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5576,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u98 Z1955 98),Z6616,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2838,(R Z7701 u89 89),Z2838,Z2838⟩,Z4745⟩⟩,⟨⟨⟨Z159,Z5062,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5930,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2239 u123 123),(R Z6890 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3261⟩,⟨⟨Z404,Z5230,Z404,Z404⟩,⟨(R u21 Z1486 21),Z6140,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2409 48),(R Z7120 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z671,Z5414,Z671,Z671⟩,⟨(R u98 Z1749 98),(R Z6408 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2712 113),(R Z7393 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3794⟩,⟨⟨Z971,Z5671,Z971,Z971⟩,⟨Z2002,(R Z6666 u123 123),Z2002,Z2002⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R Z7721 u89 89) u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z4779⟩⟩,⟨⟨⟨Z247,Z5100,Z247,Z247⟩,⟨(R u57 Z1258 57),(R Z5988 u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2285 112),Z6946,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3324⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5261,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),Z6198,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2466 48),Z7153,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3528⟩,⟨⟨Z724,Z5484,Z724,Z724⟩,⟨(R Z1812 u97 97),(R Z6500 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2774,Z7496,Z2774,Z2774⟩,Z3832⟩,⟨⟨Z1019,Z5720,Z1019,Z1019⟩,⟨(R u48 Z2039 48),Z6724,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z3003 57),(R Z7780 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4865⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5146,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1371,Z6036,Z1371,Z1371⟩,⟨Z2335,(R Z7014 u123 123),Z2335,Z2335⟩,Z3375⟩,⟨⟨(R u67 Z547 67),Z5299,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1579 32),Z6267,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2487 112),(R Z7241 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3617⟩,⟨⟨Z774,Z5538,Z774,Z774⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,⟨Z2817,Z7548,Z2817,Z2817⟩,Z3878⟩,⟨⟨(R u21 Z1105 21),Z5784,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2089 57),Z6758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3109,(R Z7817 u123 123),Z3109,Z3109⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5023,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2191,(R Z6854 u123 123),Z2191,Z2191⟩,(R u122 Z3189 122)⟩,⟨⟨Z359,Z5203,Z359,Z359⟩,⟨(R u96 Z1450 96),Z6104,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2376 112),Z7054,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u96 Z1647 96),Z6348,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2662,(R Z7345 u89 89),Z2662,Z2662⟩,Z3710⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5585,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1962 98),Z6632,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2852,(R Z7706 u89 89),Z2852,Z2852⟩,Z4757⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5066,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1218 32),Z5956,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2248 48),Z6896,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z471,Z5242,Z471,Z471⟩,⟨(R (R Z1513 u85 85) u89 89),Z6148,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2429 112),(R Z7124 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z679,Z5427,Z679,Z679⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6424,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2724 113),Z7410,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3817⟩,⟨⟨Z989,Z5684,Z989,Z989⟩,⟨Z2016,Z6676,Z2016,Z2016⟩,⟨(R u122 Z2984 122),(R Z7726 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z4805⟩⟩,⟨⟨⟨Z262,Z5116,Z262,Z262⟩,⟨Z1307,Z6004,Z1307,Z1307⟩,⟨Z2304,Z6958,Z2304,Z2304⟩,Z3328⟩,⟨⟨Z512,Z5266,Z512,Z512⟩,⟨(R u96 Z1556 96),Z6216,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2472 112),Z7159,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3542⟩,⟨⟨Z738,Z5497,Z738,Z738⟩,⟨Z1828,(R Z6508 u89 89),Z1828,Z1828⟩,⟨(R Z2781 u114 114),(R Z7513 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3860⟩,⟨⟨Z1037,Z5743,Z1037,Z1037⟩,⟨(R u48 Z2047 48),Z6731,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3011 57),(R Z7792 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4900⟩⟩,⟨⟨⟨Z309,Z5157,Z309,Z309⟩,⟨Z1380,Z6046,Z1380,Z1380⟩,⟨Z2340,(R Z7020 u123 123),Z2340,Z2340⟩,Z3388⟩,⟨⟨Z567,Z5305,Z567,Z567⟩,⟨(R u96 Z1600 96),Z6276,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2604 113),(R (R Z7246 u89 89) u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5543,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,Z6584,Z1899,Z1899⟩,⟨Z2821,Z7560,Z2821,Z2821⟩,Z3882⟩,⟨⟨Z1138,Z5788,Z1138,Z1138⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6772,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3133,Z7822,Z3133,Z3133⟩,Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),Z5816,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2164 98),Z6793,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3154 u121 121),Z7829,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u67 Z332 67),Z5178,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R Z1409 u89 89) u123 123),Z6070,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2345,(R Z7029 u123 123),Z2345,Z2345⟩,Z3397⟩,⟨⟨Z590,Z5313,Z590,Z590⟩,⟨(R u32 Z1628 32),Z6290,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2626 u123 123),Z7272,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5560,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6598,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2830,(R (R Z7586 u89 89) u123 123),Z2830,Z2830⟩,Z4733⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5053,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1193,Z5870,Z1193,Z1193⟩,⟨Z2208,Z6865,Z2208,Z2208⟩,Z3228⟩,⟨⟨Z374,Z5217,Z374,Z374⟩,⟨Z1472,Z6118,Z1472,Z1472⟩,⟨(R u112 Z2390 112),Z7067,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨Z647,Z5381,Z647,Z647⟩,⟨(R u96 Z1652 96),Z6374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2674,Z7370,Z2674,Z2674⟩,Z3758⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5649,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R Z6648 u123 123),Z1989,Z1989⟩,⟨Z2867,(R Z7712 u89 89),Z2867,Z2867⟩,Z4770⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5071,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1238 96),Z5966,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),(R Z6915 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z481 u9 9),Z5253,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6166,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2435 112),Z7139,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3517⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6434,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2750,Z7469,Z2750,Z2750⟩,Z3825⟩,⟨⟨Z999,Z5696,Z999,Z999⟩,⟨Z2025,(R Z6694 u123 123),Z2025,Z2025⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7770,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,Z4822⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5137,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u122 Z1349 122),Z6016,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2315,(R Z6987 u89 89),Z2315,Z2315⟩,Z3338⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5279,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z6244,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2478 112),Z7182,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3572⟩,⟨⟨Z745,Z5524,Z745,Z745⟩,⟨(R u98 Z1848 98),(R Z6518 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2787,(R (R Z7520 u89 89) u123 123),Z2787,Z2787⟩,Z3866⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5758,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2064 112),Z6744,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3075 u58 58),Z7802,(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4973,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1149 21),Z5827,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u122 Z2172 122),(R Z6832 u89 89),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3167⟩,⟨⟨(R u67 Z344 67),Z5186,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1420 32),Z6084,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2352 48),Z7039,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨Z614,Z5336,Z614,Z614⟩,⟨(R u32 Z1636 32),(R Z6308 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2647,Z7277,Z2647,Z2647⟩,Z3670⟩,⟨⟨Z895,Z5565,Z895,Z895⟩,⟨Z1934,Z6606,Z1934,Z1934⟩,⟨Z2835,(R Z7698 u89 89),Z2835,Z2835⟩,Z4739⟩⟩,⟨⟨⟨Z154,Z5059,Z154,Z154⟩,⟨(R Z1198 u85 85),Z5883,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2236 u123 123),(R Z6879 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3251⟩,⟨⟨Z382,Z5225,Z382,Z382⟩,⟨(R u21 Z1480 21),Z6134,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2405 48),Z7090,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3489⟩,⟨⟨(R Z668 u69 69),Z5394,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1656 96),Z6388,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2678 u114 114),Z7379,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3762⟩,⟨⟨(R u67 Z968 67),Z5666,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1996,Z6656,Z1996,Z1996⟩,⟨Z2892,(R Z7717 u89 89),Z2892,Z2892⟩,Z4775⟩⟩,⟨⟨⟨Z186,Z5091,Z186,Z186⟩,⟨(R u96 Z1245 96),Z5978,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2279 112),Z6928,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨Z501,Z5258,Z501,Z501⟩,⟨(R u32 Z1523 32),Z6184,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2458 48),Z7145,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3524⟩,⟨⟨Z720,Z5473,Z720,Z720⟩,⟨Z1799,Z6446,Z1799,Z1799⟩,⟨Z2763,(R Z7490 u89 89),Z2763,Z2763⟩,Z3829⟩,⟨⟨Z1016,Z5706,Z1016,Z1016⟩,⟨Z2029,(R Z6712 u123 123),Z2029,Z2029⟩,⟨(R u122 (R Z2998 u114 114) 122),Z7776,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5143,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1360,Z6030,Z1360,Z1360⟩,⟨Z2327,Z7003,Z2327,Z2327⟩,Z3352⟩,⟨⟨Z544,Z5287,Z544,Z544⟩,⟨(R u32 Z1575 32),Z6260,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z7214,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3614⟩,⟨⟨Z761,Z5533,Z761,Z761⟩,⟨(R u98 Z1859 98),(R Z6530 u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2807,(R Z7544 u123 123),Z2807,Z2807⟩,Z3875⟩,⟨⟨(R u21 Z1100 21),Z5775,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u112 Z2073 112),Z6755,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3105,Z7811,Z3105,Z3105⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4999,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u21 Z1161 21),Z5836,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u98 Z2180 98),(R (R Z6837 u89 89) u123 123),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z3181 u58 58)⟩,⟨⟨Z354,Z5196,Z354,Z354⟩,⟨(R u32 Z1431 32),Z6098,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2363 48),Z7046,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩,⟨⟨Z621,Z5357,Z621,Z621⟩,⟨(R u96 Z1644 96),Z6334,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7315,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3680⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5581,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1956 98),(R Z6622 u123 123),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2839,(R (R Z7703 u89 89) u123 123),Z2839,Z2839⟩,Z4746⟩⟩,⟨⟨⟨Z160,Z5063,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5934,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2240 u123 123),Z6892,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R Z3262 u123 123)⟩,⟨⟨Z405,Z5231,Z405,Z405⟩,⟨Z1489,Z6142,Z1489,Z1489⟩,⟨(R u48 Z2410 48),(R Z7121 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨Z676,Z5416,Z676,Z676⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6414,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2713 113),Z7398,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨(R u67 Z972 67),Z5679,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z2006,(R Z6668 u123 123),Z2006,Z2006⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7722 u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4783⟩⟩,⟨⟨⟨Z258,Z5104,Z258,Z258⟩,⟨(R u57 Z1261 57),Z5996,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2286 112),(R Z6948 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3325⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5263,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z6202,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2467 48),Z7154,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3531⟩,⟨⟨Z735,Z5487,Z735,Z735⟩,⟨Z1818,(R Z6502 u89 89),Z1818,Z1818⟩,⟨Z2775,Z7497,Z2775,Z2775⟩,Z3854⟩,⟨⟨Z1025,Z5724,Z1025,Z1025⟩,⟨(R u48 Z2041 48),Z6725,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,Z7781,Z3005,Z3005⟩,Z4868⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5147,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1374,Z6038,Z1374,Z1374⟩,⟨Z2337,Z7016,Z2337,Z2337⟩,Z3378⟩,⟨⟨Z548,Z5302,Z548,Z548⟩,⟨(R u32 Z1580 32),Z6268,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2511 113),(R Z7242 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨Z775,Z5539,Z775,Z775⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6574,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2818,(R Z7550 u123 123),Z2818,Z2818⟩,Z3879⟩,⟨⟨Z1114,Z5785,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6762 u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,Z7818,Z3115,Z3115⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5028,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1168,Z5859,Z1168,Z1168⟩,⟨Z2200,Z6856,Z2200,Z2200⟩,(R u122 Z3191 122)⟩,⟨⟨Z360,Z5211,Z360,Z360⟩,⟨(R u96 Z1452 96),Z6106,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2378 112),Z7060,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3439⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5368,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z6350,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2664,(R Z7346 u89 89),Z2664,Z2664⟩,Z3715⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5586,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1963 98),Z6634,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2853,(R Z7707 u89 89),Z2853,Z2853⟩,Z4760⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5067,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1219 32),Z5958,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2249 48),Z6897,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z472,Z5247,Z472,Z472⟩,⟨(R (R Z1514 u85 85) u89 89),Z6154,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2430 112),(R (R Z7126 u89 89) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨Z680,Z5429,Z680,Z680⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨(R Z2731 u85 85),(R Z7437 u89 89),(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3820⟩,⟨⟨Z990,Z5692,Z990,Z990⟩,⟨Z2017,(R Z6682 u123 123),Z2017,Z2017⟩,⟨(R u122 Z2985 122),(R (R Z7728 u89 89) u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z4807⟩⟩,⟨⟨⟨Z263,Z5122,Z263,Z263⟩,⟨Z1315,Z6006,Z1315,Z1315⟩,⟨Z2305,(R Z6983 u89 89),Z2305,Z2305⟩,Z3331⟩,⟨⟨Z518,Z5267,Z518,Z518⟩,⟨(R u96 Z1557 96),(R Z6226 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R Z7161 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨Z739,Z5498,Z739,Z739⟩,⟨(R Z1844 u34 34),(R Z6510 u89 89),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2782 u114 114),(R Z7514 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3861⟩,⟨⟨Z1038,Z5744,Z1038,Z1038⟩,⟨(R u48 Z2048 48),Z6734,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3012 57),Z7797,(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4903⟩⟩,⟨⟨⟨Z310,Z5160,Z310,Z310⟩,⟨Z1383,Z6048,Z1383,Z1383⟩,⟨Z2341,Z7021,Z2341,Z2341⟩,Z3392⟩,⟨⟨Z568,Z5306,Z568,Z568⟩,⟨(R u96 Z1601 96),Z6278,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2605 113),Z7258,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5547,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1905,Z6586,Z1905,Z1905⟩,⟨Z2822,(R Z7562 u123 123),Z2822,Z2822⟩,Z3883⟩,⟨⟨Z1140,Z5792,Z1140,Z1140⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6773,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3141,Z7823,Z3141,Z3141⟩,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4960,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u85 85),Z5824,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u98 Z2167 98),(R Z6795 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3156 u121 121),(R Z7832 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u67 Z333 67),Z5183,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1411 u123 123),Z6074,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2349 48),(R Z7032 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨Z591,Z5330,Z591,Z591⟩,⟨(R u32 Z1629 32),Z6292,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2628,Z7273,Z2628,Z2628⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5562,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6600,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2831,Z7598,Z2831,Z2831⟩,Z4734⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5056,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R Z1195 u85 85),Z5871,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2209,(R Z6867 u123 123),Z2209,Z2209⟩,Z3232⟩,⟨⟨Z377,Z5221,Z377,Z377⟩,⟨(R u21 Z1474 21),Z6120,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2402 48),Z7075,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨Z648,Z5389,Z648,Z648⟩,⟨(R u96 Z1653 96),Z6378,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2675 u114 114),Z7371,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3759⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5658,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1990,Z6649,Z1990,Z1990⟩,⟨Z2887,(R Z7713 u89 89),Z2887,Z2887⟩,Z4772⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5072,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1241 96),Z5968,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),Z6918,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z484 u9 9),Z5254,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1520 32),Z6172,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2437 112),Z7140,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3519⟩,⟨⟨Z702,Z5470,Z702,Z702⟩,⟨Z1796,Z6436,Z1796,Z1796⟩,⟨Z2754,(R Z7472 u123 123),Z2754,Z2754⟩,Z3826⟩,⟨⟨Z1005,Z5697,Z1005,Z1005⟩,⟨Z2026,(R Z6696 u123 123),Z2026,Z2026⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7771,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,Z4838⟩⟩,⟨⟨⟨Z287,Z5138,Z287,Z287⟩,⟨(R u122 Z1351 122),(R Z6022 u123 123),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2318,(R Z6988 u89 89),Z2318,Z2318⟩,Z3339⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5280,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,(R Z6250 u89 89),Z1572,Z1572⟩,⟨(R u112 Z2479 112),Z7201,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3591⟩,⟨⟨Z746,Z5526,Z746,Z746⟩,⟨(R u98 Z1856 98),(R Z6520 u89 89),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2795,(R Z7521 u89 89),Z2795,Z2795⟩,Z3868⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5760,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2067 112),(R Z6746 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,Z7804,Z3077,Z3077⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4991,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1151 21),Z5832,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u122 (R u98 Z2176 98) 122),(R Z6833 u89 89),(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,Z3168⟩,⟨⟨(R u67 Z345 67),Z5189,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1425 32),Z6086,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),(R Z7042 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z616,Z5337,Z616,Z616⟩,⟨(R u32 Z1638 32),Z6314,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2648,(R Z7281 u123 123),Z2648,Z2648⟩,Z3672⟩,⟨⟨Z900,Z5573,Z900,Z900⟩,⟨(R Z1950 u34 34),Z6608,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2836,(R Z7699 u89 89),Z2836,Z2836⟩,Z4742⟩⟩,⟨⟨⟨Z156,Z5060,Z156,Z156⟩,⟨Z1199,Z5887,Z1199,Z1199⟩,⟨Z2237,Z6884,Z2237,Z2237⟩,Z3252⟩,⟨⟨Z383,Z5227,Z383,Z383⟩,⟨(R u21 Z1483 21),Z6136,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2407 48),(R Z7093 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3491⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5404,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),(R Z6396 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2680 u114 114),(R Z7381 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3763⟩,⟨⟨Z969,Z5668,Z969,Z969⟩,⟨Z1997,Z6658,Z1997,Z1997⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7718 u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4776⟩⟩,⟨⟨⟨Z187,Z5094,Z187,Z187⟩,⟨Z1250,Z5980,Z1250,Z1250⟩,⟨(R u112 Z2280 112),Z6931,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨Z504,Z5259,Z504,Z504⟩,⟨(R u32 Z1531 32),(R Z6190 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2461 48),Z7146,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3525⟩,⟨⟨Z721,Z5480,Z721,Z721⟩,⟨(R u67 Z1800 67),Z6448,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2764,Z7494,Z2764,Z2764⟩,Z3830⟩,⟨⟨Z1017,Z5707,Z1017,Z1017⟩,⟨(R u48 Z2035 48),Z6714,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3000 57),Z7777,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4860⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5144,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1362,Z6032,Z1362,Z1362⟩,⟨Z2332,Z7005,Z2332,Z2332⟩,Z3359⟩,⟨⟨Z545,Z5293,Z545,Z545⟩,⟨(R u32 Z1576 32),Z6262,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2484 112),(R Z7239 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩,⟨⟨Z765,Z5534,Z765,Z765⟩,⟨(R u98 Z1860 98),(R Z6532 u89 89),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7545,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3876⟩,⟨⟨(R u21 Z1101 21),Z5776,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2074 112),Z6756,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3106 57),(R Z7813 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5001,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u21 Z1162 21),Z5837,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u122 (R u98 Z2182 98) 122),(R Z6838 u89 89),(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,Z3182⟩,⟨⟨Z356,Z5197,Z356,Z356⟩,⟨(R u32 Z1432 32),Z6100,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2364 48),Z7049,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨Z622,Z5359,Z622,Z622⟩,⟨(R u96 Z1645 96),(R Z6342 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2660,Z7316,Z2660,Z2660⟩,Z3688⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5582,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 Z1957 98),(R Z6624 u123 123),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2840,(R Z7704 u89 89),Z2840,Z2840⟩,Z4751⟩⟩,⟨⟨⟨Z161,Z5064,Z161,Z161⟩,⟨(R u32 Z1215 32),Z5951,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2241 u123 123),Z6894,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3264⟩,⟨⟨Z459,Z5236,Z459,Z459⟩,⟨Z1502,Z6144,Z1502,Z1502⟩,⟨(R u48 Z2411 48),(R Z7122 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨Z677,Z5417,Z677,Z677⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6416,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2718 113),(R Z7400 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3800⟩,⟨⟨(R u67 Z981 67),Z5681,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z2007,Z6670,Z2007,Z2007⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7723 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4784⟩⟩,⟨⟨⟨Z260,Z5107,Z260,Z260⟩,⟨(R u57 Z1267 57),Z5998,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2295,Z6952,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5264,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z6206,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2468 48),(R Z7156 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3533⟩,⟨⟨Z736,Z5495,Z736,Z736⟩,⟨Z1825,(R Z6504 u89 89),Z1825,Z1825⟩,⟨Z2776,(R Z7499 u123 123),Z2776,Z2776⟩,Z3858⟩,⟨⟨Z1031,Z5727,Z1031,Z1031⟩,⟨(R u48 Z2044 48),(R Z6729 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,Z7783,Z3006,Z3006⟩,Z4870⟩⟩,⟨⟨⟨Z300,Z5152,Z300,Z300⟩,⟨Z1375,Z6040,Z1375,Z1375⟩,⟨Z2338,Z7017,Z2338,Z2338⟩,Z3384⟩,⟨⟨(R u67 Z556 67),Z5303,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1581 32),Z6270,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z7243 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3619⟩,⟨⟨Z777,Z5540,Z777,Z777⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6576,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2819,Z7551,Z2819,Z2819⟩,Z3880⟩,⟨⟨Z1121,Z5786,Z1121,Z1121⟩,⟨Z2110,(R Z6768 u89 89),Z2110,Z2110⟩,⟨(R u57 Z3118 57),Z7819,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5042,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1173,Z5860,Z1173,Z1173⟩,⟨Z2203,(R Z6861 u123 123),Z2203,Z2203⟩,Z3208⟩,⟨⟨Z365,Z5213,Z365,Z365⟩,⟨(R u96 Z1456 96),Z6108,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2385 112),Z7061,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3446⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5374,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z6352,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2671,(R Z7347 u89 89),Z2671,Z2671⟩,Z3719⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5597,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1969 98),Z6635,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2864,(R Z7708 u89 89),Z2864,Z2864⟩,Z4762⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5068,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1221 32),Z5960,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),(R Z6899 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z475,Z5250,Z475,Z475⟩,⟨(R Z1515 u89 89),Z6156,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2432 112),(R Z7127 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3509⟩,⟨⟨Z689,Z5430,Z689,Z689⟩,⟨(R (R Z1787 u3 3) u33 33),Z6428,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2734,(R (R Z7442 u89 89) u123 123),Z2734,Z2734⟩,Z3821⟩,⟨⟨Z991,Z5693,Z991,Z991⟩,⟨Z2018,(R Z6684 u123 123),Z2018,Z2018⟩,⟨(R u122 Z2988 122),(R Z7729 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z4814⟩⟩,⟨⟨⟨Z265,Z5127,Z265,Z265⟩,⟨(R Z1329 u58 58),Z6008,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2310,(R Z6984 u89 89),Z2310,Z2310⟩,Z3333⟩,⟨⟨Z519,Z5269,Z519,Z519⟩,⟨(R u96 Z1558 96),Z6230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2474 112),(R Z7165 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨Z740,Z5505,Z740,Z740⟩,⟨(R u98 Z1845 98),(R Z6512 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2783 u114 114),(R Z7515 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3862⟩,⟨⟨Z1039,Z5745,Z1039,Z1039⟩,⟨(R u48 Z2050 48),(R Z6737 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3015 57),Z7798,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4904⟩⟩,⟨⟨⟨Z320,Z5164,Z320,Z320⟩,⟨Z1385,Z6050,Z1385,Z1385⟩,⟨Z2342,Z7023,Z2342,Z2342⟩,Z3393⟩,⟨⟨Z569,Z5309,Z569,Z569⟩,⟨(R u96 Z1602 96),Z6280,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2613 113),(R Z7263 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5548,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1911,Z6588,Z1911,Z1911⟩,⟨Z2823,Z7563,Z2823,Z2823⟩,Z3884⟩,⟨⟨(R Z1142 u85 85),Z5810,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2136,(R Z6777 u123 123),Z2136,Z2136⟩,⟨Z3151,(R Z7825 u123 123),Z3151,Z3151⟩,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4961,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,Z5825,Z1147,Z1147⟩,⟨(R u122 (R u98 Z2170 98) 122),(R Z6830 u89 89),(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨(R Z3157 u121 121),(R Z7842 u123 123),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z335,Z5184,Z335,Z335⟩,⟨(R u32 Z1414 32),Z6076,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2350 48),(R Z7036 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412⟩,⟨⟨Z593,Z5332,Z593,Z593⟩,⟨(R u32 Z1632 32),Z6298,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2645,Z7274,Z2645,Z2645⟩,Z3665⟩,⟨⟨Z883,Z5563,Z883,Z883⟩,⟨(R (R Z1923 u69 69) u97 97),Z6602,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2833,(R Z7616 u123 123),Z2833,Z2833⟩,Z4736⟩⟩,⟨⟨⟨Z141,Z5057,Z141,Z141⟩,⟨(R Z1196 u85 85),Z5872,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2212,Z6868,Z2212,Z2212⟩,Z3234⟩,⟨⟨Z378,Z5223,Z378,Z378⟩,⟨(R u21 Z1477 21),(R Z6126 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2403 48),(R Z7084 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5391,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z6380,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2676 u114 114),(R Z7375 u123 123),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3760⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5659,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1993,Z6651,Z1993,Z1993⟩,⟨Z2890,(R Z7714 u89 89),Z2890,Z2890⟩,Z4773⟩⟩,⟨⟨⟨Z184,Z5077,Z184,Z184⟩,⟨(R u96 Z1242 96),Z5974,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2269 112),(R Z6921 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317⟩,⟨⟨Z497,Z5255,Z497,Z497⟩,⟨(R u32 Z1521 32),Z6178,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2456 48),Z7141,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3521⟩,⟨⟨Z706,Z5471,Z706,Z706⟩,⟨Z1797,(R Z6442 u123 123),Z1797,Z1797⟩,⟨(R (R Z2757 u50 50) u53 53),Z7473,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3827⟩,⟨⟨Z1014,Z5702,Z1014,Z1014⟩,⟨Z2027,Z6698,Z2027,Z2027⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7772,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,Z4843⟩⟩,⟨⟨⟨Z289,Z5139,Z289,Z289⟩,⟨(R u122 Z1353 122),(R Z6024 u123 123),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2319,(R (R Z6990 u89 89) u123 123),Z2319,Z2319⟩,Z3341⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5284,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6252 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2480 112),Z7202,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3594⟩,⟨⟨Z748,Z5529,Z748,Z748⟩,⟨(R u98 Z1857 98),(R (R Z6526 u89 89) u123 123),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2796,Z7532,Z2796,Z2796⟩,Z3873⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5764,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2070 112),Z6748,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3078 u58 58),(R Z7806 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z4996,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R u21 Z1159 21),Z5833,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u98 Z2177 98),(R Z6834 u89 89),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R Z3179 u58 58)⟩,⟨⟨(R Z350 u69 69),Z5192,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1426 32),Z6088,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),Z7044,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3430⟩,⟨⟨Z617,Z5339,Z617,Z617⟩,⟨(R u32 Z1642 32),Z6322,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7288 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3675⟩,⟨⟨(R Z904 u17 17),Z5574,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1951 98),Z6614,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2837,(R Z7700 u89 89),Z2837,Z2837⟩,Z4743⟩⟩,⟨⟨⟨Z158,Z5061,Z158,Z158⟩,⟨(R Z1200 u85 85),Z5903,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2238 u123 123),Z6887,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3260 u123 123)⟩,⟨⟨Z403,Z5229,Z403,Z403⟩,⟨(R u21 Z1484 21),Z6138,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2408 48),(R Z7119 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3495⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5405,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),(R Z6406 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2708 113),(R Z7386 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩,⟨⟨(R u67 Z970 67),Z5669,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1999,Z6660,Z1999,Z1999⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7719 u89 89),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4778⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5097,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1255,(R Z5986 u89 89),Z1255,Z1255⟩,⟨(R u112 Z2281 112),Z6939,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3323⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5260,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6192 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2462 48),Z7152,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3527⟩,⟨⟨Z723,Z5482,Z723,Z723⟩,⟨(R u67 Z1809 67),(R Z6498 u89 89),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2769,Z7495,Z2769,Z2769⟩,Z3831⟩,⟨⟨Z1018,Z5712,Z1018,Z1018⟩,⟨(R u48 Z2038 48),(R Z6720 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3002 57),Z7778,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4863⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5145,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1370,Z6034,Z1370,Z1370⟩,⟨Z2333,Z7012,Z2333,Z2333⟩,Z3372⟩,⟨⟨(R u67 Z546 67),Z5298,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1578 32),Z6266,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2485 112),(R Z7240 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩,⟨⟨Z773,Z5537,Z773,Z773⟩,⟨Z1869,Z6570,Z1869,Z1869⟩,⟨(R (R Z2813 u51 51) u53 53),Z7547,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3877⟩,⟨⟨(R u21 Z1102 21),Z5783,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨Z3108,Z7814,Z3108,Z3108⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5007,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u21 Z1164 21),Z5849,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2189,Z6849,Z2189,Z2189⟩,(R Z3184 u58 58)⟩,⟨⟨Z357,Z5202,Z357,Z357⟩,⟨(R u96 Z1444 96),Z6102,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2375 112),(R Z7051 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩,⟨⟨Z628,Z5360,Z628,Z628⟩,⟨(R u96 Z1646 96),Z6346,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2661,(R Z7344 u89 89),Z2661,Z2661⟩,Z3708⟩,⟨⟨Z920,Z5583,Z920,Z920⟩,⟨Z1960,Z6626,Z1960,Z1960⟩,⟨Z2841,(R Z7705 u89 89),Z2841,Z2841⟩,Z4754⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5065,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1216 32),Z5954,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2247 48),Z6895,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z470,Z5239,Z470,Z470⟩,⟨Z1508,Z6146,Z1508,Z1508⟩,⟨(R u112 Z2428 112),(R Z7123 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨Z678,Z5423,Z678,Z678⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6418,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2719 113),(R Z7409 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩,⟨⟨(R Z984 u81 81),Z5683,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2015,Z6672,Z2015,Z2015⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R Z7725 u89 89) u123 123),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4799⟩⟩,⟨⟨⟨Z261,Z5110,Z261,Z261⟩,⟨(R (R Z1275 u9 9) u17 17),Z6002,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2302,Z6955,Z2302,Z2302⟩,Z3327⟩,⟨⟨(R Z511 u66 66),Z5265,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1548 96),Z6212,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2471 48),Z7157,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3536⟩,⟨⟨Z737,Z5496,Z737,Z737⟩,⟨Z1827,(R Z6506 u89 89),Z1827,Z1827⟩,⟨Z2780,Z7500,Z2780,Z2780⟩,Z3859⟩,⟨⟨Z1036,Z5733,Z1036,Z1036⟩,⟨(R u48 Z2045 48),Z6730,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z7787,Z3009,Z3009⟩,Z4875⟩⟩,⟨⟨⟨Z308,Z5154,Z308,Z308⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨Z2339,Z7018,Z2339,Z2339⟩,Z3385⟩,⟨⟨(R Z561 u73 73),Z5304,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1582 32),Z6272,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2602 113),(R Z7244 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5541,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6580,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2820,Z7556,Z2820,Z2820⟩,Z3881⟩,⟨⟨Z1133,Z5787,Z1133,Z1133⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6771,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3121,(R Z7821 u123 123),Z3121,Z3121⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5043,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1181,Z5862,Z1181,Z1181⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,Z3211⟩,⟨⟨Z366,Z5214,Z366,Z366⟩,⟨(R u96 Z1457 96),Z6110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2388 112),Z7064,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5376,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R Z6358 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2672,(R Z7349 u89 89),Z2672,Z2672⟩,Z3733⟩,⟨⟨Z936,Z5603,Z936,Z936⟩,⟨Z1974,Z6640,Z1974,Z1974⟩,⟨Z2865,(R (R Z7710 u89 89) u123 123),Z2865,Z2865⟩,Z4763⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5069,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1229 96),Z5962,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),(R Z6906 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z477,Z5251,Z477,Z477⟩,⟨(R Z1516 u85 85),(R Z6162 u123 123),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2433 112),Z7137,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3510⟩,⟨⟨Z694,Z5448,Z694,Z694⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6430,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R Z7443 u89 89),Z2748,Z2748⟩,Z3823⟩,⟨⟨Z992,Z5694,Z992,Z992⟩,⟨Z2019,Z6686,Z2019,Z2019⟩,⟨(R u122 Z2991 122),(R (R Z7732 u89 89) u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z4816⟩⟩,⟨⟨⟨Z267,Z5132,Z267,Z267⟩,⟨(R Z1333 u58 58),Z6012,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2313,(R Z6985 u89 89),Z2313,Z2313⟩,Z3335⟩,⟨⟨Z522,Z5272,Z522,Z522⟩,⟨(R u96 Z1559 96),Z6234,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2475 112),(R Z7168 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3564⟩,⟨⟨Z741,Z5508,Z741,Z741⟩,⟨(R u98 Z1846 98),(R Z6514 u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2785 u114 114),(R Z7517 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3863⟩,⟨⟨Z1040,Z5746,Z1040,Z1040⟩,⟨(R u112 Z2058 112),Z6740,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z7799,Z3018,Z3018⟩,Z4906⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5167,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1407 u89 89),(R Z6058 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2343,(R Z7025 u123 123),Z2343,Z2343⟩,Z3394⟩,⟨⟨Z586,Z5311,Z586,Z586⟩,⟨(R u96 Z1607 96),(R Z6286 u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2614 113),Z7265,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5550,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1918 u97 97),(R Z6594 u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2827,(R Z7566 u123 123),Z2827,Z2827⟩,Z3885⟩,⟨⟨(R Z1143 u85 85),Z5813,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2159 u58 58),Z6778,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3152 u121 121),Z7826,(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25127 ok25127)
