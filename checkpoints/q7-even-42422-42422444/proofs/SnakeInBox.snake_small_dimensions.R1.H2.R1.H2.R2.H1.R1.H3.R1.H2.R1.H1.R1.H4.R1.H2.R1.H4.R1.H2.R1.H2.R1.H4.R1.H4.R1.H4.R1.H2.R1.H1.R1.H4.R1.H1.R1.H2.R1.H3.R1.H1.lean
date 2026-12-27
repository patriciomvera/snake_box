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
private def s20600 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379535382582227583000) (lf 2113540) (lf 2113540)) (node (lf 11879686289) (lf 9372026969911710318676) (lf 11879686289) (lf 11879686289)) (node (lf 16711885015) (lf 1125990074984349732) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 114908697059469) (lf 9297978754052024352796) (lf 114908697059469) (lf 114908697059469)) (node (lf 137451705696443) (lf 1125974681821003784) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587351) (lf 127556905664586) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 86322065875085) (lf 6641611585233067819048) (lf 86322065875085) (lf 86322065875085)) (node (lf 179225630408775) (lf 7453178238191565750286) (lf 179225630408775) (lf 179225630408775)) (lf 68726792233005) (lf 3441021)) (node (node (lf 22542605918217) (lf 7600959373956556062766) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 129752305074196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712016089) (lf 7895909108658213191704))) (node (node (node (lf 1630375) (lf 7896134288639582126104) (lf 1630375) (lf 1630375)) (node (lf 12416622741) (lf 141297177247764) (lf 12416622741) (lf 12416622741)) (node (lf 138003542139091) (lf 137450094542886) (lf 138003542139091) (lf 138003542139091)) (lf 3244315)) (node (node (lf 1237015) (lf 8855401011470265925660) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1044909888260341768) (lf 12685107373) (lf 12685107373)) (node (lf 1810641) (lf 137454926381166) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 86441664369572614550765582) (lf 7822239234749645635624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1044949476249747592) (lf 891790796242960398) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1648386740299874350) (lf 7379382255796850196496)) (node (node (lf 8560118009301034123428) (lf 9298122879135705120814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948553) (lf 891795194289471510) (lf 16174948553) (lf 16174948553)) (lf 2072701) (lf 9297870665461944008728))) (node (node (node (lf 11342651529) (lf 9372080980121890029592) (lf 11342651529) (lf 11342651529)) (node (lf 105015642742935) (lf 630578717978099720) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 966706) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 84628054252200188107210760) (lf 8855193846986918133790) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 81373255860236) (lf 12819325103) (lf 12819325103)) (node (lf 15638257831) (lf 1126010965705277514) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 1319071) (lf 8043681228427855724584) (lf 1319071) (lf 1319071)) (node (lf 128657491869899) (lf 891790799464349710) (lf 128657491869899) (lf 128657491869899)) (lf 111225898279995991730552880) (lf 6862945479326081286160)) (node (node (lf 130304007577765) (lf 7896161326730020814902) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368595) (lf 738675009203240986) (lf 14564368595) (lf 14564368595)) (lf 1153061708313116862) (lf 6420241640352802766872))) (node (node (node (lf 43433863667727) (lf 9150341751067296202780) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 82472499068936) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1062964968028782642) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 1270064576834289691) (lf 7896107270340352737310) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 401441) (lf 9396207628) (lf 401441) (lf 401441)) (lf 136904835670185) (lf 3375473)) (node (node (lf 125356406538405) (lf 9150548923247225389096) (lf 125356406538405) (lf 125356406538405)) (node (lf 61028197556295) (lf 738671706104954900) (lf 61028197556295) (lf 61028197556295)) (lf 16980582613) (lf 8855337954478412857360)) (node (node (lf 131404458746023) (lf 9150539933640156676168) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609976631495) (lf 909817289648783396) (lf 122609976631495) (lf 122609976631495)) (lf 3260675) (lf 9371729699350954491928)))) (node (node (node (node (lf 1409392645) (lf 8043618169236979400728) (lf 1409392645) (lf 1409392645)) (node (lf 16174686353) (lf 9372081028500401651824) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 945847186716246054) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 7822320292945868685340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705688218) (lf 127552476479496) (lf 137451705688218) (lf 137451705688218)) (node (lf 17114587295) (lf 137452510462026) (lf 17114587295) (lf 17114587295)) (lf 3211591)) (node (node (lf 121506572230797) (lf 9297942731852075089960) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 738668407570071566) (lf 127007486189767) (lf 127007486189767)) (lf 139104127639725) (lf 3359103)) (node (node (lf 89464347826477860678582280) (lf 8855337970971087274030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465169) (lf 7748524305053594992660) (lf 5436465169) (lf 5436465169)) (lf 69827377979451) (lf 6420178589958019465240))) (node (node (node (lf 22541129293829) (lf 9298086838244058185752) (lf 22541129293829) (lf 22541129293829)) (node (lf 12148056213) (lf 11006910500) (lf 12148056213) (lf 12148056213)) (node (lf 122610245066955) (lf 891803993603883046) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 47832447049751) (lf 9372026939125384740892) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 5534662810227242549260) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 945864781318471750) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 105014032031887) (lf 9150404808059149271080) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663051) (lf 1071934784022134798) (lf 1663051) (lf 1663051)) (lf 131407411798191) (lf 9297843639466133225488)) (node (node (lf 163831125229612) (lf 7822320306140008218676) (lf 163831125229612) (lf 163831125229612)) (node (lf 50033618231379) (lf 1125982378402398230) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025498287898684) (lf 6715371531134182948888))) (node (node (node (lf 24740957921293) (lf 7600770212876601507868) (lf 24740957921293) (lf 24740957921293)) (node (lf 101167352037526) (lf 7453124191697502322696) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241820749) (lf 1044943972181000242) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 119309428007061) (lf 6715398556030482104350) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 7748308127873434304524) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 9224416987425234813010) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 1351717) (lf 7822347321140702724136) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504204) (lf 1044913186795225102) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 132507057856721) (lf 8855193839290336739344)) (node (node (lf 130303739076749) (lf 9298122883533751631926) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 945840589646479386) (lf 14832803989) (lf 14832803989)) (lf 1056889) (lf 6641611576436974796824))) (node (node (node (lf 10671497359) (lf 7895981168451274506268) (lf 10671497359) (lf 10671497359)) (node (lf 16711622837) (lf 90169080578056) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 1062977062656868402) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 120409073901723) (lf 9298059819944828796958) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 7305577264003856629774) (lf 1564857) (lf 1564857)) (lf 9150666052579047833768) (lf 3506545)) (node (node (lf 1324087980348211239) (lf 9372026945722454507560) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 100949364644900102929465358) (lf 91269397528596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 138555109966004) (lf 8855391997673941401616)) (node (node (lf 1071961176664227982) (lf 9298122893429356281928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917878962176150) (lf 1125990074983792676) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326211) (lf 7896017195049270280216)))) (node (node (node (node (lf 1237129) (lf 7896107267041817853976) (lf 1237129) (lf 1237129)) (node (lf 3959873587) (lf 1157506477490077708) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1125991174495420454) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 99516339658901) (lf 9298059818845317169180) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124061) (lf 137448081276936) (lf 4094124061) (lf 4094124061)) (node (lf 1056861) (lf 129757942218856) (lf 1056861) (lf 1056861)) (lf 3424585)) (node (node (lf 8117414157133615939732) (lf 7600869298665473605672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865450695) (lf 738668412133474318) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8855504637150434525356) (lf 3473791)) (node (node (lf 92919941079177) (lf 8855364992568851546158) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 1044916485330108436) (lf 7583965201) (lf 7583965201)) (lf 139105067163867) (lf 7379409281792660979736))) (node (node (node (lf 22541666230281) (lf 9298113859841822457880) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638307680279) (lf 111061479538738) (lf 34638307680279) (lf 34638307680279)) (node (lf 138003676356763) (lf 1071947978699030566) (lf 138003676356763) (lf 138003676356763)) (lf 3440927)) (node (node (lf 1252047979033116695) (lf 6641584558137745408030) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341883) (lf 7453124193896525578252) (lf 8523341883) (lf 8523341883)) (node (lf 15906709733) (lf 1126008766682021958) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 8191075032088930599054) (lf 7600896320263237877800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 181425459019851) (lf 115458251046926) (lf 181425459019851) (lf 181425459019851)) (lf 9372026984762366017742) (lf 7822122127965194256400)) (node (node (lf 1417261) (lf 7822320307239519846454) (lf 1417261) (lf 1417261)) (node (lf 14363033811) (lf 10067296278) (lf 14363033811) (lf 14363033811)) (lf 69827243729007) (lf 7600815246673852039192))) (node (node (node (lf 94568470151309) (lf 9371657643955939688476) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825655861) (lf 8781289765007005958152) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 1126008766681628722) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 7969822190145161576584) (lf 7379517371482252951582) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 738667312621846540) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803303) (lf 1126015363751788626) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 1315075283132653572) (lf 9298086847040151207976) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 121509793849485) (lf 1125977980356444174) (lf 121509793849485) (lf 121509793849485)) (lf 9445818464106941382832) (lf 8855220860888101011472)) (node (node (lf 1062952877965025420) (lf 7896107285733515526202) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106488855) (lf 127553684439066) (lf 48934106488855) (lf 48934106488855)) (lf 2105593) (lf 7527055291976643887128))) (node (node (node (lf 1187857) (lf 7895990175650529263644) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9127215112) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 1126029657402867762) (lf 8523604047) (lf 8523604047)) (lf 3522871)) (node (node (lf 119859250954395) (lf 8855392005370522796062) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 6124994650483552600078) (lf 1548473) (lf 1548473)) (lf 15906726091) (lf 3408249)) (node (node (lf 100617059377319) (lf 9298122878036193493036) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439695047) (lf 9932521492) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511223) (lf 9298239956233342550032)) (node (node (lf 7583703087) (lf 8855392031758801862734) (lf 7583703087) (lf 7583703087)) (node (lf 5973401673) (lf 130852890460196) (lf 5973401673) (lf 5973401673)) (lf 3482023) (lf 7600878297068635340824)))) (node (node (node (node (lf 1368207) (lf 9298059816646293913624) (lf 1368207) (lf 1368207)) (node (lf 93089501971846011145191444) (lf 738678859507204116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 67626072629275) (lf 127554489745446) (lf 67626072629275) (lf 67626072629275)) (lf 3408153)) (node (node (lf 116558702772373) (lf 8855364982673246896156) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094009373) (lf 8560235080896750436360) (lf 4094009373) (lf 4094009373)) (node (lf 1827033) (lf 130857722298476) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 17044242358287) (lf 9150395800859894513704) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135754527527676485877768) (lf 7453232281387094294542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826572574767) (lf 5829855753602429288464)) (node (node (lf 97318121808009) (lf 7896161322331974303790) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448465) (lf 90170020102166) (lf 14027448465) (lf 14027448465)) (lf 1144052860663447770) (lf 7895918115857467949080))) (node (node (node (lf 9740205152083120300036) (lf 9298122867041077215256) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 65425170161687) (lf 2105462) (lf 65425170161687) (lf 65425170161687)) (node (lf 138003407790235) (lf 14093533234) (lf 138003407790235) (lf 138003407790235)) (lf 3195173)) (node (node (lf 14429708439) (lf 7527028273677414498334) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 5682263784414951669772) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 8781713139655863271498) (lf 15906676901) (lf 15906676901)) (lf 3359063)) (node (node (lf 270367) (lf 7527172394363048755240) (lf 270367) (lf 270367)) (node (lf 1053962173398221003) (lf 9530425358) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9372026984762097385646) (lf 6198817656675055681552)) (node (node (lf 7315234829) (lf 9371846809433940754486) (lf 7315234829) (lf 7315234829)) (node (lf 12544200349672429731860) (lf 945838393039405078) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578824415) (lf 8855193843688383250456))) (node (node (node (lf 1171471) (lf 7379454319987958022172) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 81372987424776) (lf 8120639541) (lf 8120639541)) (node (lf 16980353243) (lf 1071967769371164722) (lf 16980353243) (lf 16980353243)) (lf 3326251)) (node (node (lf 50031738740763) (lf 7379535385880762466334) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 9395650572) (lf 499769) (lf 499769)) (lf 128108608430249) (lf 3211631)) (node (node (lf 125905692598437) (lf 9298113868637915480104) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062970472298815690) (lf 8559964871516177481748) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 974899) (lf 9297978747454954586128)) (node (node (lf 4228243471) (lf 8855365006862502707272) (lf 4228243471) (lf 4228243471)) (node (lf 65426780905495) (lf 945840592062660634) (lf 65426780905495) (lf 65426780905495)) (lf 3195139) (lf 8043564126041450856472))) (node (node (node (lf 82209907429036952849072140) (lf 7600878299267658596380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 1044909887320375304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070927) (lf 111063962566726) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 9298239963929923944478) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 7748308128972945932302) (lf 2105529) (lf 2105529)) (lf 1941613) (lf 3219847)) (node (node (lf 12282355879) (lf 7822239238048180518958) (lf 12282355879) (lf 12282355879)) (node (lf 8191291231262545068174) (lf 81371779710996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826975031351) (lf 6715317487938654404632)) (node (node (lf 11879702701) (lf 8855401042256591503444) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 891802894092255268) (lf 5973385241) (lf 5973385241)) (lf 3178761) (lf 8855256894083166552088))))) (node (node (node (node (node (lf 872488965) (lf 7527109335172172431384) (lf 872488965) (lf 872488965)) (node (lf 16174686381) (lf 9372081013107238862932) (lf 16174686381) (lf 16174686381)) (node (lf 14564384921) (lf 11140481062) (lf 14564384921) (lf 14564384921)) (lf 3293455)) (node (node (lf 7674566190327676371080) (lf 9371765730346996776988) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065261210) (lf 108860778528776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038111) (lf 129755928952906) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 103914386186389) (lf 6715398561528040243240) (lf 103914386186389) (lf 103914386186389)) (node (lf 179226167279687) (lf 8781343811501069385742) (lf 179226167279687) (lf 179226167279687)) (lf 1639378441600868396) (lf 3473789)) (node (node (lf 57727112241189) (lf 7822320302841473335342) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 130851816718356) (lf 1712209) (lf 1712209)) (lf 1153058409375531192) (lf 8855139800492854706200))) (node (node (node (lf 891803995751956616) (lf 8043708241229526974488) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 103915996881045) (lf 945838393777602582) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003542139083) (lf 7453376409769309945894) (lf 138003542139083) (lf 138003542139083)) (lf 3277083)) (node (node (lf 30238650343447) (lf 9298122869240100470812) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 1071931486024613896) (lf 12685107357) (lf 12685107357)) (node (lf 1777873) (lf 16778215542) (lf 1777873) (lf 1777873)) (lf 3375437)) (node (node (lf 87421577519247) (lf 7896026211044618059816) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044953874296258696) (lf 909805195020877838) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140203907735783) (lf 7600743184681767469072)) (node (node (lf 8560118009301034123400) (lf 9371909855430677545006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027399313) (lf 909809593067388950) (lf 14027399313) (lf 14027399313)) (lf 14020102025499227553884) (lf 9371657641756916432920))) (node (node (node (lf 13490135177) (lf 6198817663272125448220) (lf 13490135177) (lf 13490135177)) (node (lf 855785096552431766) (lf 76974940848136) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869909) (lf 16778215474) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 84628054252200188107194376) (lf 9150341752166807830558) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 666609718583787532) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 8707908153360427843666) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 1319069) (lf 8855337967672552390696) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 9224263827654508593166) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104) (lf 7379454313390888255504)) (node (node (lf 130304007577741) (lf 8855392018564662329398) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 91269800181786) (lf 14832804051) (lf 14832804051)) (lf 2105473) (lf 7379472332187444281368))) (node (node (node (lf 1215997190170869775) (lf 9297915703657241051164) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622839) (lf 7748308125674411048968) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 1071972167417741362) (lf 16980353181) (lf 16980353181)) (lf 3195187)) (node (node (lf 102815008792731) (lf 8043681222930297585694) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056817) (lf 137448349712396) (lf 1056817) (lf 1056817)) (lf 9150666052579048063144) (lf 3408241)) (node (node (lf 125356406571173) (lf 9298122875837170237480) (lf 125356406571173) (lf 125356406571173)) (node (lf 43435743043599) (lf 90169885884436) (lf 43435743043599) (lf 43435743043599)) (lf 16980582581) (lf 9298059812248247402512)) (node (node (lf 855780697969049742) (lf 9298113886230101524552) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631447) (lf 945846087204618276) (lf 122609976631447) (lf 122609976631447)) (lf 3285391) (lf 6715425574329711493144)))) (node (node (node (node (lf 2483134469) (lf 7527172385566955733016) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 945830694041690120) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711885001) (lf 1062940778772709414) (lf 16711885001) (lf 16711885001)) (lf 3490065)) (node (node (lf 1220629) (lf 7896107269240841109532) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 127557442535506) (lf 778333) (lf 778333)) (lf 3227975)) (node (node (lf 103914386137229) (lf 9371729708147047514152) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893181639) (lf 90169483231246) (lf 13893181639) (lf 13893181639)) (lf 139104127590605) (lf 3383707)) (node (node (lf 89464347826477860678565896) (lf 9150485876150976970798) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448841) (lf 891794097999233044) (lf 5436448841) (lf 5436448841)) (lf 68727731871803) (lf 6641539518842936737816))) (node (node (node (lf 40133315338245) (lf 9371873814539030609944) (lf 40133315338245) (lf 40133315338245)) (node (lf 846777897163456660) (lf 17248321572) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 138003676356819) (lf 8781559997477323096102) (lf 138003676356819) (lf 138003676356819)) (lf 3473693)) (node (node (lf 1252030385236410391) (lf 9372080982320913285148) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091037) (lf 6051171644292049518604) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1044943973120802886) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 122606218076303) (lf 9297978760649094119464) (lf 122606218076303) (lf 122606218076303)) (node (lf 50033081294923) (lf 78073244827662) (lf 50033081294923) (lf 50033081294923)) (lf 140203773452495) (lf 6198808649475800924176)) (node (node (lf 19998818348) (lf 7896107282434980642868) (lf 19998818348) (lf 19998818348)) (node (lf 6107619411) (lf 108861718052886) (lf 6107619411) (lf 6107619411)) (lf 16980599021) (lf 6862945483724127797272))) (node (node (node (lf 9887797121271134789636) (lf 7822131141761518780444) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 855785096552431766) (lf 7748272096877392019464) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8389369941) (lf 1062958370958917682) (lf 8389369941) (lf 8389369941)) (lf 3424553)) (node (node (lf 6789122479188201341064) (lf 7379481342685233922078) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325175) (lf 84671790792716) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 9224435001823744327762) (lf 62129453998121) (lf 62129453998121)) (lf 3514795)) (node (node (lf 29140078370853) (lf 7896134297435675148328) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 8781713106670514438158) (lf 130306155323595) (lf 130306155323595)) (lf 132507057856689) (lf 9297915697060171284496)) (node (node (lf 130304812884109) (lf 9298239977124063477814) (lf 130304812884109) (lf 130304812884109)) (node (lf 990910679573217428) (lf 84670314594330) (lf 990910679573217428) (lf 990910679573217428)) (lf 1056881) (lf 6715398552731947221016))) (node (node (node (lf 13892722831) (lf 7379481341585722294300) (lf 13892722831) (lf 13892722831)) (node (lf 12416524441) (lf 747672308289945608) (lf 12416524441) (lf 12416524441)) (node (lf 6376054863) (lf 1071984262045827122) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 102265185861787) (lf 7822347315643144585246) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564849) (lf 8781316789903305113614) (lf 1564849) (lf 1564849)) (lf 9150666052578913616040) (lf 3539313)) (node (node (lf 161631296618535) (lf 9372062974519473537064) (lf 161631296618535) (lf 161631296618535)) (node (lf 100949364644900102929432590) (lf 8781397857995132813332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136354744402100) (lf 9298113855443775946768)) (node (node (lf 1450033) (lf 9298239987019668127816) (lf 1450033) (lf 1450033)) (node (lf 999917878962077846) (lf 108862657576996) (lf 999917878962077846) (lf 999917878962077846)) (lf 3350935) (lf 6863008534118911098904)))) (node (node (node (node (lf 1368201) (lf 8043681219631762702360) (lf 1368201) (lf 1368201)) (node (lf 1378133375436881971) (lf 88520081686540) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51133398212635) (lf 108862791794726) (lf 51133398212635) (lf 51133398212635)) (lf 3227927)) (node (node (lf 117108525703317) (lf 9371846795140289593372) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 891787500929466376) (lf 4094074925) (lf 4094074925)) (node (lf 663585) (lf 130857453863016) (lf 663585) (lf 663585)) (lf 3490121)) (node (node (lf 8117414157133615939724) (lf 7822230227550390878248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 747675606824828942) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140) (lf 3506559)) (node (node (lf 128104447402149) (lf 9150512897748741242926) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448525) (lf 693636809342795798) (lf 14027448525) (lf 14027448525)) (lf 139105067032763) (lf 7526983234382605828120))) (node (node (node (lf 40133852274697) (lf 8043744270026546003992) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239992635415) (lf 141300800766002) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 1125991174495977510) (lf 138003407855819) (lf 138003407855819)) (lf 3490079)) (node (node (lf 10671562903) (lf 6715371534432717832222) (lf 10671562903) (lf 10671562903)) (node (lf 4228309039) (lf 8707502790911056789516) (lf 4228309039) (lf 4228309039)) (node (lf 1908965) (lf 945866980341727306) (lf 1908965) (lf 1908965)) (lf 3473749)) (node (node (lf 8191210140627843104918) (lf 7822257249148155150376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 127552879132686) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762366017710) (lf 7895909104260166680592)) (node (node (lf 4094009381) (lf 7896107283534492270646) (lf 4094009381) (lf 4094009381)) (node (lf 14631469267) (lf 891795197510860822) (lf 14631469267) (lf 14631469267)) (lf 115457138711704186634616894) (lf 7822176175558769311768))) (node (node (node (lf 112160656195725) (lf 6420223628153316507676) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655849) (lf 9224011622776840503304) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 945866977925742642) (lf 8389369885) (lf 8389369885)) (lf 3244331)) (node (node (lf 7969822190145161560200) (lf 7600878300367170224158) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9371806279240076607646) (lf 747674507313201164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 132506789404841) (lf 1126030756914577518) (lf 132506789404841) (lf 132506789404841)) (lf 3342697)) (node (node (lf 1315079681179164676) (lf 9371873823335123632168) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130305886871693) (lf 675621311321653268) (lf 130305886871693) (lf 130305886871693)) (lf 9445818463007429755056) (lf 9297942718657935556624)) (node (node (lf 1433647) (lf 8043681238323460374586) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 10335731738) (lf 52232641470487) (lf 52232641470487)) (lf 2105585) (lf 7600842268271616311320))) (node (node (node (lf 9346855575561) (lf 8855220867485170778140) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959840795) (lf 891787497708077064) (lf 3959840795) (lf 3959840795)) (node (lf 6375989279) (lf 130849803452466) (lf 6375989279) (lf 6375989279)) (lf 3359035)) (node (node (lf 119859250970779) (lf 9298113863140357341214) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 675618012786769934) (lf 1548465) (lf 1548465)) (lf 16846282987) (lf 3424633)) (node (node (lf 11745435815) (lf 7379508373079091216430) (lf 11745435815) (lf 11745435815)) (node (lf 131405532717255) (lf 891794094777843732) (lf 131405532717255) (lf 131405532717255)) (lf 66528440148023) (lf 5829873772398985314328)) (node (node (lf 3288670225) (lf 9298122896727891165262) (lf 3288670225) (lf 3288670225)) (node (lf 8120901719) (lf 11006820388) (lf 8120901719) (lf 8120901719)) (lf 3514795) (lf 7822239225953552613400)))) (node (node (node (node (lf 1630351) (lf 9371846792941266337816) (lf 1630351) (lf 1630351)) (node (lf 11363464596172608667668) (lf 1157515274120101908) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 104576584825608357357961290) (lf 129753513033766) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424537)) (node (node (lf 116560313385109) (lf 7896161312436369653788) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107757) (lf 8781596009781667708936) (lf 8389107757) (lf 8389107757)) (node (lf 1827025) (lf 15838658668) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 34636696838159) (lf 9371756729744811786280) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101532535098593320968) (lf 8781397854696597929998) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 62129856700463) (lf 6198790635077291409424)) (node (node (lf 101716168319113) (lf 8855392014166615818286) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432137) (lf 738672810179985430) (lf 14027432137) (lf 14027432137)) (lf 1144052860663447738) (lf 8043492068447412797464))) (node (node (node (lf 9740205152083657170948) (lf 9371909843336049639448) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 65424633159703) (lf 1126015363751493665) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 15570108466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227941)) (node (node (lf 963870386419859607) (lf 7600815249972386922526) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341871) (lf 6051198665889813790732) (lf 8523341871) (lf 8523341871)) (node (lf 1876133) (lf 9224434997425697816650) (lf 1876133) (lf 1876133)) (lf 3424599)) (node (node (lf 270365) (lf 7600959370658021179432) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 137448483930126) (lf 119860593524939) (lf 119860593524939)) (lf 9372022478413690945710) (lf 7379409277394614468624)) (node (node (lf 59926403915789) (lf 7822347328837284118582) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731860) (lf 1044917584841736214) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578824383) (lf 9150341748868272947224))) (node (node (node (lf 25840603766799) (lf 7600815248872875294748) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 8559955857719852957704) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 111058593857586) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 1270046982769180699) (lf 7527172388865490616350) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1056829) (lf 945832893065084940) (lf 1056829) (lf 1056829)) (lf 128108474212521) (lf 3244399)) (node (node (lf 125906229502117) (lf 9371900844932887904296) (lf 125906229502117) (lf 125906229502117)) (node (lf 990906280989769868) (lf 675621315885056020) (lf 990906280989769868) (lf 990906280989769868)) (lf 1007699) (lf 7600959357463881646096)) (node (node (lf 7449468943) (lf 9298086864632337252424) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215151126) (lf 1125984577426210842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847) (lf 8855220865286147522584))) (node (node (node (lf 82209907429036952849072136) (lf 7822239228152575868956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393243) (lf 1062924286098292744) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114587355) (lf 13288521798) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 85837127537679366701088780) (lf 9372026940224896368670) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445588753034933305504) (lf 8781325797102559870990) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727060930637) (lf 3375485)) (node (node (lf 1035927981531660455) (lf 7896044228741662457902) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781587041621250719886) (lf 108861583835156) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13872528070710259417176) (lf 7379400274593406222360)) (node (node (lf 11879702697) (lf 9298122900026426048596) (lf 11879702697) (lf 11879702697)) (node (lf 5973286937) (lf 909817292601770020) (lf 5973286937) (lf 5973286937)) (lf 3211529) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 1409359877) (lf 7600896311467144855576) (lf 1409359877) (lf 1409359877)) (node (lf 11879653521) (lf 9298239994716249522262) (lf 11879653521) (lf 11879653521)) (node (lf 14564368585) (lf 891803990382493734) (lf 14564368585) (lf 14564368585)) (lf 3326223)) (node (node (lf 7674638256168252850316) (lf 7379535384781250838556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 111059801817096) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587343) (lf 130855440597066) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 121506572230805) (lf 7379481348182792060968) (lf 121506572230805) (lf 121506572230805)) (node (lf 179226167328839) (lf 693632415859687438) (lf 179226167328839) (lf 179226167328839)) (lf 1639371844329504812) (lf 3506557)) (node (node (lf 57727112241161) (lf 7896107279136445759534) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465225) (lf 9933078548) (lf 5436465225) (lf 5436465225)) (lf 2056315) (lf 6198817661073102192664))) (node (node (node (lf 1122313) (lf 8855364980474223640600) (lf 1122313) (lf 1122313)) (node (lf 12685058213) (lf 141297579900954) (lf 12685058213) (lf 12685058213)) (node (lf 121510733373595) (lf 7748524314949199642662) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 47830836387863) (lf 9371909845535072895004) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 9224443968341068857352) (lf 12685058221) (lf 12685058221)) (node (lf 2105561) (lf 909835984299442246) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 105014032031895) (lf 8043600163634562908200) (lf 105014032031895) (lf 105014032031895)) (node (lf 8560262142083443769480) (lf 945833992576712718) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192058063) (lf 7822104113566684741648)) (node (node (lf 8560118009301034107016) (lf 9298239972726016966702) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948497) (lf 1044917583901769750) (lf 16174948497) (lf 16174948497)) (lf 14020102025499227422780) (lf 6420223625954293252120))) (node (node (node (lf 900812294652559497) (lf 6715326497336932417564) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104465954168998) (lf 639585917232857096) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241869901) (lf 909835981346619442) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 101715094462613) (lf 9297915704756752678942) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 675616913275142156) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 8781695129655400267858) (lf 16040911015) (lf 16040911015)) (lf 3440993)) (node (node (lf 1319065) (lf 9150485872852442087464) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 909805197973864462) (lf 59928551710733) (lf 59928551710733)) (lf 132507192107241) (lf 7600815242275805528080)) (node (node (lf 103915460010125) (lf 9298113876334496874550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 10335174682) (lf 14295916693) (lf 14295916693)) (lf 1056895) (lf 7600833261072361553944))) (node (node (node (lf 1216014783430656015) (lf 9371702679952213475356) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622761) (lf 84671522357256) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 115456640434226) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 120407194837147) (lf 8855337962174994251806) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 5534689832924518449166) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8855486620552901755048) (lf 3457393)) (node (node (lf 1368103) (lf 9371909852132142661672) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 738671710668357652) (lf 61028197556239) (lf 61028197556239)) (lf 16711852213) (lf 7822347307946563190800)) (node (node (lf 1071953480082833550) (lf 8855401035659521736776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 1071946878650040356) (lf 118211661586583) (lf 118211661586583)) (lf 3293443) (lf 7379508360984463310872)))) (node (node (node (node (lf 2483200005) (lf 7600959361861928157208) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 945830697196208136) (lf 3691421747) (lf 3691421747)) (node (lf 14564270233) (lf 1071947978161668134) (lf 14564270233) (lf 14564270233)) (lf 3522833)) (node (node (lf 46731190542357) (lf 8855337961075482624028) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 130851011411976) (lf 4094124085) (lf 4094124085)) (node (lf 778329) (lf 129756465823826) (lf 778329) (lf 778329)) (lf 3293511)) (node (node (lf 121506572181645) (lf 6715425583125804515368) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 8707601871202370748430) (lf 127008023109831) (lf 127008023109831)) (lf 9298240007368016167116) (lf 3408255)) (node (node (lf 97318121824421) (lf 9298059828740921819182) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965257) (lf 8560235087493820203028) (lf 7583965257) (lf 7583965257)) (lf 8523833435) (lf 6715326495137909162008))) (node (node (node (lf 40133852209157) (lf 7896161310237346398232) (lf 40133852209157) (lf 40133852209157)) (node (lf 1499191) (lf 1318962) (lf 1499191) (lf 1499191)) (node (lf 138003676356811) (lf 909818392113397798) (lf 138003676356811) (lf 138003676356811)) (lf 3490077)) (node (node (lf 1252047977422454807) (lf 6346436652957855711262) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1062958371630317638) (lf 1925351) (lf 1925351)) (lf 3375445)) (node (node (lf 122608365592731) (lf 9371765736944066543656) (lf 122608365592731) (lf 122608365592731)) (node (lf 181424653697099) (lf 1125977980355887118) (lf 181424653697099) (lf 181424653697099)) (lf 131407143362735) (lf 7379400270195359711248)) (node (node (lf 19998916652) (lf 8043681235024925491252) (lf 19998916652) (lf 19998916652)) (node (lf 120410953392339) (lf 111060741341206) (lf 120410953392339) (lf 120410953392339)) (lf 16980598973) (lf 7379454317788934766616))) (node (node (node (lf 112711552868493) (lf 7895918118056491204636) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465886920854) (lf 8559928836122088685576) (lf 104465886920854) (lf 104465886920854)) (node (lf 6241820701) (lf 1071965570347876402) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 7969714099905612644488) (lf 7822203200455068467230) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819226783) (lf 738667308058443788) (lf 12819226783) (lf 12819226783)) (node (lf 1621357445551554600) (lf 1071972167954841682) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539297)) (node (node (lf 24741763391493) (lf 8855364989270316662824) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912724082829) (lf 1071934784559497230) (lf 114912724082829) (lf 114912724082829)) (lf 9445818464107210014896) (lf 7379481334988652527632)) (node (node (lf 846773498580074636) (lf 9372026953419035902006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 1125984577425653786) (lf 1761367) (lf 1761367)) (lf 2105599) (lf 6862972505321892069400))) (node (node (node (lf 13892837519) (lf 7600842270470639566876) (lf 13892837519) (lf 13892837519)) (node (lf 16711622825) (lf 91268592222216) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 1071986461069115442) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 119857371906203) (lf 9371873817837565493278) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564833) (lf 666610818095415310) (lf 1564833) (lf 1564833)) (lf 16040960235) (lf 3252619)) (node (node (lf 161631833489447) (lf 9372080988917983051816) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912858300615) (lf 747678909923115028) (lf 114912858300615) (lf 114912858300615)) (lf 138553767657652) (lf 9371900831738748370960)) (node (node (lf 3288719405) (lf 9372062992111659581512) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 111061680865316) (lf 1777753) (lf 1777753)) (lf 3416479) (lf 7379517368183718068248)))) (node (node (node (node (lf 1630345) (lf 8855337958876459368472) (lf 1630345) (lf 1630345)) (node (lf 1482805) (lf 141296639819788) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 111061815083046) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 117110136348821) (lf 7822347314543632957468) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 9224263824355973709832) (lf 4094074909) (lf 4094074909)) (node (lf 106390194915959185433296928) (lf 15570223208) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539273)) (node (node (lf 8117414157133615890572) (lf 7896017203845363302440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964745) (lf 91268994875406) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 3539327)) (node (node (lf 128104984289447) (lf 9298086850338686091310) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448521) (lf 7748326147769501958166) (lf 14027448521) (lf 14027448521)) (lf 140204578660539) (lf 7600770210677578252312))) (node (node (node (lf 40134926016521) (lf 8855401009271242670104) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258023) (lf 13557047370) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 13288128562) (lf 120410684874907) (lf 120410684874907)) (lf 3522847)) (node (node (lf 118208171548823) (lf 6862945487022662680606) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 8781289767206029213708) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 9224317903835385970762) (lf 15638241445) (lf 15638241445)) (lf 3490133)) (node (node (lf 8191210140627843104910) (lf 7896044225443127574568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 129206509478091) (lf 129751902421006) (lf 129206509478091) (lf 129206509478091)) (lf 8855513644349823500462) (lf 8855139796094808195088)) (node (node (lf 3020201997) (lf 8043681236124437119030) (lf 3020201997) (lf 3020201997)) (node (lf 14631485651) (lf 7748542320551616135190) (lf 14631485651) (lf 14631485651)) (lf 115457138711704186097745982) (lf 7895963151853741735960))) (node (node (node (lf 112161729937549) (lf 6641584557038233780252) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655833) (lf 5534689829625983565832) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 1044946171204288562) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 1269787) (lf 7822239229252087496734) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 91268860657676) (lf 516157) (lf 516157)) (lf 136904835915977) (lf 3178861)) (node (node (lf 1315079681447600132) (lf 7896161319033439420456) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130306155323533) (lf 82473304375316) (lf 130306155323533) (lf 130306155323533)) (lf 1007735) (lf 7379517363785671557136)) (node (node (lf 3154436111) (lf 9150485882748046737466) (lf 3154436111) (lf 3154436111)) (node (lf 47834326425623) (lf 137449289236506) (lf 47834326425623) (lf 47834326425623)) (lf 3162371) (lf 7822203197156533583896))) (node (node (node (lf 26939175854089) (lf 9297942725255005323292) (lf 26939175854089) (lf 26939175854089)) (node (lf 8254873651) (lf 909801896485994504) (lf 8254873651) (lf 8254873651)) (node (lf 8523603999) (lf 1126030756914511922) (lf 8523603999) (lf 8523603999)) (lf 3473723)) (node (node (lf 1286173) (lf 9298122870339612098590) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 7305586271203111387150) (lf 1515697) (lf 1515697)) (lf 16040943819) (lf 3449251)) (node (node (lf 12282306727) (lf 6863008546213539004462) (lf 12282306727) (lf 12282306727)) (node (lf 113813078204559) (lf 909808493555761172) (lf 113813078204559) (lf 113813078204559)) (lf 8523800631) (lf 6198808653873847435288)) (node (node (lf 7583703081) (lf 9371909873022863589454) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 137449960325156) (lf 5973385289) (lf 5973385289)) (lf 3547567) (lf 7896026202248525037592)))) (node (node (node (node (lf 1368215) (lf 7600977376260437671960) (lf 1368215) (lf 1368215)) (node (lf 101716973625493) (lf 10805739540) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 130853024677926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522841)) (node (node (lf 116560313417877) (lf 8855392004271011168284) (lf 116560313417877) (lf 116560313417877)) (node (lf 8389107741) (lf 945830696458010632) (lf 8389107741) (lf 8389107741)) (node (lf 2105567) (lf 137454792163436) (lf 2105567) (lf 2105567)) (lf 3260747)) (node (node (lf 52228882882575) (lf 7379517376979811090472) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107668906183) (lf 747675611388231694) (lf 128107668906183) (lf 128107668906183)) (lf 69826438094895) (lf 6420151563962208682000)) (node (node (lf 128104447385737) (lf 9298113871936450363438) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948557) (lf 91269531746326) (lf 16174948557) (lf 16174948557)) (lf 1135045110511911098) (lf 8855148807692109463576))) (node (node (node (lf 10268844169) (lf 9298239960631389061144) (lf 10268844169) (lf 10268844169)) (node (lf 93696104730989123407757334) (lf 1126015364221583442) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 15838576690) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861)) (node (node (lf 13745439023113) (lf 7822176178857304195102) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 6124985642184786214924) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1071967769908330570) (lf 16040927463) (lf 16040927463)) (lf 3359067)) (node (node (lf 270361) (lf 7822320299542938452008) (lf 270361) (lf 270361)) (node (lf 128656686547147) (lf 7748524301755060109326) (lf 128656686547147) (lf 128656686547147)) (lf 62129856946281) (lf 7822131135164449013776)) (node (node (lf 90673421238059478307602444) (lf 9298086854736732602422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1531274456545771540) (lf 1125982378402955286) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 140204578693311) (lf 9297915701458217795608))) (node (node (node (lf 43432789811215) (lf 7822176177757792567324) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 5682272789415183171592) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1126010965704917042) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 1270064574955225115) (lf 7600959365160463040542) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 466993) (lf 76973733199884) (lf 466993) (lf 466993)) (lf 136905372803273) (lf 3285391)) (node (node (lf 98967590600869) (lf 8043744278822639026216) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 6051225691885624573972) (lf 1695823) (lf 1695823)) (lf 1007667) (lf 7822320286348798918672)) (node (node (lf 61026049777679) (lf 7896161336625625464904) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 91270471270436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227907) (lf 9150368770466037219352))) (node (node (node (lf 82209907429036952849055752) (lf 7896026204447548293148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610971) (lf 1071931485487251464) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070879) (lf 137452242026566) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 85837127663781805736280084) (lf 7379472340983537303592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 675618017350172686) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 3391869)) (node (node (lf 1384489) (lf 9371783754641110941742) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 111060607123476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259286072) (lf 7600761203478323494936)) (node (node (lf 16174686383) (lf 9371909876321398472788) (lf 16174686383) (lf 16174686383)) (node (lf 14564384981) (lf 945846089620799524) (lf 14564384981) (lf 14564384981)) (lf 3178765) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 2483101701) (lf 7896044216647034552344) (lf 2483101701) (lf 2483101701)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 16711885013) (lf 909818389160411174) (lf 16711885013) (lf 16711885013)) (lf 3440913)) (node (node (lf 7674638256168252850312) (lf 7600959364060951412764) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451571470490) (lf 115457848393736) (lf 137451571470490) (lf 137451571470490)) (node (lf 14966972575) (lf 13556957258) (lf 14966972575) (lf 14966972575)) (lf 3162439)) (node (node (lf 103914386186381) (lf 7822203205952626606120) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 9224065669270903930894) (lf 118211393167559) (lf 118211393167559)) (lf 1639378441399271468) (lf 3539325)) (node (node (lf 57727112224777) (lf 8043681231726390607918) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 137448886583316) (lf 7583965263) (lf 7583965263)) (lf 69827377979483) (lf 6346391613663047041048))) (node (node (node (lf 13745036271621) (lf 9150512885654113337368) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685058197) (lf 11007172644) (lf 12685058197) (lf 12685058197)) (node (lf 138003542139035) (lf 8781541983078813581350) (lf 138003542139035) (lf 138003542139035)) (lf 3391773)) (node (node (lf 47832447000599) (lf 9298239962830412316700) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 1125974681821560840) (lf 12685058205) (lf 12685058205)) (node (lf 9445732885817342951584) (lf 8560235114981610897478) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457357)) (node (node (lf 122606218076311) (lf 8855256902879259574312) (lf 122606218076311) (lf 122606218076311)) (node (lf 1044953874766045320) (lf 1062927584633176078) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507192058031) (lf 7895891089861657165840)) (node (node (lf 3959808045) (lf 7379517383576880857140) (lf 3959808045) (lf 3959808045)) (node (lf 1728595) (lf 82471291338774) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788) (lf 6641584554839210524696))) (node (node (node (lf 1155085) (lf 7379409283991684235292) (lf 1155085) (lf 1155085)) (node (lf 104465954168982) (lf 78074452492296) (lf 104465954168982) (lf 104465954168982)) (node (lf 6241869853) (lf 945864778902454322) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 119307280507029) (lf 7379472335485979164702) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 82472767504396) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 1044950570190569554) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 1319057) (lf 9298059825442386935848) (lf 1319057) (lf 1319057)) (node (lf 12249052440094493458444) (lf 945833994992893966) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 132507192107185) (lf 7895963147455695224848)) (node (node (lf 130304812884133) (lf 9371900852629469298742) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564368533) (lf 891797393312727066) (lf 14564368533) (lf 14564368533)) (lf 1056893) (lf 7895981166252251250712))) (node (node (node (lf 1216014783430770703) (lf 7379472334386467536924) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9224065665972369047560) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 1126015363751493682) (lf 6376087639) (lf 6376087639)) (lf 3309875)) (node (node (lf 120409073885339) (lf 9150485867354883948574) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 81373390077966) (lf 1564861) (lf 1564861)) (lf 9150634525732254580904) (lf 3482023)) (node (node (lf 30239724216359) (lf 9298239969427482083368) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197523471) (lf 747678905359712276) (lf 61028197523471) (lf 61028197523471)) (lf 138555109966036) (lf 9298086833846011674640)) (node (node (lf 1071961176731410574) (lf 9150548940839411433544) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999917878962176198) (lf 90167872733220) (lf 999917878962176198) (lf 999917878962176198)) (lf 3318163) (lf 7600869289869380583448)))) (node (node (node (node (lf 1171593) (lf 7822320290746845429784) (lf 1171593) (lf 1171593)) (node (lf 3959857203) (lf 725160913262510092) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 91267384360998) (lf 16711884953) (lf 16711884953)) (lf 3178773)) (node (node (lf 10182981059645553156100) (lf 9150485866255372320796) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124077) (lf 9127772168) (lf 4094124077) (lf 4094124077)) (node (lf 778273) (lf 14093828178) (lf 778273) (lf 778273)) (lf 3342663)) (node (node (lf 8117288054694580748428) (lf 7379508369780556333096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 8781388847497343172622) (lf 14430101703) (lf 14430101703)) (lf 9298240007368016167084) (lf 3441023)) (node (node (lf 101716168335525) (lf 7822347324439237607470) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416017) (lf 945837293527777300) (lf 5436416017) (lf 5436416017)) (lf 69827243499579) (lf 6862900447727854010392))) (node (node (node (lf 40134925950981) (lf 8855392002071987912728) (lf 40134925950981) (lf 40134925950981)) (node (lf 31339772796951) (lf 2105394) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245001371) (lf 945847189132427302) (lf 122610245001371) (lf 122610245001371)) (lf 3359007)) (node (node (lf 1252047979033067543) (lf 6420223629252828135454) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 7305550241306580729868) (lf 4228341815) (lf 4228341815)) (node (lf 15705358564) (lf 1071965570885075014) (lf 15705358564) (lf 15705358564)) (lf 3391829)) (node (node (lf 7010483411371519295630) (lf 7379535391378320605224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 181425459003467) (lf 108861181181966) (lf 181425459003467) (lf 181425459003467)) (lf 140203773255855) (lf 7600761199080276983824)) (node (node (lf 19998916654) (lf 7379535399074901999670) (lf 19998916654) (lf 19998916654)) (node (lf 119861130461395) (lf 115458787917846) (lf 119861130461395) (lf 119861130461395)) (lf 2089087) (lf 7527028270378879615000))) (node (node (node (lf 112711552966797) (lf 8855148809891132719132) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 8707502788712033533960) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 108859570569266) (lf 8389369933) (lf 8389369933)) (lf 3162411)) (node (node (lf 7969822190145161576596) (lf 7379508364282998194206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 90169349013516) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598065704) (lf 9224444009022999085138) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857)) (node (node (lf 29140078338053) (lf 9150512894450206359592) (lf 29140078338053) (lf 29140078338053)) (node (lf 130306960629963) (lf 9224443971639603740686) (lf 130306960629963) (lf 130306960629963)) (lf 9445818464107209818288) (lf 7822203192758487072784)) (node (node (lf 1062952877965025444) (lf 7822320309438543102010) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 48934106587159) (lf 115459056353306) (lf 48934106587159) (lf 48934106587159)) (lf 2105597) (lf 7379481339386699038744))) (node (node (node (lf 927837191354318991) (lf 7822203199355556839452) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 747672312853348360) (lf 16711622809) (lf 16711622809)) (node (lf 6376054815) (lf 129750291808306) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 981886983952629915) (lf 7896161313535881281566) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 5682272792713718054926) (lf 2105535) (lf 2105535)) (lf 16846266603) (lf 3375481)) (node (node (lf 161631833538599) (lf 7896161321232462676012) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912858300559) (lf 9224119715764967358484) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255) (lf 9298122862643030704144)) (node (node (lf 3288719401) (lf 7896161339924160348238) (lf 3288719401) (lf 3288719401)) (node (lf 5973401685) (lf 129753378816036) (lf 5973401685) (lf 5973401685)) (lf 3449251) (lf 7527091320773662916632)))) (node (node (node (node (lf 1237135) (lf 9150485864056349065240) (lf 1237135) (lf 1237135)) (node (lf 29140480991253) (lf 141296640376844) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 115459861659686) (lf 50033349713947) (lf 50033349713947)) (lf 3326231)) (node (node (lf 98966516727957) (lf 7896134290838605381660) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107765) (lf 909801899438981128) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 137454523727976) (lf 1827037) (lf 1827037)) (lf 3162443)) (node (node (lf 1302559) (lf 8043591156435308150824) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 7305658328797149446158) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574799) (lf 5756068777307456864272)) (node (node (lf 128105521160359) (lf 9371873826633658515502) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948559) (lf 738672805616582678) (lf 16174948559) (lf 16174948559)) (lf 138004481663163) (lf 7822131139562495524888))) (node (node (node (lf 40134926082057) (lf 9150548914451132366872) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 1319030) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 13556596786) (lf 138003407855771) (lf 138003407855771)) (lf 3178789)) (node (node (lf 14429659287) (lf 7379454321087469649950) (lf 14429659287) (lf 14429659287)) (node (lf 8523341879) (lf 639588120819515404) (lf 8523341879) (lf 8523341879)) (node (lf 1941733) (lf 8781695125257353756746) (lf 1941733) (lf 1941733)) (lf 3539285)) (node (node (lf 8191210140627843072142) (lf 8043618178033072422952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 129207314800843) (lf 130851414065166) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762365821102) (lf 9297861653864642740240)) (node (node (lf 7315234853) (lf 9150485880549023481910) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 8560235088593331830806) (lf 1744981) (lf 1744981)) (lf 115457138711701987074490430) (lf 8043537104443686584344))) (node (node (node (lf 112161730035853) (lf 6715371533333206204444) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639543) (lf 666607514997129224) (lf 8120639543) (lf 8120639543)) (node (lf 14832853197) (lf 1062960569982206002) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 50031738724379) (lf 9297978755151535980574) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 747674511876603916) (lf 516129) (lf 516129)) (lf 136904835915945) (lf 3342701)) (node (node (lf 99517413531813) (lf 8855392010868080934952) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629901) (lf 7748308132271480815636) (lf 130306960629901) (lf 130306960629901)) (lf 974931) (lf 7822239221555506102288)) (node (node (lf 7449468967) (lf 7822347338732888768584) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907479) (lf 9224263834251578359834) (lf 65427317907479) (lf 65427317907479)) (lf 3187075) (lf 7895990173451506008088))) (node (node (node (lf 44531361898505) (lf 7379517370382741323804) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873627) (lf 945830694041829384) (lf 8254873627) (lf 8254873627)) (node (lf 14967070935) (lf 137447141720114) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 15944730714125) (lf 9371909846634584522782) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 7453160223793056235534) (lf 1515681) (lf 1515681)) (lf 16846250187) (lf 3187075)) (node (node (lf 15503532199) (lf 7379517380278345973806) (lf 15503532199) (lf 15503532199)) (node (lf 122609439694991) (lf 945837291111596052) (lf 122609439694991) (lf 122609439694991)) (lf 7986667575) (lf 6420169582758764707864)) (node (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 7748524313849688014884) (lf 8120901717) (lf 8120901717)) (lf 3383707) (lf 8043600154838469885976)))) (node (node (node (node (lf 1630359) (lf 7822347312344609701912) (lf 1630359) (lf 1630359)) (node (lf 12416622757) (lf 17248190484) (lf 12416622757) (lf 12416622757)) (node (lf 121510733439179) (lf 11141038118) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 954862087519273109) (lf 9371900838335818137628) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 9224317867551502254088) (lf 12685107381) (lf 12685107381)) (node (lf 1810649) (lf 15972876398) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 86441664369572614550798350) (lf 7600878305864728363048) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 972891882211819656) (lf 9529868302) (lf 972891882211819656) (lf 972891882211819656)) (lf 1648379043718479918) (lf 6715299469142098378768)) (node (node (lf 6789194545579406164104) (lf 9371900848231422787630) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432081) (lf 10066739222) (lf 14027432081) (lf 14027432081)) (lf 1144052309766652090) (lf 9150296712871999160344))) (node (node (node (lf 11342585993) (lf 9372062965723380514840) (lf 11342585993) (lf 11342585993)) (node (lf 101717107859607) (lf 5534653800828964536328) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 15972810802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 84628054252200188107210772) (lf 7895963155152276619294) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 666609714020384780) (lf 12819325111) (lf 12819325111)) (node (lf 15638257863) (lf 9224444004624952574026) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 270353) (lf 7896107275837910876200) (lf 270353) (lf 270353)) (node (lf 128657491853515) (lf 8781541969884674048014) (lf 128657491853515) (lf 128657491853515)) (lf 111225898279995991998988336) (lf 6420223621556246741008)) (node (node (lf 97318390243469) (lf 9371873831031705026614) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456747122708) (lf 90170288537626) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 1153061709118423230) (lf 9371702677753190219800))) (node (node (node (lf 43433863553039) (lf 7895963154052764991516) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 675614714251886600) (lf 12416639145) (lf 12416639145)) (node (lf 14832803997) (lf 1044950569250865202) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 1270064576834273307) (lf 7822320294045380313118) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056825) (lf 115458116829196) (lf 1056825) (lf 1056825)) (lf 132506789159081) (lf 3342703)) (node (node (lf 125355869667493) (lf 8855401018067335692328) (lf 125355869667493) (lf 125355869667493)) (node (lf 44535523106831) (lf 84672327663636) (lf 44535523106831) (lf 44535523106831)) (lf 679987) (lf 7896107262643771342864)) (node (node (lf 131403519221927) (lf 8855392028460266979400) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748167) (lf 11006263332) (lf 119311441748167) (lf 119311441748167)) (lf 3252619) (lf 9297942723055982067736))) (node (node (node (lf 97316511015053) (lf 8855256896282189807644) (lf 97316511015053) (lf 97316511015053)) (node (lf 104466222637210) (lf 74774709944328) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038159) (lf 115462277578826) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 85837127663781805736230924) (lf 7600833269868454576168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 7305604285601620901902) (lf 47834058006599) (lf 47834058006599)) (lf 62129722466349) (lf 3416479)) (node (node (lf 31338833174565) (lf 7527172397661583638574) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 115458653700116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 113643749955258445145505848) (lf 7822122132363240767512)) (node (node (lf 11879686313) (lf 9298239993616737894484) (lf 11879686313) (lf 11879686313)) (node (lf 14564384969) (lf 1071946879187402788) (lf 14564384969) (lf 14564384969)) (lf 3211535) (lf 9371765728147973521432))))))
set_option maxRecDepth 524288 in
private def p20600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c012850900a1202625884ae8a13035402c880905ce0bac17681cf0a1212dc5ef8bf517ba09cc27784510f0a12bc26081a48a1334fc24c8409081a103c09888b7034a067c25b84c10ace142425748098bae200c04b8785054a07fc0d2819f039e130425884af09de2fd2401c1451a7e1294204840d013a22dc34fc2a503fe0bea064c0f500e2032402846558972058a2ffc4b906b1179e176805902620b3424c847d090e34fc3ec805f1045175e0a0812e88a30bb402c813105860b3424c84871a7e0f46402805f0f990cae13f85ff025e1e3c6a088d8819305a408c80d5014200ac013802900b2001401281c50bae032417482f704fe04bc0d48451031e1e1445b840d019906a645a826b0f1d03262eb81bf038a046406a80a1004e00a402c80250192055c0d483d101961e1409882c308fa1eac06b87b68193175c0df81c5023203540508027005201640028025019206a41e880cb16e21e1413982c30f55032600280c90bae05a407a8119014200ac038832b01ae114402981b106860cbc010869f0bce195c34c85db0d1209cc0d58b7300be0c02315c363060111461398b668657071406a802700ea04fc02c80050006009431582ad05da032c32a832b0f1e1e4c3c582bf058a114414a878d0f4603fc12885c50dab18b417285f30d010cae1768131058611f4243880310120cac4024655804a016401380d5038a18ac0ac81bf036200141a18655170e33ec1ae8365170613cc26281e10b7614ea32ac059000a00945b781a319f60d940118b6b097e34ba315c27f0bfe04bc065878e8bff05040a2878e8baf032419481c901ea046406a80a1005600a4038805900a617fc17482f7043a04bc04b809d04d6117445b839b06b10f563de8d41128d0f460d4812f05f61e142528d3e835305040a28784819306c408c8005035203245b8827301c219540d640c9804a016401480270056028406a811901ea071461081bf01920f5451a8d491462055c16483d0819301c407a8053004a016401480270056028406a8119038a30840b4834d0bae00842ff82e905ee08746a9818f025e025c25a88b701920c922ffc025014203d46a745d784e6300a1eac02500b200a4013802b0142035408c80f5038a30840b48c7907aa0ba417b821d031e04bc45888b3041630da1eac02500b200a4013802b0142035408c80f5038a30840388053037e35240ab8a31055a05a463c834300420a440d88119000e09cc6908c4507aa074c0ed817b098a31621eac02b004e00a403a8077027e001400181ab0c9e19442eb85db0d9e1b542ff86110a0e019c055862b06ce095c26783d4946309cc5198a3105f531e61398c06984330846aa82e905ee0874097809704d622d2610c27f1a7a0ba46a4815707a322dc6a087848353035c0b483d1035128d610e8261012d06a620881b1023200145c38a3509ee2da40d481db170612ec6a14a35800a2df21e8c0f501ae07140b4811901aa028401580270052016401283d1050e30846aa818f05d20bdc09788b487a301c407a805301ae10440e280d5014200ac0138029004a0f441a8834d09ee0d046a88d550b3e0bdc17c821d090a02741e384a687a3111c06b81b102d204640138077027e28d460a81ad0ca2176c30880ad08ce0f440108c789aab35240ab87ab1a8224ba6a9c21d031e05826a8c27f05d2353e1148d49812e352404e4d4d919635043c44d4b84d6352232ac6230dba19526a4c4091a7d33ee1968cfb0359351e262817a9a8b13cc6a1c4c5095d06a60028b7d170e06a427b86510682176c1ae85ff00cd35060a2840d01a134fe0a280d09a7b0504161812e9a77336434c4d39853a18aa69bc0671a6b190c699c6ed0c010f4e2e2846d0b6d0f3e1e983cf092934c61e283b29a5f13cc2574d2d89e614c234ec5c508e216da33fc5c50b6d18ae2e3845305ca03fc33d86ff0c4d178e2e585410a070b9437286e70cfd0f561ea85c70b96140a20dc0e10c46178c34e833087ab0f5422980ff0c4e18ac2f685f10dc61a9c2a083470a090f56283850308a20d1c2a086a50dfe1b8a1e8c3d507a2106c695c4950d7a1c2c3604d29897612ba35cc70b0d71349e37086ab8e161aaa692c6f70da9348e67d832e9a43315c0e48be082d305a40148d1f83aa33fc32881aa9a3b08a40b141698232009c01481d502d208cc11d81b100e203d4001805115b91246334866b0bda17bc33d862905ca124407f416982d202ac68dc6450c2b1b7430a468d8d7e1a3268ccd03066117762ee80009a2f0cc467d81ae9a2b07540d746599a0a18fa310c00901bf037c0008d010c4117ae2f586589a27195c688c0010bcb179c2f24cf399e60c02687c5eb0c91343632483051a1717ac347469b8df217fa329c6ed0d3518ee32981510bbe18ea31bc5d70c6e0552684c1551a0f34143274ce9800233a40aa460f8dee183a06fc0f701bd198e0ee816e8c8308cc10986630df219040b64d058dee18da2fec6f70bf9199636e86649a07000434d8d018dda177267fccd902d533f667c833099f7195c67cc6bf0d3d33de1b08cf586620c14679cce30d3133c60d881aa99df08ec0b64ced82a633ae0008ce98c6e1bdc2ea4ce782de339666d81ae99c71be43444ce18dda194a1f2c3e50769337e0eb8cd519bb05bc66dc65119b31be43204cd786c20c1266ac1d7035d) (ReplayFast.packedGroup 6 0x17243cf4681855a1e3c06d82bf058a187c3c687a30bb609442e2861105ca02b434083ef08da1b262f986c90929197e160865f0f1d0b6e2248195055a04bc01280070006001409f807700ea00a4013802b01aa0464064828501420b6c146878f01b60afc16282c10c3e1e343d18d4d0bb6017c30880ad07de11b42bc84950d821b0c2fb85ed0e121a942d98347118f106420d44fd832a0bbc08c8027004a001c002813f00ee01d4014802b01aa0324142812f0ee6050c3c887850142016422f840509fa09c432f8d4d00be1e541ca865d094e05d424282d28cbf0ab416382cf0f1a1e8c280c5c503b113f60128007000a04fc03b80750052009c01580d502320324142812f0f2210140ca80a10f1e0b046a6805f0f2a113e1ca830b063d065608c8027004a001c0018005027e01dc03a8029005603540648285025e1dcc0a187850a020a9c0ca811108c2118c32f87930f421e1c14d844e832b04640138025000e000c002813f00ee01d4014802b01aa0324142812f0ee6140415381430f221e140508059012a1e5c32f878709fa0bec0fd8d4d00be06543ca46e7889213fc3304195872a0c2c32e819506411976185802289fb173c2e885d30f421e7c3ce844b05360fdc27e83bf037a1ac437a865c8cbf0a9c0ff8157144d140601280070006001409f807700ea00a4013802b01aa04640648285025e1e143b9878b118e140432f82a90d53284c5b1465f8286044417d846108c607fc3c987a10f0e0a5c22745018232009c01280070006001409f807700ea00a401580d501920a14097878b0f221e143b9865f05160aa4155810b0f0e1e84227879307361404567832709b6058a280c3ed07fe102c20287990f3e1e5c12c844b02d1113e22785010cc306f41a486610d961aa232fc13f00ea009c08c80c9004a001c001800500ee00a401580d5050a04bc3c588c70ee6050c3c8878501420bec0ff820703f61e1c3ce8d4d0526172c02f8795157a28ac089844108c2118c3c987a10a0206f42d4865f0dce1c0a515c143021a28aa55ec5cb05261194242847f0f461e6415d8519157a02ac30885db0c3e069c06d4abd84a215e4172867f157719e451ac70b0e1128ae1ca84a7080a026a46dc3330879231e00280070b8617342e785d10f461e843cf829704b2086c33485ed0cf60b9415882b701b602ac45ac61f0efb1be43084451852e0964141412f804a001c002813f00ee01d401480270056035408c80c9050a028402c8141025e04c416482cd05a2114415682e7092e120c243832302220f5c2bd85c503b20cac423877d0f4a017c3d848478f9e017c406477d85d6009c003802504520694270820b04e62f9a105c5710af220da0ecc28d04a2082c17281d9043115ee3f0805f10550f5e3e5805f0fe10cae3e4805f0fcd0c8e3bb805f0ef90a160508059028a032c69f83ed0932127c2528409081a103c2018131116e238446f88e7108e172404888cf04b2035c0b484490896236c47482ab05f6044c156804f118e0a4c141c21b05ca076633486ff0cf505a62e483bf0d5e17b436186f1092a0f5c2be40d783fe07ec4638d4d0526086c33485ed0cf6076417240c9823203540508027005201d409f8059000a000c00380c90b0a035c12782e905e2175c0b4878504ca097c3c5878d10060a0c0d4416985e20ba41358a35050622d206bc169023202840158027005201dc09f80050006009406b832b0f0a0a1456087910006001c0128acf01ea02642028ad5032600841914285804a009c05080d7023200ac0018005027e01dc01480c906560a1401382e70b0a03541438508850b009401380d701ea15ec142829f0a110a162c280d50509289e5158a2705f515ee0138071000a001c2bd809716c515ee2c280d500a20714142c2850a1309dc3c7432b81ea02840a280cb1a7e0fb4204840d081e100c284809d116e238446f88e705d611342e48229034a131c1df86af0bda1b0c378849507ae15ea064c169023203540508027005201640028003000e032419582e90bae03d4566878504ca025c55d818f15792b3617a82f104ce09ac13088b3159a05745674acd942a2b3411b8ad0942b058425c81d0865700940038003000a04fc03b8029004e00ac0b480c90142035c1958119142a2b4c5604b6b89de144a569c0f516ce28ce1148ace942b0bb407a80a1019634fc1f68409081a103c201809d116e238446f88e7089a172450a88c7053228ca50ac157159d0cae08c80590655284e25d8162865703d405085090f0a2d9c1958a1115762afc5078abd031a0bec14f82730f1d0cae195829f04462dac3c7432b81aa0cac50a8ad314260bec0c68b6b84e62b32509c27314252b4e1398ad2942b09cc50a4b67812e2b025b0c1ff054a055c0e6450981ea028469f850907da1024206840f0806231c47088df11ce0a6422685c9146703fc31386290bda17bc36186b1079e0ee2401c2951465179e0a28d3f094a0bea284c1451006032a06bc0d500b2050409780d508a2035c2f340c981ea046406a80a1004e00a403a813f00b2001400180070192142417482f10bae09fc0d48a350f0a099412f80970f161e341058b60946b0a44127826704d6098445888b31467082c157849189220862284c0c9000a001c2848b62946313042574509819205a407a8119014200ac013802900e2)) (q (ReplayFast.packedGroup 6 0x189c2fb85ed0e1219ec1d484fd848e0f5a1d4c2b7041619fc17281db04ae1f7210dc7c100be1f120ecc0a100b2050409b8489090611f423280c9015600ac013802900ea01dc09f80050006001c1d484df04361e9c3ba87bb0f6e1ed414a81d889bf17142e4883e83b3111c07c83f303b1118e2fa86cc8437000c00280710192016405085d7028204dc24e821b088311f407843a9814201640a081370912120c23e8465027e0ea43d387750f7e1edc3da829501f2171422386250c4e069c2fb85ed0f661af436183cf083a0ef62c385610f790ea602c8141026e1224243849d093204fc038821b05b6211c40d82f7068f171416a42f782e2090a16dc4e10b050b563f687e5055e200210dc14101b607fc15082fa81b701445b340c9828202ac050802b005201d403b813f00b200140018007004a032412782e905ea099c135826104de175c09b84650932126c23e8483090e122406682d501b6038c049821b05b60abc4928923034e248216dc935126e069c499421b922e244c0d3891481b700a416a80ab005601d409f80050006036c4878859052a086c07c42d58b8a17244b540db815600a403a8077027e01640028003000e009406d82d5043603e442f885510ae218416cc3f3025d086e00280070c4e18a42f685ef0cf619ac172821b12360adc48642d585aa0b64432885f10ae21842b883f303c6079c0108515064a16dc263870f0afe17bc37942d9852a245c48c8915088e0fcc169c0fb03b3125431386ff0d85036e09f80db03b20a5407c86270c5217b42f7867b0cd60b9410c8231051f24b415d890283b3216c02f885281b7240402f89108193050405080cb1a7e0fb424c8409081a103c2018131026e0ab416182c9059a0b4406d80e501220a3c16980c90b8a17244f640c985b2110c06489ab03b226ca16cc9ad03b226d2169c9e1135226c42e481d8851f27542e489cf13a2274c0d3c4430191036e15680db125e251448e88590522172412b81958daa03e206dc09d01b621ac43b888b111e22142b98bf302ae069c43340db85d60ab406d80f90c4e17b433d8229033e00845f58bf314520f6417289e704ae26ca06dc2d90522273c4e889d5089a05a2064c467075102ae09f807700ea00a4013802b0232032405580590142035417485d7032a1e14136879f000e0014132878b04be1e342e482af01b6187c2ed8611015a0fcc127828f025d0abe15781d8851f04fc03b80750052009c0158119019202ac02c80a101aa0ba42eb81950f0a09b43cf82650f161e443b982f1049e00140128293051a1e1c06d810d0c3e1e4c2ed8611015a0fcc0cb8797089205a20cbc2f505d2016420282390f12017c3ca8395061619740cb8324847305cc0f1419585ee0bc412780d501420014003802504ce09ac130826f108622dc45988b1118610340668093117a0fdc0978293051a22b406d810d0c3e22e42ed84490c2205a4056412f8b92086c33485ed0cf61bc417282390af902ae064811901aa00ac013802900ea01dc09f80050006001c0128285025e1dcc3c287910286065417382eb05de02ac147811108be118423187970f261e845b181570f0e0a6c1a3428f8156065417782eb05ce04640138025000e000c002813f00ee01d4014802b01aa0324142812f0ee6050c3c88785012a1e5c1698787051e1e4c1a3829b05b61e842318112868f1124373879d0742137c2a984f90cc10b6e038828f004a001c013802b000a04fc03b80750052035408c80c9050a04bc3c2819505d602ac1698054851f04640138025000e001409f807700ea00a401580d501920a1409787730f0a065417580ab05a61e1c04a87970f22028402c828f05b61e54185865d02ee05cc6a681a7000a00943c780db058a187c3d185db0b8a1844056846d068e0cd61cd837906fe0cd41dcc32109be14ca16dc2eb055a1e4409f805f1a9a0b1c16781730f1a1e8c0d184c709be13843ce879f0a2e095c2f1428f804a001c002813f00ee01d401480270056035408c80c9050a04bc05581950f0a0bac1698787051e1e3c06d82bf058a187c3c687a30bb61844056857905b50d1e23c879b08860ea216dc22917e50b4e08c8791014201640ab819f034a136426d802102e6353402f8795072a0c7c24c837906fe08b627a84ae821b050c230804f022502ae0ca82e70232009c01280070006001409f807700ea00a401580d501920a14097877302861e2c05581110882116c22f846108c61e6c0868796815700940038003000a04fc03b80750052009c01580d502320324142812f0f2202840ca878b0cbe353402f8795072a0bbc17582e70ee6050c3c280ab0f0e0a4c116879d157a28ac089845f08c21e5c3738792845b137c0d286550aa502ae0ca82e70232009c01280070006001409f807700ea00a401580d501920a140978773028613f43cb80ab0226110422d846108c61e6c086c7930f420b6c2e386810b16169438087030bde17c435886a7077a105c1a340ab8232009c0978025000e001409f807700ea00a401580d501920a1427e87970f2202840ca865f1a9a017c3ca839505de1dcc0a1810d009e1e4c22482db0d0209c450987a305a6171411680ab0c22176c30f80dd08d20ea43cc83ff08fe129a1d4c3ef075212541dc86af8d861bfc3574a13872a0bbc15682cb090a1e3425381d90816) (q (ReplayFast.packedGroup 6 0x17142bd40db8192041c04f80050006001c06d43358542287c50e82fa81b7025c03880ed01d6036c15081ff07720cd45088a0f05f50ee650d8a1905f50cd603880530542072419a434787360c2c23c833306f10cd622b839b050210e41ac432b859e0b04163833486471e5402d87d284370ab409f832306560d1c14a80f90816189c10d85ed04b20b2633d82e4820f02ac03880050006001c16483b916ba041c55c43b9859202ac0038229177d0b2606480ab000a0b221d4c53d0a3d0dfe05487f0868f0bbc156813f06460cac14a80f90c4e17b433d82e504b20b6c10d42c9812e2d7a07dc1c502c5038e3c6805b0f95032604f80ab014200ac03880590006001c0128145019634fc24c84a308121034207840301c6032417580fb013a0b2407680eb057e0d1c56c8ae1046e26dc4d9856f13710d1e028805302ae0ccc0cf802106f10b260728263858203aa07dcbbf014201c413140c9804a028469f8409094a0514065809f015600a403880030192027434f805101f603ac1388003000e2b3c10a8003031a2b643208ad481f705140658d3f0812027407d85e6819334fc20484a5028a032c03880c881c7028403880e3058a03ac5df81450196098e6a48acb020f055c02840e381c634fc252849901da03ac2ca85be81f70a7c07540e581ca017c02e88ca81cb237402d898081c734fc20484a5028a032c064c09d0d3e0144565409f81560284013802900ea01dc09f8059000a000c00381410192027c12782e90bae04dc232847d0906121c24480e501c603ec3df87b70f6a1eac2e282b10b1e041c131825d0f761e9c2b7828d025b16cc084cabb05c9041e3df85c50f6a069c3d987a90af20abc3d38105812a2e1207dc2f505d20164132825f04da137c11c813f06560f5c15783d081cb028402c814105d204dc244848308fa119409f80e50eea1efc3db87b50b8a111c0d380fb0f66189431385f70bda1af43618495079e0fcc20e83bd0f750396050805902820ba409b8489090e0bd4127826504be09b426f8239027e15ec191832b07ae0a5415b83a90921027e06480a10056009c0148059004a041c16482cd013e1eb43d2805f0f62121c1ca830b06fe351c011409f813e041c16882cd05920b0c17782eb055a03240a080a10056009c03a8077027e01640028003000e0094084848702620394096881b10021f3c3f68335102617142c78469020a0d1c25383ed0772205c2b882570b661c242fb86ef0af90ee62038401101e069c408434788d217141cb8393102a202c28c84450b6a1c242fb86a30dc20d242a084ff098e1f0c0bbc157034904b61ca830b06f20dfc27a865d02ee0ee2084c10705a20b3416482ef019202ac015802707ae211c2bd81090932120c09682db04162f4a084c0270192041c1668007000a04fc03a82c307a20b241eb82d10af61714157832b0056211c04f82ef0282028402c8003026204241ff840b04160c86570829182022e12084c57b07ae01c416d810904360e6c2b8822f845e2d94561815700a908be0808ae08213129c082c109020a2b0204fc10705a20b3416482c305de0ab40648141015600ac013802900ea04fc0028003013e1eb43ba87bf0f561ea43d285c50522017c07c87b10c4a189c24383950bee17b4339867b05ca095c11787bb04f2102c2c78589094e1edc22c87bc813f041c16882cd05920b0c17782ad0192050405580a10056009c03a813f00b200140018025013e11041a38487064204c21a3c2d1059a0b2416182eb055a0d1a220c77b103620043f685c5052203e431286270bee17b4339867b05ca095c117881704f216242b18818864311042028071000a000c012809906160c845604441872a129c038800500061104078845501310d1e09f807107ae211c2bd83d10646171414880f90752189c2f6867b05ca095c10d84e1034a055c0288229157d086e413805f0fb9027e08382d1059a0b2416182ef019200ac0138075027e01640028003000e086c19a8487013d0cd61a3881a813f02840a08131013e1272190c39500a60cd426c8320813f101404f839500e2001400180f104860c2c1bc42438666090a24ec39500e2001400184a7012e110607884570487014c560421b827e0f5c1e88323065607661288802820f03240a080a10056009c014807500ee04fc02c80050006001c01285d7026e126424d849d08fa120c243848903b2038c08382a705f6086c3d687bf0f6e1ed43d887ab0b8a163c0d3805f0f661e9404a81fd0f72145c5c1831f170e130c696421b854e0bec05081fb108e091c0fd857b054e0f5c16d820b0436040456e8ad10466063456b421b845606345bc823316d9041e09f81070f4e1efc3d887ab0b8a017c15787a50f5205e41214107888204fc08381fb06560f4415784fc820f0bec0838103158107660508059028204dc244848308fa119406480ab004e00a403b813f000a000c0ec821b0eea1efc3db87b50b8a111c0d380fb0f66189c2f686c3092a0fcc2b287ba8437028402c8141026e122424e8499019200ac013821b0883171426f82db1035086e001800500ea009c01580a1015603240ec821b00b2175c0a08441026d0ea609f857b06460f5c07c82b7045e1b5210dc059028204dc24484870906127424c8465027e0a7c17d81ff03f6211c2bd832305b6086c14c80f90c4a) (ReplayFast.packedGroup 6 0x1e1a0dec1710f1a07ec153814305f60ab416782c10f461e3c238825105b61e7c2b881050f2e0fdc0de81a50f36116c1de41a58b8a110c2c78495034a16ca128c2a7028607ec17d82cf0f46171415681710f1a1e642bc82db0f3e0fcc0828797034e1e6c22d81bd094e2f4c217822f05220d6a0dec4710b8a0e6c1d087930f3a112428b84950cfe069651a86c080ab04fc03880590436113c24c849f07fe102c20287990f3e1e5c2e481a70f3605d43cf87990f1a15cc02a8347045d01561538143022603e4199805502ae2f020bac30b02ea008a0cac143052d056e01280070006001403b80750052009c015809f0192035c05580a1027e0164142811b023a01740ca81a507da12941ff840b080a06f416c824303f6050c14187f5106e09442e482af025e201c145815a850707ec0a180a90ff61fcc2e482590506069c17d81690fee11240f087ee85b320840b8837e834b07ec05082d9034a0e5414681070486050c17687f5106e1724157880705460b0417d85cd107615c418342ed81521fec14182ed0b9a1ffc192c56f060f28845128101142d0bb60a182fb059e0b043ff87eb0ade04b43fb829788b60f3a141c2590b920a2c14141a583f6050c0b887f104a20bb40d288270b920abc40282a305f6173c14b882885db0b3c160882b0a02201216cc0a10fce041c0dec7e901521f8c0b8c2c702e1065602d80a1027e016410d87c9032a0fb41ff840b080a1f5c3ee87d50b9209640d381690fb211241a387d0832b0e5402d811d0236028409f828d0fba172412c81070fae02a407181bd032a173c3ef8297852e0a0a0cac143032a129a0dec45b08be1f640d387d4832b0fcc12c85c908f212143ec87e10ade04b43e6819503fe081c3e087db05260b9433c867b0cfa17dc2f685ef0e12196c379867f037a0a5629e857e825b09642e4812c851b174416d4285804a001c002807700ea00a4013802b013e032406b813f00b21e2c14281d303f6197c0b8878d051a06943cf428d8192050c04f802700ea04fc00280070b920964157828d0f1e019c151860105f6177c2e786130f4202b414b82d882e307ec0b881e2851b09642e48143055e1e3c15182fb0b9a173c2e987a30f421e7415b8571052e145c084869c834b050c2e884e105f6069425d82a902c50a163c580a1027e016410d844f07da0ffc20584050f321e7c3cb85c904b2069c0b4879b08920d1c3c941d9821a1e4a096c28d0b1e04b20cac14305460afc17d40db872a0c1c18f40d78286028409f80cb1a7e3504048809307da126424f84a3081e100c06b805b023606540fd82850486076406d825104b226da121c2c705ed036e0ec824301b617244f380a9136d0a1615182c10bcd090e4d780a913a107664d380a91355065609f80e5130626144b9898b04b217240b481a70892261c4bf833301f204041ad40f9876210f206bc0a11a7e100c20781430196024c0488d4101ea238446f8285119e239c08182590b92035c0d385e711c60ab407388d901b70a3414140c9813e02ac0158027005201d409f80050006032412780db01f21eb445b885904ce09bc08d890f03b2251207cc24f04ca09ac13687e50f221dec121881681b70324127809f01560284013802900ea04fc0028003000e009406d80f90f0a1dd402d811b00ba1e943d882d3032a0a543d3825d06490b4e1ca82f905ea17142e485cb0f7e1eec3dc852f043313742a840f9849e04fc206826704c209bc07c811b00ba113c10c423185e20ba413f42199222253c0ec885a81f3210c45888c311660a542e480f90c4e18a42f685ef0cf619ac17282310431036e064824f013e02ac0138075000a000c003826504be09ac13680db05a6016417a82e903c6063c5b142d3827e038c169805b05661dcc3c581d90f3d0b4e3c487770f921f74121c11b03b30a542e4819481df017c02e878881b703241358265012d032604f80ab014200ac013802900ee04fc0028003004a032406d87ad116e216469f811d07da1024207893d128a11342e482d281b7032404f80ab0142009c0148075027e01c402c8005000600946a0878500b601743d287b101b603bc560415b85820bea077c005004a02846a087850f622d7c1ca805303b21e9c0ad82ed05de0b0416380ef0f5211e422b80a9094e0ffc3da415b80a20a940fc8005000e0ee40ad81e70a5a0cda0ecc775000a000c003824305820b1c3d581d90f51090e02881f90eea0014001800704861eac0ec82470f510c963d480a90f6a098e1ff810788fe0c1c1f540db8142350404c8405089d032604f802b004e0164064810701b61e4402d87cf03f603ac11cc2c10471036e03880050006036c131832515820b9c028815704550f3e23c84a6864b0324083809f04c60094013802b0142026402c80eb01da0b04192821b84360c8a131c26301b601c40028003000e0f3c0ff83d0879f0f3c1e8c05115810f3e0ab82a50771098e06d8003000e098a1dec477094d0cde29484ae84c701c41318a32866b11741ad432588f20e54202830b06f20c9419b84d909b612ba131c05103fe055c1528a2683c311e41ca82ef05da115c19984a706fa0de418e81e10345090e00283348437017c02e8d4c81b70324083809f0156009c03a80050006036c131809700e2016407680eb058a086c1ca830b08f2090c1bc421b8436)))) (q (q (ReplayFast.packedGroup 6 0x3fc0f385a883f7114c14e85a901fa079e38286cb0c5907862fa863483bf140c2a141d984ee06b20dec4c30a61041e09e810683531bd430d41a78cfa0b920d2c61b0dea181a0cfc5f30d69065e2fa8670832b1c2c336417983e2150a07fc29d01fd05de25b850e82eb056c36041738c361bd436241718be218220b4c6e102b71c2c31740c981921ac2083c0c3020e03fa097c2290976025c0208160825b12ec2b4411d8bea183208dc4bb02c1041e31386ff0c3104162f886e4820713ac25484e881c717d432640db83ee0e442a140d78dfe1bf2065c65902d9032637a8700815717d430e409f82ae0682049c539095a14da048c0010076175403bc6f70bf101d63248d0b060501c62e68485094d01560ff8157033d00a61cd831e804f00ac013802900ea01dc09f8059000a001c012809f0192015412782f900e202443c287ad00b601743d287b105a6024c3d980d707da0ffc20587b50f76069c3db816908920d1c3d74093872a0be40a180a108be1014253847f0209024603880a1027e016412f80910126046c08e805d01561fb40ad880c815709b412f824f014202ac06d80cb04c609b441b825f0fea0bd417481e303ce063c297883b0ae22fca06dc3cd0152095c3f887fb07ee05a42e4844905060d1c3f740ab84da097c13282f50142101405580cb020e1fd43f488370b920abc11c8806819709b412f826505ea1f9c3f888270b920abc11c88048157101422f826d04be099417c82f5028602a43f887e30ff60e540ca84a70fee12143ff856f025a08e43f5409380b209b412f826505ea04fc3c5878d0f3e172415782390351024612f8071014203bc07183230122016c05487cf04c61f5a048c07101de0c8c12f80e304da099417c82f1049e028409f87910f161e7c2e482af0352065c3cb83f7025e0a4c3c3809107fe1e640d381690f36112407381d881230e5406d81950f32069c3cd407185ea0bc41278143014204fc133826b04c209bc048811d00ba02ac487891d128a02a42e4893f055e100c49780cd012624f41fb812f052601c447e40ab84de0984135826705f2093c0a180a1081a033404980ab072a065406580db12c225544ae85c907ee110c0b840cb81522494490892908860fdc0b440ab85ea0bc4127894f1222247c4a485c907ee0abc0978931052601c447f409184de0984135826705ea0bc41278143014222dc45888b3118610342e480cd055e024c0d488bd07ee04bc14988ad00e308c40808a1503990156064809f015602840158027005201d403b813f00b200140018007004a015403887850f5a016c08d811d00ba1e943d880910196170c2e785d107aa1eec12881770f65032e05080cb0206035c1ff81058f6a02a43d481790cb9040e15383950286117c2028095094e11fc3da80a90f520b1c17d81f9064e2d8c25a815e812302843d380910b86173c2e883d508a21eea048c7a70f5a0e5406580910f66035c1f68499093e0ffc20587b50f76069c12c87b702d2112c22487bd0f5e0ccc1bc837d06b20c24294850b095d035e3d98395032a036c3db81a70f6902463d684050121032e2e487bb072a17142e587bf0f7214bc0fe821881231eb41ca814308be129c23f87b501521ea4163809105f607e40ae8bbf0d5204045674091855205743548103177d01c60a180a1027e01640658d3f1a82024404983ed0932128c252840f080622dc487893d128a24fc02d805d0b92096405481a7120a24ec0b4891d1282112c22482c7128e24e4155833305f60df40ef824a80ab03240a1809f014200ac013802900ea01dc09f8059000a001c01280d700aa1e4402d811b023a01743e7880d03f601c4153810505f60b1c3f6815b815220441878173004504162e185cf0ba2206440b8a1f012a05dc407407183f6050c3f2832b00e20bec2e185cf0ba22064228881680e30a8c15588190b8e090c16a4055804a001c001800500ee01d401480270056027c06480d7028602ac050813f00e201640ad82a700aa046c08e805d020a0fb425283ff081610140ba81fb05b20bec16782c1058e095c10d87f51076201c10581a5106607840de421b859e0b1c26f81fb01520a0c3ff87fb03c215bc0dec22f17a505d602d80a100b205d410d410580ba047408d80a1027e01640de81050b86173c2e88251050a041c4138829103e05de1fb8176850b0bbc05082f70ba2173414287f51076082c18342858ba2173405487ff064a1fea12bc7f3015220b2128c095143d04160fd82a70286028417d82cf05820b1c16d84df04a2041c41588050fe2209c2b88257020a207c1fb81a51046116c23b84a707360e8440e88250892125436086c30d8a17dc2f685ef0e121a94379867f052a0d22128c2a7028607ec17d82cf05820b1c16d84df05b20e540ca825105061fd441b883b100e20b441983f704160692141c0a90fe6069c3fb4251854e050c22f809501e604420dec05b0142016410d810702eb1f5c054817501c505de2258171892a1abc1df4055827e01c402c805502e21e340bb83ff08161e643cf857306422f4a0bbc1710f1a05dc3ca81070f320a343cf8573060e1e343cc879f0ae617241ca81950f36069c082879682ef05c43c681fb037a170c2e685cf0ba2174c3d187a10f3e1e7423882b704ae15c428b867f0e1217dc33c86e105ca150414d84c702ee) (ReplayFast.packedGroup 6 0x22232fcd0903591976152822a8bb7176c0d7465b867e0e4c1a0463989de16ac2ce4525877218e21cbc525072e0de2305c489064d18061c98601076a182c1d9465989ea0d0232ac19309c9194e14e84488c9b01dc000464b945a156451b46498962162a320c363052518d60fb8391048506960d2807a8c67016c15c812087c734f4161813507c611f41da41c7838e0704144462f837e0714144462d8b56166a1d1c4c109c9020e0c984c10026093c04183a309c918a60c984c10026057c12781bf09ca0e8c04346238c46189e313836506ce3112313cc5906c63132312c2d1091204d2311cb2916420d84591461f832612d413481608a7b11ec2ca83268a0b14f4282411588c2045230ec45f022909960b1826502bd186e0c9815e8c3316bc2cf461788660ed2309c3650661139e0c984c109cd144e25684a90a26143c308c39d06f11836241813087e702c418283f30d1d182e1fe847f88fe0bea2b9c2c308fa03a4099430399b2338c181857302d916fe11985be8c131004195460789e612f417c40d3881e09bc06940cf881e033a302c433067d180e25e85450a69180622b845d076517ee02b80530402021a2f2c09d0132099c69f45118a8a14422c3c4ef1011140e2f28586828317940a044eb8bca140a210c5e50841129e2f284ea8497179412542fb8bca129a144c5e505f50a1e14382e7051117e62bc85208bef34140a842bd857a1142172c475057a0b922fac84d01461e022f9c845014a1de22f8c43701d901d61ec823b00e917be45f894b00ba1d1a2f6c17d02d517a626f800719d5179e69286968bcb28e42ac8a2e8bc7040402b45e182020272070c11901c222d405845df886a0cfa2edc54d00cd17660ed85408baf33cc19645d5830605aa0c8c19102bd15062a0832c8ba7046403345d1830605b22e7c1dd02d5173627785c9896e12ba2e1c0d706f9170667e86568b7f0aac0b645b7820a1c422dac4ef1a5116ce0e4820a8b6313c41a9833c8b5b12e425745a9896e14321c0c13f07020dfc0b881a900f60b74061410f821e044c153809a8b4f0aa40e84405880a0ff418845a5886e0eca148c2910601168e1b0832c8593035c164457b85a6194c670836503b615ec0d545a19a2606b22c7c05f00f5162e25e84ae8b130f34294c43707690ef60d8852881bb0c1c1de80dc8b0f0a940fc82fa8b07080c1a4457f9a5610722bec117016104260848450843f087c08d45418a821a822bdc32d09fe147a2b8c5eb0dbd15be3328306849b16742cd82cb0285092612682e90491158620883cd07691086210842b094d154e0068b6889b3305c0ea8b308283040424a80ed0132027413d827d028213622a8c005060d153e29e84cc8a9b0bbc32b4543847605ba2a0c5eb0355137e0c084de8a7f076c0d5453b800e344229cc1d502dd14de66e81aa8a67341c0d54531800e29b20aac1b702a914be0ea81aa8a5b0c5c181432184e20c82294c17d02bd140e27585028a1702f400280af815e185418344eb84f613aa281c4f30b3e16742dd85ad05f5140610f818f023513f61cf808689d709f417d44e9881e026a270c1b7030e137e0038150834f07c40d344db83a606aa26cc26705f5129627984c31a51127612b8ce30605125608080f089230d8c182446988820c8e082838081ff04ec07f42318b9a08c20fdc13b03f503be077832288c704ec69c425f87f2097a068c26b01a108e62e3823882f3172c0bc40fd827603f222cc5c50b6511462e285b480fb04fc03e4079827e01e2227c5cb0a85030e09e80c2818304f406044498b8e1692223c5c70b51110e2e385a28883172c29f43ff8d961a4a1fbc6cb0c65096633b825887e719dc30b43d78dea1aea1eac6f50d610f4637a8690879f1bd433743bf8e161af21dec6dd0c450ee637c86d0872b1be42fd438d8dee1b3a1c0c6c709290dfe362849486fb1b0c24a437b8d821252000c5d5000109662f4800084af1764000411f8272047a03dc13f00f5048609c8120828f0e3412c41438b9a095a06dc5cb01b500a6202802880ab099402a4089828e0222041c1470105021e0a380868223050c0884085828e0212087c143021d044e0a18112826f050409b4133828204ca1bcc5d30aa10d262e9854e868f174c2a640d3828a034a066c1450199033e0a280ce866f17342e0432b8ba2160a098c141026104d60a08134864f17342df424f828e093a086c2a902190c9637a864a864316842ce42e585ca12542318682861f0b94342868286170c241858c770abe3342185c55b0aba3192184c5570ab2155463341e98702126c1bd41e583ca0bac0f443078bc2000217cc4b3095d0bde33b860485df1afc30142ed83aa33c216dc30505b3338c32842d585a61a2a14bc2970d150b4e37686da858f106419842af82de0aae00085e50c8d0a5e37686db0a410a5621a83b485270c14148c0010d121be42ec428d8b621482145c6f90db10a16686816e8507348c0d6426380ce09860008d010c01097e09d808d04b6030a12cc5cb03ea132c2a1425788f61702128c48107cd034602080d0849f0e94104808684970e6c22b84a68487172c2a041158286045211cc29d0b4d08c624482d10b8105d6276853a82e712540ba8120817f12540b980be80eb01d40b6422f8c1a1a1434a421b8dd20866365860a841712ec68e40ff88a6)) (q (ReplayFast.packedGroup 6 0x239e0d888b091c7134419548b1896e22c2470c1b10b4123760ed86979a2606ba31bc6370d2d037608c80dc84c3098403240398c9a00e242ac36510a91e9625e8d2e8e7f241439f80330f491826484895100c2231229cc5391a29175e003818119d9165e1b085d685f3165c17c417b832613040bd45c186860a0a29cccdb0a7116de2e081aa8adb13bc3f94533806e1c92249c6f904fd123e0ea816a880f340c196440383ae14cc26f426d83ae0d842a040c7818e0f1c04c41ff84da07fc0d143198656182420383b085c3100c20483b082b32c6458d8361162d055e0ab81590ad9067625a819c85af0bfc18c424389260b8416b848f0a2e090c2db84508ad316ac2b4424785d6091a031cd3500c5169e0ff85a6823f0ae408f43518012095a03ac185062e01d212ec25d06a1233e0eb816a8e2b12fc25746698cd2233a146c28b051919d60828674832f065c38a48d98ada159c205860184d20caa035c053073201ac2fd433f895a180419f48cf87fa11fa465c317052123261b081f889d313a42b548c385020b0c07646298452046a01dc00500750c8e09f832288d3172c23441df8b96077a206c8010fb9051627b8144810712d404140ff8b8e03fa0f8c38703e10c76206862884970c7412548b9820203aa2ccc2a104fd160e2d5859887430e842c148b5898213dc17c48b18b562daa16ac3a905aa0c02456c50d0a4616623d9c4f70f651be627b86f8911f08ec29c488598b631bc2d88adc90d705840b1818f0c5d173e32385ce90cf16ac286486199fe095a42ac41706612076278881c90a716ac31c859b0a26211e1758142908b1514272484385a20cda41fc2ab0cc51fce2d587f30c7120de1558538906716ac2b648278232077446448238aba32d240ec36d06e20bec1a78425067d054606581508f831f04603481b8f5e302240bc5590abe30ba405c80b060d204e2ab8c7290171854058467f89ee0d020f0c67f0242078438a480583ae34443238657100920262af87ac900f075c402c1ab077a05aa3ebc2730fad200e2ac8a9c8f9b1f3462948018ab2157466947fb8ab22ffa3f0c7e10fef15642ae8bda8feb31742aa8c5a8fe716643f7c2c5066d1fae134860889fb13dc27e4191836206423f4cbe70aaa2fa23f3c2730466337a3f2cba70aaa2ea23f1cc110aaa303a3f0cbcb0aaa2f323eecc730aaa31d22f6c5ed02bd1f660eb82af84660aba3ebcd1319a91f562af855919511ede0c187b68fa309cc6898d148d3f157c34f47cf8abe1f362ac8cb28f972f842ac8bfa8f93156458847c5823209cc2ed435786aa0d5a292c1b703550f0e292854e875f0bec21083c3075d1f0e0c386f48f83156461647bf8ab22c723ddc1db035d1ede15585ce8cbf084432f44db8362136a3d9c439067d1ebe2ab8c0e8f5b155c62d47a7855617523bac55f0ee919f62ab8b2a89fb13f421684230cf91e7e1398cd489fb0d0427e833e8f3b08cc331479b836e1b0a01dc317017a061401d4799830a05aa3c9c3631a311e362ab8bb08f170d8c67a47898ab22fca109c27304251e1e24c81368ef712cc64046fd82321bf23bcc00b036a33a2107cce90cae083c0d647778d8a060c31fc63f1a0a1bd23bac55716f11b6668882730db11c46563800916a902ae05587068e17062407186ea8e130f6411b83f28dff068c0ae46fd87b202c237cc43906811bde2ac8c9e8deb003410b81528de7085c0db82730cbd1bc62ac8cc68ddf12ec5f946ed836e1b9e10b8ce88dcb2f8c36ec55917f91b6e2ac8c8e8db3195c0d646d587820eba368c1b70a5f344432b852e8d9f0d9c14946cd836e14ba365c4b3096e3242363cbd504e6310a0aac00d02a91b1611985d08d8709cc0d646c18aae31ba35fc5590aba300235ec55f0d77155c62046b58abe1ac62ab8be68d5f2c7c2ac8b3882ab085c0aa46a98d4a1a9e2ac855d16a11a96596855516551a8e592869f8ab22d1a34ecceb09c11a562ab8c7a8d27001c0068a588d231b7c1d4468996621a162ab8b3886af0d5c17d46838306060452646818202026233ec2a305f60db419e467b894211742fd44fd86e20a8a02bc05109fa015a33cc2a5039d19c615382a50ce20bcc15382a5010e0142172c13905c919de25183ea8ce70d642fd411181ce0442338c057073e01421a8c2bf05110a8e1a6835082230a8c088447f8682196c23f413188fa04c2337cb0116060d8457f466d95e609cc577466b84e606ba0e5c1cb03860a22334c45508ba0cfa0a2c433028a1806300834086a30d4417d46539a7e3504314c40306210b962e282e48647172c19141df827e077a234c13f08d1020e314808281ff0a7407f41f983ee07e20f8c1f10cd5186e150866883f7171c0fd444187221102305c4530ca5180e27686028c0b12d430d44e7896a139a0a2c4f70c0903460a280d08473114c11c42a9897219b208ac2a9022914f6168860a819f09bc06744cf858a14f2181c303099d07e61c88079043611020f1c1f903c5134e10384d3072d19b60e4815e8cd7146c12146698b2e0a02223c453088d077e0fb839103bd0c8e1c8832301b5198627685c88c9313bc32445d989da1922220c1f7088111a60fb839108d10f6e2788353067d06760ce815e87af0d942ec42bd88ea0af21bfc37f07ae0f6a28fc1db0a3d116e22d8112822b013c08a40898402) (q (ReplayFast.packedGroup 6 0x159c277850f09a222c413484f90b0a089c17582c504fa0b0c1cb85830656115c24c843d06a6116c15f83cd01760a645d7422790660a7c25b85ab0ace13bc28784d104d20a242a382270f4609fa14cc3ed08160a620f6c45708f2236a083c8b1106612dc2d5856709de143c21f829f04e2134402483cd04d208ac0838499081e06842a384c30512097425382c301760ec40f64299853202a405387950f221dcc0fe87a0853317cc14c846f014a0f4c3f687f10ffa17141c285c28533234c46888d703fb11ac1c285c70b8507b622b8411087a0d4c0f68c8f07b2156462341ed96ae2b245ca871101bd068622b839d06f2081c154835b08721ffa083c833096e16ac2b384ef0a1e13443004049916213bc25b85ab0a1e0e742b3883304d2068421f845700920bec23d859b053e238c03e4049916213bc25b85ab0a1e0e742b388330b020124179829f06f2166c29184ae809320cc25b85ab0ace13bc28781a1087e09a4024807d8b6a08aa024c4b70b56159c200840b081e16041f688b108ae13bc287839d106609a427c8585099e166c088804905120e5c12e893106f20b0c28a807d13f627f44b7899913ba20b444d89ef138223bc14e81ed08a6041a03ec853057a01f445188a511161e044348871112e21f4426829b03da041e1c2825505c901f609d808d102220ec41c88210b8a110c3648704809307ac10381fd041213a4429807d13d225c441c89630ede228c12d803700920a64046810680fb171c22187010e061c1c1ea8171077601f43c0886910be21c409e829b04b60c3c15d88a480fb023440887c70e4e1ed4024838f00f913a64fd85b913fa25bc4aa8999105a226c2e3829b04b60aec1648238887f09a427785830c720b1414f82890a96151c113c32b09321fca0d0c1a107da10fa0d0c4e9034104261298108834320cc1148227011622c427784b70b56143c1ce856704d213e42c2879708ae0bec2c0840f08020ec425784cf0b361e8c21e87ff06a6145426285470a4e116c0d08289055a0b0c39282bd10a7113422588a2857b0af41dd472593321c944fd88ef13fa2554416896f03de0a6c23a825b02110af6356819f146a1c1422188f5057a281a3ffc37905d609fa3d1c0e70131133e27784b70b56143c267852310a51e5e419822709de12dc2d5850f0ace09a42c18639058a0a242a3833689d3126421fc4ef096e16ac2878567106609a447184ae851b11dc1f5849f087d06e655581b91619046e3dd81db051a1942068c11b09d2034404d45538aa62f7222fc10100a10db621a833b06e20db41d983b505be0ff422f82fa8b1b08d40b6431f88160c7a0bbc5ab02ed15c62c685208753076c29f857107510f4e3ff80a90f4508f649e89490f2e25520cbc579056e095405383d3032e08f21e9c57907a51eae1c7837c8f2f0bfc5d5476d90f6226c2bc889e8eaf2e3c2af8b788e4b04e409e87968b7304fc09d87308b1f16e419582f506f1078615c81e08343081c0d0446d83de00c42c741098b8a0422159c46b08da254a137c40f04de0caa147c28f056e0acc48545338e4a14cc3ae4725806a00c440740a38eda1cf439287570576028c0f04741925e1eac019874087a70adc1e9465f841a197a419c4b71065160e277858283ff08a4105862903fe15aa04bc101012d0e6e27a84c306220e6c19e496b83920d5445848b3882e1e4a241c483116502b630a80ac92c308cc1398ce6918f0464463495d879a24524a7c60d07690b3649882cd01d525161e2856a92830f1404d42d586ce0b520b7c23b02dd24e649c8a5900062b0249cc009000a290a224ca87000a2dfa064c44901920eea12ec29f04b9244623c839305f50b6625a8a3082a714fc1b382d90601032e065815285bf03b445980f0837b14d416f81bc870310d41c083b48e17020402946358aba156465144ab878a1692087c10f01310e0625584350c960eca035c10100d504ce168813286d7094c0b3823c817f04f4226808d017d07c60a3803509961c2a0f0c47500c214740f0416983e2018415c8168864f0e1c28d81f11a4e0daa171c2b508e60482060c03304aa0fec06042df859e0c9a10dc635043624420d2c38105be0b8c061c1a50185111e14e84468d9311c41c286c88b8704ec22985c3047124de13a8c7c926b160417d438982720e2402e893388e605ca491c26f081e34fa459c2c3026d04ce2448132873711741cd82fa8f530e7c48147858f0a22cc3da80a90f5122ce05180a512451e1645f8785014e22ca0d3c5cb034d24461c8891092630a7c16082888787061c1e184e0925b0d840eb8d16908b12f4258884482d305a4090492994fe155c53b49259876247e18b8c349237307c48cc5591805245e0c085be922b0f141d8463f8c7e05b2489c55f174d079e2af8bb881fb079c07e407d806a01f2488c1f700f5243e2a181191a6d243600480f701b905be0b78d1b016119a614f82888c97192c334447f8c9611fa19fc64b067d0976325825c8497192c125486b8c9621aa1abc64b06ad2076325881c875f192c1d744fd8c9613f20a2c64b02890a8e32582a28397192c0e5462f8c9618ba0e3c64b038d140e325850289d7192c27544218c961082253c64b094d01c6325807085f7192c17d42898c960a22481c04d011117d62fa887c92030d8c19648ff897e161a47ec361058d) (ReplayFast.packedGroup 6 0x1e1411480ab0e821cfc0ed866c8157297451f80f714a90296086817d008a0294099813d006e03940b981f7015611ac1c2837d04be1dc2055c899015627da12fc13d08d60df445389a5089a023402f81a483ef228450280ab84be02ac11c41738ed222744ff89f913e20e3c2e3817281cb00dc072413382fa0114199838f02661dfc4178831105a207c2e5817388d6170a099c38f027e04cc41e883508822092099c03501cb132c55085571531029608680a50666203c40c8811102a203409f8458818708040fb40a5827a043423480a50266005c31240a58186277c3ae89dd13ae278c4c188df0b96114c05240c3889a0234061876113ca27ac4ec898911ca171c052c2b9014a0e22061c5cb01861d343ad873b070e0ae4030875f027a11ac0528172818707d412d803101ca0e4406144698e5a2234443888b1122222422cc391088311ac21f435f903202344f141fd88c607f43a18947127e250c49d845306bd07f60fe8459071e171c22385c30e060414220895f08d625320fec7470e8a07f43a5446390b62164395885d10be218c2358385027e0df222cc95912c625444b3844d06bd079e23581e687bb1cd4046876886d708e404689fe86bf11ac23443338e4e1c5c391872103fa1ca20cac4b70b5620cc2b3826f04d20cac277850d032a1674199804f9066012415284b70b56159c13484010392013c04c822a832b028c25b85ab0ace20cc134832b09320b1419b852b0cc1028e25b85ab0ace20cc134832b0932128c24f87eb09de14342c1835f032a028c199835a814720cc25b85ab0ace09a402484ef0a1a0cac2cd835f06d6028a1e7c8770af2224a0f3c385087d028e0518833096e16ac2b38269009213bc28687eb0656127c24c859b0b060d7c0ca80e7082209c413782a50512097416180bb039a08a4200861703ce01f42ac83cf0aae2b6c07b8b76879f155c5e441e783ce2e4c2af8b9483cf155c564862116ad028e41984b70b56159c134804909de14343f5832b093e12642cd858306be0654073826f054a028c1b5828904ba0b0c05d8ba70802185c0f3436b85d616621afc5830b5613bc2cd8833009212dc2b382690872129c0e1840081cf039c08640a38b5613bc2cd8583096e159c41982690656128c24f87eb04de143402480a305d6070c2cc843906b5028e2d584ef0b36160c05085730932128c24f8833009212dc2b38269094e097403e8195014607de4818085801e02120cac35301f1028e2d584ef0b3620cc25b856704d224c42c1857300de0124152825d094e073420082290c2e1d5c0518ab701ee2c12090c3ef08161bec51a815b032a1ae422c81f7079e04e4054812106fa0f741b5835f132d0f3e2e3885111f6133c47641f78b8e26fc44184cf1399010e152826905120ab402180a103ee102c37d8a3502b611644fa88f71346018409041f7934223d450381e113e5010e15280cf1246022c11481cd008e013402180790ede26844f48a05139207c60fb81f080f3102c07f8703112e21c4399884d111605c403081ef071e01e2164c2a504d20a2415681a708c623bc4fd89f91382226c09c85c7088e07d4129829d0591069e23c825309d2116444f899f1406280414e836b079e04ec0d344e98e1a1c3c06b83cf06d621bc11c899c88f3271c46a897903c226ea231c2a504d20a2415680a1019e022c11481cd008e0134231887b01fe2712231c0a904a61cf442588f311e207dc23143f787ee255449088bd015211e21fbc4d308b21c3438980d707ee102c4b1892b118a18244a880a905c5134e4b2896d12a625a443283ef0b8e133e1c385c288f3256c45e890703c22522084c13b105220ac3e987f1104a0a7428c81ef02110566337815901ee2ad4558892d155d016e424872f00b621b2051c0ef011a028a21fc3ef06f9103e1fa85c28817112c221437d8b8e112c1be4401893e128c1ad43d3854a0724115437d86fa035c22142e5827e0fc43d542bd892e115c3f942bb815205a214dc2cf0a0507c6129816703e10a6627785ab0406129c144859d0b3616ec2de84270532128c2a4832a853324d41bc41ed89de16ac2cd858308ae11f4074843c8347115c23b82fa8343160c31c85bd0cd1012627784b70b56143c2b3804909a2161a024c8330b5612dc2b3826900920caa051c0a3034223ac02d898e8343017402f88cc81471d94051874e81df03bc391871900c21c72053caf715f62bc44968af480fb17d42f980a9014e1dca024c4b70b56159c03e88b10536160c41984ef0b36012424c845708220a7c13883a709de143c1ce826909f207b4115815f0342134c10384c5094e068c21e8011001e0ca41a982990abe2e4c5a9862115890a663ba855f0aae2f2c442890d165507b6207849908ae0a6421e8353021d01f6458829b0b06115c41985ab09de166c14f8049074e12dc287839d0ace09a403e829903d90a6e45884ef096e16ac287839d0ace20cc14d845708f60bec2c084cf095d0a6e45884ef096e16ac287839d04d218e4162829f0512152c2a387f30932163a024c4b709de012425742998862039c17d840f013107b61ce827f03da1ffc1608174844f311c5fb8ca717121ddc6124107908e0de2024c4ef096e16ac287856709a201242ce84cf0b35012625b85ab0ace13bc28784d104de01241e68107076220cc14f84b70b56))))) (q (q (q (ReplayFast.packedGroup 6 0xfd43b089890c662392023c9f111e2270c023876881530b0c2cc40a58142029405a82c307c60a2402c81eb014e226445388a9111a1cd444e878308e20fd401a844b0349029e22786e10dd21b8c51a821901ae02a420580a703d902a6398853300f5029e4558881056e11c428b8450814b01bc02d807d03da1cdc45381a910e901f6221840b0916227444a886f02d2212a02dc6fb0e06056c082805b00f307d4227405b913221fc4278735008f01741714043896e16ac2b3883304d20124277850d009e02fc061804d095e13042ec80e5098e13e42c280a700860e0c24d834b0fe61654073804700b61db42058703020a03e425381eb089e22a443f85791141016e2d584ef096e143402780bf009201342ec80430696126c3f980a709f201e2023c5ab09de12dc2868567009e160405f8071106609a4024804d0bb203dc03787f3095e130407287150266028c1a181b109f2016c023807983f6035407c405b986230b41eb8b1c808f01bc0238b41194a32bc0ee836510d9011e0378047197a2d341b1805a808f011c5a283610b2e1cbc44c887903e221b2023c1dd06ce21b2021c4b70b56159c4198269009213bc286804f0b0202fc03880c3009a029c25784c10bb2039426a8133014613e42c282fb08ca02a40ca847b085a039c021804506b6011c0e581c3055a01f4164812100f101f607f85c70149010e02485ab09de12dc286819501ce013c05f85670b020bec216843108f610440548465106609a403880c3009a029c2e384af0982176407284d50e2a04cc0518343036213e42c2835b008e072c0e180ff055a010c03e80a58eda102c22580790e06035c1e78105028e0b9439a407d95462a4c537826d152d010e03e80a1017602940d381210085029607f876d081601e438183cf020a051c01a873480fb03fc037892300fa14cc0528079024203bc01b83ce832b16ac27784b70a1a159c0278581017e20cc134804905f6160c0d085bd03860d6c2d584ef096e14342b3804f0b0202fc038883300920a9424941798276171c2e1843f07e2277a054c5d9046211f42c1404d873e0804481804d0109029e41984b70b56159c1348049018613bc02784af0982176407284d50a1a160405f80710266028c27c81ed01520bec23280a6815313e42d584ef096e14342b3804f0b0202fc0388833009204cc05184af09aa09a426085d901ca030c0f68715098e0e0c24d834b0fe603dc2ca806f02f228144d289cb11f22824054857903c105e60fa8195089e1ba41ff81790353146c02f81a904362c6c1148181161d07b64ed89bd132a1d9c0f889f6814f013c25b85ab0ace13bc25784d50a1a160405f80710266028c26380a713d61dc450289ff134a0fd41c2803503e6017c16b822f00f5029e2d5883309de12dc2b38269009e12bc26085d901ca135438a850d0b0202fc03881330146131c27c80a7032906a628d805f15d506563b1876f0eb21d4c17f81670a36309a053c1f5027a1ba41ff86e10d560e1c0538179933a26844c683ef006a0b5a053c3870a36017c1b481f90652029a0b9c59d08f6166a09ec387089d04ce27784b70183135c25740bf8bb204ca038c393122201c42c140a3896e16ac2b3804f0b02131c277850d10660124152826909f2161405184af0e2a176426084d501ca04cc0b9859b0b06030c07381a308ee0e0c1cf83eb014204f405a82c3051207ac060817912b225b44a3892b10c61ef42e283f504aa254423880be82f3102c223885c81831c0438181a9020a113c4a187b90e9203044934173898e13e42c282310536120412882fb07d616941c1839f0142043409ec13d091605cc37180d70886254423988c482e705cc239874501b625320b9c8c102f222ba09ec13d10b624ec3a2894d1292254422983f5064504f60b9813d12ce24240b488c482e722f4483816912ad04f609f840b06fa1bec1fa815b116e241431987428147013c25b85ab0ace13bc05184d5095d028e05185ab106613bc25b856704d2013c1d1884501ca131c286804909f2161407b819507060e7c09e829b027e05cc4a588bf127e25544b1847303d905ce0b9846b08de22ea0b9c173087e25444b389471212182417f832682e7248445e890712920aec4ab413f827204fc39c413d832a0e0c09e804f108a12dc07b85ab106613bc2b3826907460394263850d009213e42c2859b0186039c14781f705660fdc0b985c703fa15e442b891d081e24820fec4d312b507de4a58965127e25544b1895f048611c40f6c3f506f906560278845096e139407b813d0b5613bc28681331066159c13483a301ca12fc2c0804909f2161417d846508f610c42cd810d01860a3c1fb835b008e01341e9806f011606544a585590c4506560b980ff10ca15e442b417392da15e4495413d809e211425b85ab09de143409988330ace09a402485830c721fcc162849b03960d6a099c4ef057903de2d584ef096e143411883b103d9039612682bf0489030e1608502814f011c1ad40a58cda029a051c04f096e16ac2b3858109de14344198049054a0d2c1a786f905f610b42c186390b7a09fa027c5ab09de12dc286883300920a942b3826909f21614195826f0fd62364251849907da028c14d8195009e0d4c30b86f9021a030c0528b61008a118c0fe85150fe6210c19b859500de0bac16581cd0176) (ReplayFast.packedGroup 6 0x27604e800b000629a204ecacf000e290a04cc0f9079a0dcc37c809d0986005400f810d01fa026407a801b0cfe1044010814509ea03740698557095e2a3c00386ee81bb034c06e878c81a72ebc5988c8f179e305c26c80d281bb157c2ab8b2b01ba2f2a07cc3730df2130c04e8015021e006c33f84fd093200840a28311049608a407c855f187629c45ef8c030222001c3d34111963e0754601410f89860dcc04e8015003e043437c80fd0cfe108c087410d84ce194a04ec3730986027417880fd01360c7400f80151a7d042627a833c820b021407fc55f0db503f6261837301f902761b984c3013a03f6202801f028a19fc21683e900b903e661c8c171662323c0728bce813b0dcc37c84f50136027418e84fd0226116c230833881ef085c3bc40ef83aa1e62074c18d031e12ec43582250511025604a861c81cf0f3430b40e5846a09cc29c40e3841a05b206fc1b70ba2336c0d640d786ce0b6c3dd40d3823205ba067c3cd08221e2a065c2590d420cc42b082928163180c065835d0161032e27684b10a21032611988368187075443040bf80a2014c0d885c081770d940ed8d16816b0ddc17d40b186860cb2056c119017a02b42a840ab846602c2054c54d00c9029e0ed87c48147060c006809f99d61bd2046c559190d02260db83a8810b1aec61c407d84e21862023c07d008e2c5203ec1d503b6307203dc4c30cc101e618b818507720c0a038c0070302032a02fc2eb059901761b9839a80b7247c538405989821952027c1d506c605ac69d832c809b06e40da81b7156501261398696808f075c59b4045846614e2021c3c7004500de2ac8c7a80670d8c1484031853a182c22980fc804716ac25b84ef0ace01240188203004612bc2688396804720cc0248031040612dc2d5856704d20a94144804304ba0b0c1628583053200cc01183a50b9a134419587eb093e126401b83d3010a0222019c4b70b56159c01884dd11b1008e0248031096e20cc15285ab0ace09a4101828900860b142c1841104e213bc026829909f21614011806f009e011c0ba84c509860cac13787eb013e127c24c83ed0f0a011405d8037027e08f41e981110e22118c055873f006601642f7860900be079c3a1405995ca2aa406f8aee806724ec3a280330f61013e4198049054a12dc2d5856704d200c4101828900860b142c184d105f1010e27784b70b56166c2dd8042809b0b3c160859a804705f40248031096e20cc15285ab0ace09a4101828900de011c2a285bb02ea1314261826f0fd6008a023c049006212dc41985ab0ace09a410184ef008712bc268837909460caa01bc2a504520ec40e685b1087900c64198049096e16ac2b3826909de13e42c2850d009e131c2c080bf00e204cc05184af0e2a176426084d501ca00c42ce859b02e608c414d814305f60134156838300f609441f583a70b4a0284086805b008e04ec02e808b011a033c077804300b208e416e82530e0600dc38f404383da1e8441e80430fbd0176226807d03da029c1dd86ad0d66056c082807911f2272c171805d0ee1029e24683f511d227ac0b4898c80fb113409d8059053a08e412980c90df612341fa815b0eaa2344319897680f716ac41984ef096e159c134804f095e13042ec80e50a1a02fc2c0803102e616742cd814305d601241528071053601341ab823109aa1c54099807b019e08a40e6407b80de008e02280bb004501662e3829d04721c0c3838105061e01e40f781f30ea1010e2398168806316ac41984b70ace09a40248043011600c416280e6806f05c4082807b00f200d440a403180fa20cc25b85ab0ace09a4024804301160f4c277850d009e160405f8071009a12bc26085d901ca135409980a3098e160c067803107060bec216835a8063022c08a826901860a9427c8585015207d403c80a70dd61b8c02c80e301ae02d4077825b045605240c58533006e00c42058762815302a40f981ef07ba1c72067c0cf0022034a05ac47d058603a409a40a981ee02a405a88728153094c0b380a91142226445487830a3a065a054c0a90e020c940c48533011a20d441e882508d605e207bc7f91386023443f407d906612dc2d5856704d20124021808b07a613bc2868115009e160405f8071009a12bc26085d901ca135438a81330146131c27c80a50b0610440d1847707060d2c1f383eb0b4a01f4073c1c70cb902d64cd808d0fb502a61b584471079029e2e580a700f204ec37486e301ae111c0f680f906be03fc046844d0d92210203ec0a1018609c42c282ad058602dc02d80a9008f03e411c86fb0e06056c0828079008d016e02d807d11221cdc453887503e22202054c06f011a03bc0ac8795021211d441540a589021fba021c04f0bb213bc02180a50b0612043f940a5808612dc2d58567106609a402482a509de14340278581017e01c4061804d095e13042ec80e509aa1c5409980a3098e13e42c281a308ee1654073838307ce0fac1d385a50142029405481ed01f2113407b80b501fe0eec35b86b3023a041403c8771134a11b441e40ff87f20fd440c40f780de03da07cc9e313fe27143b581f1133903de09d844d01ee07d409e86e9033e0eec1fa898d03521d8a07bc8f913d61dc44d28a09057201741fa85c5126502a605084f908a608e437d87010e06056c1ea8105015201e402383bb091a)) (q (ReplayFast.packedGroup 6 0x20da018c0010bfa096436b83450376141c018804a80cb03fc03d813501b6019203ec10103aa0d8c0de841100fa125206dc007001a002c0b28b1f186e29c456c8b710202005461a8363022206f420880f100fb03b4138810880cb2c7c0ca8c3b0c0e01f406d807b026a039458f84c703aa05cc368858518c231b429483cd00ca12420b9c6d10d81039603e80e516522c8459381d7036e14943278d0509be005452240e581b601f40b980e50d9a06dc3278d0509be005453840e581ca31b20b9cc4b189e06cc0e68011174101f607f807b026a036c324807d0cfa07ac592407d82fe072c03e81eb18c501f627781dd034605cc6328529079a035c03e811e82e707740b941a3882210dc30981a318c9072e0e5881283d710dc29481e18c7202942c1417f896213bc27c87150c4605fc62640db81fe01ec09a80db0a520f34591858503aa078462281eb18ae1b343288ce3060a181c31341eb988a2c8c26384f90bb2316431180650609078647f801f18ae2e8c62d81b383c2223a06dc0ff0f5a314a032c68b1a66338416983670f7614fc28f80650a420ac40d980db0cea09e20f0ccdb0d9907460068ae680f701ec35741ab800e062209ccaf30ab22bf203dc0ff00f604e40d5800703c2074454280cf9a62033c48a41e782e2181c54641e1835604e40f08007151229c40ea827319ca17520f0c0071506007c53088ff15161b343288cd9111e2a3a0e8c1390d2606ae3e8807b01fe06ac0a68c36835704e412b8cd914e2060461a801f188233bc5cf41898302038a09dc25719b2223a09cc07b027204ec0c481ab06c600442ac8bb1023208cc4ae83f2835715640d0c01518f506260c4800d027215640ea896100222d6a0c4c13b027201ec0c4814d0ab2068412b8cd903561b140518b5a8357005465541a18ab20684051801f1715068600f8caa831305340d0825719b206ac3ce80150c0e06220d5c559002a2eca0d0c5dd19c2007c36687d70342161c0f0413b827203fc09d41a383461a6209cc13901fe30dc1b18165002204445cf890f188105361b180ca8273005461a40e586ca05fa03dc07b0d11036608c870880f71af403d800701b204e40728a9c8273036435e807b01fe05340d581d501ca09cc0de81af082a104c09c865683571af406c80e5002a32a20a6c2730a7208cc0088bb481b31af403d800714ee03fc03d86bd03a2314c06c81d5037a105420981aa81b31af40e880ff00f6314c0ea81bd029a07541b1868d05de124403380d90aee14e20d5c139029b191c32b814d091d04e61b1868d05de33e4248862b0ba6019c480838b07e204e41bf8011144505360a681aa83a31af403d800714ee005462341bd86c607542db8331029a1a6466c848e82770394643407b82761a8c03d80ff02761f341b181d51a3206f406c8696834707741b18ce319b20a2c24885f90cc504ee34280ff00f622cc404407b827601ec351413b80f604ec0ea804903a104ee03d813b03aa01240ca8c5e827713bc258871503aa0124623407b8d1201ec09d8d110cae1b34688864703aa17540248c68827704ec68886570d9a0964350885503aa01243038c6c827703fc68886570d9a315c3cf8607197101ee07f81e7034601ec20b82590d420cbc09d852e80f7344432b864703aa175462a879f00f632da0f3c8ff0d2907862ac8cac83bf15645a241d18da231820e6cc4b14e631340db8402839714bc1b381b702ff075c29781bd04b2030c12b87b7107e06cc15a86df02fe1a6c28f81df00c9070e1198284837b075413141b98ab22e6a0dac6b117c503fe0a280ff0d7a051461c41a9801e29620d3c607166d069612c82570da60c0a07cc18301f1011613980448347157c62481951641068625e8188833f08cc5d541978ab22a4a0cac1830185062e219818b09ee0d0432d830d06e20eba0c5c3df0da906266268caf01ca2cfa0c2c1810a76173a0bac36102e905e61e2802282e334c40b8891482eb34641d5829282e720dc2bb8575023d05c61e6841119ed05be0db820e82db0f64285416b86c2032a0b4c36119ae056e2b0833082b3001c5324147960e003c533414397ae15745e3413f8306038e6888ced0c8e038a09ec1810556233a09dc34311cd04d65e2855917a504ce1788d48823f335c1b0829680c3018408f4131836a002c2d041218262253a08ec3b30c960ed208ac4c50cc1044e2c184850ad9033617080cc816b0dbc05a40fd886a0cec1f280fc821f043c139827718a1043e5e3827517ad043615281d08213045c2ed40fd86ea0db207cc1b71a3d034e06984f1103a0cf2069c4f1069e0d2c0d1847e812310d419f405d80ba0244185405d81a60dcc26184050cb210a41d6805c81a702441b984c309ea03e424d80d3067903e61d98429083e03e206ec34f01b903e617d83df076103761a582fa81a70e740de40ad8d8e09dc13a8bc4813309d4022409189860dcc33f842d003e051427a833d002a008404c80d3015a0f341888313049603742ab8449175e2a1c60b8c8b017a024206ecbb1151e001405e8c95183e02460c28090815b0dcc00f814501a61be400d801501ba03e448986f9151e2ce40568bd281f32a745ec8b47015a2ee206ec0dd003e05142ab8bae81bb034c1b981450df2006c00a8557179e2cc40568a8681a7051404c877516fd02661b980990211) (q (ReplayFast.packedGroup 6 0x4fc0c58d28804f06940138c86834b009c2ac8c36827f009c09f805d03f6316c0fd813f00ba009c5f08021180e00c42aa8c5c830b157465f413f83e610340f986a903f607cc3f481fb004207cc0d287e30aaa061409f41a5982206140d241fb83e618d20fcc27311b907de3fa81f58aba156466041f3828a009c0108c1500621f2a0f8c20500ad069e0d38005001229020d3ca5700062afa013c015004d04e657080091709029e6208bc5187e300c11d882680c70d94053404597ba002c56a40278272009c0f38559151e00145c240278d5e007c09c81a7008a2e7c6208bc5023200845388027180604440318542808b069c01081b302ee15640228bd2836715645d841a7827604e405c81a70ab206ca0f7c1dd0aba079a0f6ca65000a2d7a0f3ca71000a2dc20eeca91000a2e1a0ebca61000a2d520e8ca6d000a2da20e6cbf50397001c54841c383a22c2a0decbdf000e29c20ddc53117b906e65238007161506ce538800315b1069e547800315c1069600a8a80827f005453f413b8c6a023a09cc01f027604fc09c41898c8e195c403413f834a062409d813f0ab21f645a6413f827e129409d81bd0d49069658f813b834a04ec00f8bb0827704ec0c48d110c8e327c3ce8c40834b069c00f81a4834f04ec0c4823b0ab2069a09dc13b094a04fa0d2c559173d04ee09d81bb0341030e29783bd0185068e0b085a702c504ee0c486350276310209fc1a3031200c409f8189034600c400f81a5019200c45ef41a583722e5a0d1c1bd0d4a06940de8189003e1f9420681dd036631dc12c81a2836708ec41f41a5837a1fa42618661037a06240d284c3003e19842aa8ba9036631c20d2c015034906f635381bb803e062406480f4834f20fc61f41a597ce29fc63781b7030218ec36641a386ca1a8436f85710c25068600f87e4832b007c07a41898042246a0bfcc710aaa31ba0bbc559183d05ce3df8b1280bf0ba402f406188e601820b3c4ef02ed016625a8058812b0a9c04a4031829200c20a7c4bb03fd02ae0a780ab1821053e2ae87e2827f1f2458440f781ee2fa208dcbf102362fca07bc559180103d62ae85591779038e2ae80ab8ab230ca047cc410aaa310a03ac49b0ce50126024855f009b012401886dc8093012401886b080932f8c018c07500920134018800702fd01d60248007001a1af40188075011e12ac0d4408f801e2a1a03ac135009201d4018800f000e023c00b8a60811f08cc36286430c8a338433286c3029e084a03ec56f0425012603a807d026a012425580e2809301d4024807d026a02ac35e804d0062005c04740e380ea013435e80ab0de1023e17e80010ab2183c66385290b4a0ff41db8b91042e023c07a808b07d5012602480e3006202ac35e804d0956006c65340e380ea01f409a40498062005c0268075015603dc0188049026a344432380e303120c1c30a80010c1e16941db8529079a085c2ac808f02e62eea071c1810b1a16fc5dd404984e6344432b81ad0092085c0a585bf16b1012668886670092084c0b380e281ef02ac03a86bd009a05945db8227171a1f640008cc51a0a13cc26181550d9612ba055c13f00eb03dc0558195034201d462041a18062065e0078a70832b013461d4189801e296a07bc031003630d2055c04d01ee2e940c180ab0062003c52f8007062e06945d340ab815600c20bfc00f151103de00b80308157006c00b8ba080cb204c631404d809a0414255804d020a16941db8529079a00c4032800f0d2603dc10b8257000215643be860f011e03d42f88017022e02ac5d8417381ea08cc2be85f082a31564547406581fe00c40828151001e01945b8800d02d60392032c031009a14a41e6806514e230d400f8c41173e08ec2854151801e30dc5be8a85030218fc00b8233175904f62af880281ef15645c240e58c0e30fa051c36103ae0a12045c431025603b203dc45d0795019600d8b72809b03fc01881350d7a01ec045800700ca013434981e71509019600780648117001c0078a77002e298c3f38607153501ee045807b026a03fc01880a302d6344432b804d01ca03dc3cd81b70bd229c207bc07d187903962ec80db8dee30fa051c4c71a22191c0078a850302233c642877b0f49022e35e8135187201f668886670cae012407186c302ce052c109407b80f6006c018407b809a181c03d8189032d01ee539813d1899019600d8a82809b003c018c07b026a0194018804d00fa003457380b90d3d01f6026803100162ab2026c04d0062001c006806501fe01ec09a80e503aa022c05180b900fa31fa051cb7d16fe29641b1852900220f340e18b54811700340058ac109562b7a026c0e50062001c032807b026a15640d0809d0d2602e4543403180ca03fc03d813501b6077c018855f166212ac57380a302d6069c599403181ca01ec09a806501b600c40268173002a1a0c071404d8ab22bb40518b488063039403d813500ca036c018804d15ce02e459e801f002a2be448b8a4a809b085c2eb855916820054523403181ca03fc03d813500ca036c0ef80f702e612fc2ac8587009a197c0a88181156e16140458031002a293a0b9c4ab167903de03280db01ee12fc2ac8587009a1b9c57640f7955e03dc57440b9820202e2084c221012d02e621b85290be2125405c848281cb157c03240db80ca012e0ea86970422) (ReplayFast.packedGroup 6 0x230c24a40fb844603ea020c4bb02ca010408240c1822630da020c3c50c5208a4060814f0082026a07ec55f0ab21f5407e8ccc822706243468cf902d103061e28d31041618a411481570ad6164406040e78512129c072c1291171027e0b0809f02c50386317815e81af343c2f58806817706fc31784a7024a22e205ccd0f0bd60bb42f6409f836205f468f400b80162fd204ec4ef10cd020e041802081130524010407580320082039c49700e900e60138cb0806b11f409b402180422f7c3c4802180260082019c3670111008601081bd004200e4019809d0d2602e40e6403383fa00860198b1f006a04540108073029a00840198073187e078461c4073807201cc01a8033186e13c406b4073806a00cc01c8c37016208aa01ac021006600d40398515013e023a039c14d187e05d461c4035806600e401a80bb00e629d462b81f70c0e1a7462a40bb806a00cc1858515013f16145388c3d0d3a027a01ac033004200e401a80bb03ee10d41da83cd01c20c141b38c3e81c31a2c670822e8177051461b4035861600cc01c802101ca30fc01080bb006a315a05dc2fd01c222d4492821701761a1c0c3838d0a9e30f2072c2fd01c229d453d8a7d116a022453c40e186ba1be431340bb98d600d46344033806600e434f86a9095602a457386ed166902a608a81ea80670084019814d006600e401080a903ea344431e80a90a5212ac1e686cf190a045410340a9886a01cc1da83cd028a1b3c4004073870208b2019c021007202a4019855f06c6035420380731a3100ce0108039015216142af836301aa101c68c8343082202ec1b184071a321114320803308ce0fc41c5841d077e07cc0cc81b7191902ee31c88b104e22382054c0210072157c12c830b015231fc058c4b708721be41168112815331fc36b88b508721be43d984f706ba0d0c11e8cc3036e07fc19085a080e711142ae864100662a7c51e8a3b08ce0c541c5857e807300e40de8039178a00e458f8039004202a412c86a100e602c453a8237150101ce688863d04b21a3c538807301761614270809e80e700d403940a9820a008401c8a71015202c612c868f016201cc0bf81150fb902ee10c8c3e8163344432b863d036e00d427081d9013d02a645a82fd124a039c24e407385fa0d9c46e8217015a01cc61e4035836e14fc0a980a90c9e00d42fb40a986ce076c054853e813f310c0728c3a807300e4058809f037102c60ac8038813f00e4003827303fa1a4c48a8d31079a104400e8a610386038201cc1350162008404f869f04e609642ee8ce10f3602ec35386d303be04c401c86cb1a8a047c0398b32823f05ac5a540bb84b21a845248a4f022a1b6452881b10b4623f41a188b114a500e618b8187119600e446484cc813f02c405d86a7086622d46988b3315ce291c0c3809e81771a7c058c021017604d40588d110cae1e6c0fc82590d42047c0c28237193a045465041858cae1e6c0c281150aba32ea08fcd110cae1e6c0fc811f06c6346420386d908220d0c0d88d31116206ec3038238823f321408a8c828163008405d81351a22195c3cd827303f20964350820d023e06bc1b1823711661b640e98ccb153e333c0d880b11196332208fc11f041b344432b879b0f9e0d8c20388b30db20d0c0d888b1191902ee05d820d000234143fb8433116a34c45e88b5f0f862992106c0bb0042090c68886570f3607e431e82590d1e083426284f5022a12bc36587c30a5a25745c0420d8cae1e6c2ae8c99041a3282121cd110cae1e6c0fc8a8d022a2a2a116c4c5045902ee05d855f179d02ee01083070c2a00742af8baf0176323a0e6c55d039907f62af81fc847b232c54342399922232c545423786c60b1a115cc430ab630e2010c22b004230d2118c5eb0a7d08be61f8c3d036e14fa115c021006d089e2f08409012d086e21c86f901da121c16f400b80162b8a0b7cd1102dd086608a8c3c842f2494180421380222ec2065c361000e032a108cc510aaa313a107c00f154d083621981130cfd081e641815516f90816110856883ff06dc28341fd800e2a1a0fdc5050bce168a0f9ca0b141a0dea0f0c1bd02e9070e11b8a8e83772e0c3798c98832b04ac21d413385020a7c099411f8abe208a08ec55d18f9046e18b83c281ef104420d40d7886a047205dc2370df9028e0518be50ff6028e08d80a301ee068c0dd81db17be02ec1da83cd01ae124408f82710d1616bc2cf857b032906ee0b58171038502ee2088437017609cc09a411b81ee0d840518bdf17ea2c2c13a811a814703dc0d18017001e00640f0816b173206f40dd82330fce028c2c4813481ef1f2c07b81a283c31afc3f440f781ee15542ae8be681ef051407b41a58f122f7a0d1c6b50dc901ce26085868007000c039826083430e5401d40dd89e202d406e833c8333001c29d820e832b13bc5f7418b83920aa40cc8512827f00c418540fd804e129418540d3804e0412053c817181102860048b70804f006c013409983c20ed204ac2070a2501760cc815e804f009c0c586a8804f062c01381a103160654013c18b0042009c60f8c410132328a013c02700ba062c01080a1014e009c14a8027070203f421a813f07be0f8406982a305be0ecc04a81a2814f011c050824903ca0a1c05380ad0a7a18344be89750af225ea053c1e50ab2029a0c5c02709ee)))) (q (q (ReplayFast.packedGroup 6 0xd0c3e0828308220b7c24b80ed091200a42c18358809b00a400d8101003e00d41508053013e17ec144803d021100a600d803f00ea040400f803505420a0404782710362126c16f84110c36164c21c87c105060d0c029809f074a16a40e7401f80360044014801f0ce2015200fc05f044200fc03a805f042a00a400d81e30362040414480c7013e080c09382a3003e0044080804d05f619ec0598680809b0d0c01f81a5012601d4250839300a2023c02687c102e614c4053863706590146049805080bf00a402ac0b3012d014621d81148053007c008803f00ea006c0f181b1020222e4076827105420a0420884390b2a109c218808f0f8200a4113806905f500a6110803f00ea22e41508281011e040407684390f8210441388289040202fa00dc0170202006c02880290102014c1c982210a0601ba014c101003603b400788b90266109c045843900a2017c17d401b820204ac00d849f0792030a00dc12b012600fc03a800f00a2015400d81b1020203a4036807301860bec0408053044215941a18355072600a41ce8503020601340d1803101ae1f02026c4f3009901ce074806d00a2128c02fc04300bd0136026853480bf00fc069867880a3003c01f81010bc2025c11383c9002e352449182f505e2073c25b8205050222e4075812b01b900fe0808073001e00fc24a80ed0252048c099820b037e18bc0a0821d017500fe105803f08fa22e42188073001e04040e2828105d2005c6a7403f807e1154077403f818a178c039805100fe017c01f809308760bec113821d094e039431740c580e6014403f805f007e003c04984570bfe1ea421d80fb04ca039a028c05f007e040402880530392115c1ac405f80e6003c08084a30102014c00b83930bca017c05dc0971a9618a201fc073020200fc21780bb069a1c2a05dc0bb007f01cc00c810101da00fc036c06d0df102ee21282fb0452089a02fc10100a201cc10e862f0252017c037407380e6000405d80f1003a02aa039c073017704040974073820201cc05d849f094617ec06282df08720d640e482a903e2117a062c101018e02ee039810101e2031405d85e3016e0bec22e84570d02015c07640c5818a087404b40f1820208a4314809704d63522039c101086203b424386f90b6601ca077c2290bc103ae0498495117211540ca40e981260c2a070c3c70d01024e1e2809281af306460e8c1b03f6304a034c06902e502de22f839f0bc5024e3408915016e34c41708477004e0faa034c0bf035a093c1cc8657012633e4053833080af02cc080845f018201a402b8d3f05d61e1a069c359013d030e09b800f0bc9027e08080530402178a01fc09f022a12d401f811e818300f422f403f82160bc4173862f0446057401f805081731564614403581e200d407540a7814e308c1b28c26814f0d9c1b18c2a813f03ec08a4095897608b2047c00100620692046c4bb0a0203a40704085828a305a032c03103950136026855f00ca00040da813f00c901e625684a91159013626280a7009a31940008bfd00621574668404d80020134184406580ca01e4262881680f313143d74065898a029a027c55d008300045ef8031011d00ee2598124800300ec0828145000100ee31a81050002051404740158b060b1431c4001802a1564020800117090056000804116e1000601d8001002a013c0028d11004e0bf425d818901f9013e013813c80770004013801509760c2c49484a5000a201403240018002023461b8001809e00ec0008079033a06c40078165008e14dc1198235042501e62ac84bb02ae04c201dc04f01de00ea027c04f006e000203bc4bb0109017625d8d2f09e616ac01181c912d6143c1e085230842160a027c10500ee000401d80790976003c04a81e9009e044c649404f812a01740278559193501762d5818b0b69013e0b284bb03ca056427c804701722cdc1b1809f009e089402e82eb068e264427d84ff132a347c2b184c9132502e625d8361017102562ac84bb02b22ce404f822500ba0bac0af8bd304e634542f580a080ef01dc000408589de16ac2da82a9039202542874077897601dc2ac80c3151e2ce464a8151002e2ec203bc55902ad000661a803b0002021425d87a500ed000661a8001020902e606b8690800302e400040778976030461f40018082079c000403b8c6a084401d80b9061500ee538804103ce12ec0618b1f002e2e7c09c8c40800330ec25d80c300022c7c03b8017173e00ec0cb40b9897605940078111163e02e4050c3630d1e1a840ad8490809f0d8c25d804e80f3034c03c404f809e0ef42a040798082028425d80790186053a0afc43709d505660cd821e82af00145474151800a193401d414f801e2c7a09cc23b02d9049627a858a80bb0a24317805c81df13cc09240a181422b6201cc55d0ab200e2069c559008204e403c804b0ab2003c59c407980f229c40a88079897603bc03c80d3186901e602081a715b234445b88351031230fc0478c410f4a01e461d40ef81a6010449c80ef0ab204c66888189193d03be02089390ab2145431a8c7b170a2b840688351192a06840774125897a34a2077cd110c8e32545d880ef002e2ce2068c7a5193d01ee200807a8083010404dc4bb01360f1411480d081370f141148915016e026a020c0410615047e17982f10446071437f41158202) (q (ReplayFast.packedGroup 6 0x8e00380010022009c609801b8006300a008c007000213bc2d684c51806001c00084ef0b5a13140bb4007834a00c403a891a8007007c00180a30022006c5368007183a05ac01e401b800601bc051401180220012001c0050022000400f80e3000229b460e801702e6011c1b3800315aa05143e0814d014207442f5801b0cd62f0a00bc0170009007e00e80058ab20012004c1930982009c3d2805f0aca16041d983b108560faa002c00900321abc00480370026001400f81450275007e12c80a1190d00162ac8a8f001200dc03a8019000a007c1898317005a00ac0178c950326020c27389230e35007e00f8009006e01d430281b1096a006459c855d02a60344651401f801201d425d8501170a0c6401c400d82c2091c086400b82f6136c3024009801201b40d98009003e003407f855d001600ec3f080451941002e004801f000206cc07f800b034a15740068233192e02b406f8c9c801b000421a81a501aa03fc11981ab0aba0ed41e6800d055e16fc14980af093a202c0c1838507f6018431883d10635003600680788017007c00481b30046002c27883530bbe03fc119855d015a14e459d40238012007c0d9800b0aba0f6c20f85b1016a08cc00081a501fe0b84011818100e218fc10a8941170d008e2ac80688017157400080ff0016069407f80c91a22191c2df84f109f208cc2e881810d9612bc0488023028d007e004814501c500260048029001206cc013801f004a01ac007855d006206ac54a4025806208cc01380071506003c013893700e5007e000801f0013009402181b30002002405180310aba01240078065009a2a92024c009036601240188001001a012c03c8bd4809300c4024804d169d010e01281b300121f0460e8a6d06c2003c35780470142018c17b85eb1786019c3dd80ab04e2045c21b80f2804b010c004805100ee00940e88171183901de0b58c1c80a300040d580a28087010c03d403d8f82051405540398452251200fc02717d500560008009003a246a004c0090976026c00f8d45002607bc0288009002a007c12c80a100321aba00fc0090002300c004800102ed005625d8001004e00546a2803c802b009c01c8c348013007c03a81a50012003400a80770062157403cc00b00362e1a004c1a500ea01dc03c80090c6901e6688863d00f200c42558c1b02aa2da203cc16f0aba3272028c05100f201ee3e080410aba2fb40188c8880f301d4028c043097601e200fc0510032007c02cc001183e000448c405180a2048400f84bb00b2351435780130136009c03e810f050e050c066802700f62dea03ec027175501ee01381190f1e02f4541405980a2007c01380011825014600f84bb0002014435780590f8201e66a281f680b312ec06780591a8a004c03c81ed029901e61b18273029a077446381d680b30d8c0008bc3173a036460f4051978a048400f84bb000201443e08d4500260a1c04d8a75019a1abc5d18c5d16ea02f408c850880a3007c25d80511a8a004c04d81e70d5e1e4c20c8c4280a3007c0008c02803f04d402c8021003e014403bc041180501460d280770097012c2ae8050809700c40ea804b01e901de139802102e61f041b1814d0aa62e74698811901ed007e0138059004204d403b801e806f009c01b40778042009c03b819f182501de1398021004e01ca035c0270aba01aa039cc130a722cba02cc075034a04d448d80410ab201645d8802380821b64119802280b300c40138007001a06a41e2805880df00c431a406d81fe00e2035c03100922d0a034c55d041d017e27383a109c5017611f8241051101661d9828d076100fe25a803f0c3e0e842734057804e00f201fc18f098200fa029c05d00ed01460478b3a809b1f64020404b92c20102024c04b008101163f38040808700043e0402380fa052c2df4015808a006c2a94009802a008c0a2808f0012300a011c023002a206c2af80150046021400440238002012200ac0b1002a12e403a401580ea008c054805100a60052011c4b903920aa44588265031a129c154818d03921814277804c801301640048817004614a41e0804280132b5402b800900b2008c31c82710b4206c40b388b1073a0cd202cc437102d00260048b6880af12ac40b405580b20c7c27140538972354c27780230b5608a41e382d9065604b200ac07509de0b642d58023015207040e4807b013a14040e384a7002a166c21385bb020e128c1e54051804622c4105807a809b16ac04681670b3616ec308404389de16ac2e486390b061204052835700f100fe30f84e2807b30a42ac8c04806b15640204029804e02e200fc0411809006e049830b0036178c00f8439016e115c21882fb00860d6200fc10101da007c00d80b70bc6117c2f08097044e117406082fb0256049c04382f51a7d007e08080ed0036007c340826700ad007e24a827d04f60404076801b016e178c22f845d04420a2410483c702ce0bec1ac84870df1006e00d82e7003e125413e8114803f007c21880e8803f040400f849f0942115422b868100a600f408085e5002e17ea00fc01f007e006c17382eb039e014413e84ef11720b44316401f807e006c17382eb039e04041ed83530b621094217805300d60e6401e80e105f5006e080801b003e00d415082810436007c080801b007e01d40d8803504e20a84140808f009a) (ReplayFast.packedGroup 3 0x1600080030bd6028461b40018002005c003802700ea12d40c98605003a058400280090421004e0c98013096a130402a4011804e08942b2805d00220ec2000c02700ae010400085590042047200bc017004e007c61a402180622fe200fc037002f036c01186af002e008425d801f06ce001c0138c3d18760ea4012819100b5008e00c8017802e0164051401781b6001c00b8c191836046c5368033001e008a00bc0070082005c2ae8031193a325c07c8b3a804b076c16a4023811205ca003c0070275004624d8676800f001c277801100460b64012817900a6026449c8433003a009c0028c35187e05ac61b40258026))) (q (ReplayFast.packedGroup 2 0x8c405040058276002400b80010146004c3578011028a0014005401380020034001801918050046000800d00350026000800300820004004801a801b000400180408013005c03a80090c0a005c03a8193096a001c01f801d0019002600b8075032612d42608007004e0234175860502c2017c00883490025) (q (ReplayFast.packedGroup 1 0x3409d8005029201d400081450f810006002800d0002000c003814900ea302c0db8c0d001205cc007800100060034002814900ea30340658a6a8013) (ReplayFast.packedGroup 0 0x20a0004027808f006a328a000c91b00ea000404a80148003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20600 : (runProg 6 (evenMask 217) (s20600,get4 s20600 0) p20600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h34 h50 h57 h67 h85 h89 h98 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s20600 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5002,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1241 96),Z5849,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2274 112),(R Z7566 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3385⟩,⟨⟨Z383,Z5136,Z383,Z383⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6838 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),(R (R Z7742 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩,⟨⟨Z702,Z5327,Z702,Z702⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7074,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2754,Z3876⟩,⟨⟨Z992,Z5543,Z992,Z992⟩,⟨Z2029,(R (R Z7252 u34 34) u98 98),Z2029,Z2029⟩,(R u122 Z3092 122),Z4915⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5030,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u122 Z1349 122),(R Z6228 u123 123),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2327,(R (R Z7596 u34 34) u98 98),Z2327,Z2327⟩,Z3445⟩,⟨⟨Z512,Z5179,Z512,Z512⟩,⟨(R u96 Z1547 96),(R Z6872 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2478 112),(R (R Z7765 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨Z749,Z5356,Z749,Z749⟩,⟨(R Z1867 u98 98),(R Z7119 u89 89),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R Z2813 u51 51) u53 53),Z4741⟩,⟨⟨Z1037,Z5575,Z1037,Z1037⟩,⟨(R u112 Z2073 112),(R Z7344 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3158,Z4935⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5056,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1403,(R Z6720 u89 89),Z1403,Z1403⟩,⟨Z2348,(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),Z2348,Z2348⟩,Z3500⟩,⟨⟨Z590,Z5204,Z590,Z590⟩,⟨(R u96 Z1600 96),(R (R Z6907 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2605 113),(R Z7817 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5377,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7143 u123 123),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2865,Z4788⟩,⟨⟨Z1134,Z5687,Z1134,Z1134⟩,⟨(R u122 Z2165 122),(R Z7409 u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R Z3262 u123 123),Z4952⟩⟩,⟨⟨⟨Z320,Z5085,Z320,Z320⟩,⟨(R u96 Z1445 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2389 112),(R Z7713 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3533⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5271,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1639 32),(R (R (R Z6999 u34 34) u98 98) u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2674,Z3826⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5405,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1989,(R Z7204 u89 89),Z1989,Z1989⟩,(R u122 Z2984 122),Z4864⟩,⟨⟨Z1192,Z5771,Z1192,Z1192⟩,⟨Z2226,(R Z7514 u89 89),Z2226,Z2226⟩,Z3323,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5007,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1247 96),Z5871,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2281 112),(R Z7581 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395⟩,⟨⟨Z405,Z5150,Z405,Z405⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6842 u34 34) u98 98),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2437 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3644⟩,⟨⟨Z706,Z5338,Z706,Z706⟩,⟨Z1797,(R Z7084 u89 89),Z1797,Z1797⟩,Z2769,Z3880⟩,⟨⟨Z1014,Z5547,Z1014,Z1014⟩,⟨(R u48 Z2039 48),Z7258,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3109,Z4923⟩⟩,⟨⟨⟨Z153,Z5034,Z153,Z153⟩,⟨(R u122 Z1353 122),(R (R Z6363 u34 34) u98 98),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2332,(R Z7603 u123 123),Z2332,Z2332⟩,Z3454⟩,⟨⟨Z531,Z5189,Z531,Z531⟩,⟨(R u96 Z1559 96),Z6885,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2506 113),(R Z7780 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨Z764,Z5360,Z764,Z764⟩,⟨Z1871,(R Z7124 u89 89),Z1871,Z1871⟩,Z2829,Z4749⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5610,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2084,(R Z7352 u89 89),Z2084,Z2084⟩,(R Z3184 u58 58),Z4940⟩⟩,⟨⟨⟨Z261,Z5065,Z261,Z261⟩,⟨(R (R Z1410 u89 89) u123 123),Z6740,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2359 48),(R Z7699 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3506⟩,⟨⟨Z607,Z5223,Z607,Z607⟩,⟨(R u96 Z1604 96),Z6925,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2646,Z7822,Z2646,Z2646⟩,Z3762⟩,⟨⟨Z883,Z5390,Z883,Z883⟩,⟨(R Z1950 u34 34),(R Z7161 u123 123),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2878,Z4795⟩,⟨⟨Z1140,Z5696,Z1140,Z1140⟩,⟨(R u122 Z2181 122),(R Z7437 u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u48 (R u32 Z3283 32) 48),Z4966⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5096,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1452 96),(R (R Z6796 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),(R Z7718 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨Z660,Z5275,Z660,Z660⟩,⟨(R u96 Z1644 96),Z7044,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2679,Z3831⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5414,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2001,(R (R Z7217 u34 34) u98 98),Z2001,Z2001⟩,(R u122 (R Z2994 u121 121) 122),Z4885⟩,⟨⟨(R Z1200 u85 85),Z5777,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2238 u123 123),(R Z7521 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3327,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5015,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u57 Z1267 57),Z6036,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2295,(R Z7587 u89 89),Z2295,Z2295⟩,Z3424⟩,⟨⟨Z497,Z5155,Z497,Z497⟩,⟨(R u32 Z1522 32),(R (R Z6847 u34 34) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2463 48),(R (R Z7754 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3654⟩,⟨⟨Z720,Z5344,Z720,Z720⟩,⟨(R Z1812 u97 97),(R Z7093 u123 123),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2783,Z3884⟩,⟨⟨Z1018,Z5562,Z1018,Z1018⟩,⟨(R u48 Z2050 48),(R Z7281 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3139,Z4927⟩⟩,⟨⟨⟨Z158,Z5040,Z158,Z158⟩,⟨Z1372,(R Z6502 u89 89),Z1372,Z1372⟩,⟨Z2337,(R Z7628 u123 123),Z2337,Z2337⟩,Z3463⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5195,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z6893,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2549 113),(R Z7796 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨Z772,Z5365,Z772,Z772⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7130 u34 34) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2834,Z4761⟩,⟨⟨Z1095,Z5665,Z1095,Z1095⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7360 u34 34) u98 98) u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3222,Z4944⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5072,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z6744,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2363 48),(R Z7704 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3519⟩,⟨⟨Z616,Z5248,Z616,Z616⟩,⟨(R u96 Z1608 96),(R Z6957 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2659,(R Z7832 u123 123),Z2659,Z2659⟩,Z3794⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5395,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1959,(R Z7172 u123 123),Z1959,Z1959⟩,Z2891,Z4822⟩,⟨⟨(R Z1145 u85 85),Z5711,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2198,(R (R Z7447 u34 34) u98 98),Z2198,Z2198⟩,(R u112 (R u96 Z3309 96) 112),Z4970⟩⟩,⟨⟨⟨Z353,Z5109,Z353,Z353⟩,⟨Z1466,(R (R (R Z6829 u34 34) u89 89) u98 98),Z1466,Z1466⟩,⟨(R u48 Z2409 48),(R Z7726 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3579⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5294,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z7055,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2713 113),Z3859⟩,⟨⟨Z967,Z5497,Z967,Z967⟩,⟨Z2014,(R (R (R Z7238 u34 34) u89 89) u98 98),Z2014,Z2014⟩,Z3006,Z4899⟩,⟨⟨(R u32 Z1210 32),Z5819,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2247 48),(R (R Z7527 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3335,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5019,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1328,Z6178,Z1328,Z1328⟩,⟨Z2315,(R (R Z7591 u34 34) u98 98),Z2315,Z2315⟩,Z3433⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5168,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),Z6863,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2473 112),(R (R Z7759 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663⟩,⟨⟨Z735,Z5349,Z735,Z735⟩,⟨Z1843,Z7099,Z1843,Z1843⟩,Z2796,Z4734⟩,⟨⟨Z1027,Z5566,Z1027,Z1027⟩,⟨(R u112 Z2065 112),(R (R Z7310 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3152 u121 121),Z4931⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5045,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1379,(R (R (R Z6564 u34 34) u98 98) u123 123),Z1379,Z1379⟩,⟨Z2341,(R (R (R Z7690 u34 34) u89 89) u98 98),Z2341,Z2341⟩,Z3489⟩,⟨⟨(R u67 Z556 67),Z5199,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1580 32),Z6902,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2555 113),Z7808,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5373,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1918 u97 97),(R (R (R Z7135 u34 34) u98 98) u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2838,Z4768⟩,⟨⟨(R u21 Z1105 21),Z5671,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2158 u34 34),(R Z7381 u123 123),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3251,Z4948⟩⟩,⟨⟨⟨Z300,Z5078,Z300,Z300⟩,⟨(R u32 Z1426 32),(R (R Z6754 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2377 112),(R Z7708 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3525⟩,⟨⟨Z634,Z5258,Z634,Z634⟩,⟨(R u32 Z1632 32),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2664,Z3820⟩,⟨⟨Z922,Z5401,Z922,Z922⟩,⟨(R Z1971 u98 98),Z7182,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u57 (R u49 Z2908 49) 57),Z4847⟩,⟨⟨(R u21 Z1162 21),Z5764,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2209,(R Z7472 u123 123),Z2209,Z2209⟩,Z3319,Z4974⟩⟩,⟨⟨⟨Z377,Z5130,Z377,Z377⟩,⟨Z1489,(R Z6833 u89 89),Z1489,Z1489⟩,⟨(R u112 Z2429 112),(R (R Z7733 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614⟩,⟨⟨Z692,Z5308,Z692,Z692⟩,⟨(R u96 Z1654 96),Z7061,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2734,Z3868⟩,⟨⟨(R u67 Z979 67),Z5525,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2025,(R (R Z7246 u89 89) u123 123),Z2025,Z2025⟩,Z3018,Z4909⟩,⟨⟨(R u96 Z1229 96),Z5839,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),(R Z7537 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3351,Z4998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5003,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1242 96),Z5852,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7578 u34 34) u89 89) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3388⟩,⟨⟨Z401,Z5137,Z401,Z401⟩,⟨(R Z1515 u89 89),(R (R Z6839 u34 34) u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2434 112),(R (R Z7743 u34 34) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z703,Z5328,Z703,Z703⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7078,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2756 u50 50) u53 53),Z3877⟩,⟨⟨Z993,Z5544,Z993,Z993⟩,⟨Z2030,(R (R Z7253 u34 34) u98 98),Z2030,Z2030⟩,(R Z3103 u123 123),Z4917⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5031,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1350,Z6267,Z1350,Z1350⟩,⟨Z2329,Z7597,Z2329,Z2329⟩,Z3446⟩,⟨⟨Z518,Z5181,Z518,Z518⟩,⟨(R u96 Z1548 96),(R Z6879 u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7768 u34 34) u98 98) u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3671⟩,⟨⟨Z761,Z5357,Z761,Z761⟩,⟨(R Z1868 u98 98),(R Z7120 u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2818,Z4743⟩,⟨⟨Z1040,Z5576,Z1040,Z1040⟩,⟨(R u112 Z2074 112),(R Z7345 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3179 u58 58),Z4936⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5057,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1407 u89 89),(R (R Z6721 u34 34) u98 98),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2349 48),(R (R (R Z7696 u34 34) u89 89) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3501⟩,⟨⟨Z591,Z5205,Z591,Z591⟩,⟨(R u96 Z1601 96),(R Z6915 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2613 113),Z7818,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5378,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,Z7144,Z1924,Z1924⟩,Z2866,Z4789⟩,⟨⟨Z1137,Z5689,Z1137,Z1137⟩,⟨(R u122 Z2168 122),(R (R Z7413 u34 34) u98 98),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3264,Z4956⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5086,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z6772,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2390 112),(R Z7714 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3555⟩,⟨⟨Z647,Z5272,Z647,Z647⟩,⟨(R u32 Z1640 32),(R (R Z7000 u34 34) u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2676,Z3827⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5406,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1990,(R (R Z7205 u34 34) u98 98),Z1990,Z1990⟩,(R u122 Z2985 122),Z4866⟩,⟨⟨(R Z1195 u85 85),Z5772,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2228,(R Z7515 u89 89),Z2228,Z2228⟩,Z3324,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1255,Z6001,Z1255,Z1255⟩,⟨(R u112 Z2285 112),(R Z7583 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3397⟩,⟨⟨Z459,Z5151,Z459,Z459⟩,⟨Z1519,(R (R Z6843 u34 34) u98 98),Z1519,Z1519⟩,⟨(R u48 Z2456 48),(R (R Z7748 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3645⟩,⟨⟨Z714,Z5339,Z714,Z714⟩,⟨(R u67 Z1798 67),(R (R Z7085 u34 34) u98 98),(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2777,Z3881⟩,⟨⟨Z1015,Z5548,Z1015,Z1015⟩,⟨(R u48 Z2041 48),(R Z7263 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3115,Z4924⟩⟩,⟨⟨⟨Z154,Z5035,Z154,Z154⟩,⟨(R Z1354 u89 89),(R (R Z6364 u34 34) u98 98),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2333,Z7608,Z2333,Z2333⟩,Z3455⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5192,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z6887,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2507 113),(R Z7785 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨Z765,Z5361,Z765,Z765⟩,⟨Z1873,(R (R Z7126 u89 89) u123 123),Z1873,Z1873⟩,Z2830,Z4752⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5611,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z2095 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u122 Z3189 122),Z4941⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5066,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1411 u123 123),Z6741,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2360 48),(R Z7700 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3510⟩,⟨⟨Z612,Z5225,Z612,Z612⟩,⟨(R u96 Z1605 96),(R (R Z6936 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2647,Z7826,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z894,Z5391,Z894,Z894⟩,⟨Z1953,Z7163,Z1953,Z1953⟩,Z2879,Z4797⟩,⟨⟨Z1141,Z5703,Z1141,Z1141⟩,⟨(R Z2184 u98 98),(R (R Z7442 u89 89) u123 123),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u48 (R u32 Z3284 32) 48),Z4967⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5105,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1456 96),(R Z6807 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2406 48),(R Z7719 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3566⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5285,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z7049,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2680,Z3832⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5416,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2002,Z7223,Z2002,Z2002⟩,(R u122 (R Z2996 u121 121) 122),Z4887⟩,⟨⟨Z1201,Z5784,Z1201,Z1201⟩,⟨(R Z2240 u123 123),(R (R Z7522 u34 34) u98 98),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3328,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5016,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6058 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2304,(R (R Z7588 u34 34) u98 98),Z2304,Z2304⟩,Z3425⟩,⟨⟨Z498,Z5156,Z498,Z498⟩,⟨(R u32 Z1530 32),(R Z6854 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2469 48),(R (R Z7755 u34 34) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3658⟩,⟨⟨Z721,Z5345,Z721,Z721⟩,⟨Z1818,(R Z7096 u89 89),Z1818,Z1818⟩,Z2785,Z3885⟩,⟨⟨Z1019,Z5563,Z1019,Z1019⟩,⟨(R u112 Z2058 112),(R Z7296 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3141,Z4928⟩⟩,⟨⟨⟨Z159,Z5042,Z159,Z159⟩,⟨Z1374,(R Z6504 u89 89),Z1374,Z1374⟩,⟨Z2338,(R Z7632 u123 123),Z2338,Z2338⟩,Z3465⟩,⟨⟨(R u67 Z543 67),Z5196,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1577 32),Z6896,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7801 u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3712⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨Z1899,(R (R Z7131 u34 34) u98 98),Z1899,Z1899⟩,Z2835,Z4762⟩,⟨⟨(R u21 Z1100 21),Z5666,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7368 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3234,Z4945⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5074,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1418 32),Z6747,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2364 48),(R Z7705 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3521⟩,⟨⟨Z617,Z5250,Z617,Z617⟩,⟨Z1624,(R Z6960 u89 89),Z1624,Z1624⟩,⟨Z2661,(R Z7851 u123 123),Z2661,Z2661⟩,Z3800⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5396,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1960,(R Z7177 u89 89),Z1960,Z1960⟩,Z2892,Z4824⟩,⟨⟨Z1148,Z5712,Z1148,Z1148⟩,⟨Z2202,(R (R (R Z7451 u34 34) u98 98) u123 123),Z2202,Z2202⟩,(R u112 (R u96 Z3310 96) 112),Z4971⟩⟩,⟨⟨⟨Z354,Z5111,Z354,Z354⟩,⟨(R u21 Z1483 21),(R Z6830 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2410 48),(R (R Z7728 u89 89) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3589⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5296,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z7057 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2718 113),Z3860⟩,⟨⟨(R u67 Z968 67),Z5511,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z2015,(R Z7239 u89 89),Z2015,Z2015⟩,Z3009,Z4904⟩,⟨⟨(R u32 Z1218 32),Z5826,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z7529 u34 34) u98 98) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3337,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5020,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1333 u58 58),Z6180,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2316,(R (R Z7592 u34 34) u98 98),Z2316,Z2316⟩,Z3434⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5172,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z6865,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7761 u34 34) u98 98) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665⟩,⟨⟨Z741,Z5351,Z741,Z741⟩,⟨(R Z1844 u34 34),Z7103,(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2797,Z4735⟩,⟨⟨Z1029,Z5568,Z1029,Z1029⟩,⟨(R u112 Z2067 112),(R Z7318 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3153 u121 121),Z4932⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5046,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1380,Z6649,Z1380,Z1380⟩,⟨Z2342,(R (R (R Z7691 u34 34) u89 89) u98 98),Z2342,Z2342⟩,Z3491⟩,⟨⟨(R Z561 u73 73),Z5200,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1581 32),Z6903,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7811,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5374,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7136 u34 34) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2839,Z4774⟩,⟨⟨Z1114,Z5680,Z1114,Z1114⟩,⟨(R Z2159 u58 58),(R Z7386 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3252,Z4949⟩⟩,⟨⟨⟨Z308,Z5080,Z308,Z308⟩,⟨(R u32 Z1430 32),Z6758,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2378 112),(R (R Z7710 u89 89) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5268,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1635 32),(R Z6985 u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2670,Z3821⟩,⟨⟨Z927,Z5402,Z927,Z927⟩,⟨(R Z1972 u98 98),(R Z7186 u123 123),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u57 (R u49 Z2910 49) 57),Z4860⟩,⟨⟨(R u21 Z1164 21),Z5766,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2212,(R Z7488 u123 123),Z2212,Z2212⟩,Z3320,Z4975⟩⟩,⟨⟨⟨Z378,Z5131,Z378,Z378⟩,⟨Z1502,(R Z6834 u89 89),Z1502,Z1502⟩,⟨(R u112 Z2430 112),(R (R (R Z7739 u34 34) u98 98) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615⟩,⟨⟨Z693,Z5309,Z693,Z693⟩,⟨(R u96 Z1658 96),Z7064,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2748,Z3873⟩,⟨⟨(R Z984 u81 81),Z5536,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2026,(R (R Z7248 u34 34) u98 98),Z2026,Z2026⟩,(R Z3073 u58 58),Z4911⟩,⟨⟨(R u96 Z1232 96),Z5841,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2260 48),(R Z7544 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3352,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5004,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1244 96),Z5858,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2279 112),(R Z7579 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3390⟩,⟨⟨Z403,Z5138,Z403,Z403⟩,⟨(R Z1516 u85 85),(R (R Z6840 u34 34) u98 98),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2435 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩,⟨⟨Z704,Z5330,Z704,Z704⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7080 u123 123),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2757 u50 50) u53 53),Z3878⟩,⟨⟨Z999,Z5545,Z999,Z999⟩,⟨(R u48 Z2035 48),(R (R (R Z7255 u34 34) u98 98) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3105,Z4921⟩⟩,⟨⟨⟨Z141,Z5032,Z141,Z141⟩,⟨(R u122 Z1351 122),(R Z6344 u123 123),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2330,Z7598,Z2330,Z2330⟩,Z3451⟩,⟨⟨Z519,Z5182,Z519,Z519⟩,⟨(R u96 Z1556 96),Z6880,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2482 112),(R Z7774 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨Z762,Z5358,Z762,Z762⟩,⟨Z1869,(R Z7121 u89 89),Z1869,Z1869⟩,Z2819,Z4744⟩,⟨⟨Z1041,Z5582,Z1041,Z1041⟩,⟨(R u112 Z2076 112),(R Z7347 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3181 u58 58),Z4938⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5061,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z6737 u89 89),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2350 48),(R Z7697 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3503⟩,⟨⟨Z594,Z5206,Z594,Z594⟩,⟨(R u96 Z1602 96),(R Z6921 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2614 113),Z7819,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5379,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1934,(R Z7150 u123 123),Z1934,Z1934⟩,Z2867,Z4791⟩,⟨⟨Z1138,Z5691,Z1138,Z1138⟩,⟨(R u122 Z2172 122),(R (R (R Z7434 u34 34) u89 89) u98 98),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u48 (R u32 Z3274 32) 48),Z4958⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5087,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R (R Z6783 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2401,(R (R Z7716 u89 89) u123 123),Z2401,Z2401⟩,Z3559⟩,⟨⟨Z648,Z5273,Z648,Z648⟩,⟨(R u32 Z1642 32),Z7037,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2677,Z3829⟩,⟨⟨Z936,Z5407,Z936,Z936⟩,⟨Z1993,(R Z7213 u123 123),Z1993,Z1993⟩,(R u122 Z2988 122),Z4876⟩,⟨⟨(R Z1197 u85 85),Z5775,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2230,(R Z7518 u89 89),Z2230,Z2230⟩,Z3325,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5013,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1258 57),Z6003,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2286 112),(R Z7584 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3399⟩,⟨⟨Z472,Z5153,Z472,Z472⟩,⟨(R u32 Z1520 32),(R (R Z6844 u34 34) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2457 48),(R (R Z7749 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3649⟩,⟨⟨Z715,Z5340,Z715,Z715⟩,⟨Z1808,Z7090,Z1808,Z1808⟩,Z2781,Z3882⟩,⟨⟨Z1016,Z5549,Z1016,Z1016⟩,⟨(R u48 Z2047 48),Z7272,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3117 57),Z4925⟩⟩,⟨⟨⟨Z156,Z5036,Z156,Z156⟩,⟨Z1360,(R (R (R Z6494 u34 34) u89 89) u98 98),Z1360,Z1360⟩,⟨Z2335,(R Z7610 u123 123),Z2335,Z2335⟩,Z3456⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5193,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1572,(R (R Z6891 u34 34) u98 98),Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R Z7789 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩,⟨⟨Z766,Z5362,Z766,Z766⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7127 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2832,Z4758⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5612,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2110,(R (R Z7354 u34 34) u98 98),Z2110,Z2110⟩,(R u122 Z3191 122),Z4942⟩⟩,⟨⟨⟨Z289,Z5067,Z289,Z289⟩,⟨(R (R Z1412 u89 89) u123 123),Z6742,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2361 48),(R Z7701 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515⟩,⟨⟨Z613,Z5228,Z613,Z613⟩,⟨(R u96 Z1606 96),(R Z6948 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7828 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3764⟩,⟨⟨Z895,Z5393,Z895,Z895⟩,⟨Z1954,(R Z7168 u123 123),Z1954,Z1954⟩,Z2888,Z4816⟩,⟨⟨(R Z1142 u85 85),Z5704,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2189,(R Z7443 u89 89),Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112),Z4968⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5107,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1457 96),(R (R Z6808 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2407 48),(R Z7723 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3572⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5291,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R Z7051 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5417,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2004,(R Z7225 u123 123),Z2004,Z2004⟩,(R u122 (R Z2997 u121 121) 122),Z4888⟩,⟨⟨(R u32 Z1203 32),Z5787,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2242,(R (R Z7523 u34 34) u98 98),Z2242,Z2242⟩,Z3331,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5017,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1307,(R Z6060 u89 89),Z1307,Z1307⟩,⟨Z2310,(R (R Z7589 u34 34) u98 98),Z2310,Z2310⟩,Z3427⟩,⟨⟨Z504,Z5165,Z504,Z504⟩,⟨(R u32 Z1531 32),Z6855,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7757 u34 34) u98 98) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3660⟩,⟨⟨Z723,Z5346,Z723,Z723⟩,⟨Z1827,(R (R Z7097 u34 34) u98 98),Z1827,Z1827⟩,Z2787,Z3886⟩,⟨⟨Z1022,Z5564,Z1022,Z1022⟩,⟨(R u112 Z2061 112),Z7300,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3147,Z4929⟩⟩,⟨⟨⟨Z160,Z5043,Z160,Z160⟩,⟨Z1375,(R (R Z6539 u34 34) u98 98),Z1375,Z1375⟩,⟨Z2339,(R (R (R Z7688 u34 34) u89 89) u98 98),Z2339,Z2339⟩,Z3467⟩,⟨⟨Z545,Z5197,Z545,Z545⟩,⟨(R u32 Z1578 32),Z6897,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2552 113),Z7802,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713⟩,⟨⟨Z774,Z5367,Z774,Z774⟩,⟨Z1900,(R (R Z7132 u34 34) u98 98),Z1900,Z1900⟩,Z2836,Z4764⟩,⟨⟨(R u21 Z1101 21),Z5667,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7370,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3235,Z4946⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5075,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z6748,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z7706 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3522⟩,⟨⟨Z618,Z5251,Z618,Z618⟩,⟨(R u32 Z1627 32),(R (R Z6961 u34 34) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2662,Z3810⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5397,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1966,(R (R Z7178 u34 34) u98 98),Z1966,Z1966⟩,(R u57 (R u49 Z2904 49) 57),Z4839⟩,⟨⟨(R u21 Z1160 21),Z5714,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2204,(R (R Z7452 u34 34) u98 98),Z2204,Z2204⟩,Z3317,Z4972⟩⟩,⟨⟨⟨Z359,Z5113,Z359,Z359⟩,⟨(R u21 Z1484 21),(R Z6831 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2411 48),(R Z7729 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3594⟩,⟨⟨Z671,Z5301,Z671,Z671⟩,⟨(R u96 Z1652 96),Z7059,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨(R u67 Z970 67),Z5521,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z2016,(R Z7240 u89 89),Z2016,Z2016⟩,(R u57 Z3012 57),Z4905⟩,⟨⟨(R u32 Z1219 32),Z5827,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),(R (R Z7530 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3339,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5021,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1347,(R (R Z6194 u34 34) u98 98),Z1347,Z1347⟩,⟨Z2318,(R (R Z7593 u34 34) u98 98),Z2318,Z2318⟩,Z3439⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5174,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),(R Z6867 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2475 112),(R (R Z7762 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3666⟩,⟨⟨Z742,Z5353,Z742,Z742⟩,⟨Z1852,(R Z7105 u123 123),Z1852,Z1852⟩,Z2807,Z4737⟩,⟨⟨Z1031,Z5570,Z1031,Z1031⟩,⟨(R u112 Z2070 112),(R (R Z7322 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3156 u121 121),Z4933⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5052,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1385,Z6651,Z1385,Z1385⟩,⟨Z2343,(R (R (R Z7692 u34 34) u89 89) u98 98),Z2343,Z2343⟩,Z3495⟩,⟨⟨Z567,Z5201,Z567,Z567⟩,⟨(R u32 Z1582 32),Z6904,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2602 113),(R Z7813 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5375,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7138,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2841,Z4777⟩,⟨⟨Z1121,Z5685,Z1121,Z1121⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z7397 u123 123),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3253,Z4950⟩⟩,⟨⟨⟨Z309,Z5081,Z309,Z309⟩,⟨(R u96 Z1440 96),Z6764,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2385 112),(R Z7711 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3530⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5269,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z6990 u89 89) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2671,Z3823⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5403,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1977,Z7188,Z1977,Z1977⟩,(R u57 (R u49 Z2911 49) 57),Z4861⟩,⟨⟨Z1167,Z5768,Z1167,Z1167⟩,⟨Z2214,(R (R Z7491 u34 34) u98 98),Z2214,Z2214⟩,Z3321,Z4976⟩⟩,⟨⟨⟨Z379,Z5132,Z379,Z379⟩,⟨Z1508,(R Z6835 u89 89),Z1508,Z1508⟩,⟨(R u112 Z2431 112),(R (R Z7740 u34 34) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616⟩,⟨⟨Z694,Z5317,Z694,Z694⟩,⟨Z1765,(R Z7066 u123 123),Z1765,Z1765⟩,Z2749,Z3874⟩,⟨⟨Z989,Z5541,Z989,Z989⟩,⟨Z2027,(R (R Z7249 u34 34) u98 98),Z2027,Z2027⟩,(R Z3075 u58 58),Z4913⟩,⟨⟨(R u96 Z1236 96),Z5842,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2269 112),(R Z7550 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3372,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1245 96),Z5862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2280 112),(R Z7580 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3394⟩,⟨⟨Z404,Z5149,Z404,Z404⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6841 u34 34) u98 98),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2436 112),(R (R (R Z7746 u34 34) u98 98) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3642⟩,⟨⟨Z705,Z5333,Z705,Z705⟩,⟨Z1796,Z7081,Z1796,Z1796⟩,(R (R Z2759 u50 50) u53 53),Z3879⟩,⟨⟨Z1005,Z5546,Z1005,Z1005⟩,⟨(R u48 Z2038 48),(R (R Z7256 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3108,Z4922⟩⟩,⟨⟨⟨Z152,Z5033,Z152,Z152⟩,⟨(R u122 Z1352 122),(R (R Z6362 u34 34) u98 98),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2331,Z7601,Z2331,Z2331⟩,Z3452⟩,⟨⟨Z522,Z5188,Z522,Z522⟩,⟨(R u96 Z1557 96),(R Z6883 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2487 112),Z7776,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3675⟩,⟨⟨Z763,Z5359,Z763,Z763⟩,⟨(R Z1870 u98 98),(R Z7123 u89 89),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2820,Z4745⟩,⟨⟨(R u21 Z1044 21),Z5588,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2083,(R (R Z7351 u89 89) u123 123),Z2083,Z2083⟩,Z3182,Z4939⟩⟩,⟨⟨⟨Z247,Z5063,Z247,Z247⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z6738 u34 34) u98 98),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2352 48),(R Z7698 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3505⟩,⟨⟨Z595,Z5212,Z595,Z595⟩,⟨(R u96 Z1603 96),(R (R Z6922 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2628,(R Z7821 u123 123),Z2628,Z2628⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5380,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1946 u34 34),(R Z7156 u123 123),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2870,Z4793⟩,⟨⟨Z1139,Z5692,Z1139,Z1139⟩,⟨(R u122 Z2178 122),(R Z7435 u89 89),(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u48 (R u32 Z3280 32) 48),Z4960⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5092,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z6792,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2402 48),(R Z7717 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3560⟩,⟨⟨Z654,Z5274,Z654,Z654⟩,⟨(R u96 Z1643 96),(R (R Z7043 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2678,Z3830⟩,⟨⟨Z941,Z5413,Z941,Z941⟩,⟨Z1996,(R Z7216 u89 89),Z1996,Z1996⟩,(R u122 (R Z2993 u121 121) 122),Z4881⟩,⟨⟨(R Z1198 u85 85),Z5776,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2236 u123 123),(R (R Z7520 u89 89) u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3326,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5014,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u57 Z1261 57),Z6034,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2287 112),(R (R Z7586 u89 89) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3412⟩,⟨⟨(R Z484 u9 9),Z5154,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1521 32),(R (R (R Z6846 u34 34) u98 98) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2460 48),(R (R (R Z7752 u34 34) u98 98) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3651⟩,⟨⟨Z719,Z5342,Z719,Z719⟩,⟨(R u67 Z1809 67),Z7091,(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2782,Z3883⟩,⟨⟨Z1017,Z5559,Z1017,Z1017⟩,⟨(R u48 Z2048 48),(R Z7276 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3121,Z4926⟩⟩,⟨⟨⟨Z157,Z5038,Z157,Z157⟩,⟨Z1363,(R (R (R Z6496 u34 34) u89 89) u98 98),Z1363,Z1363⟩,⟨Z2336,(R Z7616 u123 123),Z2336,Z2336⟩,Z3460⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5194,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z6892,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7792 u123 123),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3708⟩,⟨⟨Z771,Z5363,Z771,Z771⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7128 u34 34) u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2833,Z4760⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5653,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7355 u34 34) u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3211,Z4943⟩⟩,⟨⟨⟨Z293,Z5069,Z293,Z293⟩,⟨Z1413,Z6743,Z1413,Z1413⟩,⟨(R u48 Z2362 48),(R (R Z7703 u89 89) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3517⟩,⟨⟨Z614,Z5237,Z614,Z614⟩,⟨(R u96 Z1607 96),(R (R Z6949 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7829,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z900,Z5394,Z900,Z900⟩,⟨Z1958,Z7169,Z1958,Z1958⟩,Z2890,Z4819⟩,⟨⟨(R Z1143 u85 85),Z5710,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2193,(R (R Z7446 u34 34) u98 98),Z2193,Z2193⟩,(R u112 (R u96 Z3306 96) 112),Z4969⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5108,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),(R Z6816 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2408 48),(R (R Z7725 u89 89) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3575⟩,⟨⟨(R Z668 u69 69),Z5292,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1647 96),Z7053,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2712 113),Z3858⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5488,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2007,Z7226,Z2007,Z2007⟩,Z3005,Z4892⟩,⟨⟨(R u32 Z1206 32),Z5817,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2243 48),(R (R Z7526 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5018,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1315,(R Z6096 u123 123),Z1315,Z1315⟩,⟨Z2313,(R (R Z7590 u34 34) u98 98),Z2313,Z2313⟩,Z3430⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5166,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6861 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2472 112),(R (R Z7758 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3661⟩,⟨⟨Z724,Z5347,Z724,Z724⟩,⟨Z1828,Z7098,Z1828,Z1828⟩,Z2795,Z4733⟩,⟨⟨Z1024,Z5565,Z1024,Z1024⟩,⟨(R u112 Z2064 112),(R Z7309 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3151,Z4930⟩⟩,⟨⟨⟨Z161,Z5044,Z161,Z161⟩,⟨Z1376,(R (R (R Z6562 u34 34) u98 98) u123 123),Z1376,Z1376⟩,⟨Z2340,(R (R (R Z7689 u34 34) u89 89) u98 98),Z2340,Z2340⟩,Z3488⟩,⟨⟨(R u67 Z547 67),Z5198,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1579 32),(R Z6899 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7804,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3715⟩,⟨⟨Z775,Z5368,Z775,Z775⟩,⟨Z1911,(R (R Z7133 u34 34) u98 98),Z1911,Z1911⟩,Z2837,Z4766⟩,⟨⟨(R u21 Z1102 21),Z5669,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2136,Z7377,Z2136,Z2136⟩,Z3236,Z4947⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5076,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),(R Z6753 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2376 112),(R Z7707 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩,⟨⟨Z628,Z5256,Z628,Z628⟩,⟨(R u32 Z1630 32),(R Z6969 u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2663,Z3817⟩,⟨⟨Z920,Z5399,Z920,Z920⟩,⟨Z1970,Z7181,Z1970,Z1970⟩,(R u57 (R u49 Z2907 49) 57),Z4842⟩,⟨⟨(R u21 Z1161 21),Z5761,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2208,Z7460,Z2208,Z2208⟩,Z3318,Z4973⟩⟩,⟨⟨⟨Z360,Z5128,Z360,Z360⟩,⟨(R u21 Z1486 21),(R Z6832 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2428 112),(R (R Z7732 u89 89) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613⟩,⟨⟨Z676,Z5302,Z676,Z676⟩,⟨(R u96 Z1653 96),Z7060,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2724 113),Z3866⟩,⟨⟨(R u67 Z972 67),Z5522,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z2018,(R Z7241 u89 89),Z2018,Z2018⟩,(R u57 Z3015 57),Z4907⟩,⟨⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),Z7532,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3341,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5029,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u122 Z1348 122),(R (R Z6196 u34 34) u98 98),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2326,(R (R (R Z7595 u34 34) u98 98) u123 123),Z2326,Z2326⟩,Z3443⟩,⟨⟨(R Z511 u66 66),Z5177,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1546 96),Z6868,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7764 u34 34) u98 98) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨Z748,Z5355,Z748,Z748⟩,⟨(R Z1866 u98 98),(R (R (R Z7118 u34 34) u89 89) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z2810 u51 51) u53 53),Z4739⟩,⟨⟨Z1036,Z5571,Z1036,Z1036⟩,⟨(R u112 Z2071 112),(R (R (R Z7343 u34 34) u89 89) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3157 u121 121),Z4934⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5055,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1394,Z6715,Z1394,Z1394⟩,⟨Z2345,(R (R (R Z7693 u34 34) u89 89) u98 98),Z2345,Z2345⟩,Z3498⟩,⟨⟨Z588,Z5202,Z588,Z588⟩,⟨(R u96 Z1599 96),(R Z6906 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2604 113),Z7814,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5376,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7141,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2864,Z4785⟩,⟨⟨Z1133,Z5686,Z1133,Z1133⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7401 u34 34) u98 98),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R Z3260 u123 123),Z4951⟩⟩,⟨⟨⟨Z310,Z5082,Z310,Z310⟩,⟨(R u96 Z1444 96),(R Z6768 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2387 112),(R Z7712 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3531⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5270,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),(R (R Z6994 u34 34) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2673,Z3825⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5404,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1984,(R (R Z7192 u34 34) u98 98),Z1984,Z1984⟩,(R u57 (R u49 Z2913 49) 57),Z4862⟩,⟨⟨Z1181,Z5770,Z1181,Z1181⟩,⟨Z2217,(R (R (R Z7512 u34 34) u89 89) u98 98),Z2217,Z2217⟩,Z3322,Z4977⟩⟩,⟨⟨⟨Z382,Z5134,Z382,Z382⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6837 u89 89) u123 123),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨Z697,Z5319,Z697,Z697⟩,⟨Z1770,Z7073,Z1770,Z1770⟩,Z2750,Z3875⟩,⟨⟨Z991,Z5542,Z991,Z991⟩,⟨Z2028,(R (R Z7250 u34 34) u98 98),Z2028,Z2028⟩,Z3077,Z4914⟩,⟨⟨(R u96 Z1238 96),Z5848,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2273 112),(R Z7562 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3384,Z5001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20600 ok20600)
