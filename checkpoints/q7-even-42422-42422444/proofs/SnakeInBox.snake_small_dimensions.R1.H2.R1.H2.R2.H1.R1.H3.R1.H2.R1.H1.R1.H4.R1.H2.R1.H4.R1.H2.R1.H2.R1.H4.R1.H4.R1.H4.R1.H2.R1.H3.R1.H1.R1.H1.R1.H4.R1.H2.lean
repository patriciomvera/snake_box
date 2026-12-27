import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s23053 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379517363785671557136) (lf 90117) (lf 90117)) (node (lf 11879702673) (lf 7527091329569755938856) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 16375881754) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104127525053) (lf 1071947978161569818) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9961593105863934074890) (lf 7822230218754297856024) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 94905178124558541550665754) (lf 8855337969871575646252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 738672811387830280) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 15839051814) (lf 3522841) (lf 3522841))) (node (node (lf 84628054144109948558278664) (lf 7379472334386467536924) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1515697) (lf 8043744285419708792884) (lf 1515697) (lf 1515697)) (node (lf 1982694) (lf 9224119711366920847372) (lf 1982694) (lf 1982694)) (lf 3260747)) (node (node (lf 12080971941) (lf 7527046288075924013086) (lf 12080971941) (lf 12080971941)) (node (lf 114912858300559) (lf 137449759055994) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 747678905359712276) (lf 2023543) (lf 2023543)) (lf 3539325))) (node (node (node (lf 1368215) (lf 6715317487938654404632) (lf 1368215) (lf 1368215)) (node (lf 134702591025317) (lf 7896125290236420390952) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 891803996489564198) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099733975230) (lf 135256305745946) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 82209907429036952849072136) (lf 7527172385566955733016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 8855419034664868462636) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1125990075923906568) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 130857722298418) (lf 3522847) (lf 3522847))) (node (node (lf 32437673615371) (lf 9371756723147742019612) (lf 32437673615371) (lf 32437673615371)) (node (lf 179225630408775) (lf 8043699250522946633782) (lf 179225630408775) (lf 179225630408775)) (node (lf 1957999) (lf 675618012786769934) (lf 1957999) (lf 1957999)) (lf 3391829)) (node (node (lf 97318121824421) (lf 7527109338470707314718) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448841) (lf 725160913262510092) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421687) (lf 10066542614) (lf 140204310421687) (lf 140204310421687)) (lf 7600743184681767469072))) (node (node (node (lf 110512261243017) (lf 7822131139562495524888) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 7379481350381815316524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1933473) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 137449960325170) (lf 3285391) (lf 3285391))) (node (node (lf 5570256915) (lf 9298113859841822457880) (lf 5570256915) (lf 5570256915)) (node (lf 4228309023) (lf 8855337970971087274030) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 639588116256112652) (lf 14967070879) (lf 14967070879)) (node (lf 3195187) (lf 135253487173706) (lf 3195187) (lf 3195187))) (node (node (lf 85837127663781805736230924) (lf 9371783744745506291740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486237360290619402) (lf 9298140900131284402234) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1144046262788341966) (lf 1107975677817045006) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3514795)) (node (node (lf 1351112876781576204) (lf 7896161313535881281566) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8855378520966094717072) (lf 909815644944941070) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410315055288) (lf 10066739222) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7526983229984559317008))) (node (node (node (lf 95118293082253) (lf 9371702677753190219800) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 7379517379178834346028) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 7748263089678137262088) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 1999012) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 8855148809891132719132) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 7822257255745224917044) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9224047653772882788364) (lf 1056857) (lf 1056857)) (node (lf 3506497) (lf 9224480053213180903534) (lf 3506497) (lf 3506497))) (node (node (lf 999887088878010510) (lf 8855401011470265925660) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1062970472298815690) (lf 7896161338824648720460) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846332147) (lf 1071986463216615438) (lf 16846332147) (lf 16846332147)) (lf 3408249)) (node (node (lf 11745419407) (lf 6641611585233067819048) (lf 11745419407) (lf 11745419407)) (node (lf 12544200349672429731860) (lf 1125988427461771284) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663513306) (lf 1099009161029337110) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7527046280379342618640)))) (node (node (node (node (lf 1409359877) (lf 7600959357463881646096) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 7379535391378320605224) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 91270472015910) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513899808129212) (lf 135247849472026) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 113810124972175) (lf 7379517368183718068248) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705696443) (lf 7822338316140471222316) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820701) (lf 9127018504) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 137450094542886) (lf 3293467) (lf 3293467))) (node (node (lf 84122774184073) (lf 8043555121041219354652) (lf 84122774184073) (lf 84122774184073)) (node (lf 5704884297) (lf 7527109351664846848054) (lf 5704884297) (lf 5704884297)) (node (lf 16577781959) (lf 1062958373106401292) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 1324087980348211239) (lf 8043564129339985739806) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 122609439694991) (lf 666607520298729480) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826975031351) (lf 134150351110164) (lf 69826975031351) (lf 69826975031351)) (lf 3441023))) (node (node (node (lf 1122313) (lf 7822122132363240767512) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 8855364989270316662824) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 129753513467942) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 909818395200405542) (lf 1056893) (lf 1056893))) (node (node (lf 7674566190327676371080) (lf 8043681219631762702360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058221) (lf 7527082325669036064814) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 9127215112) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 1126030756914511922) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 7822239228152575868956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023109831) (lf 8043744286519220420662) (lf 127008023109831) (lf 127008023109831)) (node (lf 1648379043718479918) (lf 78068681228302) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3359063)) (node (node (lf 101716168319113) (lf 8043618172535514284062) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 747686058225090572) (lf 5436416017) (lf 5436416017)) (node (lf 135805189939383) (lf 891802896239738902) (lf 135805189939383) (lf 135805189939383)) (lf 9371630615761105649680))) (node (node (node (lf 5033271307) (lf 9150296712871999160344) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675685179542) (lf 9371729710346070769708) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 16778535034) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 945866983428735050) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 9371909843336049639448) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 9371864819434403758126) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 8781289767206029213708) (lf 17114587343) (lf 17114587343)) (node (lf 3326259) (lf 16376283218) (lf 3326259) (lf 3326259))) (node (node (lf 8117414157133615890572) (lf 8855337961075482624028) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13826097355) (lf 7822347338732888768584) (lf 13826097355) (lf 13826097355)) (node (lf 1144045712428351662) (lf 8781397854696597929998) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3309935)) (node (node (lf 12684992677) (lf 8855419026968287068190) (lf 12684992677) (lf 12684992677)) (node (lf 1522263958689046546) (lf 1107974028549603342) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69827377979451) (lf 1125982378402398230) (lf 69827377979451) (lf 69827377979451)) (lf 6641584550441164013584))) (node (node (node (lf 94568470151309) (lf 7379472332187444281368) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 9076428662987640897544) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490065) (lf 135255769251958) (lf 3490065) (lf 3490065))) (node (node (lf 30238650327059) (lf 6346436651858344083484) (lf 30238650327059) (lf 30238650327059)) (node (lf 466977) (lf 7600959377255090946100) (lf 466977) (lf 466977)) (node (lf 1827037) (lf 129751767531532) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 9224480000436622770190) (lf 16846315731) (lf 16846315731)) (lf 3506553)) (node (node (lf 1450033) (lf 7822203205952626606120) (lf 1450033) (lf 1450033)) (node (lf 134704470319253) (lf 129753177833494) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144052310303523002) (lf 1126034057328541718) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 8855211853688846254096)))) (node (node (node (node (lf 172037) (lf 9371846788543219826704) (lf 172037) (lf 172037)) (node (lf 32439284441139) (lf 7822320299542938452008) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609976631447) (lf 1343521) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 129756465610778) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1187857) (lf 7896026202248525037592) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 7822347323339725979692) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 90169080692744) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 9224480013630762303526) (lf 3473693) (lf 3473693))) (node (node (lf 7969822190145161576584) (lf 7895990175650529263644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5704851461) (lf 7527172402059630149686) (lf 5704851461) (lf 5704851461)) (node (lf 139104396091597) (lf 135249326424076) (lf 139104396091597) (lf 139104396091597)) (lf 3539279)) (node (node (lf 100617059377319) (lf 7379517371482252951582) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781587041621250719886) (lf 88519813251080) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775538359) (lf 111060607123476) (lf 136905775538359) (lf 136905775538359)) (lf 5756068777307456864272))) (node (node (node (lf 40134926016521) (lf 6198817661073102192664) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 8043735271623384268840) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 108862456250418) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 1107976778805067814) (lf 2105597) (lf 2105597))) (node (node (lf 1543675923) (lf 7600977376260437671960) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 7822239238048180518958) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1062964969907830792) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 115462009143366) (lf 3424553) (lf 3424553))) (node (node (lf 15944730714125) (lf 7527109337371195686940) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039095304) (lf 8043699252721969889338) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507192058031) (lf 747687707626749966) (lf 132507192058031) (lf 132507192058031)) (lf 3490139)) (node (node (lf 12550791341) (lf 9371783745845017919518) (lf 12550791341) (lf 12550791341)) (node (lf 16174948559) (lf 129751767588876) (lf 16174948559) (lf 16174948559)) (node (lf 1693423836756623448) (lf 129753379160086) (lf 1693423836756623448) (lf 1693423836756623448)) (lf 6862891436130552741904))) (node (node (node (lf 1155085) (lf 6420223625954293252120) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 5239505895649074839560) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 1107996570014367818) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 6641539521041959993372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325179) (lf 9298239972726016966702) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 666609712409772044) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 1999084) (lf 3424567) (lf 3424567))) (node (node (lf 34636696870927) (lf 8043699236229295472668) (lf 34636696870927) (lf 34636696870927)) (node (lf 5167996941) (lf 7896161336625625464904) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200477232) (lf 129751901945870) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3457393)) (node (node (lf 130304007577741) (lf 6420241649148895789096) (lf 130304007577741) (lf 130304007577741)) (node (lf 1089990970954121427) (lf 90170759217172) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1702429936633724986) (lf 15838920726) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7822176171160722800656))) (node (node (node (lf 918828892453732493) (lf 8043555118842196099096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 8043618180232095678508) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867210) (lf 6124958618387998687240) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 11140481062) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044239291965458) (lf 7527028272577902870556) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 96718788214909369626001440) (lf 7600977391653600460852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 11007000588) (lf 1810649) (lf 1810649)) (lf 3342663)) (node (node (lf 270353) (lf 6715371534432717832222) (lf 270353) (lf 270353)) (node (lf 61028197556239) (lf 8855401042256591503444) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028053) (lf 82473304375316) (lf 139104933028053) (lf 139104933028053)) (lf 3244411)) (node (node (lf 7583703087) (lf 7527082322370501181480) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269854716052) (lf 10804936730) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 14020102025499227422780) (lf 1343514) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 7379481334988652527632)))) (node (node (node (node (lf 1630345) (lf 5829873772398985314328) (lf 1630345) (lf 1630345)) (node (lf 1482805) (lf 9298059825442386935848) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 15839035553) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 1998874) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 26939175837705) (lf 7527109335172172431384) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107765) (lf 9371900847131911159852) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 129753379045384) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 1108000964973576242) (lf 3408159) (lf 3408159))) (node (node (lf 32437673631771) (lf 7527082315773431414812) (lf 32437673631771) (lf 32437673631771)) (node (lf 696325) (lf 9371846809433940754486) (lf 696325) (lf 696325)) (node (lf 138554573168844) (lf 1126029658610941964) (lf 138554573168844) (lf 138554573168844)) (lf 3277139)) (node (node (lf 1384489) (lf 8043600158137004769310) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 10805641224) (lf 5436465229) (lf 5436465229)) (node (lf 136905775440087) (lf 16375775252) (lf 136905775440087) (lf 136905775440087)) (lf 6420151563962208682000))) (node (node (node (lf 11342651529) (lf 6862900447727854010392) (lf 11342651529) (lf 11342651529)) (node (lf 65424633258007) (lf 8855401018067335692328) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 13557309514) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 15839035442) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 7896134288639582126104) (lf 1812127763) (lf 1812127763)) (node (lf 4228341807) (lf 9371783754641110941742) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 9224479997138087886856) (lf 8523603999) (lf 8523603999)) (node (lf 3440941) (lf 137452242026566) (lf 3440941) (lf 3440941))) (node (node (lf 51129237069837) (lf 8043618171436002656284) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663051) (lf 9371900854828492554298) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 11007016974) (lf 140203773452495) (lf 140203773452495)) (lf 3408225)) (node (node (lf 1523886) (lf 8043681222930297585694) (lf 1523886) (lf 1523886)) (node (lf 14027432081) (lf 88520215707662) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554777) (lf 91269531746326) (lf 136905775554777) (lf 136905775554777)) (lf 6198817656675055681552))) (node (node (node (lf 42333143965709) (lf 7527028270378879615000) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 8043591158634331406380) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 738667313829609480) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 1108000968060878930) (lf 3244301) (lf 3244301))) (node (node (lf 116558702772373) (lf 7600770212876601507868) (lf 116558702772373) (lf 116558702772373)) (node (lf 17114325167) (lf 7822239241346715402292) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 738672811656265740) (lf 761937) (lf 761937)) (node (lf 3375425) (lf 16779214970) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614550798350) (lf 7896161312436369653788) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912724082829) (lf 8855401035659521736776) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107209818288) (lf 1062964970310483982) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3252619)) (node (node (lf 1433647) (lf 7527046293573482151976) (lf 1433647) (lf 1433647)) (node (lf 133055538446547) (lf 945837294265974804) (lf 133055538446547) (lf 133055538446547)) (node (lf 139105067229371) (lf 1071986463753486358) (lf 139105067229371) (lf 139105067229371)) (lf 6420241635954756255760))) (node (node (node (lf 43433863553039) (lf 7822203197156533583896) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487963) (lf 7600959372857044434988) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967331868874) (lf 1062927586511929352) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 108862791794726) (lf 3408153) (lf 3408153))) (node (node (lf 963870386419859607) (lf 8043537106642709839900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564833) (lf 7822347327737772490804) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 747674507313201164) (lf 1777825) (lf 1777825)) (lf 3490121)) (node (node (lf 1319057) (lf 6420241643651337650206) (lf 1319057) (lf 1319057)) (node (lf 100948774286038799349235726) (lf 9298239994716249522262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982863572) (lf 1071938082556821524) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3416479)) (node (node (lf 7583703081) (lf 8043591156435308150824) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 115459526115354) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067180253) (lf 137449960325146) (lf 139105067180253) (lf 139105067180253)) (lf 7527082309176361648144))))) (node (node (node (node (node (lf 155653) (lf 7527091316375616405520) (lf 155653) (lf 155653)) (node (lf 16174686383) (lf 7822239234749645635624) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 137449758998554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131228) (lf 409626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9961593105864873598986) (lf 7896017195049270280216) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11585104751533025091610) (lf 9150485875051465343020) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 9076473698983914684424) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 130853024677926) (lf 3195163) (lf 3195163))) (node (node (lf 84628054252200188107210772) (lf 7527046286976412385308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515681) (lf 9371909858729212428340) (lf 1515681) (lf 1515681)) (node (lf 16577847527) (lf 129751767728140) (lf 16577847527) (lf 16577847527)) (lf 3293515)) (node (node (lf 12081004709) (lf 7600833264370896437278) (lf 12081004709) (lf 12081004709)) (node (lf 122609439695047) (lf 725156514947497992) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 91269397528596) (lf 69827109511255) (lf 69827109511255)) (lf 3359103))) (node (node (node (lf 1630359) (lf 6862891440528599253016) (lf 1630359) (lf 1630359)) (node (lf 103915996881045) (lf 8043699242826365239336) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401673) (lf 11140382753) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 137455329034266) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 82209907429036952849055752) (lf 7600959361861928157208) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107373) (lf 9371927868729675431980) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 8781397851398063046664) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 135255768875058) (lf 3211559) (lf 3211559))) (node (node (lf 50029859659787) (lf 6863008536317934354460) (lf 50029859659787) (lf 50029859659787)) (node (lf 179226167279687) (lf 9371864823832450269238) (lf 179226167279687) (lf 179226167279687)) (node (lf 69826572574799) (lf 82472901722126) (lf 69826572574799) (lf 69826572574799)) (lf 3424597)) (node (node (lf 101716168335525) (lf 7600896314765679738910) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965261) (lf 88520081489932) (lf 7583965261) (lf 7583965261)) (node (lf 140204310323415) (lf 129752438620182) (lf 140204310323415) (lf 140204310323415)) (lf 7822104113566684741648))) (node (node (node (lf 900812294652559497) (lf 7895918115857467949080) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855785096552431766) (lf 7527055302971760164908) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885001) (lf 2105580) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 13288898630) (lf 3293443) (lf 3293443))) (node (node (lf 5570453523) (lf 9371900836136794882072) (lf 5570453523) (lf 5570453523)) (node (lf 8523341879) (lf 9371846805035894243374) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 7453124193896525578252) (lf 14967038159) (lf 14967038159)) (node (lf 3227955) (lf 134156257935434) (lf 3227955) (lf 3227955))) (node (node (lf 990879889489035404) (lf 7600959364060951412764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410416455883) (lf 9371927876426256826426) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788341934) (lf 1125990076326559758) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3539297)) (node (node (lf 1351112876781576204) (lf 8043735266125826129950) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1728595) (lf 945844441963970574) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 129752438816790) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8043492064049366286352))) (node (node (node (lf 112710479126669) (lf 6420241640352802766872) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 7527091331768779194412) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 1062926487000285192) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 16510124150) (lf 3408145) (lf 3408145))) (node (node (lf 30238650343447) (lf 9150296715071022415900) (lf 30238650343447) (lf 30238650343447)) (node (lf 499761) (lf 7896044232040197341236) (lf 499761) (lf 499761)) (node (lf 729121) (lf 90169348931596) (lf 729121) (lf 729121)) (lf 3522881)) (node (node (lf 999903581619609750) (lf 9298122869240100470812) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 990906280989769868) (lf 9371900864724097204300) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662547) (lf 1108015260235644942) (lf 16443662547) (lf 16443662547)) (lf 3424633)) (node (node (lf 16040452263) (lf 6715398561528040243240) (lf 16040452263) (lf 16040452263)) (node (lf 134704738771155) (lf 891801246972297238) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663513274) (lf 9076870023447705403414) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 7822194185559232315408)))) (node (node (node (node (lf 73733) (lf 7822320286348798918672) (lf 73733) (lf 73733)) (node (lf 11879653521) (lf 8043618178033072422952) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748167) (lf 111061681578058) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872510601273245884) (lf 1126008766681628698) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 113811198713999) (lf 7527091320773662916632) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 129751499096072) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1071986464827228198) (lf 3375389) (lf 3375389))) (node (node (lf 119307280507029) (lf 9297933718055750565916) (lf 119307280507029) (lf 119307280507029)) (node (lf 630857) (lf 7822257256844736544822) (lf 630857) (lf 630857)) (node (lf 16577781927) (lf 1062964970176266252) (lf 16577781927) (lf 16577781927)) (lf 3490125)) (node (node (lf 161631296618535) (lf 6862999530218191224862) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532717199) (lf 725162012505718792) (lf 131405532717199) (lf 131405532717199)) (node (lf 1684415537855774774) (lf 1107966880112853012) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 7895909108658213191704) (lf 13745036271621) (lf 13745036271621)) (node (lf 846777897163456660) (lf 9298086847040151207976) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901717) (lf 134151559979046) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 11141414950) (lf 1056889) (lf 1056889))) (node (node (lf 7674638256168252850316) (lf 8855337958876459368472) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 7822230230848925761582) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 1125974681821003784) (lf 8523604059) (lf 8523604059)) (node (lf 3326247) (lf 135256305745970) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 7896026204447548293148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575865450695) (lf 7896107285733515526202) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1648386740299874350) (lf 9529671694) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3424599)) (node (node (lf 828759099802173604) (lf 8855274911780210950174) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7583965201) (lf 88520081686540) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957968363734) (lf 909817294749253654) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 5829873768000938803216))) (node (node (node (lf 1812062219) (lf 9297870665461944008728) (lf 1812062219) (lf 1812062219)) (node (lf 9076653869361651826838) (lf 6715425585324827770924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978075) (lf 137454792482938) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 13557334090) (lf 3416479) (lf 3416479))) (node (node (lf 46731190542357) (lf 9298239960631389061144) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 7822347324439237607470) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 1098956383799328780) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 1108015264799047762) (lf 3391797) (lf 3391797))) (node (node (lf 17044242358287) (lf 9298059818845317169180) (lf 17044242358287) (lf 17044242358287)) (node (lf 14631403723) (lf 7896134315027861192776) (lf 14631403723) (lf 14631403723)) (node (lf 1974385) (lf 1098969578073276430) (lf 1974385) (lf 1974385)) (lf 3342703)) (node (node (lf 11611185293) (lf 9150566932148176764958) (lf 11611185293) (lf 11611185293)) (node (lf 1522266157712302098) (lf 1125988427059118094) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 68727731871803) (lf 108861718052886) (lf 68727731871803) (lf 68727731871803)) (lf 7379454313390888255504))) (node (node (node (lf 112160656195725) (lf 7527046284777389129752) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416622761) (lf 7379535393577343860780) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 9224002615577585745928) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 137454792507514) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 6641584557038233780252) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056825) (lf 7822320306140008218676) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 747687707492532236) (lf 1827033) (lf 1827033)) (lf 3227975)) (node (node (lf 270367) (lf 9298140883638609985564) (lf 270367) (lf 270367)) (node (lf 44535523106831) (lf 7896161339924160348238) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028083) (lf 675621309711040532) (lf 139104933028083) (lf 139104933028083)) (lf 3539321)) (node (node (lf 3288719405) (lf 9371729708147047514152) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269854716114) (lf 1125988427595989014) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2072701) (lf 9224480004834669281302) (lf 2072701) (lf 2072701)) (lf 9150359758868735950864)))) (node (node (node (node (lf 1171593) (lf 8855391997673941401616) (lf 1171593) (lf 1171593)) (node (lf 1378131176279400466) (lf 7896107275837910876200) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 135804116164807) (lf 1343649) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186097745982) (lf 134154512121882) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 9346855575561) (lf 8043600154838469885976) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 8043708252224643252268) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 891802895300214792) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 13288128562) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161560200) (lf 6715425576528734748700) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 598021) (lf 7822320307239519846454) (lf 598021) (lf 598021)) (node (lf 139104396091565) (lf 1071986463082397708) (lf 139104396091565) (lf 139104396091565)) (lf 3162451)) (node (node (lf 127005338443943) (lf 7527091324072197799966) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 891801246032773128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204444672231) (lf 1062964970713137172) (lf 140204444672231) (lf 140204444672231)) (lf 5829855753602429288464))) (node (node (node (lf 40134926082057) (lf 6346391613663047041048) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508519) (lf 9298113868637915480104) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 1318962) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1125991177314582566) (lf 2105593) (lf 2105593))) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 16980091037) (lf 7822257252446690033710) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 15838806024) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 15839313990) (lf 3457321) (lf 3457321))) (node (node (lf 33537051025429) (lf 7600896313666168111132) (lf 33537051025429) (lf 33537051025429)) (node (lf 118761216090310) (lf 9371864826031473524794) (lf 118761216090310) (lf 118761216090310)) (node (lf 140203907735759) (lf 90169483345934) (lf 140203907735759) (lf 140203907735759)) (lf 3539291)) (node (node (lf 12483674284) (lf 7600959365160463040542) (lf 12483674284) (lf 12483674284)) (node (lf 14027448465) (lf 134151224262668) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259286072) (lf 1071946881334886422) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7379400270195359711248))) (node (node (node (lf 15944059559947) (lf 6641584554839210524696) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825655849) (lf 7600869300864496861228) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 5460866824533992112136) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 1126010968523882570) (lf 3547567) (lf 3547567))) (node (node (lf 83418980840616371454885892) (lf 6715326497336932417564) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819292335) (lf 6863008549512073887796) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 6124985642184786214924) (lf 778321) (lf 778321)) (node (lf 3506487) (lf 16510713974) (lf 3506487) (lf 3506487))) (node (node (lf 52228882915343) (lf 9371864809538799108124) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436448781) (lf 8855392028460266979400) (lf 5436448781) (lf 5436448781)) (node (lf 132507192107185) (lf 108861181181966) (lf 132507192107185) (lf 132507192107185)) (lf 3482023)) (node (node (lf 130303739076749) (lf 6641602578033813061672) (lf 130303739076749) (lf 130303739076749)) (node (lf 119861130461395) (lf 141298251235348) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204713140467) (lf 130851950936086) (lf 140204713140467) (lf 140204713140467)) (lf 7895963147455695224848))) (node (node (node (lf 1171471) (lf 9371720692151699734552) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 8855274919476792344620) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051474) (lf 639585917232857096) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277079) (lf 129753512558630) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 7600815248872875294748) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 7822338320538517733428) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 134151425589260) (lf 1810641) (lf 1810641)) (lf 3408201)) (node (node (lf 1319071) (lf 7527028273677414498334) (lf 1319071) (lf 1319071)) (node (lf 52232104501263) (lf 9298122900026426048596) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104933028021) (lf 9076473705580984451092) (lf 139104933028021) (lf 139104933028021)) (lf 3342715)) (node (node (lf 3288703017) (lf 7600869298665473605672) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 108862456250394) (lf 1761367) (lf 1761367)) (node (lf 1711438235534327868) (lf 15839035418) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 7527055287578597376016)))) (node (node (node (node (lf 1237135) (lf 6198808653873847435288) (lf 1237135) (lf 1237135)) (node (lf 11363464596172608782356) (lf 9371846801737359360040) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571222) (lf 137449960644730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578889919) (lf 16376496154) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 44531361882121) (lf 7822257240352062128152) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009373) (lf 8043744281021662281772) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1071946880395362312) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 1933362) (lf 3440927) (lf 3440927))) (node (node (lf 50029859676187) (lf 7822230220953321111580) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857270788) (lf 7600977392753112088630) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 138554573168812) (lf 9076870017950147264524) (lf 138554573168812) (lf 138554573168812)) (lf 3293523)) (node (node (lf 10920724719606218145800) (lf 8855256897381701435422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436465225) (lf 1071945231127920648) (lf 5436465225) (lf 5436465225)) (node (lf 136905775440055) (lf 137448886583316) (lf 136905775440055) (lf 136905775440055)) (lf 6641512492847125954576))) (node (node (node (lf 92919001391241) (lf 7379409281792660979736) (lf 92919001391241) (lf 92919001391241)) (node (lf 65425170161703) (lf 9298122875837170237480) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384921) (lf 129755928674337) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 130852890460210) (lf 3219847) (lf 3219847))) (node (node (lf 3422740499) (lf 8855364980474223640600) (lf 3422740499) (lf 3422740499)) (node (lf 4228341791) (lf 7527172397661583638574) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 5460875833932270125068) (lf 14967070935) (lf 14967070935)) (node (lf 3457325) (lf 134156257902662) (lf 3457325) (lf 3457325))) (node (node (lf 85835946946058649289785356) (lf 8855274910680699322396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033081294923) (lf 8043744288718243676218) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452463) (lf 129753379094542) (lf 140203773452463) (lf 140203773452463)) (lf 3440993)) (node (node (lf 1417261) (lf 8855337962174994251806) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 90169483206670) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315284696) (lf 1062940781591183382) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 6346391609265000529936))) (node (node (node (lf 42334217707533) (lf 7600815246673852039192) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 8855247897879028072492) (lf 3825639449) (lf 3825639449)) (node (lf 104575551798932480008470554) (lf 6124949611188743929864) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3211535) (lf 1126015366570393682) (lf 3211535) (lf 3211535))) (node (node (lf 116560313385109) (lf 7822131141761518780444) (lf 116560313385109) (lf 116560313385109)) (node (lf 17114325151) (lf 9371765743541136310324) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 675616913275142156) (lf 1056861) (lf 1056861)) (node (lf 3408193) (lf 1108016366055506030) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614550765582) (lf 8043735265026314502172) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130306960629963) (lf 9298122893429356281928) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153054011731607728) (lf 15838855182) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3277175)) (node (node (lf 61026049777679) (lf 7822194198753371848744) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 10805739540) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 134156257509398) (lf 139105067032763) (lf 139105067032763)) (lf 6641602564839673528336))) (node (node (node (lf 43432789794827) (lf 6862999526919656341528) (lf 43432789794827) (lf 43432789794827)) (node (lf 67624059232283) (lf 7822320301741961707564) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810525) (lf 738671711876186120) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 111061815083046) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 9297915703657241051164) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 7896161325630509187124) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 7305658327697637818380) (lf 1712289) (lf 1712289)) (lf 3539273)) (node (node (lf 99517413531813) (lf 6641602572536254922782) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929432590) (lf 9372081014206750490710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863540) (lf 945846091634065428) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441021)) (node (node (lf 7583703057) (lf 9371756729744811786280) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 141301337702426) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180221) (lf 91262820859930) (lf 139105067180221) (lf 139105067180221)) (lf 7822230214356251344912))))) (node (node (node (node (node (lf 141838208024580) (lf 7822239221555506102288) (lf 141838208024580) (lf 141838208024580)) (node (lf 11879686313) (lf 7896026211044618059816) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 91270471270433) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513900345131196) (lf 15838101530) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892722831) (lf 8043591147639215128600) (lf 13892722831) (lf 13892722831)) (node (lf 16845873339) (lf 9371846803936382615596) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 747672307484540936) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 16375922726) (lf 3244315) (lf 3244315))) (node (node (lf 84628054252200188107210760) (lf 7822194192156302082076) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 9371927873127721943092) (lf 1450145) (lf 1450145)) (node (lf 16040911047) (lf 1107962482066341900) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 1368103) (lf 8043555122140730982430) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 725157614459142152) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827109511223) (lf 9932521492) (lf 69827109511223) (lf 69827109511223)) (lf 3383707))) (node (node (node (lf 1630375) (lf 7379400274593406222360) (lf 1630375) (lf 1630375)) (node (lf 134702859460773) (lf 9371864816135868874792) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 11141390374) (lf 8120901719) (lf 8120901719)) (node (lf 9445881518900173848766) (lf 91270471368742) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 79724190736521) (lf 7822320290746845429784) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107357) (lf 9150666019036560490540) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 9076545756577952743432) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 134156391399474) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 7379517370382741323804) (lf 50031738740763) (lf 50031738740763)) (node (lf 179226167328839) (lf 7896161326730020814902) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826572574767) (lf 8781325797102559870990) (lf 69826572574767) (lf 69826572574767)) (lf 3490133)) (node (node (lf 92919941079177) (lf 7822257243650597011486) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448785) (lf 90170759151628) (lf 5436448785) (lf 5436448785)) (node (lf 140204310323383) (lf 747687708163620886) (lf 140204310323383) (lf 140204310323383)) (lf 7895891089861657165840))) (node (node (node (lf 1006739467) (lf 8043492068447412797464) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287311014) (lf 7600842279266732589100) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 1999009) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 129755660976198) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 8855401009271242670104) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 7822338317239982850094) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 78074720927756) (lf 17114587351) (lf 17114587351)) (node (lf 3277107) (lf 1108015264262176842) (lf 3277107) (lf 3277107))) (node (node (lf 990895282853224596) (lf 7822320292945868685340) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 119860593524939) (lf 7822338331533634011208) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080995317645164718) (lf 91268994875406) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3244399)) (node (node (lf 11879686309) (lf 8043744273325080887326) (lf 11879686309) (lf 11879686309)) (node (lf 50033618231379) (lf 10805690382) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 1071939182068645910) (lf 2056315) (lf 2056315)) (lf 9150296708473952649232))) (node (node (node (lf 112711552868493) (lf 6641602569237720039448) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 7822239236948668891180) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 8781280757807751200776) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 16778559610) (lf 3440913) (lf 3440913))) (node (node (lf 47830836387863) (lf 9297870667660967264284) (lf 47830836387863) (lf 47830836387863)) (node (lf 499745) (lf 8043618184630142189620) (lf 499745) (lf 499745)) (node (lf 663585) (lf 747674506507796492) (lf 663585) (lf 663585)) (lf 3547567)) (node (node (lf 999903581619609742) (lf 9371909845535072895004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8707854109071898132620) (lf 8043744298613848326220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846348531) (lf 9076870019049658892302) (lf 16846348531) (lf 16846348531)) (lf 3449251)) (node (node (lf 16040452239) (lf 7379481348182792060968) (lf 16040452239) (lf 16040452239)) (node (lf 134705007206611) (lf 10805755926) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144052860663316666) (lf 9224443976037650251798) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7895981161854204739600)))) (node (node (node (node (lf 1409392645) (lf 7896107262643771342864) (lf 1409392645) (lf 1409392645)) (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415315) (lf 115459727441953) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089087) (lf 13556596762) (lf 2089087) (lf 2089087))) (node (node (lf 113811198828687) (lf 7600878297068635340824) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124085) (lf 8043699245025388494892) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 134149545607176) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1108015261846257702) (lf 3391773) (lf 3391773))) (node (node (lf 6789122479188201341064) (lf 6862972507520915324956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5167980549) (lf 7896044233139708969014) (lf 5167980549) (lf 5167980549)) (node (lf 15503777959) (lf 1098993767195230220) (lf 15503777959) (lf 15503777959)) (lf 3359055)) (node (node (lf 161631833489447) (lf 8043591150937750011934) (lf 161631833489447) (lf 161631833489447)) (node (lf 8781650092566125297862) (lf 88519813054472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204444672243) (lf 1125981278890770452) (lf 140204444672243) (lf 140204444672243)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 8043483061248158040088) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 9371873823335123632168) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385241) (lf 1125991174495322145) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 129753513492518) (lf 1056881) (lf 1056881))) (node (node (lf 7674638256168252850312) (lf 9298059816646293913624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 1062958372837965832) (lf 6376087583) (lf 6376087583)) (node (lf 3375401) (lf 1126035154961088562) (lf 3375401) (lf 3375401))) (node (node (lf 85232590957988797898440714) (lf 8043600157037493141532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 140203907735783) (lf 129751901749262) (lf 140203907735783) (lf 140203907735783)) (lf 3359067)) (node (node (lf 828759099802173576) (lf 9150422816960100646942) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448525) (lf 909815644810723340) (lf 14027448525) (lf 14027448525)) (node (lf 9372058511608756486326) (lf 945846091768283158) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 6198808649475800924176))) (node (node (node (lf 5033287691) (lf 9371657641756916432920) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220062870) (lf 6862999537914772619308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909905947) (lf 135256305745953) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 129755929411658) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 6346391615862070296604) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 7896161322331974303790) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 9076437672385918910476) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 1108019662845558866) (lf 3424565) (lf 3424565))) (node (node (lf 34636696870935) (lf 9371846795140289593372) (lf 34636696870935) (lf 34636696870935)) (node (lf 14631420107) (lf 8855365006862502707272) (lf 14631420107) (lf 14631420107)) (node (lf 1657395039200723024) (lf 9224119712466432475150) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375473)) (node (node (lf 15906218149) (lf 9298140884738121613342) (lf 15906218149) (lf 15906218149)) (node (lf 1522266157846519826) (lf 88520618360852) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 69827243499579) (lf 9076707893861119770646) (lf 69827243499579) (lf 69827243499579)) (lf 7527028265980833103888))) (node (node (node (lf 112161729937549) (lf 7822194189957278826520) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622745) (lf 7527109346167288709164) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 5534662808028219293704) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 1108016361223667822) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856673923090) (lf 6862945485923151052828) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 401441) (lf 7896107282434980642868) (lf 401441) (lf 401441)) (node (lf 1827025) (lf 891802895568650252) (lf 1827025) (lf 1827025)) (lf 3260743)) (node (node (lf 270365) (lf 9371927859933582409756) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 8855392031758801862734) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 675621311321653268) (lf 139104664576213) (lf 139104664576213)) (lf 3187075)) (node (node (lf 3288719401) (lf 6715425583125804515368) (lf 3288719401) (lf 3288719401)) (node (lf 990910679573217428) (lf 11007172634) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1711438235534573660) (lf 91270471270426) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 9371720687753653223440)))) (node (node (node (node (lf 1237129) (lf 9298122862643030704144) (lf 1237129) (lf 1237129)) (node (lf 1378133375302656018) (lf 8043681228427855724584) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 118211661586583) (lf 2105508) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711701987074490430) (lf 1108000964973576218) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26939175854093) (lf 9297978751853001097240) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 909817293809729544) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 129755660206130) (lf 3522845) (lf 3522845))) (node (node (lf 17044376608787) (lf 6862999529118679597084) (lf 17044376608787) (lf 17044376608787)) (node (lf 696397) (lf 7896107283534492270646) (lf 696397) (lf 696397)) (node (lf 132507057627309) (lf 134156257427468) (lf 132507057627309) (lf 132507057627309)) (lf 3195219)) (node (node (lf 127005875314855) (lf 7600878300367170224158) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 909815644542287880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140204444672215) (lf 9224317874148572020756) (lf 140204444672215) (lf 140204444672215)) (lf 6198790635077291409424))) (node (node (node (lf 9740205152083120300036) (lf 6420178589958019465240) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 30239992635415) (lf 9371900844932887904296) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 15839010866) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 111061680865330) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 9371864807339775852568) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 8043618181331607306286) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 135249057988616) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 16376184902) (lf 3522857) (lf 3522857))) (node (node (lf 51129237069845) (lf 7822257242551085383708) (lf 51129237069845) (lf 51129237069845)) (node (lf 972891882211819656) (lf 7896161328929044070458) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735727) (lf 891802895702867982) (lf 140203907735727) (lf 140203907735727)) (lf 3318163)) (node (node (lf 1425580) (lf 7822320294045380313118) (lf 1425580) (lf 1425580)) (node (lf 14027432137) (lf 1125988426924900364) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710259286072) (lf 1107975678353915926) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7822122127965194256400))) (node (node (node (lf 15944059559941) (lf 6715371531134182948888) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825655833) (lf 7822230229749414133804) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 5534653800828964536328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 14094205010) (lf 3211529) (lf 3211529))) (node (node (lf 99516339658901) (lf 6862900449926877265948) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292319) (lf 7379517383576880857140) (lf 12819292319) (lf 12819292319)) (node (lf 1056863) (lf 7305577262904345001996) (lf 1056863) (lf 1056863)) (node (lf 3522875) (lf 16779149434) (lf 3522875) (lf 3522875))) (node (node (lf 52231030431771) (lf 7896134290838605381660) (lf 52231030431771) (lf 52231030431771)) (node (lf 12249052440094493458444) (lf 9298113886230101524552) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507191877809) (lf 1062958373240619022) (lf 132507191877809) (lf 132507191877809)) (lf 3506545)) (node (node (lf 130304812884109) (lf 6715389554328785485864) (lf 130304812884109) (lf 130304812884109)) (node (lf 133055269994707) (lf 88520618557460) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204713140443) (lf 16375791638) (lf 140204713140443) (lf 140204713140443)) (lf 9297915697060171284496))) (node (node (node (lf 25840603766799) (lf 7379481339386699038744) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 9371783753541599313964) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051466) (lf 7748272096877392019464) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293463) (lf 1071947978161668134) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 7822176177757792567324) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564857) (lf 7896125296833490157620) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 1107975677682827276) (lf 1810593) (lf 1810593)) (lf 3424585)) (node (node (lf 1319069) (lf 7895963155152276619294) (lf 1319069) (lf 1319069)) (node (lf 61028197523471) (lf 9371909876321398472788) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641074869) (lf 747678904554307604) (lf 136905641074869) (lf 136905641074869)) (lf 3375485)) (node (node (lf 3288702993) (lf 7822230227550390878248) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254355) (lf 111061479538714) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067245805) (lf 130852890460186) (lf 139105067245805) (lf 139105067245805)) (lf 7822203192758487072784)))) (node (node (node (node (lf 1368207) (lf 6346382606463792283672) (lf 1368207) (lf 1368207)) (node (lf 1387141674337476628) (lf 7600977385056530694184) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 9076798002144061472918) (lf 141304022728826) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578824415) (lf 135255768875034) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 82209907356971112272592904) (lf 7896044216647034552344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 134151425556488) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 15972810802) (lf 3473695) (lf 3473695))) (node (node (lf 50031738724379) (lf 7896017197248293535772) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 131957301805228) (lf 738671712278839310) (lf 131957301805228) (lf 131957301805228)) (lf 3342675)) (node (node (lf 10920724719606218145800) (lf 9297978755151535980574) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 136905775308983) (lf 90170020020246) (lf 136905775308983) (lf 136905775308983)) (lf 7379382255796850196496))) (node (node (node (lf 110511187435657) (lf 7526983234382605828120) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633159703) (lf 9298239969427482083368) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 129755929387082) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 16375906354) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 7896161310237346398232) (lf 5570224147) (lf 5570224147)) (node (lf 8523341883) (lf 7600959373956556062766) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 639588114645499916) (lf 14967070927) (lf 14967070927)) (node (lf 3506477) (lf 15839346762) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486230763086635018) (lf 8855419042361449857082) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 131407143362735) (lf 1071946880798015502) (lf 131407143362735) (lf 131407143362735)) (lf 3473761)) (node (node (lf 1351112876781576204) (lf 8043699237328807100446) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027399313) (lf 90170759168014) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284664) (lf 8781397859094644441110) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 6862900443329807499280))) (node (node (node (lf 42334217805837) (lf 7822176175558769311768) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 9150395803058917769260) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 630578717978099720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 1933476) (lf 3244303) (lf 3244303))) (node (node (lf 116560313417877) (lf 7895918118056491204636) (lf 116560313417877) (lf 116560313417877)) (node (lf 516157) (lf 7379535397975390371892) (lf 516157) (lf 516157)) (node (lf 761889) (lf 82472767504396) (lf 761889) (lf 761889)) (node (lf 3440961) (lf 135256306712694) (lf 3440961) (lf 3440961))) (node (node (lf 122606218043535) (lf 8855392004271011168284) (lf 122606218043535) (lf 122606218043535)) (node (lf 121509793849485) (lf 9371909869724328706120) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597390000) (lf 16375726094) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309943)) (node (node (lf 91277957943850287122137102) (lf 7895981175048344272936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 129753177817108) (lf 6241820755) (lf 6241820755)) (node (lf 140204578857179) (lf 1108015260772515862) (lf 140204578857179) (lf 140204578857179)) (lf 6862963493724590800912))) (node (node (node (lf 43433863667727) (lf 7379508360984463310872) (lf 43433863667727) (lf 43433863667727)) (node (lf 67624193450011) (lf 7896107278036934131756) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869909) (lf 7748299118475156291592) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 115459861659686) (lf 3473689) (lf 3473689))) (node (node (lf 13745439023113) (lf 6641602571436743295004) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 8043735278220454035508) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 91268860657676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195211)) (node (node (lf 98967590600869) (lf 6862963501421172195358) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912858300615) (lf 88520216551438) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117027414004367540) (lf 11007066132) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3473789)) (node (node (lf 11879702701) (lf 6863008542915004121128) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 1318938) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527069) (lf 11140382746) (lf 139104664527069) (lf 139104664527069)) (lf 7896017190651223769104))))) (node (node (node (node (node (lf 872488965) (lf 8043618164838932889616) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 9371765736944066543656) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 91270472278054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345000124) (lf 16374972442) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96217938927759) (lf 9371756720948718764056) (lf 96217938927759) (lf 96217938927759)) (node (lf 16845889723) (lf 7600977387255553949740) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 945830694041632776) (lf 8389369941) (lf 8389369941)) (node (lf 3277083) (lf 135251071254566) (lf 3277083) (lf 3277083))) (node (node (lf 84628054252200188107194376) (lf 7895981168451274506268) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9445588753034933305504) (lf 7379535399074901999670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 30239724216359) (lf 7379481342685233922078) (lf 30239724216359) (lf 30239724216359)) (node (lf 131406606491851) (lf 725160912994074632) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528440148023) (lf 1071938082557018132) (lf 66528440148023) (lf 66528440148023)) (lf 3408255))) (node (node (node (lf 891803995751956616) (lf 7526974227183351070744) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 134702859460757) (lf 7822347321140702724136) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401625) (lf 11141128230) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 891803996690890790) (lf 1056895) (lf 1056895))) (node (node (lf 97316510998665) (lf 7896107267041817853976) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091067) (lf 7379508373079091216430) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 9224119709167897591816) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 1108016358136594482) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707979) (lf 7527091322972686172188) (lf 50031738707979) (lf 50031738707979)) (node (lf 127008023060679) (lf 9371900852629469298742) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438094895) (lf 90169483149326) (lf 69826438094895) (lf 69826438094895)) (lf 3539285)) (node (node (lf 97318121808009) (lf 7896044219945569435678) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965257) (lf 141298251169804) (lf 7583965257) (lf 7583965257)) (node (lf 140204310192311) (lf 90170020216854) (lf 140204310192311) (lf 140204310192311)) (lf 9297843639466133225488))) (node (node (node (lf 1812045835) (lf 8855148807692109463576) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287310998) (lf 7822203208151649861676) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711884953) (lf 16510099574) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 1107994370991112262) (lf 3326211) (lf 3326211))) (node (node (lf 15944596496389) (lf 9298122867041077215256) (lf 15944596496389) (lf 15944596496389)) (node (lf 8523341871) (lf 8043699246124900122670) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1062927586780364812) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 15839412306) (lf 3309875) (lf 3309875))) (node (node (lf 990895282853224588) (lf 7896107269240841109532) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119860593524939) (lf 9371864833728054919240) (lf 119860593524939) (lf 119860593524939)) (node (lf 1144046262788145326) (lf 1062940781054312462) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3285391)) (node (node (lf 15906250925) (lf 9298122870339612098590) (lf 15906250925) (lf 15906250925)) (node (lf 12470404365078758055954) (lf 134151224279054) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 69827377979483) (lf 1107967979624480790) (lf 69827377979483) (lf 69827377979483)) (lf 6346436645261274316816))) (node (node (node (lf 112711552966797) (lf 6715389545532692463640) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 7896026213243641315372) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 1098955284019249160) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 16376496292) (lf 3457297) (lf 3457297))) (node (node (lf 47832447000599) (lf 9371657643955939688476) (lf 47832447000599) (lf 47832447000599)) (node (lf 466993) (lf 7527172400960118521908) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 9395453964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342661)) (node (node (lf 8191210140627843072142) (lf 8855419025868775440412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1062970472298815628) (lf 9371909871923351961676) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16577880275) (lf 9224443971639603740686) (lf 16577880275) (lf 16577880275)) (lf 3473785)) (node (node (lf 8781505959783715618958) (lf 7527055300772736909352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 17248206870) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135045111048782010) (lf 1108019658819026966) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 8043555114444149587984)))) (node (node (node (node (lf 106501) (lf 8855337954478412857360) (lf 106501) (lf 106501)) (node (lf 16174686353) (lf 7600959370658021179432) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 115459728089170) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243729007) (lf 14093533210) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 927837191354318991) (lf 7822239225953552613400) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124077) (lf 9371864818334892130348) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 747687707224096776) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 1126034058402283558) (lf 3440925) (lf 3440925))) (node (node (lf 7969822190145161576596) (lf 7822203199355556839452) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 696393) (lf 8043618185729653817398) (lf 696393) (lf 696393)) (node (lf 1108016365720617126) (lf 15838838796) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457359)) (node (node (lf 161631833538599) (lf 6863008537417445982238) (lf 161631833538599) (lf 161631833538599)) (node (lf 8191291231262545068174) (lf 747686057956655112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775538391) (lf 7748542319452104507412) (lf 136905775538391) (lf 136905775538391)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 9371648634557661675544) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 7896161319033439420456) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1125991177113255974) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 134151560003622) (lf 2105599) (lf 2105599))) (node (node (lf 7674638256168252833928) (lf 9371846792941266337816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 7527091332868290822190) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 115457848393736) (lf 6376054863) (lf 6376054863)) (node (lf 3408169) (lf 111063962566726) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 7379535384781250838556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899528713) (lf 7896125300132025040954) (lf 4899528713) (lf 4899528713)) (node (lf 132507192058063) (lf 1125977980355690510) (lf 132507192058063) (lf 132507192058063)) (lf 3391835)) (node (node (lf 828759099802157192) (lf 9297996769550045495326) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027448521) (lf 10805673996) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 11007082518) (lf 2039929) (lf 2039929)) (lf 6641530507245635469328))) (node (node (node (lf 5033385995) (lf 6346436649659320827928) (lf 5033385995) (lf 5033385995)) (node (lf 1515577) (lf 7379508371979579588652) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 137455329353850) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1071967772995338314) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 6420178592157042720796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325087) (lf 9371900848231422787630) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 9224011624975863758860) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 15973843054) (lf 3359031) (lf 3359031))) (node (node (lf 52228882915351) (lf 7896125283639350624284) (lf 52228882915351) (lf 52228882915351)) (node (lf 1679437) (lf 9371873840927309676616) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323012656) (lf 9529868302) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3441009)) (node (node (lf 15906218125) (lf 9371927861033094037534) (lf 15906218125) (lf 15906218125)) (node (lf 120410953392339) (lf 81372517711892) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 1098993767866318870) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7600815242275805528080))) (node (node (node (lf 112161730035853) (lf 7895981166252251250712) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622837) (lf 7822257251347178405932) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 738668413341253640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 1126030759733182574) (lf 3277077) (lf 3277077))) (node (node (lf 10256777044238889312274) (lf 7379454319987958022172) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1056817) (lf 9371846808334429126708) (lf 1056817) (lf 1056817)) (node (lf 1826977) (lf 909817294078165004) (lf 1826977) (lf 1826977)) (lf 3293511)) (node (node (lf 270361) (lf 9298239962830412316700) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 9298239990318203011150) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 7748308132271480815636) (lf 139104664576181) (lf 139104664576181)) (lf 3219847)) (node (node (lf 3288719377) (lf 7379508369780556333096) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 91270269943834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711438235534573628) (lf 11006263322) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 6641611572038928285712)))) (node (node (node (node (lf 1368201) (lf 9298239956233342550032) (lf 1368201) (lf 1368201)) (node (lf 1378133375436873746) (lf 8855337967672552390696) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 135804116164759) (lf 15839035425) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578889967) (lf 1933338) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 44531361898509) (lf 9371765728147973521432) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074909) (lf 8043735273822407524396) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 11006967816) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 13556596786) (lf 3359007) (lf 3359007))) (node (node (lf 17044376608779) (lf 7379508363183486566428) (lf 17044376608779) (lf 17044376608779)) (node (lf 630789) (lf 8043681236124437119030) (lf 630789) (lf 630789)) (node (lf 139104127393965) (lf 1108015260101427212) (lf 139104127393965) (lf 139104127393965)) (lf 3227987)) (node (node (lf 1035927981531660455) (lf 7822239229252087496734) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1712209) (lf 945844441561317384) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 15838904340) (lf 140204444672183) (lf 140204444672183)) (lf 6346364587667236257808))) (node (node (node (lf 10268844169) (lf 6641539518842936737816) (lf 10268844169) (lf 10268844169)) (node (lf 65424633258023) (lf 8043744278822639026216) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 13288874054) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 1343538) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 7822347312344609701912) (lf 5570207763) (lf 5570207763)) (node (lf 4228341815) (lf 9297996778346138517550) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 134156257394696) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 135253218738246) (lf 3391789) (lf 3391789))) (node (node (lf 33537051025421) (lf 7896044218846057807900) (lf 33537051025421) (lf 33537051025421)) (node (lf 118761216090248) (lf 8043735281518988918842) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507191861423) (lf 909817294212382734) (lf 132507191861423) (lf 132507191861423)) (lf 3375457)) (node (node (lf 1523884) (lf 7896107270340352737310) (lf 1523884) (lf 1523884)) (node (lf 16174948557) (lf 725160913396727822) (lf 16174948557) (lf 16174948557)) (node (lf 1693423836756377656) (lf 1125990076863430678) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 8043483056850111528976))) (node (node (node (lf 24740957921293) (lf 7379454317788934766616) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639543) (lf 7896017206044386557996) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 630578716367486984) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 134154512793682) (lf 3178765) (lf 3178765))) (node (node (lf 98966516727957) (lf 7526983236581629083676) (lf 98966516727957) (lf 98966516727957)) (node (lf 17114325175) (lf 7527091336166825705524) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 1062930885315297292) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 16510779510) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798358) (lf 8855364982673246896156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 130306155323595) (lf 9371900862525073948744) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153054011731837136) (lf 115458251046926) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3211639)) (node (node (lf 8707709976289488437388) (lf 7379472340983537303592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 133055538430163) (lf 909815645347594260) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067229403) (lf 135249997512726) (lf 139105067229403) (lf 139105067229403)) (lf 9371702673355143708688))) (node (node (node (lf 43432789811215) (lf 7527055291976643887128) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 7527172396562072010796) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 78074452492296) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375385) (lf 1125991174495420454) (lf 3375385) (lf 3375385))) (node (node (lf 118209782210711) (lf 7895963154052764991516) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1125990076192342028) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 1319065) (lf 8043537107742221467678) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929465414) (lf 9298239993616737894484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664330421) (lf 81367216111636) (lf 139104664330421) (lf 139104664330421)) (lf 3391869)) (node (node (lf 3288670225) (lf 7896017203845363302440) (lf 3288670225) (lf 3288670225)) (node (lf 65426915254295) (lf 111059332055066) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067245757) (lf 16375906330) (lf 139105067245757) (lf 139105067245757)) (lf 7379508356586416799760)))) (node (node (node (node (lf 1630351) (lf 6641530511643681980440) (lf 1630351) (lf 1630351)) (node (lf 101716973625493) (lf 7822338313941447966760) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 91270270042150) (lf 1777753) (lf 1777753)) (node (lf 140204578824383) (lf 134156391399450) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 82209907429036952849072140) (lf 8043618169236979400728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 9371909854331165917228) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 1107975677414391816) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1998898) (lf 3490079) (lf 3490079))) (node (node (lf 50029859659795) (lf 8043591149838238384156) (lf 50029859659795) (lf 50029859659795)) (node (lf 47834058006599) (lf 7896125297933001785398) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554371571884) (lf 738672811790483470) (lf 138554371571884) (lf 138554371571884)) (lf 3375445)) (node (node (lf 1333096279248805896) (lf 9371765731446508404766) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5436465169) (lf 725157614727577612) (lf 5436465169) (lf 5436465169)) (node (lf 140204310421719) (lf 82466727739414) (lf 140204310421719) (lf 140204310421719)) (lf 7526956208386795044880))) (node (node (node (lf 110512261177481) (lf 7600770210677578252312) (lf 110512261177481) (lf 110512261177481)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 134154512121889) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 135250937036850) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 8855392002071987912728) (lf 3422773267) (lf 3422773267)) (node (lf 4228309039) (lf 7822320302841473335342) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 738668413609689100) (lf 17114587355) (lf 17114587355)) (node (lf 3359023) (lf 16376217674) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486237360156401674) (lf 9150566947541339553850) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140203773255855) (lf 134151425605646) (lf 140203773255855) (lf 140203773255855)) (lf 3490145)) (node (node (lf 164930771091501) (lf 8043708244528061857822) (lf 164930771091501) (lf 164930771091501)) (node (lf 16174948497) (lf 88520215904270) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 9224119716864478986262) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7379409277394614468624))) (node (node (node (lf 81000834017446539126980612) (lf 7895963151853741735960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639529) (lf 9371756731943835041836) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 7453115184498247565320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 15973253230) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519273109) (lf 8043492070646436053020) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 516153) (lf 7527109350565335220276) (lf 516153) (lf 516153)) (node (lf 729169) (lf 8781325796003048243212) (lf 729169) (lf 729169)) (node (lf 3473729) (lf 1126035162611531894) (lf 3473729) (lf 3473729))) (node (node (lf 855771900802154638) (lf 9371900838335818137628) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 130305886871693) (lf 9298239987019668127816) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 135249460641806) (lf 16577896691) (lf 16577896691)) (lf 3375481)) (node (node (lf 12819226791) (lf 9371720700947792756776) (lf 12819226791) (lf 12819226791)) (node (lf 5704933397) (lf 134150350970900) (lf 5704933397) (lf 5704933397)) (node (lf 140204578660539) (lf 1126029659282030614) (lf 140204578660539) (lf 140204578660539)) (lf 7379472327789397770256))) (node (node (node (lf 9961448981879765196810) (lf 7527082313574408159256) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 67623924949019) (lf 8043681230626878980140) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869901) (lf 81372987424776) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 1062964971921096742) (lf 3490073) (lf 3490073))) (node (node (lf 48932092846101) (lf 6862963500321660567580) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548449) (lf 9371900851529957670964) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 8781397853597086302220) (lf 1990887) (lf 1990887)) (lf 3244363)) (node (node (lf 11544101029) (lf 7379472335485979164702) (lf 11544101029) (lf 11544101029)) (node (lf 131405666967755) (lf 88520619204628) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135041812513849524) (lf 134151425654804) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3506557)) (node (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907527) (lf 15839010842) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664527037) (lf 129753512460314) (lf 139104664527037) (lf 139104664527037)) (lf 9371756716550672252944))))))
set_option maxRecDepth 524288 in
private def p23053 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0b3416382e6058a2adc6350ab5156631a85588aaf18d42ab411382ee044a087c177021d182e318860a8b8718cc2e146258c5e18922e0c6330b8116fe31985be8b7b18cc2de45bb8c6616ea0b2c17302c9188e31786228c4318bc31046098c621822303c6310c0d181631886048c0718c43014067855e019a36ec19d05e21b74358c7650d611b8e17884e71ea21b8a36cc6d905e10e5617886e50dc50e461ca84ed07211976025865c9faf158c28046bf8f0a1afa7eac5690a013f4e0e781b68c7f18fc0024fd1812602027e7c45707953c8e791818e8cbf1cd432f4fcd88020c9231ec63d00091d6e3a3875a9e0f3c1c0c747458eb21d12779cef306813f2e30785d09dd3011c7744fc9831e190e00286430d513f1e30787590e8a14aa7e2c1d90c753f0e1fd8fc1864a1ba600286e90ede18e27abc76f1ead3efe11b863a9f7b183c2954fbb87e60c927dcc00d00bd3ede03b807913113bc64c388088cbb02e40a58083000a3bc432e469782da032c12e81068d03041c19886970d013ed601781f500ae3e327d9c56d0a013ec631681f90aa13ebe294833d0e061d227d6c4bf0c493eae15986089f530ed424984fc8a9f18b42a74fa782ee03d40b34fa5877a02aa0a4c17502913e8e14f85f086cb13a427683649f4310dc26183af09f93e162738f8502b53dfe0b68291023a04f2350c15708ba3dfc3504f9f884e03940814f9d82e2016424681409f3705b414d805702813e062b183e907ad2d0e1308433139f139c7c08102936310ec08746fb84be067a34bc6e50df519a606584890d6d199e3a086688cc307ec1d5809e85bb05c403b84b7013e198433387850ea61a5c348815905ba04ea328c48f0ca23e1a349c7410d2525062af850091cf26c44b68941024a239a4d8c9cf1362046c5a14f998a1a079a329c6530d411c063808550939f047408c89ce9f2f14142a04f9382da3e4a7cac42b02da09840658f93820e1a3409e46518d2619443bf85f28d671d4c3594f7b839605fa35bc16f1ef5192e32586b703853e4617881050dba19ee3b2867a9f1f1b741784f8d82de041c0518f8b8cf61d9433247258ca21c92367c7850d9d19fe3a0867e9f1307c42a84f87853e05027c2cf7d0e6d3e0e2738f818cf61d9439d464f8c9e199a7bfc6530e653df63c286969ef7041c34681408eaf162c360876f0ead06960d281809ef31a9c36282129eef139c2db864d0e753dd611480d700720602335c6530cd53cfe0b68f3e9e8f08747a386788d1b1a343bc86788ea3193c3a846f78ea61bda35ac6530d691b2e32586ca9ee707ec1d585509ee30a642f94f6f853e123c2db85f30ec21dde3bc87769edb194c3404f6b809a0cf277cc0c31df13da61e68719800a1c643a3863e9ecf140c2a04f6588a60f2a7b1c62f099213f224bc497028d242e24184a7140d23fe47f8293051e242a47fc8ff053a24fa2c3c4250c56095c15f85870b6b0bc42da864d0db9281e50381409ec3139c78a87830e6d1b2e365821c9ebf07fc0c881ac9ebb0a940a2c17502893d6e0ba82a505960c1a3b1c2d30ec526ce4d984709eb315842804f578dd20c8a5e9c49906c5157631a855c97a32f4c5e883068db71b6c17849b387a60f542b48474930f26cc03c8077130d26ce4d9807515793d267a482f082c305cc0b04f558f061a2a7a9c425140d3d4632987428ec70644121464d8c9a1d8a503c4e70d1a1de439c49e3940e0b1c4f14f359e6a04ea0dec2f1037a1b6c7a7c7790d6d3d0e15b8f4280cf05d42508067028d1c863bc87208e7f194439f84e68e171d043854f4d84a216247a5c2f11e2a3d2636c87838f0a1e0a338c76f0ce1396e72d84551ca53d0e14682510422086e1788f4304353d1e3bc86ca9e8b08741788f438d961de436d4c1d8886170238bc7170d0b1d643424ba7974e2e941834c1b983630741834f4182f606ba79fc141043a1a3c366c7650d993cf62b285009e7714342804f3985520814183410d82ee04320afc17302bd3cde1da83369e6b1a4c17886510dc13cce24f860a9e63087c797c1a303013cb606b8f2d01b93bfe77f86709e5b1104795411182ee11140884f2b82ee044232dc65b0ede1bf2351ceff0d453ca637f87169e4f020c78f86ea9e4b14142804f2381063c863528f1f8eb2197230ac6270962185278ec5030a013c6e30b85030b593c662828e5e9e2f189c25a86149e2b189c30a4f138c52123c17881410db63c463bc868c9e1f18b42a7870185e21d443a986de8c83000c000812f0d0e190438083408ee31d643b84f0d839601a2394c7850e511c363c2870c9e1708a40c146738e8e19ca783cf0706411bbe39a86ee9dfb02cc0068ee9000a3bc43424ee981663bf2322c0050c87191432146ab9dd20c82324c6490d551a0e05c814b025e020c3418f098ede196a31dc63b031d3c1e37787350d513c1678083249e070fe41928ee31e031ba477fc76f0e291bfe3ac86fe9df708dc10b476d8c6a18c477d466d8eda19b277ec13102591c6e39a871a9df7073428d4ef9879a085c38d87350d8d3bde0ed818e81a702cc098800d01a518ee351863b0d82085a32bc76d0cad1b163a386c49deb0cfc779c0050dfe3bc63ac863c8e071cd43814eef809e0d02776c36d1dd70d041928ee98dfa3b9e3b786e8882b10541ec4ee58ede1a8a771c0c10799) (ReplayFast.packedGroup 6 0x5dc4ff8889005a200284cc3b3213142ee0e98182a1730dbc7e050b783f60eac2a750b584c210cc0828f8b9f160282859c075058a056a858c3a5090a1cda7afc2651ebd42be13085b29f9f03047e750ad8a163cf2855c38b069142a61fd83c8a14f12f41c950a589460512851c1cb036d428624a8608a13f06dc0dc81c9038a077c183509b8396426a84ec3b10a6e06d40e281cd0ab9426e0da81b72082422a84cc201011602aa84bc1cb039a0d9a84ac4e906cd177e25f85df0c4141d616c82d103710b4e1699074a01f0b6480745e98bca17a42b0860a8a8315042a490938406157283dc4bb20f542461338242a11f073428f508b83963dec843908b03053f6e2298fdaa11b30542f85089836e06d40bf818321120a84846508b8542422a846c2cd211707fc1835089830609ac0bf41a983520602843c1cb1ef609ac0c150858776156a807c4c9201d19661fc8658a10711b47ee508183720a8c0da507f83c606d283ec5070a9141ee21b8fa8a0f30dc41a05077839e01b232dc1b920ee06d207bc2d501ee131c0b340838682196c0415077840a0a8c1835075859606e2839c51b0a3a0ab424f86068a6f0ec429b82030ab541c628f906f8a3641b61db855aa0d710d4834c4c309f916ae28186170b55419e236834aa0cb0b3c2608162a0c708d405d86430319418610081b4a0bf10e42e0500189ae138427185c9057a400282ec4170ace0f5282dc2730b85416606484270205415e079810e85af131416b45a7898e03dc16a816285af0b5c2d38620a0ab0ac428b8608a0a7111c13a8112a0a3083c057504f888e043a826cf590c15412e3468102a093111c2e1504790a627d406588ea8adf15bc28050458aca3c72821c1e3202541060da82cd036d1db6249849907ad07f63b681fc88d31db42344fa98eda3ea27d0c76d1f411b963b686e49eb71db47ad44fd8eda13f2183c76d060d40fe2ad85570406071c0da503d88920da41a6503b83b618ea81cd02313992ae608d893e956f2adc55c85c7156940de0cc8180a06b0b2430950338ce603b2818c4b905921b8a410c8d301ca2082817c7830c2525f64668985023a25f2816c13f20571984814c64f0d21409e13084330b66153c812c7510ecd310e11a863a8edb1db46215023968204644b550218c9a1cda341c04b0d05407e0178f8ca03b0dbc3558f6aa037055c32984e69feb06647fa50198296020a80bc3cf07d540560ed818aa027073c0da4c158eee1b8202fc04500bd1db63b68c148f171d443c5501186be0d22387c70f0f15403e29f8624a01b09a42e042ab82e21ce439b864f0cf6028417381068287050c0a382ab01b5402e2488474a01301041388112a00f10f421a832aa00b1ba4190500386da0cf25f3cbe717ca0c1a800c5f11fff1ddc36d4ffd847202ec10b412b8c7e1a1c09541fd855207f4183424d8bd2178c24a824c97f72fec5fc83069ff70edc2ae4ff98882043a7fbc2090ab13fd610c81809fe71d6c3534ff18c9a16da7f7c0bd07fa08f40784fed87f20c8a7f5c2c71e933d243094fe984d606b27f3c00b191d3f96362863e9fc717a42f082a70c150936156860a8493093417a82488d4312b435043e787ce0f5a7f0c23d046e34827efc44907e63f72234c46308d213f27eec56907b13f6e1a08fd99e520f2a32cc4550cb13ed638c83c89f6308f40c74fad84c21b8a7d5c67101e108ee34f82f0846708ec11986e29f4f3cfc3094fa58c8a1b1c1094fa38e0a0cf27cfc0090c8d3cbe1108f2e9f2b0ee40564f898446060a7c3c4a3056605227b8c7611edf1ddc2f84f578016320232cc3411e523cd202fc093000e18f432c805e9e9b14147ac4f3f8e7e1e3279ccf570c713cd622a8ee29e27153c5a1c7510e71281e1618f4c8d0310c434046a182d61a82485c16d140d1e160b68f348ef305b4485476f87523ed216ec39f05b91d960b78b428ca305b43284763852e3cfa3acc6291edd1d4e13287628e8f05b47894669885a19a23a1c4891f291a5e21686968e8305bc7cf473d8c523e8a39dc62b1ee11cd63168f888e6305b47c346e584d63ce22dbc62b0b6d16c631585b0827f05b409f413d82da04f209dc16d027505060b681408c23189c30846138c4e184a04ec171013916ce31585b28bdf18a42f740a382e2028a04fc171013d1536316854c8aa318b42a8410782de041a080c16f0201040e0b78102820b05bc08245f38c5217ca2f6c6290bd917c631485f08dab1b9436a46958dca1a5237cc7410e611b5e3a086f88d3f1d0434f46478dae191a364c6d70d911a2639a86888ceb1cd433a470f8ea61c3a384c7530e111aee3a986ba8e571d9439547238eca1c8a37ac7650de91b463b286d08e5f1de439747078ef21c1a396c7850e591a1e3a386868cdf1d1c33746598eb2196232ac76f0ca9139e3a184e68e731cf427347378e76139a370c73909cd1b7e39b84e685e31b8417846378dbe0bc2002c6370009191e32380048c7318e4002415782d6055a0acc16b02b102860b880a082b705ac0ad4f7f874e3ec260ec4c71f4d18be3178fac8c6718cc60e46318c623eaa7b9c1791f4926c60bb89b08cc305c43304f5189063dfa799c62d1ee5125e0ba849697a70ed45e946358c623cca057c179015d02a60bc80a8815b05e405640ab82f202aa0a1c1750285051e0ba814682cf)) (q (ReplayFast.packedGroup 6 0x109c21989c3138a272c16f84d311ce14cc3328b7f0729199627c817304ba096c4bb898d0aea416a299c4f9060605cc3c787810c2216042df85711399134e27c83030b2a170216fc17302ea0adc15e89990b2e239a0f0c1730bca04640bc87c30522211408a816902ea0b7c4bb802d03ee097426988e703c2272431683ab0a660adc4cc859713961bec0518ff10cc91bee12e81f7005a04c4083867d0d661bea299c25d03ee00b417890cb0cce43f20f0c17902e61f0c0b484fb060a156429990ff137e023c4c4839f1f6e0ae45be81e089a7211412e817902e604643e181f7005a0a440b484fb060a189c15e90cb072a0bc4098878f0cce028c26983ab0c262724290855885bf05cc2f2811902f21f0c422811502d205d417f84f521f626e416f825504c2096c4cc89cb131a08ec4e483ab0b2e239c88185810b3a271425886110f1a1cfc81091078ae6182a881c4f9060617022cbc4f90606165c2e049b98bca04640b9811502ea26e415c82b7057a26244cc88e703221dac8809103220b0c0c17c8244a207185c625510189de0be4880476b89de0bfc27a82f90c12182c3b586250b4a3d62880c6250c4615942f350ff89f60c1429a85589373179408c817902e61f0c4dc8b7f83f62dfa4dcc5e5023243ec0b98291022a13e40b483950f0226e44c690ff1396416c2b99021139b17c44e650ff8bca04640b490fb052217aa4dcc1690bca046487d82911f1e19ec42280c91372041a87ec131014543ee0b9862d16ff08ec4e449b98bca05cc08c884502f21f0c01789b9005213e427d833692d301441b345e5908a05e40b9816902ea0bfc27a817711be1edc15d85e512d6182c4b485730ae2247c06f895b051a096c0668b7f0476259c0fd8f44a19700b40fb90cb020d25a60ba817311be0aec42284fb060a25a42ae896721f609e461950fb82ea05e43db81fb0866098487cc62b02d217aa496c0e1030a092a3b5c53b1eb117ae1ca876b0b6d17960b9817511be0aec4228293125a25a42f58261086643e42f2862902ea05e43db84ef02d213ec18282f90aba259c0fd83ab072a1dac2d98f0f0b02148431250f9822a312a496c5eb022a24b487ac5e5189524b62f584f909de0c0c17c892d0c4216fc2b085e6925b17ac0b9817511be211408a81770b1a165c2ca892d01f2038c2f38bea84fb1b3c11f411589de0be42e281150c42188c281827d1073163428045cb81c62fa213ec11509ea0bfc2e2860902e605d413e8839024a04742e588e49073171427782f90c421604311817902ea24f487a883902361ec41d5839f127614cc49950f5904610cc13084f505fe17143048ab90c52114422586dd82d21b724d6c17902e61ef40fd89aa927b05cc0ba89ad023624f255cc17302ea2ae241cc17902e61ef41d5839f135614cc4d1482382e605d40bb8823023620e213ec5c509de0be408a86210b0213d417f860902f205cc0b484fb060a05dc2ae90f904fa26a44038b41113e2cfc59e8629053e098421981fb21ea19ac7b6839502a2053487bc6610262040a13ec17902e605a413d827d108a04644e589cd0f8643dc4e450f982f205a40ba8177127225ac4b487b7105a259c13d827d21ef18a4130843303f616d287ac76b0b6543ce4b481191395408608c848f139921160b9817502ee211408c882c956f18ac13084330dbb40842d9411589ea0bfc2e2860902f205cc0ba84fb060a239c87885c7100e045436e81fb18691b760ba893909ea0bfc2e286091682123c14f8173135212e4164862702d213ec18286dd072a1e3c78a8581156e30d62ae8b3c956f05a40bb889f02f2201c27c830307561b8c21985c1167d1b760b989a909720b240bb889f02f2201c31384f9060605a412a826104b62c3c59f8ae504762cf41d585c121d616042ce8b371e2a2cec2108f3e847713ec182855c822b13d417f85c50c1205cc0ba88e721e2171c27d83050a42156459e8525022a2ada0f0c0a10c9e18da08ac4f505fe171430490f10b8e13ec18285210ab22cf40bc880703f614943078173135205d449c811516820a7c25c82c902ee227c313816905f207840f381850476282c0c88b0f01c6095436c86cf048108ee0fd802d04ba1b720f0c52102f2201c27d83050ab22cf40fd817512720a7c0bb889f02e626a40b4807303c208ec614863b186908ee07182550476056a878c17302ea17342e490388b8f05cc0ba85c715732ae44d750ef85b214ec0f3850b0c4935fe1ef8d7ea1db108c25784e6a1d709bc2ba85c2a1d3081c05750e7809602fc32350e583ca06e2871c0c31ed1020e1b881db010543861a583ad0699437e2b085f50bcd437660e843b01ea0bd408750db8a5e0ec42ad50d986e23bca835c4cd0c411db61d685690eda15a47ee906b07ad2eb686c8045009a2eb286ccbc100922e7a7b3c6171ecd435e07c8023083143561fd82351df12fb65fe8bed008e2eba5f6cbed218b4314869c17902ea3c3460c4bf582f205d40344bed82f205d45fa8049009e2e8c7868bec97eb05e40ba8bf5008e2eb47868c0aa1a3140c867c5670a01433609e81571efa1a2a865c67b1f1d43268258140a18f12e4164815897a30bfc181830505f22f42862c17906be41da20ec4f909de142c286841ca18702d47d250c185720bc285fcfe5042d2e9e18182ff060a0be45d350bd82f2) (q (ReplayFast.packedGroup 6 0x14022b7c4fb060a14ee2af8f1d0ab514ce0bb889f02e626a42cc859b167603e40728be489a713bc17c86210b26250211dcbfd04762cfa227cbfd02e605d481c4419857a1842170c04f08aa438a160c1cd03650a6608c891e847705cc0ba90f283c3142c28041918a0625020c4c56708260f620adc38b069905560fd83ab1e25054e2198fac82a3183c2c5414f86be0d2a0a6d029014504ce0178a6a823f0974865411584c210cc2da402b97fe05cc0ba82ff09ea0454099802b024a04740a781510a420534473811f057a182430988e50f0e12041498f6e829b0544290814f02ea04cc015812502f205cc08e87ab047623841d5862d02d20bfc27a815302aa42dc3aa873f090211f4472814d11b505560ba817902e61eac29d8539119e023c46c8079178905460b98175026600ac092811d02ee206427782f902a2055431285a30b4a03e446e88d301ce2fa20aac11505fe13d42f48c4a82a3045417f84f502a2182c87a84f505fe182c880415382ea05cc0bb8819084e10cc46e84d311c505460a78175026600ac092817902e604743d5823b11c20eac0fd862d02ee206408a816902a2239424082930be21dfc39f842d084e10cc46d88dd11c615d426988d111ce096c800415189ea0bfc7ac8608829f04cc015812502ea05cc08e84ef05f2129c25588dd11ce056c0ba81330056047409281730952236425588e705fe13d429c814f05260a3447288d10ade182a0a7c02b0266049408e817302ea12ac47384a911b214fc46782b90a4205dc40c84a711ba134c471826102f21eac11d88e1075607ec0b48f0e805705e40b984fb060a00ac3de81530266208c0a7893d086605a40b9817500562354241815102aa239c255873f0ed209842db41558266208c0a7893d02e605d401588d5090613bc0b482f902aa06243128581156d062627d83050aba05cc015852102a204cc411814f127a10cc0ba88d5090605a40aa873f0eaa26ac4d6854e82ab04cc0b9802b09de0be4253844f0952269c4d181890a7207840c881550c41064630b819083c30e1461c419189f213bc17f84f5083215a42f3814d07ad062627782f902b718942d181558b3e14020a7c15102e600ac099817502aa056c0a784a70956269c26988e682a305cc01584fb060a18b40a8415b82e600ac0ba88d50266208c27c8303085a109c4d289a709a6239c11d89ad02b617042e190eb0b3a15c44c5898f15720a64064825b05861d1a0adc17302f21ef40ba88d509f613d4028805906ce26820aac17302f21ef427d830502a70eac0a8414f826605cc0ba802b11aa120c0b4873f0efe053a0a8c55d1355053e099817302ea00ac46a8483104604540b9817511aa0bfc27a81770e7a26bc30585710ae6269406f80cb17b900ae17f84f50056053c2f48608829f00ac08a90f4823f0bfc27a85e8805705d4099811b09f60c14015855d127500ae0ba81330236208c08a84f9060605cc0bb802b023e053c49e859709a6248c07c80e317d6185c2e0414f8a4205e40ba811b0f62243403a83ab03f618b4256882302d210cc789817902e6053c29c808f1789047e099811b02ea00ac48681790f6212b441184ef05f218940a88581127a10cc0a9814f215e168c2d2875f126e248c7be80eb216500ae0158133095a046c41184ef02ea0c1417c811f0c4a16040a8893d0866054c0a790af0b4643bc2d2875f126e01cc4918f7d01d6056a0a9c133104610cc130817902ea046c3d883ab0c5a12b436e415182ea046c411817302ee165c269892301f2172a08fc17902ea046c3d883ab0c5a12b441181690a4214ec29f893300ee053c08f893d0b2e134c491893701c6109c7c2411f8866047a0a7c17505fe13d4240847d127e24d40a6cfb30c15047e0bc81750f620eac0fd862d02d23c4a015c17902ea04cc08d87b1023e048c411811502e60b841648151029a0b1416088e7121a248c87f8597127624f41d590b5005a00ac32288ed0d521dac0c88189220230bc30b91048267078427d8305026630d209cc4b9206904de7b885b6826705dc0f0889f0a662cfc21982610bca05d449c8179100e05cc4d4830302d20c140fd83ab027204d414b829b026604dc5728a711f1a00a40168f41141504e60bb889f02f2201c0b989a902a2053416282c1216a2ad45878029005a3d7c5054135829e0eac0fd86e305e204d409c86670cfe19840a58102829f07ec0aa8153029e0bc4333867f21ed14ce2f281e102ee227c0ba8179100e05cc4d4811509f21bec299825d04aa096c5058b0f15ca08ec2cb8b3d11ce0eac25c905b02ee227c0ba893902e626a40b485750ae62cdc8118489085a42322f2c1e102e626a408a817505fe13ec27a83050c5a189c3148b81167a239c81185590a5a4132299c1e112ee1bec2998177113e05d449c8179100e05cc4d4811509f20c0c0b482f10db619fc3bb8665141600b434b8b370bca170a332c1e112ee1bec2998179100e045411d866507562cf24bbc173135205d416482c111ce165c58746fb82ea078449c817313520bfc27a8297053e2b9488390228ccb05dc44f8175127205cc4d484f902d20bc436d867f0eee416c2f28b37091210b406586e3029e040a2f2c5712046123c2f8453382f2201c0fd823b1679078608a817902e605a40ba88450bca046414887c303c2134427084d7085a) (ReplayFast.packedGroup 6 0x46c4c548df8bb6237a470c2a72149237e153860691b70d34870906891b313a427583f091ab13cc27b83f091a7185c2f0416189820582133c267021d233e0bb817501ad07560f1908083a307540e88306913f12f4821907707660e4a422c455067d20b605e90a890471ef41f548078e063bba3e1cee3207a0c923dec49109320d2a3dbc43f0b750dfe1bf835906911ec6192903d07991db623690670eda0d323b7c455009e3bd23b5c27703b206e23b2c27f08ae3be21aec35d09f91d7e239802a8eb311b4833814f06ba3f8a3a3cf2b02221cf621d832a8e331c641e5415382de054a398c62720611c9e3138a06843705bc10d415582e2055208ac16f0229047e0b8811e8e43013485c468182de1a0213dc25304f51c1e0b78ab68e030e6c87646fb82e242c232cc04f0cb11b76166908a8d9f10c43b746658c561d92328c29f0ca118c612d90588a6715cc299448184e612022f9c433215d17c60e690888bdf099c82b45eb8aca3c6a2d5c5650b5517a60f1907c8bcb123c39e45df891e1cc22ecc2db20d5172e13a90488b8f0efc82845b584ea413a2d2c2d10bbd167e24f90548b3b11148044597894618c22bbc44907e60f622bac1cd030511e6158849b0c1111de23c84e908ed15be21785b28a670ab413785178c0e13c42e1448b892a181a240c43f0b85113e15385d90c0d112e0b7825b0db5074e0e9817e883307c42a7427b858e109c0738589030e041412086cf0ced08ee2e68418843710cc1308f90826b123c2f9402b8056311413d8481091604d414d8297053e29c45728b410aee145c59b8315166104d613d8173091626a40ba8bfd0056311486f844b11ce0b2410d823b02ee227c130843302f2201c3158169026a29c40fa85ea826b09ec245816917fa05cc4d48179100e12040bb889f043608ec315826102ea00ac62290df0896239c1648433026a2cf425c85130a2a113c598848f0be60e9460a448b8902086c13d823b0c5600ac62290df17fa05e40b9816902ea13ec182884502320a4413087c30896239c15e848b0b2e14cc22790f120421cf43ba87810ab61e0c1ca852103de184c4c484b50a6e26fa299cbfd04f605a4015821b04761204148884504c205e40b981190f8605d462290df0896239c15e848b0b2e18ac2888513137a25f402c81f50379134e35d81c0891718ac0fd83ab0e01120610d827b047618ac0158c4521be2ff40bc817302d205d40bb89390f6e20b446f843304c2112c47384b909020a3c149828d121225ac48f85170aee25444ad8ff121611206240817302ea09ec46f8bfd0056311486f844b11ce12e449c82bb043608ec0bb882d04c210cc0bc87b70c5605a487c81f503f6134c4848597089e14542f789510eee0e9424586e089a705d40bc87b712722ff401581f503f62424289859689032ff413d8175127209fc619444b89de0be4228427b8056311486f8bfd09de05cc0ba82f904f6112c2e688e708a3188c0c88620889700ac62290df189109ee10d802b17fa05e40ba8823127a10cc130827b0f62112c22889310b6e1d843b387770ea23ccc49d8511157212042f6445182e605d446a84ad02f21ec44118261086618ac0b483a508fe3dda225c17302ea09ec46a84ad02f21ec45fe8823043624f413084330c5605a4225845112620e947bb445197fa112c0b9817504f6235425681790f62208c10d893d086618ac015816908a21d843b487770e7e0eac49d85110a2a2ae447f85f288a32ff4411821b127a098421985b684f72ff4411821b127a0984219862b005605e40b981690236120c3de827b1572134c22c84510a66268428889ab07562d0c7994533874a0164370870706a9134e0b981790f7a00ac62290df17fa05d42db87670ea23ccc4d585110a2601c44d0897d00b62ed213dcbfd1046086c49e826108661d6210dc02b188a437c5fe830302e605d417f830505f205dc10d827b104614cc08d848309a6239c2b78ab90b8e0a7c2f6877b0d9a15d44d280cb17c2037c1148c1a8aeb05cc2ba898b0192096c10e456f82e605d45fe802b21be09ec299811b09a6239c255862702f21ef4241882302d205dc2b8857301be26944c5842d0196096c2b7453397fa09ec411802b21be05e40b9816902ea05dc3d888d509a612b447386270a6615c42b980df126a245423e842d04b603342b7cbe108b2115c5eb83e1029e1c9c3908ba11eda1b8404d81068a6705cc0ba88d5059212b427c83031572171c24085330bd909ee01590df17fa13e4181817302ea047409284d311ce173425582bd04f6239414985ef0a671dd43c1861105bf16042e0427b82e605dc0ba88190ae215cc06f88db11a203345f0421b89f20c0c2e08bfd0a6615bc2cb862d108a00ac62290df02f205cc0b4817504f6046414887c305be07ec26988e70b3a43c413f85710ae6270c4c680cb04b6086a2cec17302ea2ff401590df0232134c47382df0522160442281690b3e113c81085f30eea1e043c183950c22095425889990b3a27122cfc17302ea05dc2b8857301be270c0658be084f731145fe85330ade165c316802b21be05e40ba87b703f631240b9817517fa00ac86f84d311ce237c15d884502d209ec878827f0ae215cc4ad891f04b6033410d456f988a15bc881459782e605d44b381191391162e28483328a673114881855f0a66)))) (q (q (ReplayFast.packedGroup 6 0x15842bf8579088609bc2e04f0189fe0d2c1eb83d90932236e21a88da9df3124421a84bb09f93b6624883e908e53a3e0248351067d33b622382750b8126b60228bfe82473c7c7e8406d817a26b4091800f001633b403686e90d563aca036c0bd0246003c00589ad19da048c0078235017a24f46a9806d1a1133b611a80191246354c0e58c62935b048c11a80bd135a01b449e49ad8246002c0078235017a3a3c00c89ad19d93a3e6248c5899af14244a04ba184520602091c12317420fec05e8b0f0c921b2405e8cd69c8b0864682d03720c52e865d08123046a02f449181cd1d652e860918235017a248c13c81cd0396007c5d04c438a12398a587c6f10e3a1ec2234c56908d11c9e2588726908b0304422493b809a24ea0aac62d02a9020e02680828eb315a43ac46518c52194239ec4450e790c46333809e824737c4090c123003a2c3c090804b008e2f1484d8cc48243030c1888120984b002c00b8c96961f048c0618121003a34e40258310824704840918c25161e17c47404b0f8242048c7154121961e00945878121188634140e58bf5003217c40058cb29a0b310c090800b001e030c6828c5b18c6354e11a8d4b839a259e0c1896702fd341600c8b0e99f707641604c43961e048400580c3188600646478ccd846a31264d58c989887048461ac00f19e12f260058c96961f2c3c090800b001e390c68381cb17ea005c2f88cac961f2c3c090800f01862f240e590a3036a09dc0ec8c4319f52f26090800f1a0d2c3e090800f0186389c6768235135b26ac7224715a13a150a365c5f50bc1048609080250d96030c75b83fd04722c3c090801d1aa51b2e090850b0d961c5479e81e11db11b2e00e850b12823572090c0c30d9604844d6801f1d0e0ff411c8b0f1a89048636581211d6e0484061801f179209dc0db82790096011c6a081cb19991b2e61a89ad0a12007c2808f3d0abe1b2a61ac9ad0a12007c11a80c30a02157c13c89230096011c69f81cb198926b64d68e78967b073478549ad818609e40238c371a0a390a498c0c3122a0c543b746e9846a312213cc64304f11b2e74787151a9509e611a89a71685048e078800b0022030c11a806d0d521b1c0c7818d042e084c0f6827904b2067c36586ae81e30fec061823501e224c409381230dd103c611a83fb018618fc87180f116851c560618b3c82430ff406189ad186a1b1c7fe8121024e19c438a8ee29dbf073476f4bc996863be40258bc91a82426c666412181863fbc0908c349dff3cac27881469df3003c0238b429deb002c6504eeb8742242a28fc5f50a3d346e0e68be98bea146a4a8c56117d119ce6f881cd1c2d0c4635583fb06223ed2092c14b03b62542078c673024a03c2498c3fb12623b8a069c21901a533ee7138c21213633ea682d09b1a0d33967a3810699af08d41098217168308641088181033206324c7cb411a091aae18c8313131d0c4618786aa80db1bbc38d806d062220b261ccf551e2907862af81e0913f227c0a749ad9872191208bc4551ddd034608b80d082a33fcc0a843c99dfe0f22317c4ff0bea437c2f1907105ee18ba491c9ad036d174649185d099873f9477d4c4b839e3f4c0a7835f0bb6147a624d0bb03a6259e10c819912cd30e61fe86750e363fbc09183cc986b0ff411c863f21c619cc36280f1024a3ff2613c1cf06be1472611c5010ac2398260dc04b17ff190c77b47178e2e3ba24e5c5f51396437a5f5cee51ded2fa62fa857e97cb2b94798830697c308dc77b4ba19ab601146874b81839a05fa5bfc1cd20fd2df60058644908b11547ec8844968708d485f4b418332074a3afc2f909ea0bfc144875e967f013486c4b0f8096052c587863e967b115c13f812f8096052c097863e966f3db43c74977801e25da598c00f1a352c3e33980f08d0709fc3414ae583923e2255cc04919c916862d08500956f08f477b4ab583963c2a505c1cb0305281e2be847988f215ea4e6c23d0319272e2f089c985a218924e2d09b03962fd24e1c1c9044a060a4dfc26f20bd26f611a8fc8937308d47d249aba02626ac7e949af847a362a234c4fd08d20f941e8495b92b6085a476c04719850d66476846b08ca0d62097c687025d26b60da89ab84ee3f12476c34d11da0d2a4d4c2351ded24f635486c7127a063a4d3c76b031d269611c8150908b013c422493b86de3baa374c93b042d1ad61e680f1024a085a355c6e900d90cf6355833c833b308c0ce8c270d6a139a4d1d0e706de1c147b549a18e0a400a4ccc00f19dd18360228d268b5b18342d6498f80da3c04416498d854a0abc0db498b801e004466b49899eda1e024bbc0470c8925ae022864492cf3de40c6495b825e1a2436349519e4e0c8249fc3e307a124f63b582168c1b183429547c3846a1f0a49dcfab0d811f0e07886730ce21bb438a87c292733c141e449378de21c743e14933865e0c82498c7151df219c409080f08eaf08e43ab49238d921dca1e5c71d0795245622a804f0e3118d631a85e6921b0fec19248ff87f63c14416406d87f60c8a034c06900da12840a2437d897a402a1acc35909fa0df41a448ed87060d62473c0691f2a01ba44fc35f113e4042472c26d08763caa471c4f307251cc60b5873091a300b43fb435d85960c1a1acc35906b90a66471829911a204744c64299824a0a62471c91515ca) (q (ReplayFast.packedGroup 6 0x31c1218832818f015418182f907e6090c0bc8175018e304c786838d046a30ca1c6cc1f17de2ea405d8007008e3ce2192c321003a015418182f9048630c402a8be3184208d42bf80c6864301545c5817306422e340bc801d171e13bc18184fb05f2090c5c8823509ca11242368b95003e2e4c305808f06d20e3432183250dd61bfc777464380aa2e2c1f984010bd62e72305c01d171e07640f2818f17361aa41b6880689cb01545c5801d171e2e4411a8321171a02e40158277042e1b047738ee509ca007c5c944e582f205cc0c781d9011e0da47dd8fdc864301545c5801d171e0c0c17c8177172e02f4190802b04ee090c5c88b8d046a085c36484e5172a007c5c983fb161d139605e82170d8e1c6c02784551e6a256c0728892864311245cb801d171e01545c58b8d003e2e4c190827721aa2e42190c0551716007c5c983fb003a2e3c22481b903b21394190818e89cb01545c58235172100d632a803489c702cc7cf43238c86062a190c6a31dc50b7605980110c8d015602a8c32836323f440e80cd1209031e27c830309f60c1419a81ad2179015641e84e302e605d40bb81b100aa02d45ed80c701b20f3c07c40c789c6008402a80b517b60c0c17c824520ba0fa462240558606008c00a8305004206b400d860b0afe2fb40b9817700aa0fcc07c822f018e3e9410c81811825031e06386c10426086446784e4818f3b9c190800b172a0dbc5c2405589f613e427180230666005430584ef00360e3c0108303060a06b42bf8bed02f205cc0ba817706463ce437686c50e16105c07c8a13101a2d2c4538947136e08bc0fb8055018e0b7408c82168e170084271801503620c0c0b9817505f205dc12280f9079e0364272460b89c6006c17c82ff036211b4144830302e60c140bb80210372079c30580f921a20912305c4e3004615fc0d88bed02ea05dc1f983cf0646036438586f08363005417f802b05f2138c144801b0ad2008c27784fb03620d341a583930f2606d429e85008363138c17c82ff00560a242b4801b0a02138c011857f09f60be417f802b051215a47ee841707e613bc0ba84f5060a0e3c19186f10042143c3e290ef0a6206c42f088e7175a0d8c28e860b1f021c2e38584e50c8d138e27c84ef02e605dc271883721ad138e3af883d063a13e427784fb060a0be41998021003600542bf90450726079c271483d804630da41bc30305f2008412248359fca08523afc4ef0ebd20ce0b981771066222441d80eb114d20ce4198b1501ca2642419c0e701c626da3e2c4f909f60cd42bf84e389c62f1232ac6550c711ee627c84fb06691e4e27d84f5212e304a3c5c1cf183104be05c812e8ecf1594469474f8452233a39dc0330f45138e0bc817309c51c2e3858bd501662fc239ac1751ee91c2e05f80b517991abe05d89b88aff2e641978c3689cb002c0088b8689c7261c27187f100fa1efa271c17902e63bc226ec44904ee00aa1bdc273040b08140d642e985d2043a0d7c5c120be10fc1ea4197832e005c0d742ed8c0a428424e860885d310ec22083d485cb10d424d84fc854b0ab43034265896a189c0fd85231e95098e0b1801b02c9070619d847f0dc21cbc22f41a9863e0dea0b4c5230a9e1e2c3094137876e0d8a084c5630afd018e1e2845c80c3018c7aa4037806e004c16a8060814f1ac40cf4061802a057a01bc03702de05c40b58793021204dc3b3806102de00dc0b6816b10320a940b48f5b06ba09a41328837109220c40538833036220d40b7816b109220dc27284dd05da0ba4014819f0d5e1ac43bb874f0e761cd44258513108d029e0b7816d02d6206415284dd05da0b940df86bb0efa1cec7b8884a80c305bc01b816d02d6206415281710f26139426e82ed05d20b940b4822f0052014405280a700c601848098f5b06ba20f441981d904ca42ec0e088310d7a1ae438586b117760d540cd804d031e3c8403f413782de00dc0b6816b103204241528263026e3d5441e4137806e04240b5816f02da206415281710f2605a409b8833040e3ddc7ad835d035104de1a78037021205ac0b7826302e21e4c0dd81b521320d2409b8c3a84c705bc0b6816b10320a940b8879302d2029c0308f5b06ba09940be8c16826f0d445d841098f7205c401b816b02de1e4c0b4816d10320b4c27184dd05d20b947e981b7021209a4131884917be17143e2813710952f7e0b5816f106e21240b6881909c613741748bdf10961cec7f8877a97bf0abc7b747c582de05b40b58819055e3dc23dcc16f02d600dc0b4816d103205c43c982d3036e04241578f7704c606a201bc2d3006d1d9e1039060821306e40db8201055e0c1a01bc017006e04248484037806e0b542f780f309d6058a359c3bf1e6516de61f83df17bd069e0e281a702fd00de27182ed05d205c40b58029002a00e401b85b50f721f142db87670d66067a24ec3e51e350d76131835c81af035c06d849d028d396e24884bf09f9392672d845908ae39227cac20d02fd236e3de88da9ef3124c1a1847488ef3de423b4f918a2a3fda7c4d09706913de6239849306913dde103806103ad3c9e2ae8546834306847934f41851a3d027b8c4a3028d165e2cb84a32026051a7b7c59709463f4c0a34f558942051a7a0c2590db1035606a81449e67083c0554f27838a05fa78dc56307ad3c4e22185ba9e0b) (ReplayFast.packedGroup 6 0x403c52f40758c56293415d811902d60a2c03a83a9147e1b84788813f012a1b8c12f875313a51e4e1d086e11e2204fc02880590f1702ac3ed47798eda033c52886991e2204fc02880af007a0c24527476d8ed621940658a548ed7033c064886c8ebf01d40f780a08eaf05ac1cf8077096e3e123a7c499076a05da39ac3b900c91c2e22382750b7d1bae2c4861081c71bac071885f01d62152071c0e301ca2812375c9751062039c4b841a9895e06a2372c16f08661cfa248c4910dbb0f3c23945958b2a417a2e4c62d057a148c2e484b51e9113ee1d584fa8be3096c2f846c18dea0cc2342c0cd0d091a8e07281048d0b0ea412d901e8d070a8416681748c1b011c30646818016003c62c466f8eae3ff232dc235046e35ca32aca2f090a2882321c0b91c11182e6bf8e568be3033408345af818608522d4c5210c2515fe1788693027914f601880a289fb12a41cc81c087ff02b41ff8089011625e21ffc983010e2912099c1f1218104c620f84eb09ee05bc1f981330192032c52c8a4d14aa293c52d84a7023a10fc31684e70e6e297434a8f6d0c9a1bd4130813f0ade0144098810508020cc2099c41f09ee0ffc29e802902662a8427e862d015a02bc028890b096612bc4c28089152504ce014841f09ee05bc253857f0ef2139c0288695015e3d4409987dc8aff03ec3168a73154a047421f80df179d14f620f816f0a7a129c2bf84e70c5a0bac539811d1f2515fe34a8f6d1ea2041c12d8a4c8a7b107c275816f14e2296453f8aa104b618b47c98107023219f47b6897d0c9e1c040b28a9300e602243f384fb83f602821ffc41f02de18ac13084fb020e19fc33d87690e6e129c53f856f07fe1a0227dc62b0b5e0fcc20f84eb09ee00a4098805112161de425984af130a13f45498089015904c60b78029015e04c427d84fd0906129c29e862b0dc23c442bf80c9149e00bc3ed457f8cca0384072813d02c625f229eca83005e1faa27eca7f005e1f9a27dc4fb15020eac3ef44fb805e0e9c3f4413194fa00bc3f2412b81660034098812a89f3128c159814486fb0f541be83d884d70bec13580d685cb11241e9402b80560b9227ac02b11b513be0158f0089bb00ac72d446980563be21aec02b06b910760158be4871b00ac234435980560d62192c02b0ed9074601581d0864700ac84f4321805617c2183c02b20f50c16015865a860700ac84442ff80561b720fec02b03f90be60158fa8849700ac7d041d780563d8a0bcc02b0dc905de01584fc82eb00ac18341738c4e0b0c7c7406580ca43a2094c04d06de4012069c295072901ae32286c71ff901562b483d080570c845fe80b902e600ac069835f00aa007c5f68baf178a003c035813117b600ac3c98c451e16304a069c02b09f613d40694055805613ec27a805501a7434c1b34055986e2ff45f6832102e600ac1af80b90f260154007800b174a2e0c00b8bab02522ea202ac32102e600ac1af80b9175e015479c8321017218fc33780d280ab0c8405c863f0cde13ec27c833307e61004623805501a715fc0158793188a0c3c609873517b6034c0c140558642015418182f9106631140f0824282e700ac3c984f509f62fd41b14129846a259a063c5051fa901ae190863f0d0e04a2015c02b001e14f2015c06b00560c841a58349018e11245f6846d06d205cc5e18bb902422efa0b9c321071a0c0c17f830505f205cc3238bfb0de20c944868bf282e704bc3b5865c80572ff4035832100aa0c0c0b9817505f205dc05c853d008e18f434280c7005613741a881d702f22edc09888d7104e2f1c07280e31eb2253c493841d049505e61a8832102e605d40a5817911ae0c8c09881cd17b91376023832101722f5c5e081310253052c09484dd0255075e5de832102e605d40a588d702622f42015c53d00d600ac622417982f205cc0ba81d711ae015c3e041d782f205cc0ba805d00b61eaa015c02b03ae147c61e41d79816073461e402b8ac2014427c830305fe0c142d4874f03ae17d401583e91faa0f542bc85990b8100ae063832109de13d4238802b04ee303c0908455025e2efa2d4c51f1e16306229ec17902ea14f47868bae8a7b05e40ba8ba70f1601c2125c5a904950cb61fe8f68864705e40b981751302233402c87ba8257052c0954123824618f2035c2f905fe0a2427784f5005611d40dc81d906920da45f6832102f205dc29e8bf1017201ac007865d177e007400f8c1f18624014191832d065e06640218b9080d705e40ba806b175514f617c82ff051213bc27a802b08ea06e40ec81b706920da45f684490ebe0c8402a83030c86158c305853d0d46090c8628ba30d062ea413f8655046a0c5c58446a38ac613bc27d801d03c63cec1c9453d83b213bc27d830505f2003c32a85010a7a3e641c94655864202ec00e89bd18520734603460b864202ec1a48369180643145da800f0cba182a321c2f905fe0a2427784f5005611d41a486430ca91a0e1908ba30d062e7a32ad0c51765190e19080bb05f20bfc14481b903b20da45f6800f1802313c32e827f178e2d0c00e8c2a8c172f2c00e89bd185d139606488a4864b00946098325170231021c6c0bd01722fe2192c303060a00640d640c78026007c063432180aa0c0c17f830505f22f9a063c05506060bfc18282f917ce15fc3dc83250642007402a830305f2))) (q (ReplayFast.packedGroup 6 0x293414582fd05e601c4432806f09d6107c221843704ce297452b862b04c200fc01480af015a01440a0868f0d261a5433d874112f6021c0448a3f14a604cc2578a5b09ce0e64086403f84c218ac7c986b7023201443bc897b015e021c0b1803f147e03844e982b903da086a037c2ad056201c44328041056623f4153828b05fa05dc0378f73015e01cc014803f13a609740af80c5014a1db20afca4d11fa05747c9813d084e1a2c52b8f7d0531057608c811d12f6130452c40a585620ab417e806f015e00fc4e98029008201c443283f1055a0a9c020817705660ac447e816d149a0bec14582fd05e617dc2ff85710ada29741b3815d14a210cc315825d094a0ccc2ae8a5b004a0e8c0fc8243033a1c1c1198a4a80df01040bb82ad056201c4432805100de00a401f80a513a6097415882ad05160acc47e866914aa0a9c52682f30ef204fc345868f0f063df4396867b082225ec263815f14ae038421381048823129415882a7055a293415d815702b2039452b84c30822294a14cc4a5149a131c25d897b0532044615d815880df0ac41598f3700dd01c617d82fd007a044400d80ac80830acc15882ad11fa0a9c52682fb05160bf4278849f093612545288a59023a10d434786910cf6193c0208071007a1672038c8fd14aa2194038806f015d01c6014803f0d2e274a020c8fd14a213245268a59023a01c43ed8059074a010406f8cd0808301042cec0dd022501060148041014607dc4e944c9818a1db4089859d005200f44e987db00b20e940fb80a2886b04fc09e8059018a1db43ed803d0225099e21e84450ed9021615882ad000a00ec52982a7149a0aec15988fd02320bf423d84d70912120c52a8a59097a11a40bb8a57088210f44328a4f01ca09840ab869b0cf61a8c014802f0fb60214056400585620a9c1568a4d05760acc47e811905e613b4002848d0906294452c83b9076e0eb43ed8a5b14a601dc0ac869d0ea242dc290852314be17543114005872e0ac415382ad149a0acc47e81190c5605b417d828b0276001434c8f7d1e221b7c09e842f084a10cc0628a4f14ae21941da89b10e162942002c39709e6293415d81190c5605b40ac80051e221b842178425149e295c12583bd14a601dc3ed4005949a0aec08c815902ae0e5c315828b027e04f402280c5001a02c403a800510ca195c0a980950fb63ee41de830b149d04ee52681190c5605b41458a5508561b842738f110ca604f406280750ed900ee15882a7055a293415d82b311fa0464315816d05160bf409d8a5704ce00ec3458f110f063df4396815900e601dc3ed80ad0052104452a842b0e861b84432839b007a293a208c2b1054e0ab452682bb056623f408c8469005629642628a5f06d71734309837108bd099e15682b10276295c15988fd0912099c21a8a5480770ab4158813b14ae0a9c52682bb056623f408c862b02da0bec145813d018a0dac52a876d085626c403a80e100761d5c3ed436b855a0ac409d8a57054e293415d82b311fa046431582fb0516126c2348435005629642628a5f099210cc43289b101c210441b544c985620a9c1568a4d0b9a0aec15988fd023205b414582fd099213f43098a510a42148c52d84098a22156209dc2b1054e0ab452682bb056623f408c862b02da0bec14582fd084a04ec7be84090dbe0e741cc8752821b0434528440985fa0a2c17d82ad05620acc47e82a7149a046415d813b0d361cac21282f30912120c52a8a5904ce13ac220843d10ca293c072831f081216042c18a5f0baa1882133c2b1055a0acc47e848314b211ec133817682771094315816d02b2055c039807701c203943ed8865015602b40288029007a293c1cd831f06621bcc37b8f110e7204ec24480c51ff22952264c16d0f0e1e34788869f0e7e04fc0ac839f00a201cc3c5426785620a9c1568a4d05760acc47e811905160bf425d84bf14ae297c2c184c91e2e1e1c3c68f110d3e05640ab807300ee038407580e50fb6292c43280ab04ce0144062813a89930ac415682fd0a42148c2ad8a5a82bb05dc25280e102ba25ec08c82bb02ae1a6c34f872b0f1a132452987ab0786104452b83d9084a101c26e858314bd132625284c9097a130c52f8a5914ae17342c186108f5705dc25281570d3e1e341b5848314b211a426e8a5714be160c78b85210a46156452d436ba19a03141f6415d8c5612940b6815d0982133426584c70ef2296452f8a5314ae120c15e85cd084a160c697861100461e34705836b0e7d16fe2b885be8e17038415882a7055a293415d81570d323c443298f7d09ee0e5c27982b311fa05b4145848d219a04fc06280590fb60efc1de83b314b6293c529862d0e021b7c52b842f0862297443285710e16105c1f74779823204744bd8a590982059201dc28b0d323c4409f80510ca63df415882ad019e0f6c3b680c505f60bf401d8113007a293c21487ab09ce18b452d83bf0ef2127c28883668f570ac415682fd07420e9c3a9ca510b6b296c086c5111ff500ee27b8447088a10ec0578a5d149e295c01d862b13a61c0412f8a530db242640f68a3e80eb293415d811902d60bec14582fd02ae05640708073021e04342da89b109ee107c2228a5d14ae293c31580eb149601d43ed803b0156274c028825f027e1a3c34986950c9a0bc438085b303da294c2c08583147e) (q (ReplayFast.packedGroup 6 0x296c1d3806f056623f40b6828b05fa0bcc0ab8a57087621943b68153096a12e4529897b0b4e292c2c281150be607ec0f887610fb628fc788808b0ef204f20a9c26102da1cdc0a9890b0cf607ec02881070fb600a405741578962160c39f87690b6104ee15882ad0076293c0208a5b074e00fc24d802b02ee295c22084b10b061c1c432413385620ab401d8a4f007e05dc24f849b0137026c528411194aa107c52688fd14b204745278a5b074e05b4432876d02623d4452b86911e2210e43a886e114ba42dc20c84ad0e861f6c086c02907fd026615882ad0076293c0208a5b074e00fc15988fd054e0a2c17e82f30056295c220813110c9010601f82b1055a0a9c0208a5f013214d40d940a581ea26c204cc2fd05e6188c2fd855880830ac415682fd008202645284041807e0ac4156803b149e01042588a570056026e1848a5480830ac4156803b149e0e8401f82a7149a0af40208a5d085e01bc15988fd02da1b7c3c1809b0a423c542c1858514ae292c015813b0b4e25ea04dc2fd0ab5025e1d0816d023a173427e84ab0f26294c27380730d2a194c088813f12f6016404487da80e312ac7d3404180de0ac4156803b149e0acc47e816d05f60bf42ad855d008217fc2888a5f0b86172c2de8a51083e10fc21c88650eda3c742c883a114ae292c258825501ce273a037c2ad056218b4313862b14b6297c52e804185fa0bec2ad855d0a5a17fc280858d0b7900fe15882ad0076293c15988fd054e293414582fd09d213ac0ae803f14a201bc020862714be075c25f8a5314b20cec1a28bf680df13ac15882ad05f610a42178a5514ba014e2b885c280830e840ae84a502da1e4c27380730ca604444bd84c1099a132c52c8a5f14a617340e0403f855a0ac41538a4d056623f40ae84eb094a13a401d8a4f02da0a2c17e803f0fb601044bd82bb00a61e3c037807109ce0e6c1d38a5314b6075c25e851114be29642ac85cd0b5101c615682b105fa18b404d406f89d6129415882a7055a293417d8429085e108c52a8a5d14ae16fc25d84c50b02296452f85cd0c21014e14582fd0d2a194c09f811100a201cc055404182ba05b426084cd0996131c52c8a5f14a6295c2e68627057a1c0436a8282807f0ab415882a7149a0acc47e815d094a00ec527816d05f60a2c1d4803f00822194218805312f6133426584c714be294c52b8627063e1b0439b405389d6129427482bb00a601dc52981d70986297c52b862701ca406a029c1590d3a3df432786df05de0282020c28b05660ac415688fd054e29340ae803b149e010409e80c505f600fc1d484a502da0bf4037897b00ea014c052869c80df13ac25284c1099a131c2f78a5914be295c52585cd0c4e0af42118f3f0dd5014e1d484eb094a13a40b6807700ea294c7be81d70986297c52b862708461b7a020c3a9149a23f40ae84eb094a13a40b6868b0d2a01c43c1872d021a25ec03b8a5303ae130c52f8a570c4e108c273403f949a23f40ae84eb094a00a401788651e56044c07080c5027a1a2c03887831efa1cb4086897b0576055a01dc2b305620ab447e82a7149a0bec1458041007e1f6c037817702ba04cc09e813f018a014402c8a51007600a4089876d11b217fc1b3403b85160ab415882a7149a0acc47e816d008200fc3ed806f02ee0574099813d027e014c02c8a51012e129417e803b14be13340eb897b14a60aec0ac839f0d3a193c27d875f14b628fc29a840880770a2c15682b1054e293415988fd02da010401f87db00de05dc0ae8133027a04fc029805914a2025c252862702be130425e830712f6294c52b90c700760e7c7be8a5d0dbe10842138a55033b21942b885ca82bf0a2c15682b1054e293415988fd02da010401f87db00de05dc0ae8133027a04fc029805914a2025c02884a514b217340af845f06720d942ff85fb1c45057e15882a7055a293415e82fd0e661be4335878d09f6184c52d85210811025e006805102ee129404b819d12f6130426684c714b2297c52b82bd0b9a057c39986f90daa1e3414086eb218506760bb84a5057601dc529824b03ae12f452b8a5f14b2189c2e6815f0e661cb437c86530dbe1e340ab83f70c21057e22e845f078a0ce45e98a548267293447e817702ba129434587831efa1cb4038810d12f60aec03b815714a6092c0eb84bd14ae297c52c85cd0c220ff422e410d894a130426684cb14b2297c52982bd06d501c6345872d1efa1e0c34a8a4d11fa0574252816d0532295c088897b098213342658a5914be294c31382bd0b9a18441cf845d07ea139a037c2ad056200fc3ed82b311fa0a9c526828b05fa0bcc275841f088610dc222826714ba295c432826100e201cc03786b7020e016433e8a51014b193c27d809b94b60266288855c80e31de409e868f0cf6040c3a080e102ce25ea037c2ad05621114432844314ba0984315843714ae0acc47e8267083e13ac0b682a7149a0bec14582fd05e601cc03780590132026c5288071027a3d4408c8a5912f6058c0708665095e12c45298a5f0baa3de2038c68f0d263c4433d82f10dc21d0415c84af12f628fc0468a5280df1114432802d13a600a42218a5d04c210dc52b8267083e0504345868f0d221afc33d864f020619840738a5b14963d7c0d69085147e061429082b903de077201fc2b305620ab447e816d054e) (ReplayFast.packedGroup 6 0xc44e9406f85e60a2c15682b1054e293415988fd00760e5c0028a5b077e1f6c1db8a5100b2123417d84f70776293c03180530762294c279816d11aa0fb42b88a5d0c56139c38084a914ae0f3c52c40538d2a19ac09f809d008301cc3bc4005807613dc1cb82b305620ab447e816d054e293417d862d00a62964241800507720ed41d687db149e294c254804114ae1c04211831f0d2a1cdc7a886f5018a0cc4031c029005e044c432404185620ab40298a59007600141d68a5309520ed452783b90fb60a9c52682b311fa0474241862d09ee13b41cb84f302da0bcc0208f51018a018c52e842f0e7e1b7c3aa872d216e14842918a5f0c4617142fb806f08b9018e15882a7055a293415988fd00a629640208f51018a00ec00283ad14a612a41dc87db090618b427b839709e605b417d828b0ae216fc2ca83ef0b02163c52f8417057a148c17482651ec203fc432404185620ab40298a59007600141d68a5309520ed452782b311fa120c31684f7072e05b41538a4d05f61a2c78887830dc210bc52e85bf0b2a160411d8a5e800b0ac415382ad149a0acc47e805314b20474241803b072e0a2c1798a51000a129c25484ad14ae294c4bd83b3075e1f6c527805903f604fc816869100e6193c60e80a3005e2192002c2b1055a29441538a4d056623f40298a59023a120c316803b09da0e5c0b6828b05e6010452e800512f6021403187db00b2021c09f8f5314ad018e17982ad05620a9c52682b311fa00ec1cb84ed09ee18b40298a59000a25ec042806314be047424184f302da0ef41d98a4f14a610bc19d86df09fa1cb42e2845b0c4618841e185031f660fba043c62d02da016409f902d1e2201cc37090dd08662192042c48302da03147a88f110dc210942198a5710ca03d40b1406385620a9c1568a4d056623f40298a59023a120c01d84f709e60bec15e85cd0956018c52e85710b7e160430887871e221cbc7a8845d018a01be1e183ee80c712ac15882a7055a29342e682bd056623f4241862d00760e5c0b682fb05160bcc002897b00c60314037878d0e7e1b942128865014a295a037c6110c26160c2c285230a4a295c5258a53147e023407b40638956173415e8483072e05b47a880851e22184437085810b0a10cc525886501e6091a029c03b09ee13cc15982b1055a23f41538a4d0082297402985c50bee175452f82bd00de29442468063202e295a042c48d072e05b43c3878d1e221cfc7ce842f0fb60ef4527406f872e0ee41d687db14a607ec25a816880a70ac4156804114ba00ec276839709e60bcc02983b9076a0eb43ed8a4f14a607ec217806f0c060d5c2a8846f0e9a0f0c1e7872914ae0c7c25784030b02160c3108a5e80df0ac4156804114ba00ec02983b90fb607ec1d68a5309da0e5c15988fd02da0a9c52682fb05160bcc2288fb314be0af425a8523000a3c3c4bd825704be098452589d310ca03cc0ca824280a70ac41568041007613b427982b311fa294424680530dba0ac41568a5d007613b41798a5700c6114452f4063884a18b401d839705660ac415688fd02da055a029c2b10a9600ec279851d0c05010601d84f705f6014a01fc3ad14a500ee15682b1056623f417d803b0912295401f8a5d087e014a01fc2b1054e0ab401f8a5f056623f401d848314b2122452a8469091a294426d84cf08f60a2c17e82f3010a25ec2608177088221942da8a570b06293415e811503f607c43ed8a3f010e059201fc2b1055a0acc47e803b090629642468a510912295417e84dd087a10fc2208a4f14ba21942da826105e60ac415682b311fa120c52c84bf0baa188c31085810a421364080856e807704cc15882ad0116297c01d8a4f0082296c1d3803f056623f4153828b05fa0bcc0318439088e295c43281310baa18842c9883880c70ac4156809714aa107c0458a5f0076293c0208a5b074e00fc03782b311fa05b41798a5d01321cfc27386df0ed21d5434a872d015e295c03186230c4214842c0854f05ce16ca031c2b305620ab447e82a7149a17142ea8a59023a018a057c2b305620ab447e82a7149a0a2c179843b10ca1db406f8f51015e175452c409985620ab40458a5f007e0bcc04c85210c4618942e985d514b2129c52b85a30a01026615882ad0076010452d8a5d012e022c52f803f00de0acc47e82a7149a0a2c17e82f30132295c21d88650eda037c05785d514b212a408840af8c42366c2c085f30ec23614788827f0279026615882ad14ba0acc47e816d05160bcc25384af09662964529897b0baa176431185030a7e28fc0f885870b42292a04bc2b1055a022c52f803b149e010452d83a7007e0bcc015843f0132110452b8a5d0baa219431186210a421604813870703e212bc51f853f14a5022e15882ad007e025c0bb808b087e04ec52e408b807e025c0bb82b1055a00ec527804114b60e9c03782b311fa0a9c526828b05fa0bcc057808b14b90406812854c815f107c0b68439088e295c432876d09621cdc273890b0cf61a54028813d023225ec0b180e1020200a401780af0fb5025e03782b1055a00ec52782b311fa0a9c526828b05fa127c24d849514a2295452c8429012d022e15882ad0076293c217803f00de0acc47e82a7149a0a2c17e808b02ee127c24a8a51012e2962045c2b1055a04ec1538a4d057a00ec527842f0082))))) (q (q (q (ReplayFast.packedGroup 6 0x15a42eb826100e202745778af706122bfa04ec09d16322c8c1848b26813b027459c8b2d06122cca04ec2111c7901c61328071013a0a64151858918990a8e0b7888f11260f146064299852a12c414c81f30e4e0a8c584830916150a8e31382bd205e3d0214cc6270532184c3c6878f072a07ac15182ab855611fc2428a308557288c23e8a1e8547189c39f803f0742287429b89e685330af416189fc813b12c431382810c261e3414c809d13f227c423f83a10e7d0a660b7829190fe0c24440409d83e612c414086130f1e189c1ca828f10f600cc04e4281857a0b0c569409d8962189c30987890f1e19ec1ca8105051e039c56940718c4e01c40f9809d16022bd44418ae3095611fc1d0816f057a0a3c37140718c4e2814510865510be28dc16183a102de01c204ec29503e60a045868b2911220af4255816f01390a0631382c305022cec597889d095611fc1d0816f0dc50a061088e3684cb189c1328b1515da2d444538b2b142605bc06681f31e85099631384b104ca2b5456e89ef10fa0b0c14781f302de3d22132c281141227fc508826514290a0614a81f305220a04589828311490a4658b88a9050705bc393428189620f1472c8c0d0b122c1c15e809c84c309845478a8504cf0c2454c426184c2298453d8a4f14fa29ac1328a7e84c3189c130886f152a27745458a9b14ae05bc0198485074212ac7c185f084c309845448a8d14c629b45288265878a16241088e9884c312c431383a1061229944368a97058616240b7847f1ec1097e2ed90a0845b09bc2b9822c84af0b2430842338eda08ca125c5610d95091e1ba88fe848708a47858ba106f615f2079c1f501e509060238efc84771414195874f069108ce2be90530361086e2b285010a120cd20fdc0bd07fa0f247f741f1893205da0f7c2af092d077e224893a83af075c5e441dd862e0c6442241d78016003c0eb8c670016003c0eb81451e16073463141d783ae072c0da41d7828a06840ef841c828b00440058c7e815b239c05684f302890706008800f0016314a095c0450255067605980b91add0656026907882d307cc14a82f082cb13dc2788362827b095407381028237046c09e416385420d720afc4bd075a05da0aec1c520ea05d20acc1ff06020bdc18240a58a0602920abd013184e14dc80841538ace0f5c1ea8461081a05da0a6c37106a23daa0a1c6171ece15042aa8ffa82771cac3c4413585921a82099c545011a3e5a06cc14301b104c647280d882333f3420086ed0eb6269208ac0bd1f85044e819863e8223137c26c90c8821f1a340a0410189621baa07fc2a71ee103de148811901ca433207ac0cb0912412c09e40f39f36015c0a640af841a14ec82d40a58c2e150a051c253030e090204ec627051a17347a44099805e09542188104812f0a2416681b4811b0b64310408b846e3e92043c2a702e902161d48431005e096c0648f8c80eb0aac17582ef00df3e2c083406385460166143817480a7158c1f483d480830a7c09a403f896a0e6c39f403b82da123c60a85e4800b0ac4156803b000a295401f87db077a0ee4042403f800a00ec15682b1056623f41538a4d05f60a2c1798053007e13540208a4f076a0ebc1dd8a5114a6296c02c8f9d096a12bc25481fb0d22297c52b8a590c9e17542ca866105ae29740398a4b04ae1de415b878480830bcc14582fb05660ab415882a7149a00ec0028053007e23f452a848900821de409e868f0c9a018c52983ad00e9018e01d84ed055a0ac417d82f3096a12bc25484b714be295c52c897b0baa165407b862114ba292c2c082570add0106179828b05f60acc15682b1054e293401d800500a600fc276839709e623f40b680730082294c25a84af0952297c52b8a590baa165416b862314ba292c2908257056e018c52d83b7215611d2031c1fb1e1d01061d683b114a2296c02c902b1f3900fe47e806f14aa1224276839709e605b402080df010e296c316890b0dbe139c02c870d0d2a294409e8f51076a04643bc8a59149e25ec039816301ea26cc52b8339007e0c7c1bc404191fa01bc52a848909ee0104089886500c618b45c48a5b005e0eec527406389ee0e5c0b6890b09ce016434a8a51027a0ed43bc8a4f00e6018c155404191fa2954244839702da00a40438a5b0c5a1ce4273864f0d2a13ec020813c810f021c52a405391fa29540298a5b010f0eec1db8085949e01d61848a5080a71db417d84f7018a044c014810f01c20bcc1458a4d00de2954244839702da18b4029805914a20ed41d68a4f14a6021436f8f7d0e5201d44bd80f514ae0c7c1ef8404810b12bc25b8a5701ea25ea029c1fb0c5a295424484ed072e13cc0b680530146139c3318f11027e046408e877912f6296407a8a57136612bc1c08a5280df295424484f709a210a4215842d0842293c52e886514ae0ed41d783bd077616545288a530fb6296c52f82bd0a4601bc21a8f9d02320314052897a80df1a2c3c182df1e29001601d82b1055a001452d83bb149e01bc2178431033a2972037c2b305620ab447e803b000a296c1db8a51091a0ec452983bf0fb60eec52784ed072e05b4145806f018a3e7434886950c9e02142738701096a12a452b8a5f14b21754248408585660ac415688fd0076001452d83b714a20efc3ed80590776293c1cb862b05de297405185710902) (q (ReplayFast.packedGroup 6 0xc24556411196320c24591410f821e20041848802821f0b1c3138171021b1b6c07bcf4f037d03d607a8b2714ca2c74558880515b2189c14a805b058e05c412c81bc81eb05f407a8103155503d607a80f7148e040e0c38e2a81ef0a547158187159e1fd4161862704a605c401881730db61ac47a7819b0386061c02d8ac481eb094c53d8b57168a202c57582950c4e0b0c02d81710379038e1d286e2813300c464b4089852a1b8a02ac5030aae156c106820f04060824180859b0b32164c2c085c50bea172c2e1843f088601540448a2f140628d442e8a1113d21f4425880e7057e026459b86108113110c021843f00e205fc64e407180e21cec4054071806200b4452405d946a061c59340558a06155c2ad820d040608242cc805d060217d42e1843f0bf2237c02a85cb05fa05fc11690131ee2037c305405d8a06156c1018209036500160388f3d00e2160429985010abe159c2c7858d0b22172c13085110a2609942ad852101c60bcc14582fb054e0acc30085c309d6107c21f844301be044407a800500ba022406780cd105502266c4808904222cac1848b2e81132c7c1848b1480bb16dc08680cf01120c2424480f7150a22bc58c805d021e04f207bc489096203dc5308b0700ba0af461c814081ef122408187870f123c4433d8141027e01744344089819e03dc04488a102762c4207bc8b516462ccc12d813d01ce0adc108827d0ced022624480cf0c4e12c408d8a6311162c2412d82bd0d9e3c547b080f710061e1c1cd89931e222c6c044814100a21aca08dc6270912033c08187270f0e1e243c68f110cf600fc09f88b110d6226429b847303d63d44563410d821a0c244a98827124e033409d410d929a2494497811d104900162db82b3054e0a2c002811b021a06c457b830915dd046e57a830915d903d606f8521023603d457d411b8a42046c494895912be20a449a811d84a2040c16180e704221e24368823e8237148408d82750192059c08e427582da229446188b311360e8431384b1091a0af47b041678a4203240b38b6302762c720b3c0c904b6123402e81410d6e1a3c014867b035a18c409e8741003a03840b38996823722f45928b35019208446c241118566037c0be81110c162bec4ac811b1179044615980df054e0a2c088800501ea16dc13a810d9242246448b862709620a04086427583622bdc4fd888715b62bbc02e8253006619a20d8c48909620a0478a87870f123c4433d81b1019604fc0a0805d15ad06c643f830910f904fe065813c81eb2204579891b15b22bfc575816f091a0b0c31384b101e9044606f81110c1624a44af88f5105224d408182c30c4e05bc3c1890503e63d02088c0df0222182c09f8a1f146a2174508848d00ba189c25880c91dd504fe0b681f30236230c393888e823703246be411182da037c3b681110c160472088c86710e621ac43688690c4e12c4161810d890a03d61d08f6081c709942ad852104c2144c28885cb0a661604303848b08f613c424d84a320b6170c06f817d05ea093c13a80e3027e03d440e886f10da21c43b6829881eb05bc07a8a9f120e295c54a8a9b14ce189c16182970eda10b42558f151ec2047c3c387890f1e0e643f28f110cf60e5408d869703da043207ac42701ea297c47e8a4b02061db408840f581be03d4482890903620a6207ac427052e1db46bd80f5023b299409d8a9881eb03d41e28a6881eb109c073813d01ea19dc3c1828902062a8c08e8a74827f274c4ef89d513ba23a442789db0ed6108409dc10302232cdc09e40e384c21444289848b0c0e11ec278849b094609d412782f502fa037c27485810276038c4fd88eb13ee27b44fa904710a6189c14d805d0962108407382ae81c7038c47c88f711ea0ab440d40e3852a148402e8111019e0504345868f0f0619ec18480e310aa217c430810385861852071c42d020603840718167003e0ccc509813d13fd04460b68a31140628bc51a885d09560b0c07384270c4e03240888f608277098428885130916181c23d849b094609d4127817d01be14840f982a30c4e04ec14a813f02da01740e186bd1e9e1a4c36d81410586033c064888e827f0a540f985210c1624a4414828312b104ee2c0813f123e247448d881f122612ac21083c50586039c78a813b080d04fe313824f05ea16040b6829b00ba0ae409f814105120a0415d839501961e3c57e84ab1e290aee442811d10f50ae626986908547037c1518b0515fe2c0c490888715b610841e284a70536017406580e717b20abe088890a854707cc151896d12be259441782ad878a03346bd42a3852a01740e186bd0d26050406780c9118509d60be80df04ea2d9c4a98af716d20a8c5b14275849e05f429082ad069609d2156c0df14a2240c5448a8d0ed60a64545427581be09d41568919129e209c493829505050ab60b6829b055a2bd456b8af310fe05cc21080cb0cf604f2156c29b02da189c1568b1f16c22d9416180cf1c9215fa156c16d0e4e2c8458e82a3819e0a661e28d7a84eb037c17181f3144227c45008a23143e23c442c80e7019e10841e280f51b1e11646ca426585fa0c0428b42618aba0bf4302409d80ae1d8a038c0710b7a15ac280407186020bec127827504de09cc134855d0ab6144428985210a0205f42b58f130b7613c420f8439087e181c22785c50ba6) (ReplayFast.packedGroup 6 0x7b416382950c4e016c3ce85c700a2070c7a78c110db5016e1cc81ed04b205c403c805b062205a2042c02f0236040c02a8111021e33b427f82f703d20bf418082090406083c82f85c10b7a05f402184f109d6107c60880a7010a02740518259019e21d443488af052a03d4366811d0439033e0678071827a01c2067c0e30112033c3ef40e384b22d5c55f8a7b16a2189c163827b052a05a458980f50cfe1ac4082892d0335033e2f886770cf61e0c0448a7d150a29042588627058e1bec0718a768113096414a80888147029c575887d154e2bb43fb8aef149e0b1c2588627023a00b412e8107023e19ec14786fb15ba2b9c288855706c2097c297834c813b028c038809d11a221f204ec259027a21a43ce8825019e122404e413d84b200b406688110fe21f7c31382c7052a3d12051c13d0f3a1fdc05187de827b037c09e813f15d621f448b825d0536015c334413f98f604fc4a280cd104904fe06784e4827b037c4348a4f150a290411989010c4e0b1c14b811e81330c244364085805e0154676810f0222046c180905f020608240be820f0086170427884eb083e0264042411d818a13e2042c2f7014e08241078c1104060bf4042825d0066047405187ff0ff61fbc3fe84b1058e04f406280cb09f21eba09ec107061219dc3fc878301c504763f187db0fb21f943f685f109620b1c33b878306121f84071c5110aae182429080e281eb189c1638f8e8147097414a808919ca031406484f90f6902260668f470be10216107820304120bf40f482f70f4a1e6c3d187970f32096414a80850a4214b42a987a90c1212c416385c5027502162ab86250a221ea43cf862709620b1c1d084850dc500be08d810300aa04440878ced01120474180820f20be170427884eb005e05c40b78794805f083c101820905fa07a4042830903d20bf41048203041e021409e802f10be28844fb87d30a2225a4342402f841e080c104830105fa07a417b813d005e14442a989f113ce21644ec87cd0c4a096c066829507521a1451286cf014601444788497055500be2ab86090a4214b429785050a0e171409f802f13c227cc4fd81410f9100be2e28167027e04f407a89df13a21f1c163802f0c262cdc2f84167827e216c43088510f2a05061cd8079058e06a4387861281eb0a54021825b01ea28b43eb831f005e32b207ac13f0b8a04ec12280f48277189c7a44085827a21744f489f513b628bc12d8295010a287c28885570c121484296852f0b8a28d409f86271fd502163e8802f075227d412d89db00b63e3404280c509f223d208ec05519da0444081811b011204f4087855d0ab6436c28885130a4214b4298811d09e213ac21c813b0282287c51a885d13d227d451389db145e0e8431382c7096207ac12d831f052a0e54051878f0e220aac30983770b8a0ce423a414199da044409d813d021e0c244f889e710b228744ec8a251442096c06681eb07360a5431382c701461c9c7c78489140219ec47882690e820acc4b982d502e904fe25784b1145904ee0b7885d0612216208ecced0222043c2e085bb201a093c2fe8177023a04fc09d816f0612217209fc627061228d209dc3a1027a0c2425280f5146a27a44fa89db052a07ac09d86e2827b10a4218885c827712141558a0309761c9c32a411d894a03d450f89f113ce216450e89d914022894214816f073607ac14a87270c4e1b8c51084bb0555046e02a84430c660c042ad85050665040e02a810f041a15742ad85130a0e040a044c055021e33b442b89ef02de096c0448a0d0a223fec849855703d20bf410489e50a4214b429789d71436283c14a8627058e1b643c1849f0c1212d4071c5c50c25022602a8ced10ae0444508842d02de043c24280e30aba156c86d85130a5a14c404441118ae21eda087c26f0ae616f2081c273030606aa044c9d7141e286c4f289ef10ae12d41cc8627058e07ac12d808881c70bdc0f483010412080c107820d20be170431989e513ae284c275841f088e27bc3e5885704b60a540b883a50146286c053c52d0c49028e31382c709621b8a02ac5810b261664281850b0a12166c2ad855703d20824101820f041a144402a853304ca16e42b885fd066605dc25280a3014e03d408189d713de284450d89ff14261f2c1288295090a189c210817101c5040e07a80a7094a0e8418489db145e280c51a89e90fa227d4211862702e2094414a86e30e4e0aac29384bd144d03d64f182c3057e27aa053c4a5141a287c3e689f113ce28945008a2113b210a40b883a904a20a5415f86270dc61c9c1558527097a2872051c17d03d203d408780a70222028c0818a4281470b0c31384a5090a0c243ef8a7d148205c41d284211ec21cfc29386d314f2028c26580eb12fd04465428309151d029e25280a70222040c564411186121214129881115de2d745618171074a0a5421082bf030e302437140a784a6129431382c3014e044424283090fe21fdc4068187052a108460286e30db60d4c325411182061fca053c2c30c4e094c25281110236029c0818aa8814f00c40b88253052a029c0b9411b82062aea088c171090a016c184811108422bb414a81bc8223016c1d281710e721cfc327870902d2027c1aa8aa700e601e419c839115d1043e0878ad706122b52087c10f14c60c24530410f84b20a54088810f155e))) (q (ReplayFast.packedGroup 6 0x156c2f1852d0a0100f64a885610bea15e428d8029006e3d642b085f50af216e421c8443088e107c28f84930a360edc4a8826f0b8a04342f18f5d007a05d486d81630d06156c1678521007e2dcc5ba8a95159a2d4445e895916d62c944e0829f03d6123c02b403f8222043c01f896312ca251c41589071222255449588dd053a07ac02bc39b04aa1cc201fc16d0196229c46488c71172189c2f6803f0efd00f60f4820d0406083c01e811100ba2d6c54e88c7147620544b1825d0066015c14d80cb0d6d017631485ed0ef61df43c087230c9e0f8402e882b120e23dc488816f053a09741ca82c712c9017606588a710de1e9442f8057075214f201ecb7300ba2dd454a8a2f159a22f44ac8629053a09741638fff0bc900de13785610496437c16882a102ea154c28085930b8213ac4e540298bea15842bc895104de00dc20f80290496040c2e04029806e135c268841f12a2089c062851f0bea146c1db85610af209bc2e2849302ee12fc26084bb00522dcc4e08b750bda1dd43c185c10b02095a014c3b7083e124c0bb846b097613040af84df09ae09bc2b085c5085210b401485ed0efa1dfc327869306c601442ef803d01aa0184437884311721e9403b81f5013d00f64a385010b1618ca014c26f16b62a7446386330436035401e802912c603cc40a403781fe25441148227018a147c2fa851b076e15842bc826f0b8a041c2498177088e10e42dc83d50a0204342f18471207e0d7c29085070aa614c424b803702ea0ad41678071021e0446244848712c5043e08783e080e32b340388b7313822dd451788bd152a07b414e84b904ba04ea087c71f0e4a1e0c3bf85ed138e04e45bd410d8bea146c2d2852d0c5d041e4a882270bea146c2b0857904de092c86f82d102ea154c31281038b26140207fc51f0bea146c1db85610af213ac07f805b049503fe27584e90a3e17d428d83b701ef15842bc895104de11ac1b185c10a76080c80940f58a12104c19540e38182115459f40d382620f52067c5d11ff9033605e832c8193142486740a7876e3e42051c56707b1027622b87171f9d026e7e982ff2025026611480dc80ab13b402a4089846e0632042c89701d62132038c16b02de210202ec17102da1ed202dc6190c3a1704180855a80ab0e1c2a04037841a06aa017c65b1ad900160028055021e0444081811b005e02142ae855b21b6144428985210a5a14c4282850702fa016c01b807100ba026c0878111011200cc218825d02de026404e8627058e028c5448a91074212d405386e3052e0a3448288e114dd029e24684f91209028e313816f014e19fc1788297051a0c2448188e114d902662188111021e33b406280df020e19dc3c18099013b099c5474099858e026404e8309150d027615980ce81330acc0678a9080bb01c40878111011200cc04e8e2b192e0264051811100ba09a42de85ff02ea0b2c0d940a3852a189c16380f708950276019843104ba05bc088810f19da02745798aff15f20e8431382c7096a028c06486e3053613e448d40c988f6123448d8f5d1f0e2b84028828f0379028e06280df020e0acc33b87830199027612e816f0222043c676809d0cee19ec3c180a301be0acc06482c706122bc4067c4b5019b184c2e285968147028c064c30915ed028e07a829b051e0c2448c88e115bd0276019825d0d2e10c408380c5021e13e4184891880e3043c0888089006601c404e8aab06122aa204ec033086209740b78111052a325c04c8ac5159e2b2c1d08627096a027408380c50192243c15984a3029201440e18f4f0db60af47ae8ab2813b189c14a86790cfe19ec7a781690e6e070c15e848d00a22acc07f890e813333b40218295014e19e47a780cd038501c6218816f00e10226019843102de07cc0f68071948e290c5228a3f1492029c1d084851eda033a01bcced006e07cc0f68862806f0444676803710f20c2443b4037806e325c1978e42806f04446768037013221aa01bc111021e33b41488ced04b20a54715818700e20c244618037111d01c60c3829504b233b445a888b006f189c16380370219016e0818055021e02142ae851302fa046c08885110ab6141c298852d21b600bc676805b005201c412c809d011221d443488a5115e228c4508295090a12d41cc80d3180a00dc05140d3858e189c67680f50dc61ac420f819b201a028e0c38888813b07cc0f68a40811305bc676810f022200a4038825901122d1453b8b471576029c14a867b01e902260b78ced021e0444014807104b20274053867b01122af45a78a79052a03d2044c0a71eda1214216816f073202240678ac2811310b40b782590146033c0448a84819f189c25a84e6813b010c53d809d019b0144055c0130155028e0b78f6d0146029c5ab8a7b058e034a053c42d0be1028e31384e10be22d5a038caeb10fa2a9c5778a4f15d22b9c216816f04ba07b41638627073212d424284e70dc63db414d828f020e245c56e80c511c1016e02d8aeb062a2b9a02dc05b0146029c0f98070814f29ec3ef8a85148229e453b842d019a00b403c8399096a121403a4071992e05bc03840a38b8e014405181f30139028e53d831514ed027612c829503861af435c86bb0d9a02745ab80cd043902760b786270c6e0b1c55f8abb157a10b42428399096a1cfa02dc25910ea21a445788a31142) (q (ReplayFast.packedGroup 6 0xbdc7fd405580ee124c032850508e612fc02a4077870a0d22032c065064a008c03b8f4d1b9d01de0328385069a1124192801901b6007c03b8c75190e32c463e812b2022318203bc01901b605140328385069a0c941a48449003e009403b90111e9a36646ab8d0d0256384a03bc0791c2235647658d931cfe02cc025814b047a03f408940658a0a0e141a6846508d6008c1928349017a05dc39e8449003e05840888019004a036c032811b023a0f7c03b807900f631e46968d471ac603f41fe80b703f501ee1ef814500f603f40878c8a80f7210445b814b00f6033470e4077823a0f7c00c80db02360e14192802300ca14141a6846508d60d2405e81770e7a112400f8161022240447a680a901a201dc07e810f191901de42088b700ee1e8a068cd2b01a2011c665411d81b63d346cc411b81b6008c6b88023003e348c0118da1070a036c192802300ca0d34224810f809603461ef82dd079502de00480b7078e1c4c38e866d01a2138a05ec50509ee0edc1da8f6708360caa032c0b700ca02f46b540db870a036c80883850a0a036c1a6837f021e150206dc505070a036c00c8023023604441a6846501b1046e136874681b7036c088898d01b9044628283850221036e1c2850501b6044680383250f7a3d341f540db870a036c06e873d06b2051c24b84a10689043e2ee8500821b08dc49e4107809e013465e4105809a1912081c3f303bd04060ed89a91e420352043c2cd010d02a61dc80a881ff011c16e40f982b642ac1c590e503ca41940da8735011d03de1c4817681e726ac6d840eb93563972073c50101cb158c73040d580964062069c00d0c7d032e11785ac818b41d431140af812e06da055c0d301b902862308176813f0a4c2e44085817626f203ec385047501e6281814280eb07240ae407181821dba037c0c112290196060819c80c30b0c080405d854e097a02dc43d0e9d015e05f895a808702ec374404181762d0a01fc1a1083900f6100904103cd00ee2248eec805b02fc0618e14805315842fa89510af209bc01482a9005a08240ba82870bea158401f4033898a2722016c5f50a32254401485610af209bc2e280610b8233b44df8f0509ee13ac20f808500ae027c02e835f2106019c032802d006600f429090750c4900ce83a8178805b019c0cc8043005a01040b7803300de00ec03e8071095e0e6c02d8075102d01c64ab807116dd01d60b784af00b625bc5688489019601e403a407d92c22de4038c6971312179201dc81312ba2ddc5b88b6d075218a401d406f806609747bf8caf191232a43aa81210cfe0412020c199008602bc1d48041105222fc46088bd116e18b401dc4af007501061d4817100de232c4628041117501be01883a903ee05c43168f7f196a32bc644875507ba199c36b873f01420cc422683731e0500b6033802d015e229445688a71156228c0b8807080cb081c055806480bb25442b085f50af209bc01484f709e201741b182d103a100b60b78067018a00b416d8262805b00b45a9880b16a22d245aa8abf136a18b4247806e805b1224065802d101e2d645af8b4d158226ec314806f858a03943ab402d8c5a00b43f888090f7e0e74162807d101a05bc25780e51f0900b60fc825d005a261c1d5806e818b1ecc4a48943128e252c4a28071875601062578070807b039c01e87cb1432284c50b8a0f091e031201ec03d01aa0ea4314804100761df43a890b7147212bc514403d8fa61f3c01e87d481cf23cc47787ad11ea23dc47d84af073605c402d40d5946628ec5158a3d091203162578154815f1e943c887a10f3a00f43d3409f8bea01844a885610af226fc28c809f0bce0d0c02ec951005215842fa857904de0f5402e409f810a15842fa857912a209bc03085c109d60b4431285390a01021601481c70bea15842f1895100520aa42bc826f00b101862fa895100520aa42b0857904de01840ba861b050e178a038c42100b718a4243805a80c3071c014405d8bce178c25f847109e213cc24985c10a32185c104855a80b71b843bb85ec80af0b640fe403f8bc6187c30d855b09ee170201bc493097605da014c51f006e092c24980290bea146c1db80f702ed00a62b085f50af2147c01b824b12a2178c01482a10786146c137803f045605fc1068058807f111c275849308e20d7c06c40378a3e17d428d83b70ac215e44a88037092612fc0bb85b9021a140201bc51f0bea146c1db826f0ac2437c15082d102ea154c01b8103139500a62b080290a0100de275805a805317d42b085790052179c2f18593021900a62b085f50af2146c28f83b70052111c67685930a76092c101849302ee11ac8098362805300a41f98561006e0f544a88229054217d42bc851b0a3e0edc13785c500ae0bdc16882cf0a76436c12585c1092613ac238835f092e0b2c1f980f9007e36b202bc951054215842fa85790a36147c13781750aa60edc81f403f883e110c01f40378a3e25442b085f50af2146c150826f045600dc2a98058807f00fc07580e7107e20ec40c803d109500fe410803f096603940428889111a2254313839b007500fe4ca8991133a00f6257839b0c5200ea01bc3b71f2a156a014c51f0bea146c1db85610af225441378029006e124c01e8177097e178c15085c1015e05fc115403d8a3e17d428d83b70ac2254401e82fd0542) (ReplayFast.packedGroup 6 0x370428485670046104c6e9818703b60dc4026810517fe1d24065414d805e008c6ea40e9804601f401781bd01ce03a46e38dc91b8a0dc40ed8fbd0e921d2c3818649202a06646e181d3029a336a0cec0bf1b4503a603e802f01ce06f40ce80e903d602d459e8d7083d7352c11b8dd681d337846f480e91bcd06766ef8dd901d2377203ed0d10a0a3f5c74f807d0337158c792407d80fa022e05f8e1880fb06f4073802f00f902260458ff5011101f603e8ed7046e352a03ec0231bb500be064807d01c2039c0de81eb03da07cc058802f03ea3a82017c1db0336062c77b8199174200ba0cdc3710d521a943818745032a14ac2248f81033a183c0cd41f5967a361a0f9c1bd00fa07ac07381d1809a191c38281050d5207440f8823d1d4e05344c7901483a3074411e8ea283db06f403e81eb03d907c60df818c83db07b405c8e0683db04143548eab156e3a920f5c1bd009a1abc10c8d0501cd077e72286ae80fb434403e85051fae3a7a03ec1bd01ce077c02686af0432010413f80bb020a1aa403e8edf0305077e0de80e70a0a3f5c02686af043202ec08286a900fa3882073cd3901ce077c0f4c5091fa9077e0de81eb01ce01342b481df03d238fc6da8e6d082a0dc422481a91de507a66f88fd51c6e013411b80bf17fe3c620efc1bd03d601340f481bd03d6077c6f841e99c7e07a473641eb818e039a0efc04d047a02e45ff8e5e82c7335c73040e79c6e34e40de831d01ce3c640ef816283d3076c04241df9cca03a61b881db01ea2f82041c19501061bf40748bea83a301345ff8ea0837b008c0de413b827635da0cdc19b1b9106760ce8dc6837b07440de8dc10172380a0e8c023037a02fc05d8da0839314347ea41c78a1a3f5c6ae41bd804a06f20e1c3db05c906f60de8d44837f06645c041bd9c56013432387051d0a158c7408f251d06053404d8cfc836709dc67d413f817e04fa07ec30f01f902f62cf80bc836309c4135405b8786016a087c0b3021d041e0248106835702ec13c4179835205e46e041a9817e37c20cfc04f08b23bca0cec0b11b15066e0588d8c822f013c0608116831304046f84187817602d46b8412b817e04aa0bcc0b91be105de22a8df082db12641f641678a3e2fa41a7854b1f5d057674980c71d39045e3238705022d054e1b88f6a829f0db408d4143817e02e469041039f02040c02941398c921b24099410186e20402089c5690225029611a89aa800b17ac2d5822f031e07640528549076200141c784bd0ecd04ce11b89a71df503e6027804b11d900c619280311ca9016e7ea856900b6050409c8132806300c46f840f1803603e2018c03118963972018c0f1006238dc060816d046a0fec0a1893c81e338dc01880f1029e36ba018c031003638dc00f81211b51053e00d803182ce38dc018814f0242002c68f801518dd053e05f814f024f002c0ae4031824e34e42e290e7126e054c05f804b0c8a1aa460d8231006105ce0078cbe82db1a04007801519b105a60078cf480c3057c08640318c7a3c7c323874b202a0dd40ed9005010200c40fb819f0d5a1e0c030852a82cf38dc09081690016059c6498023190105a60b68c4b02d2012c69d416982d238da0b6ce37024205b40b3868082e300dc0118db282df34d401b8d3c82db38dc0b4816b808e012c65f4169824202fc09e81690aca391c0118db482d3058c2804167803200546d441639886390a0afc71b0dde0fe43d8415382a6397a0aecdaf02ab005464b4153a08a398a0a1cb0f0cea1c6c36486b4824f030409e80c102860fe411b810d0d92085c38d81270799053e1fd814b0f850526023804b1989050e1fc89368283142479e413f809604f6322810c826711b41ac8759029e0d2c2758132827702fc05980b91ad904e627f846d02720d34870832907060e3209cc40b127d04ce31282f305a218d2098c1e5036904be1f4802880773e0401d80528257030c707403b87e600ea08fc4531de504761f984490145046e7e08fdf1de5044e23183e6822308e47d2410f816202d46cf40fd863204a207bc647134101de209856703120df41ea900b003201da07acfc70d4901f603e818081b708dc7d2864504321aa40c08199011102861f180a081b3118c24e40d1875a07c2066c237046a3732017c65b135e00ba05ec2b121420d2a05bc2b31ee102a617e81e68143159c0a9846707ad01e61c080f680ef13b403c406583b63efa019c5e70066178201bc05b078601941c2850506920d3400c8493006e0d5c03b408d801e002c62a407d8332273203dc00f0016314203bc07908e5016e1c2834d00ee016c76340778a0a0e141a4801906ae01dc03cc4eb09760cdc1954077870a0d24249805b00ca11ca02dc065070a141400f807900f601f4224846708c20d2402d801909ee102c39e815307aa01dc80880d90382158c04681332022145419081b704ee04bc6be8241197d02361908df680fb0e141a2807907a6103c20580551e363b4203dc0790046016c20583d50ac6375202dc385069a119c1a480650a0a016c17c83b701ea04ca03cc3850a0a401c1a68467079e01f202dc467014101561ad835702ed00de02a8385069201941c28505006e0cac1da834d08ce016c0a9807780ee150201bc065070a1414209840f08160d3401b83b7026501561c28055069901de04686210a8a)))) (q (q (ReplayFast.packedGroup 6 0x1e402a8348812b0dd4092407f87be09fc04e407b83ba24c2038c31500e1015e027823500ad01ae0078cea80cb002c074405b846a248a021c049035500ce06d80471c2d000600f8023019201ac0328d4f00ca050c03f8001006e016c0198d651a92349409a8d6704fe3ff436389771992010c6b0403380ca01fc000803700b600cc691827f0b8a025c6af860f00f6033c1f98d5d0892158c1a590e107a20f9484b403380ca050c03f805b026a35346b48fe1021a00cc4bb8cce80ff01940e3407b8c1e19ba032c06500d7000409a8037004a19cc04b40658192008c02d8001006e04d40128097039a072c035807b1b86377413f80bf006e019466f8dbd001e04fa032c0651b7501ee03f8ea3006e3a84739807b001e340a03fc0b9009600dc13f80951d1a08d481d8b31008101ae0128249026a000401b807f1d5237940358ee0812f06d40db82cd0152025a04ac0c7001e0c844e28d0e80ff0094124813500fe37247568e7700f6002c00c8caa80ff04d405f807f1d2237ac11a8c1b0016006465c407f817e04d402d806b1b7e04fc11b8033001e3382035c0bf026a016c11c806b027e00cc00c812e80d708e40a580bf009604d4000803700b630b40a681d90162197403581110c7a18e41b482771e3e19c41a68349036e428c03f80ed08ce058405381cd017a340412d80c5133a266c04a809f133d02c609a8019016105360da81b9039609dc680800f00d504d61928000810302fc13f8cc28003020400080c91d8104b6005800f18bd02060008e970002020402d82371d7e3af40418b3d016a3642041cd4b1d79020600080251cf501ee02580b9047a2ffa02dc05b000200dc725405b9c6e009403d805b010239bc0b8831d02de032400c8e6d00a2031c6fa40819a72020404181db025a04d40118d9c826b02fc13f863b046e008c0648db4825b076c05d82350c7609fc6f84083810604b40118da4825b03247188ded018f02ec025827f00d5020671980810123008c6db40819bf226a435480bb00962df400c8ca080f70094000807b004a000471a8e29010202ec046c235011326ac726405b864a000402d81c900f701ec040c0231b5501ee6f880f90002266469b80b90c8a1aa47278e35135238a202dc05b0002392a03bc00b00323252015c0111ae9000600081e9005501460058c9a805700640008569005601dc044808100f63cec028407b805601ec011800b18da010c63c408980ee000401580230112003c00589c518b902264e2800f0016023407480910202031c6324077805601f434080030016075c6478c9f046e3122000c3390002142403b40018046000203ec00b1921000603e8d23000201f404480171a8a353c015812d0086356a096c12d001e3302096c12d000608d44b3814d1ab904b6008800f1975022603e802b001631da040c00b18e501460058c70800300ac03e81731be2014400180011a66350c6a0801104fe11647fe86c70d861a243b8812d0ca2173a03ec0891b820224040802b026a054c00b8db9000601f46eb4153811200ac0078cdc826b0224040802b026a054c0ae800b19050576001807c82a7022401581d71b7104d6044808d0055022600c80890056002c6544089810200ac0018089026a08d4019414d87d23e0411481ef01b904d601582350006259c0e6800f1a1d04be005800f18d503d62b183e9048503a60078c5681cf002c0078c688113022407380171d11039e01580b18016075c653409180160242044c0890162005c74340b18056000411c8057002e37f2044c02b016202240eb8ca4816300ac000823900ae022401581d71909024600781d718b50226005802a810300ac04080191ead020601580810122022471d8e411c7e0dc40ed80f51f61022604481891cdd0246041802a811300046f8814b04fe116402b864104720dc47364083804a020a040c0810056002c0448019192102262828235000602244d58fd71ccd0226007800119ee37c402bc14b04fe015a040c19b0101015e22c80568107002c00c8c8e81030094717407d839600be11b89668057008c0158d2301c200ac03e802f037a00ac0738d531a9d00be01580e1005e01f605d81431a5100be0158d51037a00ac073802f009208d466380338396259a017c1bd01ce077c6a8802b805e050401581bd00fa039c01980e90c860742019c02b037a01f4017808901ce0134019815d0046378c1b881db039a059a019c1bf20c500ae019802b00463702019c02b037a01f4017808901ce17141e182371a9602fc05a80331c3e04bc6bc4033846e01341b881db17c23c8c35486a50e061d140a981950a5611fc09a402b837a01f4017808901ce15a4280823d006605340ce80b1005607d2019c1bd047a01f4017808901ce15a4280814d033a3a94015c569009a0dc40ed80831dee112435486a51fba0f5c019865f0e061d142078329064e00ac04081530a5202441a7854b0781067608286a903e1053611e80bb1a9503a60118dc681130224074814c82bb008c6f3414d80463772074c08900fa039c0de80e901763a8a074c1050d523b6c4d481d0811301f40de8089004603a40ce8dc281d304143548dc317c2374a065c181040a060a044c1bd047a00bc073808901763a6a044c04d063a04145ff86a90112057203ec0c7005f06f4017807d01d2104c011814d00a6) (q (ReplayFast.packedGroup 6 0x2cf403a8ec681033b2403ac0770ac22ad459e8ba10452066404080751ba102060c28ba11e16071455a801500fb06c40d640518186014203bc3211da101d611a818d0d521a9c33a871b0d8a030c1fd80ef105a0f3410b80fb07b6112413b80df016e179a016c0e7005a1912037c3130141014611a805080b7087c02d4063846e3bec5a0821280b7016c0bf81590359016e0e2807500c6093202bc0c301823812028c93d07f602c201cc03901ad01360d880ca808b004c0784035800e00d201bc187012d00c6059809e800b077403740039a7202a472a80a5000a390c0018031006e397c6f88e4b0032038c03d807c8007011400c800300fa1a040118f57046a03aa022ce61006e011472f804d0172076c028816300ae38dc731810d12d633c202bc02300ae01b46da823701e5015e6d38e3f07fa08f402d40519c8201b4048404d9c6a030c0268cef135a08dc66b8e50809b008c0468daa808b00dc0268019008a000c0288ef506e20c647ed4045809a01140ed837100ae02e408f4057809a39040428090808b01347378e3b08a6030c31e86470dfe1c7419f83151ec900de7308f4d006e398402b8077006e38d4061804503223942022ce53046e022467780450101015e7308019015601f477a802300ae3d5a055c0b9020a1aa436381911c6e04cc73140a78016326202bc0571be1001605480051ca9028680e83170251001605280ab000a028471f836f014d0286061804d06de05dc779831706264072002c0ab014200f47308617000a11241258e5c800b185c281804d06de0ce418e834112761bf41f98ee50009028671b80c31cca01341b780a0815702ac0188e4a815702f471b80ab00c2398a05ec03d03223982058c71b0dde1ec2055ce531ca20fe411b87651be102a60008e4301560c940558e371be202fc0258e4b06de046c7308011015102ae05585671e3a00f2055c0e51cba02940558e631cca38dc7258157024630d4040c0811be102ae71b80ab1afa040c73040ab802202d404a40a9820635f2052c0931c55027627683668127024c04e803d0a0e078c0ea81b905120bd417b82d3032d0276049803d0a0e308a035c44900d5025e087813a812b0dbc02680b08127009472140798ac60fa4055406b8ac603a478d4035808a024c01a405b82a2063a02acf291d1d014e0008e428087007c721803d9cbe00f4021805500b637c4027836d00f2014c03e8e25002600546998da703b6025406780d480a700f402180551be2016c03c8053024e01ac04b81011c55025e0018d31014a34ea035c173020201aa029c00b0006004c0294079984a016e71b8df1009e0db405f811a80ab010c01e83251c95014e3408fe7003633347ab40438086014c02a805b012e073c72e405b986a010a02ac01703ad014e021800b0006004c00d801d1eae01f43408ccd1fcd010e71b805300860db469c804d035202a2029ce370086397402990131fa60b3402a81e70406309c7254055863a227c7254053808600f402a80530086048c71581ab002a36ba029ce651c96014c64b8123065e06a480240558086005c69c8df1017e034c03c405386d20dd41a68cbf18de349c2248123065e02fc13f82411e7234741f980531a7d010e71b805506da00f472e801d013a006c02d8179018e02f467a8db5008638c202dc1a9039e38ac02d8dae817b02f40248cf0818f0db408c8da519b20316024813c813b0db471980131942006c1978933013a36dc3788f070176191c0ec8049202633c202ace5d003a392c01e831d1cc23f5c02a84ee817b3f0408e8ef281631c842bb8ef2813b38cc11a8db6807b397c72a80bd007a027409780c91c95027671b80b9013a0484693824707b637dc0148df2813b027401890ad1c5502760708c4b016234ec6f9804b018a002c04e83f9018d03860188123018a1a0400b806a807b38dc05e803d025e34e40708313062e407472540e18186392c02680a98252191c1858fa2814303f47ed403d817a00f4036831d015238ac35580a1113e078473340a180da38ac0f08d3f014233ca054c06d018602a471881251c6502a618e80e10152227c0618e69024a39aa070c0e1001e028409f81148153030c67a812519ed00f605e803d1b5e02a40ab8e5c815304fc0618e2b1a7233c40ed80450152055201ec1170079048e0b5860d19c5045e28589411cc100f605e8143022e054c09181cf06be404c01e90768247048c035806102d1048e0a583750186048c7188cf503b601140548015193d048e0618061024601c20a9ce6900c238b20a6c34b069a438484a8392829734c40308d40828700846d7413f86ea34e205ece55027e02f4725413f86da03260648df0817b38dc09f812101c2007405e413f803636ba092c3fb024904d625e88e308e504be1b683751a6d04964d2815f0eb9045e08b8dac80c3030c03041239a6201146754117818636d40308da4819f3c2418680ce822b347c6a18d3302323502076c34f06d20d1a074c4f507b1034e1978c96819f1bf480140c983ba045a063c3191271031673180718c8e1bc41fc8fed061e3ed2037c07100dd02f66ce8def00da37b205cc0c1018637ba058c3751a75028e20b80a28153001c09140a78cb237c2050c375008a045204fc04701a5027664f80151b6901e61ba804b2009015623084670a1e015427b80a080ab) (ReplayFast.packedGroup 6 0x3e052800105ea007c01c8076800b00040178001003200740444001803239ec00080051bf9000673e8001001e39e2008c5470b8e023c00d9064801f004400c8e7b1d0a158c7158e81138a073459e8cfd0262360c0078d45012a02d473840119d0a00cc01380111bf6004400c8e7b006a158c01d802b1aea02d40184035803239ec023809b1bfd00c61b68ef30aee3f02008c0191cf6013c4e28035017e00ec008804f0062053c7444035938a006473d804f0076013c67c8d8106a203fc4d04027806638040138cff01363a2a013c0191cea02fc73d804f06a2003c4d18d450026328c19786471e721c1437383f3004d00ce0008034803300647408019064238aa00cc033003200746ad402d8646024a014c0091c9500660498019003e068c5c08ed100323cbc00f401980e627140168029006e068c191804b0002053402e8461003213dc02881e11fae158c2e081930af605ec0da405180523b42025c029005a2714039802500a100de0c08029005a01cc4e2801704320094028803706463cbc768403784ee00840eb804b00aa00dc01c8ed08097012c70b4055906a3a6a028c14d026a0d2423b84930139013605d8110808f013c55c4035807a389a019c321012500c61b6819e805f2714049401986ce0062016c1e303aa00b40dc9075051100b604981e30a0e1c542f4402983422dfc0e681b5036e00a404381a302fa08840404029839a41bc847401f83420c8c14280588023003c0088cd280330d2c8538348802b00146f8400d80260512005ce5d00132714190801f1b2e002474d80b51a1e3b4c08689771c2d00260048cd700ed00267598011001200341928e9b016a343c763805107be385c02387190892374400580151965003675980191d3600b400680b500663b4a00cc0091d3600b400c8d0b00c2345a00cc07700123a6c01680b50032344c68c8d1719d204e413f877300d63f2a00cce9b016a002400c80291a22004409e402d9a1e3a6c0168ec71c2e01fc76a402d9a1e003474d8e171daa011c018827f03561a1c774802f1ba100a60a48ce6803303c40ad838b21ca07940d385a5006900261908009003e365a004c18500ee00a400c802d1d7a0024014801900ee0614016c1cd1702060c7f4820d044a0bdc0ff8be905120b02004c009005200640164009809a3a6c02a8009005202d403b8cd701b63b4a02ac029003232ca026c049009e339a014c9c5005100b603b801f030a3dec505822500b500a60168eaf00ee007c0268029005a3aca026c05f016a007c01680551a0e3acc75c80631d620f7c02640638092191c6a58705046a08dc7478dcb005e3ada02fce93005b00b41908ebc805b0c8402f4029839a00a401681cd1a36036409b851e80bf3a6c00f898b1a1e02d4024835101ee191435486c71d9e01dc0c880631da5016e0e58fe9041601a202bc0ad00d10156007801119a900b6016851e809b114c02a8f64805b05940b6402786a23a3c0e1831a8017191c373832f001603b418d401f805a009c00f80391d3d00b64e2804d005900e65728b3d05da00e2026c01515ca009c00f832105da00e46ed8e1b1a2a02ec4bb806e80730fa41148108806b0d2401c8f26805b00b4843803480730edc2a3402d830a009c07a8075030a009c07a8ae5003e0bdc0e2828900bd002e005832f2009009e013802d167a3b22016cec7004f27140138019003e0614016807d0ae900b60268027938a009c009803515ca009c00d8023045200b2011c02301ad00b6572802d0642016a01ac21f03620602016c0270642007c00d80af00da2e840d8822901163cb47aa834a804f009c57289c5007208a403c802795ca00b400f8185010a282c0c08183033206ec0e6802700ca00d4044805700e23a8c70e807b1d89009e06b80270216019c24b808b10460372033c08306960d34033838701a20372045c49701ba1ef476c84ed097a3e22042c01f030a0214045807d845207345c0809b20e6083403e408b8452016a042c22906423aec1148321005a3a6c1908084806b32b474a8d551a12030c01a408580c23b72016c02d15ca0214505803980720602044c0f9020e3832042c02d045201e600a8078810302048394083869a0d2c870909709d20e4a040c55b20da13cc152908e80f30c84036805a80df08d449e406d9d3601b46ed402d830a007c0378183039a00b40c181cd1da10196032812c80df088c10f8229003e061403782f700eb06b45c08ed080df0a240ba81c500bf05fc0ff82c11da1016e76180051c3500b61148ba11e16157c016403580be0c2c01a402d8196090c139847880473bfc796401f803e0c94011801f022627145728147005a000475a402f8892028a011c01f022627145728147005a3a7c00f8113138a2b940a3802d030a00bc0118d5d003e15a4045806f012900be00f8113138a2b940a38ebf005b0fa404c40238226271457281470ad2006c009832100f20c0c02d81c500fa060200fc01f1d362cf474f401f8046007c0168b3d039a3b3470980bf005d00b600f8ec68047050403a401f938a01d40118141003e00640268107039a060c10c8b810332030c017802d0d521b1c0c581b30b5d013600c81851da22e84114804c80cb0774032402380460204190806d1ba1020603a80230186050406680828047008c03ac0751d6a2cf475940758102))) (q (ReplayFast.packedGroup 3 0x240538040800b00040048007000a000c022803c800f00040048052800b00a4000c0a500ee000400b800f000e02940d08023000a072c02b40058002029479783210042005c003801f000a00642b1802503c206bc00e8219140d009618180a48047270c0524019814a0004190801700420094003801903823a6c7638dd11d663af470b83fb05c100760e08e9b1ba20134769400f803a0002003c0a5000e026c55a8ed0800f001c0108000800f00040528f31000e02940008ae5034a008a003c0a5001e0c8474d812b014a000400b8321043e08a410c8005005a09dc10a86c70c8a34540038cb6801f0004007803f0149) (q (ReplayFast.packedGroup 2 0x240018007007a07940059013001e00340028d7d21a202d467880c51cc5002e0058000801f003c00080090006004c003803d21ca07940028e6121a233c464b8f8100920d4419785a5067a0da4008400f800200240018013000e00f40f280052026006c6f88e3900020024001803d21ca09dc02780091b62) (ReplayFast.packedGroup 1 0x2002400180430002002400180450052001400080091caa00040048014800b00040048e370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23053 : (runProg 6 (evenMask 217) (s23053,get4 s23053 0) p23053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h77 h85 h89 h98 h116 h117
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u21 := (R u85 Z1042 85)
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
  have good : Claims4 f s23053 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1235 96),Z5354,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,(R (R Z6338 u58 58) u77 77),Z2209,Z2209⟩,⟨Z3204,(R Z7419 u77 77),Z3204,Z3204⟩⟩,⟨⟨(R Z323 u3 3),Z4984,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1489,Z5469,Z1489,Z1489⟩,⟨(R u48 Z2351 48),(R Z6765 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R (R Z7618 u52 52) u54 54) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z587,Z5092,Z587,Z587⟩,⟨(R u96 Z1652 96),Z5638,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6970,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3666⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5213,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2007,Z5951,Z2007,Z2007⟩,⟨Z2999,(R Z7216 u89 89),Z2999,Z2999⟩,Z3879⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4909,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1348,Z5384,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6414,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3260,(R (R Z7486 u58 58) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z378,Z5012,Z378,Z378⟩,⟨(R u96 Z1546 96),Z5499,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),(R Z6805 u18 18),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,(R (R Z7723 u54 54) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z632,Z5126,Z632,Z632⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5675,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2787,(R Z7057 u89 89),Z2787,Z2787⟩,Z3708⟩,⟨⟨Z1016,Z5259,Z1016,Z1016⟩,⟨(R u48 Z2041 48),Z6034,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3038,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3038,Z3038⟩,Z4743⟩⟩,⟨⟨⟨Z187,Z4930,Z187,Z187⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R (R (R Z6654 u52 52) u54 54) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3324,(R (R Z7521 u18 18) u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z424 1),Z5040,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1578 32),Z5547,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z6890 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3555,(R (R Z7806 u52 52) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z697,Z5147,Z697,Z697⟩,⟨(R (R Z1897 u33 33) u53 53),Z5745,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2834 u117 117),(R Z7093 u18 18),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3763⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5292,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2079,Z6138,Z2079,Z2079⟩,⟨(R Z3103 u116 116),(R (R (R Z7347 u52 52) u89 89) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4775⟩⟩,⟨⟨⟨Z287,Z4951,Z287,Z287⟩,⟨(R u32 Z1432 32),Z5444,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,Z6724,Z2326,Z2326⟩,⟨Z3392,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z512,Z5069,Z512,Z512⟩,⟨(R u32 Z1629 32),Z5601,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z6931,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3618,Z7851,Z3618,Z3618⟩⟩,⟨⟨(R Z772 u77 77),Z5179,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1971 u98 98),Z5796,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2924 113),(R Z7163 u54 54),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3859⟩,⟨⟨(R u85 Z1186 85),Z5327,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2159 u58 58),Z6230,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3152 u117 117),(R Z7392 u58 58),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1242 96),Z5363,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2214,(R Z6351 u18 18),Z2214,Z2214⟩,⟨Z3208,(R (R Z7442 u77 77) u89 89),Z3208,Z3208⟩⟩,⟨⟨Z335,Z4992,Z335,Z335⟩,⟨(R (R Z1515 u77 77) u89 89),Z5474,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3447,(R (R Z7622 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z593,Z5097,Z593,Z593⟩,⟨(R u34 Z1723 34),Z5654,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2615 113),(R Z7004 u54 54),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5230,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2018,Z5963,Z2018,Z2018⟩,⟨Z3018,(R (R Z7245 u58 58) u89 89),Z3018,Z3018⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4914,Z141,Z141⟩,⟨Z1353,Z5393,Z1353,Z1353⟩,⟨(R u48 Z2253 48),(R Z6430 u54 54),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7493 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z401,Z5016,Z401,Z401⟩,⟨(R u96 Z1556 96),Z5512,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,(R Z7729 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z639,Z5131,Z639,Z639⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7071 u77 77) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3716⟩,⟨⟨Z1029,Z5263,Z1029,Z1029⟩,⟨(R u48 Z2048 48),Z6050,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3045,(R Z7311 u18 18),Z3045,Z3045⟩,Z4750⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4934,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1410 u89 89),Z5430,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2295,(R (R Z6670 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3328,(R Z7539 u18 18),Z3328,Z3328⟩⟩,⟨⟨Z471,Z5046,Z471,Z471⟩,⟨(R u32 Z1582 32),Z5558,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),Z6897,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3561,(R (R (R Z7820 u52 52) u58 58) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z723,Z5153,Z723,Z723⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5761,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2839 u117 117),Z7103,(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3824⟩,⟨⟨(R u85 Z1126 85),Z5303,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6162,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3109,(R Z7352 u89 89),Z3109,Z3109⟩,Z4786⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4956,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5449,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,Z6729,Z2333,Z2333⟩,⟨Z3397,(R (R Z7559 u18 18) u54 54),Z3397,Z3397⟩⟩,⟨⟨Z524,Z5073,Z524,Z524⟩,⟨(R u32 Z1637 32),Z5609,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2472 112),(R (R Z6941 u54 54) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨Z777,Z5184,Z777,Z777⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨(R u113 Z2936 113),Z7172,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3863⟩,⟨⟨Z1201,Z5333,Z1201,Z1201⟩,⟨Z2172,(R Z6274 u54 54),Z2172,Z2172⟩,⟨(R Z3157 u117 117),(R Z7396 u58 58),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4867,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1255,Z5375,Z1255,Z1255⟩,⟨Z2228,(R (R (R Z6377 u18 18) u52 52) u116 116),Z2228,Z2228⟩,⟨Z3234,(R (R Z7469 u54 54) u77 77),Z3234,Z3234⟩⟩,⟨⟨Z353,Z4996,Z353,Z353⟩,⟨(R u32 Z1522 32),Z5481,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R (R Z6795 u18 18) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,Z7632,Z3455,Z3455⟩⟩,⟨⟨Z616,Z5109,Z616,Z616⟩,⟨(R u34 Z1727 34),Z5663,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨Z2774,(R (R Z7025 u52 52) u116 116),Z2774,Z2774⟩,Z3688⟩,⟨⟨Z967,Z5248,Z967,Z967⟩,⟨Z2026,(R Z5986 u89 89),Z2026,Z2026⟩,⟨Z3029,(R (R Z7266 u52 52) u116 116),Z3029,Z3029⟩,Z4733⟩⟩,⟨⟨⟨Z160,Z4921,Z160,Z160⟩,⟨Z1362,Z5398,Z1362,Z1362⟩,⟨(R u48 Z2260 48),(R Z6498 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7499 u18 18),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u1 Z408 1),Z5021,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1560 96),Z5525,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),(R Z6864 u54 54),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,(R (R Z7776 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z676,Z5139,Z676,Z676⟩,⟨(R Z1843 u52 52),Z5720,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2820,(R Z7082 u18 18),Z2820,Z2820⟩,Z3739⟩,⟨⟨(R u85 Z1070 85),Z5267,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2064 112),(R Z6081 u54 54),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3073 u52 52) u58 58),(R (R Z7315 u18 18) u54 54),(R (R Z3073 u52 52) u58 58),(R (R Z3073 u52 52) u58 58)⟩,Z4757⟩⟩,⟨⟨⟨Z247,Z4938,Z247,Z247⟩,⟨(R u32 Z1414 32),Z5434,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,Z6713,Z2311,Z2311⟩,⟨Z3337,(R Z7544 u18 18),Z3337,Z3337⟩⟩,⟨⟨Z481,Z5060,Z481,Z481⟩,⟨(R u96 Z1602 96),Z5582,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),(R Z6902 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z738,Z5160,Z738,Z738⟩,⟨(R u34 Z1931 34),Z5768,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7123 u54 54) u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3829⟩,⟨⟨Z1137,Z5313,Z1137,Z1137⟩,⟨(R Z2130 u97 97),(R Z6178 u18 18),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7383 u52 52) u54 54) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4792⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4961,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1456 96),Z5459,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2343 u77 77),Z6735,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3424,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z538 u3 3),Z5079,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u32 Z1642 32),Z5617,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z6953 u18 18) u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5196,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1993,Z5839,Z1993,Z1993⟩,⟨Z2984,(R (R Z7182 u52 52) u116 116),Z2984,Z2984⟩,Z3869⟩,⟨⟨(R u32 Z1210 32),Z5343,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2188 u98 98),(R (R Z6306 u77 77) u89 89),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3182 u54 54),(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4904,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨Z2236,(R (R Z6382 u18 18) u54 54),Z2236,Z2236⟩,⟨Z3249,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z365,Z5003,Z365,Z365⟩,⟨(R u32 Z1532 32),Z5493,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R (R Z6801 u18 18) u54 54),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,(R Z7716 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z621,Z5118,Z621,Z621⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5671,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7030 u54 54),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3703⟩,⟨⟨Z989,Z5253,Z989,Z989⟩,⟨(R u48 Z2032 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3033,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3033,Z3033⟩,Z4737⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4926,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1376,Z5404,Z1376,Z1376⟩,⟨(R u112 Z2274 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,(R (R (R Z7517 u18 18) u54 54) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z417 1),Z5030,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1574 32),Z5541,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),Z6883,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3530,(R (R Z7786 u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨Z680,Z5143,Z680,Z680⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨Z2830,(R (R (R Z7089 u18 18) u52 52) u116 116),Z2830,Z2830⟩,Z3759⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5272,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),(R Z6110 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3081,(R (R Z7326 u52 52) u116 116),Z3081,Z3081⟩,Z4768⟩⟩,⟨⟨⟨Z262,Z4943,Z262,Z262⟩,⟨(R u32 Z1424 32),Z5438,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,(R Z6717 u18 18),Z2315,Z2315⟩,⟨Z3375,(R Z7550 u18 18),Z3375,Z3375⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5065,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1607 96),Z5591,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R Z6918 u18 18),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3614,(R (R (R Z7841 u52 52) u58 58) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z748,Z5172,Z748,Z748⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨Z2890,(R Z7153 u54 54),Z2890,Z2890⟩,Z3854⟩,⟨⟨Z1148,Z5318,Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u97 97),Z6207,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3138,(R Z7388 u54 54),Z3138,Z3138⟩,Z4799⟩⟩,⟨⟨⟨Z310,Z4972,Z310,Z310⟩,⟨Z1472,Z5465,Z1472,Z1472⟩,⟨(R Z2347 u77 77),(R Z6743 u54 54),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3433,(R (R Z7599 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z561 u73 73),Z5083,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1646 96),Z5625,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z6960 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5208,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1999,Z5858,Z1999,Z1999⟩,⟨(R Z2993 u114 114),(R Z7198 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3875⟩,⟨⟨(R u32 Z1219 32),Z5347,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R Z6322 u77 77),Z2203,Z2203⟩,⟨Z3192,(R (R Z7410 u18 18) u77 77),Z3192,Z3192⟩,Z4829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1236 96),Z5356,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2210,(R Z6346 u77 77),Z2210,Z2210⟩,⟨Z3205,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R Z326 u3 3),Z4985,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1490 u21 21),Z5470,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2352 48),Z6777,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3443,(R (R Z7619 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z588,Z5093,Z588,Z588⟩,⟨(R u96 Z1653 96),Z5642,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2612 113),(R (R Z6987 u54 54) u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3668⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5214,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2014,Z5954,Z2014,Z2014⟩,⟨Z3005,(R (R Z7221 u52 52) u116 116),Z3005,Z3005⟩,Z3880⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4910,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1350,Z5385,Z1350,Z1350⟩,⟨(R u48 Z2247 48),(R (R Z6425 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3261,(R (R Z7487 u58 58) u77 77),Z3261,Z3261⟩⟩,⟨⟨Z379,Z5013,Z379,Z379⟩,⟨(R u96 Z1547 96),Z5502,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),Z6814,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3500,(R (R Z7725 u54 54) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z633,Z5127,Z633,Z633⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5679,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2795,(R (R Z7062 u52 52) u116 116),Z2795,Z2795⟩,Z3710⟩,⟨⟨Z1017,Z5260,Z1017,Z1017⟩,⟨(R u48 Z2044 48),(R Z6042 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3042,(R (R Z7302 u54 54) u77 77),Z3042,Z3042⟩,Z4744⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4931,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1407 u89 89),Z5422,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2285 112),(R (R (R Z6656 u52 52) u54 54) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,(R (R (R Z7533 u18 18) u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z426 1),Z5041,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1579 32),Z5550,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),Z6893,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3557,(R (R Z7809 u54 54) u58 58),Z3557,Z3557⟩⟩,⟨⟨(R Z719 u77 77),Z5149,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,⟨(R Z2835 u117 117),(R Z7094 u18 18),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3764⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5293,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨(R Z3104 u116 116),(R (R Z7348 u54 54) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4779⟩⟩,⟨⟨⟨Z288,Z4952,Z288,Z288⟩,⟨(R u96 Z1440 96),Z5445,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R Z6726 u54 54),Z2327,Z2327⟩,⟨Z3393,(R (R (R Z7555 u18 18) u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z518,Z5070,Z518,Z518⟩,⟨(R u32 Z1633 32),Z5602,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),(R (R Z6932 u18 18) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩,⟨⟨(R Z773 u77 77),Z5181,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1972 u98 98),Z5801,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2927 113),(R Z7165 u54 54),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3860⟩,⟨⟨(R u85 Z1187 85),Z5328,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2165,Z6258,Z2165,Z2165⟩,⟨(R Z3153 u117 117),Z7393,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4861,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u96 Z1244 96),Z5368,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2217,(R Z6370 u18 18),Z2217,Z2217⟩,⟨Z3210,(R Z7460 u77 77),Z3210,Z3210⟩⟩,⟨⟨Z336,Z4993,Z336,Z336⟩,⟨Z1519,Z5475,Z1519,Z1519⟩,⟨(R u48 Z2362 48),(R (R Z6788 u54 54) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z7623 u54 54),Z3451,Z3451⟩⟩,⟨⟨Z595,Z5100,Z595,Z595⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5656,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u113 Z2616 113),(R Z7017 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5236,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2019,Z5966,Z2019,Z2019⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7246 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3884⟩⟩,⟨⟨⟨Z152,Z4915,Z152,Z152⟩,⟨(R Z1354 u89 89),Z5395,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6438 u58 58),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7495 u18 18) u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z403,Z5017,Z403,Z403⟩,⟨(R u96 Z1557 96),Z5514,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),(R Z6838 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3506,(R (R Z7730 u58 58) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z640,Z5132,Z640,Z640⟩,⟨(R Z1812 u97 97),Z5711,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7076 u52 52) u77 77) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3719⟩,⟨⟨(R Z1037 u116 116),Z5264,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u48 Z2050 48),(R Z6058 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3046,(R Z7312 u18 18),Z3046,Z3046⟩,Z4751⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4935,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1411,Z5431,Z1411,Z1411⟩,⟨Z2305,(R Z6686 u54 54),Z2305,Z2305⟩,⟨Z3331,(R (R (R Z7540 u18 18) u52 52) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z472,Z5052,Z472,Z472⟩,⟨(R u96 Z1599 96),Z5559,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z6898 u58 58),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R Z7825 u54 54),Z3564,Z3564⟩⟩,⟨⟨Z735,Z5155,Z735,Z735⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5762,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2840,(R Z7104 u58 58),Z2840,Z2840⟩,Z3825⟩,⟨⟨(R u85 Z1127 85),Z5304,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6166,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3115,(R (R Z7364 u52 52) u116 116),Z3115,Z3115⟩,Z4789⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4957,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5454,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z6730,Z2335,Z2335⟩,⟨Z3399,(R (R Z7560 u18 18) u54 54),Z3399,Z3399⟩⟩,⟨⟨Z531,Z5075,Z531,Z531⟩,⟨(R u32 Z1638 32),Z5610,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),(R Z6946 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5185,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1984,Z5817,Z1984,Z1984⟩,⟨Z2973,(R Z7173 u77 77),Z2973,Z2973⟩,Z3864⟩,⟨⟨(R u32 Z1203 32),Z5339,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2183 u98 98),Z6290,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3158,Z7397,Z3158,Z3158⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4885,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5376,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2229,(R (R (R Z6378 u18 18) u52 52) u116 116),Z2229,Z2229⟩,⟨Z3235,(R (R Z7471 u58 58) u77 77),Z3235,Z3235⟩⟩,⟨⟨Z354,Z4997,Z354,Z354⟩,⟨(R u32 Z1523 32),Z5483,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R Z6797 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R (R (R Z7699 u52 52) u89 89) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z617,Z5115,Z617,Z617⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5665,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨Z2775,(R Z7027 u54 54),Z2775,Z2775⟩,Z3697⟩,⟨⟨Z969,Z5249,Z969,Z969⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨Z3030,(R Z7273 u54 54),Z3030,Z3030⟩,Z4734⟩⟩,⟨⟨⟨Z161,Z4922,Z161,Z161⟩,⟨Z1369,Z5401,Z1369,Z1369⟩,⟨(R u48 Z2261 48),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7500 u18 18),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u1 Z411 1),Z5022,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1561 96),Z5535,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6869 u52 52) u54 54) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,(R (R (R Z7782 u52 52) u54 54) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z677,Z5140,Z677,Z677⟩,⟨(R (R Z1865 u98 98) u116 116),Z5724,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2821,(R (R Z7084 u18 18) u89 89),Z2821,Z2821⟩,Z3741⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5269,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2065 112),(R Z6090 u58 58),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3075 u58 58),(R Z7316 u18 18),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4758⟩⟩,⟨⟨⟨Z249,Z4939,Z249,Z249⟩,⟨(R u32 Z1418 32),Z5435,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,Z6714,Z2312,Z2312⟩,⟨Z3339,(R Z7545 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z484,Z5061,Z484,Z484⟩,⟨(R u96 Z1603 96),Z5587,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),Z6904,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3578,(R (R (R Z7835 u52 52) u54 54) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z739,Z5164,Z739,Z739⟩,⟨(R u34 Z1937 34),Z5770,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2870,(R (R Z7139 u52 52) u116 116),Z2870,Z2870⟩,Z3830⟩,⟨⟨Z1140,Z5314,Z1140,Z1140⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6180 u18 18),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3132,(R (R Z7384 u52 52) u116 116),Z3132,Z3132⟩,Z4793⟩⟩,⟨⟨⟨Z300,Z4965,Z300,Z300⟩,⟨(R u96 Z1457 96),Z5460,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u77 77),(R Z6737 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3427,(R (R Z7583 u54 54) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z544,Z5080,Z544,Z544⟩,⟨(R u96 Z1643 96),Z5618,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z6956 u18 18) u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3653⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5199,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1995,Z5841,Z1995,Z1995⟩,⟨Z2985,Z7186,Z2985,Z2985⟩,Z3872⟩,⟨⟨(R u32 Z1212 32),Z5344,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R Z6314 u77 77),Z2189,Z2189⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z7406 u18 18) u54 54) u77 77),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4905,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1328 u18 18),Z5381,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2238,(R Z6398 u18 18),Z2238,Z2238⟩,⟨Z3250,(R (R (R Z7480 u54 54) u58 58) u77 77),Z3250,Z3250⟩⟩,⟨⟨Z366,Z5005,Z366,Z366⟩,⟨(R u32 Z1533 32),Z5494,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z6802 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3463,(R (R (R (R Z7718 u52 52) u54 54) u89 89) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z622,Z5120,Z622,Z622⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5672,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7032,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3704⟩,⟨⟨(R Z1010 u18 18),Z5254,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u48 Z2035 48),Z6014,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3034,(R (R Z7282 u52 52) u116 116),Z3034,Z3034⟩,Z4738⟩⟩,⟨⟨⟨Z184,Z4927,Z184,Z184⟩,⟨Z1378,Z5406,Z1378,Z1378⟩,⟨(R u112 Z2275 112),(R Z6609 u54 54),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3320,(R (R Z7518 u18 18) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z420 1),Z5032,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1575 32),Z5542,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),Z6884,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3531,(R (R Z7788 u54 54) u58 58),Z3531,Z3531⟩⟩,⟨⟨Z692,Z5144,Z692,Z692⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨Z2831,(R (R Z7090 u18 18) u54 54),Z2831,Z2831⟩,Z3760⟩,⟨⟨Z1095,Z5273,Z1095,Z1095⟩,⟨(R u112 Z2073 112),(R Z6113 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3099 u116 116),(R Z7327 u54 54),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4769⟩⟩,⟨⟨⟨Z263,Z4944,Z263,Z263⟩,⟨(R u32 Z1425 32),Z5439,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2317,Z6718,Z2317,Z2317⟩,⟨Z3384,(R Z7551 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5066,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1608 96),Z5597,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2463 48),(R Z6921 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3615,(R Z7844 u54 54),Z3615,Z3615⟩⟩,⟨⟨Z749,Z5173,Z749,Z749⟩,⟨Z1958,Z5777,Z1958,Z1958⟩,⟨(R Z2891 u116 116),(R (R (R Z7158 u52 52) u54 54) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3855⟩,⟨⟨Z1167,Z5320,Z1167,Z1167⟩,⟨Z2136,(R (R Z6210 u52 52) u116 116),Z2136,Z2136⟩,⟨Z3141,(R (R Z7389 u54 54) u58 58),Z3141,Z3141⟩,Z4800⟩⟩,⟨⟨⟨Z315,Z4980,Z315,Z315⟩,⟨Z1476,Z5466,Z1476,Z1476⟩,⟨Z2348,(R Z6750 u18 18),Z2348,Z2348⟩,⟨Z3434,(R (R Z7606 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z565,Z5086,Z565,Z565⟩,⟨(R u96 Z1648 96),Z5632,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),Z6962,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩,⟨⟨Z920,Z5209,Z920,Z920⟩,⟨Z2002,Z5862,Z2002,Z2002⟩,⟨(R Z2994 u114 114),(R Z7208 u18 18),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3876⟩,⟨⟨(R u32 Z1221 32),Z5351,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R Z6324 u77 77),Z2204,Z2204⟩,⟨Z3193,(R (R Z7412 u77 77) u89 89),Z3193,Z3193⟩,Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z4842,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u96 Z1238 96),Z5357,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,(R Z6349 u18 18),Z2211,Z2211⟩,⟨Z3206,(R (R (R Z7439 u54 54) u77 77) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u67 Z333 67),Z4986,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u85 Z1501 85),Z5472,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2359 48),(R Z6780 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3445,(R (R (R Z7620 u52 52) u58 58) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z590,Z5095,Z590,Z590⟩,⟨(R u96 Z1655 96),Z5646,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2613 113),(R Z6990 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3670⟩,⟨⟨Z936,Z5217,Z936,Z936⟩,⟨Z2015,Z5958,Z2015,Z2015⟩,⟨Z3006,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3006,Z3006⟩,Z3881⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4911,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1351,Z5389,Z1351,Z1351⟩,⟨(R u48 Z2248 48),(R (R Z6426 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3262,(R (R Z7490 u18 18) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z380,Z5014,Z380,Z380⟩,⟨(R u96 Z1548 96),Z5503,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2401,Z6816,Z2401,Z2401⟩,⟨Z3501,(R (R Z7727 u58 58) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z634,Z5128,Z634,Z634⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5687,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2796,Z7064,Z2796,Z2796⟩,Z3713⟩,⟨⟨Z1018,Z5261,Z1018,Z1018⟩,⟨(R u48 Z2045 48),(R Z6046 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3043,(R Z7307 u18 18),Z3043,Z3043⟩,Z4745⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4932,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1408 u89 89),Z5423,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),(R (R (R Z6662 u52 52) u58 58) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3326,(R (R Z7534 u18 18) u54 54),Z3326,Z3326⟩⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨(R u32 Z1580 32),Z5552,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3559,(R Z7810 u54 54),Z3559,Z3559⟩⟩,⟨⟨(R Z720 u77 77),Z5150,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5754,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2836 u117 117),(R (R Z7101 u52 52) u116 116),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3821⟩,⟨⟨(R u85 Z1122 85),Z5298,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2084,(R (R Z6146 u52 52) u116 116),Z2084,Z2084⟩,⟨Z3105,(R Z7349 u89 89),Z3105,Z3105⟩,Z4781⟩⟩,⟨⟨⟨Z289,Z4953,Z289,Z289⟩,⟨(R u96 Z1444 96),Z5447,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,Z6727,Z2329,Z2329⟩,⟨Z3394,(R (R (R Z7556 u18 18) u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z519,Z5071,Z519,Z519⟩,⟨(R u32 Z1634 32),Z5603,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),(R Z6933 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3620⟩,⟨⟨(R Z774 u77 77),Z5182,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1974,Z5802,Z1974,Z1974⟩,⟨(R u113 Z2930 113),Z7168,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3861⟩,⟨⟨(R u85 Z1190 85),Z5330,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2168,(R (R Z6270 u52 52) u116 116),Z2168,Z2168⟩,⟨(R Z3155 u117 117),Z7394,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2218,(R Z6373 u18 18),Z2218,Z2218⟩,⟨Z3211,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z346,Z4994,Z346,Z346⟩,⟨(R u32 Z1520 32),Z5476,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R (R Z6790 u58 58) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z7625 u54 54),Z3452,Z3452⟩⟩,⟨⟨Z612,Z5104,Z612,Z612⟩,⟨(R u34 Z1725 34),Z5657,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2617 113),(R Z7019 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5242,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2024,(R Z5970 u77 77),Z2024,Z2024⟩,⟨Z3026,(R Z7247 u89 89),Z3026,Z3026⟩,Z3885⟩⟩,⟨⟨⟨Z158,Z4916,Z158,Z158⟩,⟨(R Z1355 u89 89),Z5396,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2255 48),Z6445,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7496 u18 18) u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z404,Z5019,Z404,Z404⟩,⟨(R u96 Z1558 96),Z5522,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),(R Z6851 u54 54),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3508,(R Z7732 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z643,Z5133,Z643,Z643⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨Z2818,(R (R Z7077 u54 54) u77 77),Z2818,Z2818⟩,Z3733⟩,⟨⟨(R Z1040 u116 116),Z5265,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2058 112),Z6070,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3051,(R Z7313 u18 18),Z3051,Z3051⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4936,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1412 u89 89),Z5432,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2308,(R Z6701 u58 58),Z2308,Z2308⟩,⟨Z3333,(R (R Z7541 u18 18) u54 54),Z3333,Z3333⟩⟩,⟨⟨Z475,Z5058,Z475,Z475⟩,⟨(R u96 Z1600 96),Z5566,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),Z6899,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3566,(R Z7830 u58 58),Z3566,Z3566⟩⟩,⟨⟨Z736,Z5156,Z736,Z736⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5764,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2861 u52 52) u54 54),Z7106,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z3826⟩,⟨⟨(R u85 Z1128 85),Z5305,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6174 u77 77),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3121,Z7375,Z3121,Z3121⟩,Z4790⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4959,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5455,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,Z6732,Z2338,Z2338⟩,⟨Z3412,(R Z7562 u18 18),Z3412,Z3412⟩⟩,⟨⟨(R Z533 u3 3),Z5077,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨(R u32 Z1639 32),Z5611,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2474 112),(R Z6950 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3647⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5186,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1989,Z5819,Z1989,Z1989⟩,⟨Z2978,(R Z7177 u89 89),Z2978,Z2978⟩,Z3866⟩,⟨⟨(R u32 Z1206 32),Z5340,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2184 u98 98),(R (R Z6294 u18 18) u77 77),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z7398 u18 18) u77 77),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4892,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5377,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2230,(R (R (R Z6380 u18 18) u52 52) u116 116),Z2230,Z2230⟩,⟨Z3236,(R Z7472 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z356,Z5000,Z356,Z356⟩,⟨(R u32 Z1530 32),Z5488,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),(R Z6798 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,(R (R Z7700 u54 54) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z619,Z5116,Z619,Z619⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5666,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨Z2776,(R (R Z7028 u54 54) u58 58),Z2776,Z2776⟩,Z3699⟩,⟨⟨Z971,Z5250,Z971,Z971⟩,⟨Z2029,Z5998,Z2029,Z2029⟩,⟨Z3031,Z7277,Z3031,Z3031⟩,Z4735⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4923,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1374,Z5402,Z1374,Z1374⟩,⟨(R u112 Z2269 112),(R (R Z6514 u54 54) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7514 u18 18) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u1 Z414 1),Z5028,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z5537,Z1572,Z1572⟩,⟨(R u48 Z2409 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,(R (R (R Z7784 u52 52) u58 58) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z678,Z5141,Z678,Z678⟩,⟨(R Z1869 u116 116),Z5732,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2822,(R Z7086 u18 18),Z2822,Z2822⟩,Z3756⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5270,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2067 112),Z6098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3077 u52 52),(R Z7318 u18 18),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4761⟩⟩,⟨⟨⟨Z258,Z4940,Z258,Z258⟩,⟨(R u32 Z1419 32),Z5436,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,Z6715,Z2313,Z2313⟩,⟨Z3352,(R (R (R Z7546 u18 18) u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z497,Z5062,Z497,Z497⟩,⟨(R u96 Z1604 96),Z5588,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2459 48),Z6908,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3596,(R (R (R Z7836 u52 52) u54 54) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z740,Z5166,Z740,Z740⟩,⟨(R Z1948 u54 54),Z5772,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2876,(R Z7140 u54 54),Z2876,Z2876⟩,Z3831⟩,⟨⟨Z1141,Z5315,Z1141,Z1141⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6190 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3134,(R (R (R Z7385 u52 52) u58 58) u116 116),Z3134,Z3134⟩,Z4797⟩⟩,⟨⟨⟨Z308,Z4969,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5463,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u77 77),Z6741,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3428,(R Z7584 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z545,Z5081,Z545,Z545⟩,⟨(R u96 Z1644 96),Z5619,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R Z6957 u18 18),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5202,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1996,Z5842,Z1996,Z1996⟩,⟨Z2988,(R Z7189 u77 77),Z2988,Z2988⟩,Z3873⟩,⟨⟨(R u32 Z1215 32),Z5345,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2192,(R Z6318 u77 77),Z2192,Z2192⟩,⟨Z3189,(R (R Z7407 u18 18) u77 77),Z3189,Z3189⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4906,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5382,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2240,(R Z6400 u18 18),Z2240,Z2240⟩,⟨Z3251,(R (R Z7481 u54 54) u77 77),Z3251,Z3251⟩⟩,⟨⟨Z375,Z5006,Z375,Z375⟩,⟨(R u32 Z1534 32),Z5497,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R (R Z6803 u18 18) u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3464,(R (R (R Z7719 u52 52) u89 89) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z628,Z5121,Z628,Z628⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7039 u18 18),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3706⟩,⟨⟨(R Z1014 u52 52),Z5256,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3035,(R (R Z7293 u18 18) u77 77),Z3035,Z3035⟩,Z4741⟩⟩,⟨⟨⟨Z185,Z4928,Z185,Z185⟩,⟨Z1380,Z5413,Z1380,Z1380⟩,⟨(R u112 Z2279 112),(R Z6610 u54 54),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,(R (R (R Z7519 u18 18) u58 58) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z421 1),Z5036,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1576 32),Z5543,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R Z6886 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3533,(R (R (R Z7803 u52 52) u54 54) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z694,Z5145,Z694,Z694⟩,⟨(R (R Z1894 u33 33) u53 53),Z5743,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2832,(R Z7091 u18 18),Z2832,Z2832⟩,Z3761⟩,⟨⟨(R (R Z1116 u18 18) u21 21),Z5280,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨(R u112 Z2074 112),(R Z6114 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3100 u116 116),Z7328,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4773⟩⟩,⟨⟨⟨Z267,Z4945,Z267,Z267⟩,⟨(R u32 Z1430 32),Z5440,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,(R Z6720 u89 89),Z2318,Z2318⟩,⟨Z3385,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5067,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1627 32),Z5598,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2464 48),(R (R Z6926 u52 52) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3616,(R (R Z7846 u54 54) u58 58),Z3616,Z3616⟩⟩,⟨⟨Z768,Z5174,Z768,Z768⟩,⟨Z1959,Z5778,Z1959,Z1959⟩,⟨(R Z2892 u116 116),(R (R (R Z7160 u52 52) u58 58) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3856⟩,⟨⟨Z1173,Z5321,Z1173,Z1173⟩,⟨(R u34 Z2141 34),(R Z6214 u54 54),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3143,(R Z7390 u54 54),Z3143,Z3143⟩,Z4802⟩⟩,⟨⟨⟨Z320,Z4981,Z320,Z320⟩,⟨Z1482,Z5467,Z1482,Z1482⟩,⟨(R u48 Z2349 48),Z6757,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,(R (R Z7612 u52 52) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z567,Z5089,Z567,Z567⟩,⟨(R u96 Z1649 96),Z5633,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R (R Z6965 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3663⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5211,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z2004,Z5883,Z2004,Z2004⟩,⟨(R Z2996 u114 114),(R (R (R Z7209 u18 18) u52 52) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3877⟩,⟨⟨(R u96 Z1229 96),Z5352,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R (R (R Z6326 u52 52) u77 77) u116 116),Z2205,Z2205⟩,⟨Z3201,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3201,Z3201⟩,Z4832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1241 96),Z5362,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2212,(R Z6350 u18 18),Z2212,Z2212⟩,⟨Z3207,(R (R (R Z7441 u58 58) u77 77) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z334,Z4990,Z334,Z334⟩,⟨(R u85 Z1507 85),Z5473,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2360 48),(R Z6786 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3446,(R (R Z7621 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z591,Z5096,Z591,Z591⟩,⟨(R u96 Z1658 96),Z5653,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2614 113),(R (R Z7003 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨Z941,Z5225,Z941,Z941⟩,⟨Z2017,Z5962,Z2017,Z2017⟩,⟨Z3009,(R Z7244 u89 89),Z3009,Z3009⟩,Z3882⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4912,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1352,Z5390,Z1352,Z1352⟩,⟨(R u48 Z2249 48),(R (R Z6427 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7492 u18 18),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z391,Z5015,Z391,Z391⟩,⟨(R u96 Z1549 96),Z5511,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2402 48),Z6817,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,(R Z7728 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z638,Z5129,Z638,Z638⟩,⟨Z1799,Z5692,Z1799,Z1799⟩,⟨Z2807,(R (R Z7068 u18 18) u77 77),Z2807,Z2807⟩,Z3715⟩,⟨⟨Z1027,Z5262,Z1027,Z1027⟩,⟨(R u48 Z2047 48),(R Z6048 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3044,(R (R Z7309 u18 18) u89 89),Z3044,Z3044⟩,Z4749⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4933,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1409 u89 89),Z5424,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3327,(R Z7537 u18 18),Z3327,Z3327⟩⟩,⟨⟨Z470,Z5045,Z470,Z470⟩,⟨(R u32 Z1581 32),Z5554,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z6896 u54 54),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,(R (R (R Z7818 u52 52) u54 54) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R Z721 u77 77),Z5151,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5760,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2837 u117 117),(R Z7102 u54 54),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3823⟩,⟨⟨(R u85 Z1125 85),Z5301,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2105 u33 33),(R Z6158 u58 58),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3108,(R Z7351 u89 89),Z3108,Z3108⟩,Z4784⟩⟩,⟨⟨⟨Z293,Z4954,Z293,Z293⟩,⟨(R u96 Z1445 96),Z5448,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2332,(R Z6728 u58 58),Z2332,Z2332⟩,⟨Z3395,(R (R (R Z7558 u18 18) u54 54) u58 58),Z3395,Z3395⟩⟩,⟨⟨Z522,Z5072,Z522,Z522⟩,⟨(R u32 Z1636 32),Z5608,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3641⟩,⟨⟨Z775,Z5183,Z775,Z775⟩,⟨(R Z1976 u98 98),Z5806,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2933 113),Z7169,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3862⟩,⟨⟨Z1199,Z5331,Z1199,Z1199⟩,⟨Z2169,(R (R Z6272 u52 52) u116 116),Z2169,Z2169⟩,⟨(R Z3156 u117 117),(R Z7395 u58 58),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4864,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u96 Z1247 96),Z5374,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,(R Z6374 u18 18),Z2226,Z2226⟩,⟨Z3222,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z350 u69 69),Z4995,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1521 32),Z5480,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R Z6793 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R Z7631 u58 58),Z3454,Z3454⟩⟩,⟨⟨Z614,Z5108,Z614,Z614⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5658,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R Z2626 u116 116),(R (R (R Z7022 u52 52) u54 54) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3684⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5247,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨Z3028,Z7265,Z3028,Z3028⟩,Z3886⟩⟩,⟨⟨⟨Z159,Z4920,Z159,Z159⟩,⟨Z1360,Z5397,Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z6446,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7498 u18 18) u58 58),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z405,Z5020,Z405,Z405⟩,⟨(R u96 Z1559 96),Z5523,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2406 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3509,(R (R Z7770 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z644,Z5138,Z644,Z644⟩,⟨(R u34 Z1822 34),Z5719,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2819,(R Z7081 u77 77),Z2819,Z2819⟩,Z3735⟩,⟨⟨(R Z1041 u116 116),Z5266,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2061 112),(R (R Z6078 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R (R Z7314 u18 18) u52 52) u116 116),Z3052,Z3052⟩,Z4755⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4937,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1413,Z5433,Z1413,Z1413⟩,⟨Z2310,(R Z6706 u58 58),Z2310,Z2310⟩,⟨Z3335,(R Z7542 u18 18),Z3335,Z3335⟩⟩,⟨⟨Z478,Z5059,Z478,Z478⟩,⟨(R u96 Z1601 96),Z5571,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),Z6900,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,(R (R (R Z7833 u52 52) u54 54) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z737,Z5159,Z737,Z737⟩,⟨Z1924,Z5767,Z1924,Z1924⟩,⟨(R Z2865 u52 52),(R (R (R Z7122 u52 52) u89 89) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3828⟩,⟨⟨(R u85 Z1131 85),Z5306,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2110,(R Z6175 u77 77),Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7380 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4791⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4960,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1452 96),Z5457,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2342,(R Z6734 u18 18),Z2342,Z2342⟩,⟨Z3417,(R Z7563 u18 18),Z3417,Z3417⟩⟩,⟨⟨(R Z536 u3 3),Z5078,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u32 Z1640 32),Z5616,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2476 112),(R Z6951 u18 18),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5188,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1990,Z5833,Z1990,Z1990⟩,⟨Z2979,Z7181,Z2979,Z2979⟩,Z3868⟩,⟨⟨(R u32 Z1209 32),Z5342,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2185,(R Z6298 u77 77),Z2185,Z2185⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R Z7400 u18 18) u77 77) u89 89),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4899,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5378,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2231,(R (R Z6381 u18 18) u54 54),Z2231,Z2231⟩,⟨Z3248,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),Z3248,Z3248⟩⟩,⟨⟨Z357,Z5001,Z357,Z357⟩,⟨(R u32 Z1531 32),Z5489,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6800 u18 18) u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R (R (R Z7706 u52 52) u89 89) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z620,Z5117,Z620,Z620⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5667,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨Z2780,(R Z7029 u54 54),Z2780,Z2780⟩,Z3701⟩,⟨⟨(R Z984 u81 81),Z5251,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨Z3032,(R (R (R Z7278 u52 52) u54 54) u116 116),Z3032,Z3032⟩,Z4736⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4924,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨(R u112 Z2273 112),(R (R Z6578 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,(R (R (R (R Z7516 u18 18) u52 52) u89 89) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),Z5029,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1573 32),Z5540,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R (R Z6875 u54 54) u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,(R (R Z7785 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z679,Z5142,Z679,Z679⟩,⟨(R (R Z1870 u98 98) u116 116),Z5733,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2823,(R Z7087 u18 18),Z2823,Z2823⟩,Z3758⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5271,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2070 112),Z6102,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7319 u18 18),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,Z4763⟩⟩,⟨⟨⟨Z261,Z4942,Z261,Z261⟩,⟨(R u32 Z1420 32),Z5437,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,(R Z6716 u77 77),Z2314,Z2314⟩,⟨Z3372,(R (R Z7549 u18 18) u58 58),Z3372,Z3372⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5064,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1605 96),Z5589,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),(R Z6912 u54 54),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3613,(R (R (R Z7840 u52 52) u58 58) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z747,Z5168,Z747,Z747⟩,⟨Z1953,Z5773,Z1953,Z1953⟩,⟨(R Z2887 u116 116),(R (R Z7152 u52 52) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3852⟩,⟨⟨Z1147,Z5317,Z1147,Z1147⟩,⟨(R (R Z2134 u73 73) u97 97),Z6202,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3137,(R (R Z7386 u52 52) u116 116),Z3137,Z3137⟩,Z4798⟩⟩,⟨⟨⟨Z309,Z4970,Z309,Z309⟩,⟨Z1466,Z5464,Z1466,Z1466⟩,⟨(R Z2346 u77 77),(R (R Z6742 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3432,(R Z7587 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z557,Z5082,Z557,Z557⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z6958 u18 18),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5203,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1998,Z5848,Z1998,Z1998⟩,⟨Z2991,(R (R Z7191 u77 77) u89 89),Z2991,Z2991⟩,Z3874⟩,⟨⟨(R u32 Z1218 32),Z5346,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2199,(R Z6319 u77 77),Z2199,Z2199⟩,⟨Z3191,(R (R (R Z7408 u18 18) u58 58) u77 77),Z3191,Z3191⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4908,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨Z2242,(R Z6406 u89 89),Z2242,Z2242⟩,⟨Z3252,(R (R Z7483 u58 58) u77 77),Z3252,Z3252⟩⟩,⟨⟨Z377,Z5007,Z377,Z377⟩,⟨(R u32 Z1535 32),Z5498,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),(R Z6804 u18 18),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R (R (R (R Z7720 u52 52) u58 58) u89 89) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z631,Z5122,Z631,Z631⟩,⟨Z1770,Z5674,Z1770,Z1770⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7054 u18 18),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3707⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5257,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u48 Z2039 48),Z6030,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3037,(R (R Z7296 u77 77) u89 89),Z3037,Z3037⟩,Z4742⟩⟩,⟨⟨⟨Z186,Z4929,Z186,Z186⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨(R u112 Z2280 112),(R Z6641 u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R (R Z7520 u18 18) u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z423 1),Z5038,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1577 32),Z5544,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2430 112),(R Z6887 u18 18),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3536,(R (R (R Z7805 u52 52) u58 58) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z695,Z5146,Z695,Z695⟩,⟨(R (R Z1896 u33 33) u53 53),Z5744,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2833,(R (R Z7092 u18 18) u58 58),Z2833,Z2833⟩,Z3762⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u54 54),Z5287,(R (R (R Z1117 u18 18) u21 21) u54 54),(R (R (R Z1117 u18 18) u21 21) u54 54)⟩,⟨(R u112 Z2076 112),(R Z6126 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,Z7331,Z3101,Z3101⟩,Z4774⟩⟩,⟨⟨⟨Z270,Z4946,Z270,Z270⟩,⟨(R u32 Z1431 32),Z5442,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2319,Z6723,Z2319,Z2319⟩,⟨Z3388,(R (R (R Z7553 u18 18) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z511 u66 66),Z5068,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1628 32),Z5599,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),Z6928,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3617,(R Z7848 u54 54),Z3617,Z3617⟩⟩,⟨⟨(R Z771 u77 77),Z5177,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R (R Z7161 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3858⟩,⟨⟨(R u85 Z1185 85),Z5326,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u34 Z2145 34),(R Z6221 u58 58),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3147,(R Z7391 u54 54),Z3147,Z3147⟩,Z4803⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4982,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1485,Z5468,Z1485,Z1485⟩,⟨(R u48 Z2350 48),(R (R Z6758 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,(R Z7613 u54 54),Z3437,Z3437⟩⟩,⟨⟨Z581,Z5091,Z581,Z581⟩,⟨(R u96 Z1650 96),Z5637,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),Z6967,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3665⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5212,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2006,Z5887,Z2006,Z2006⟩,⟨(R Z2997 u114 114),(R (R Z7212 u18 18) u58 58),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3878⟩,⟨⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2206,(R (R Z6330 u54 54) u77 77),Z2206,Z2206⟩,⟨Z3202,(R (R Z7418 u54 54) u77 77),Z3202,Z3202⟩,Z4837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23053 ok23053)
