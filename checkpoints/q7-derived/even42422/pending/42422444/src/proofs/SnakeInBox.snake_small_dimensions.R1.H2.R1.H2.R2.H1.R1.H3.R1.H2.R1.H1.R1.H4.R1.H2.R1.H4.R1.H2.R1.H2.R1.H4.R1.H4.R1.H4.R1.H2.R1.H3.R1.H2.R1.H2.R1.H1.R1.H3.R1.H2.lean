import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17779 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150512885654113337368) (lf 90117) (lf 90117)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 8707773006888699510796) (lf 8523604047) (lf 8523604047)) (lf 3391803)) (node (node (lf 117108525703317) (lf 8043699236229295472668) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 8855401035659521736776) (lf 12819325111) (lf 12819325111)) (node (lf 139104396091627) (lf 129754318340146) (lf 139104396091627) (lf 139104396091627)) (lf 3244411)) (node (node (lf 3557138469) (lf 8043555127638289121320) (lf 3557138469) (lf 3557138469)) (node (lf 1695823) (lf 1318934) (lf 1695823) (lf 1695823)) (lf 69827109511255) (lf 7895990169053459496976)) (node (node (lf 7449468971) (lf 9371729710346070769708) (lf 7449468971) (lf 7449468971)) (node (lf 135254427492562) (lf 945866981079924810) (lf 135254427492562) (lf 135254427492562)) (lf 2105599) (lf 7600815246673852039192))) (node (node (node (lf 40134926082057) (lf 7822131141761518780444) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524441) (lf 9371873829932193398836) (lf 12416524441) (lf 12416524441)) (node (lf 1827037) (lf 11006148630) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 10256777031044749778962) (lf 6420223629252828135454) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1564849) (lf 9371909873022863589454) (lf 1564849) (lf 1564849)) (node (lf 1648379043718479918) (lf 135253487173706) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6420151563962208682000)) (node (node (lf 1892527) (lf 7600869298665473605672) (lf 1892527) (lf 1892527)) (node (lf 5436465169) (lf 141298250596388) (lf 5436465169) (lf 5436465169)) (lf 13872528070710259286072) (lf 7896107262643771342864)) (node (node (lf 11879702697) (lf 7896107278036934131756) (lf 11879702697) (lf 11879702697)) (node (lf 16711885013) (lf 1157555961956515948) (lf 16711885013) (lf 16711885013)) (lf 3514795) (lf 6862972505321892069400))) (node (node (node (lf 94568470151309) (lf 7822194192156302082076) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550824107) (lf 9298077847537477845046) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 111061680865316) (lf 1990887) (lf 1990887)) (lf 3539285)) (node (node (lf 14631026844) (lf 7379508364282998194206) (lf 14631026844) (lf 14631026844)) (node (lf 179226167279687) (lf 9372081028500401651824) (lf 179226167279687) (lf 179226167279687)) (node (lf 1974385) (lf 1126030756914511942) (lf 1974385) (lf 1974385)) (lf 7895909104260166680592)) (node (node (lf 102266259734699) (lf 7896044225443127574568) (lf 102266259734699) (lf 102266259734699)) (node (lf 50033618231379) (lf 141299190399026) (lf 50033618231379) (lf 50033618231379)) (lf 9372081034555501002938) (lf 6715317487938654404632)) (node (node (lf 133053390684339) (lf 8043591159733843034158) (lf 133053390684339) (lf 133053390684339)) (node (lf 14967070923) (lf 1125990074983677960) (lf 14967070923) (lf 14967070923)) (lf 3277079) (lf 9371756720948718764056))) (node (node (node (lf 936845490254913676) (lf 8043591149838238384156) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107381) (lf 8855364999165921312826) (lf 12685107381) (lf 12685107381)) (node (lf 66527500509225) (lf 9224480012531250675748) (lf 66527500509225) (lf 66527500509225)) (lf 3309935)) (node (node (lf 1302559) (lf 7896134291938117009438) (lf 1302559) (lf 1302559)) (node (lf 128657491853515) (lf 738667307118895116) (lf 128657491853515) (lf 128657491853515)) (lf 16846315731) (lf 8043537100045640073232)) (node (node (lf 103915460059301) (lf 7896134297435675148328) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564368533) (lf 15973228654) (lf 14564368533) (lf 14564368533)) (lf 115457138711701987074490430) (lf 7526983234382605828120)) (node (node (lf 12416622757) (lf 8043708253324154880046) (lf 12416622757) (lf 12416622757)) (node (lf 14832853205) (lf 9395421196) (lf 14832853205) (lf 14832853205)) (lf 3195179) (lf 7822320290746845429784)))) (node (node (node (node (lf 872488965) (lf 9298113859841822457880) (lf 872488965) (lf 872488965)) (node (lf 8120639543) (lf 8043681235024925491252) (lf 8120639543) (lf 8120639543)) (node (lf 14967070927) (lf 93468420816916) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 116558702772373) (lf 8043708243428550230044) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819292335) (lf 9372062992111659581512) (lf 12819292335) (lf 12819292335)) (node (lf 132507057627309) (lf 945853783786176562) (lf 132507057627309) (lf 132507057627309)) (lf 3416479)) (node (node (lf 98967590600869) (lf 7379481348182792060968) (lf 98967590600869) (lf 98967590600869)) (node (lf 7449731143) (lf 115459526115350) (lf 7449731143) (lf 7449731143)) (lf 1684415537855774774) (lf 7822230214356251344912)) (node (node (lf 16040452267) (lf 7600869300864496861228) (lf 16040452267) (lf 16040452267)) (node (lf 5973401685) (lf 1157560357721391178) (lf 5973401685) (lf 5973401685)) (lf 3195139) (lf 8855193843688383250456))) (node (node (node (lf 5033271307) (lf 6641584557038233780252) (lf 5033271307) (lf 5033271307)) (node (lf 34638576115755) (lf 9371900851529957670964) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826977) (lf 573462) (lf 1826977) (lf 1826977)) (lf 3391821)) (node (node (lf 84628054252200188107210772) (lf 7379454321087469649950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 9150666037728258162766) (lf 1548465) (lf 1548465)) (node (lf 140203907735783) (lf 137453047332946) (lf 140203907735783) (lf 140203907735783)) (lf 7822104113566684741648)) (node (node (lf 11879653541) (lf 9371756729744811786280) (lf 11879653541) (lf 11879653541)) (node (lf 7583965201) (lf 11409825834) (lf 7583965201) (lf 7583965201)) (lf 2056315) (lf 8043699229632225706000)) (node (node (lf 16174686381) (lf 9371864818334892130348) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 1157562559160598638) (lf 16711884953) (lf 16711884953)) (lf 3244301) (lf 7822203197156533583896))) (node (node (node (lf 3154370577) (lf 7527055294175667142684) (lf 3154370577) (lf 3154370577)) (node (lf 9224227824150620029098) (lf 9298113876334496874550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 860197) (lf 130852890460196) (lf 860197) (lf 860197)) (lf 3318163)) (node (node (lf 1286173) (lf 7379517371482252951582) (lf 1286173) (lf 1286173)) (node (lf 14497218761) (lf 90162369667080) (lf 14497218761) (lf 14497218761)) (lf 132507192107185) (lf 7379409277394614468624)) (node (node (lf 1417261) (lf 7822320299542938452008) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 573473) (lf 120410953392339) (lf 120410953392339)) (lf 68727731888189) (lf 7600761203478323494936)) (node (node (lf 31339638464533) (lf 7600896323561772761134) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846119123) (lf 13556596744) (lf 16846119123) (lf 16846119123)) (lf 3424537) (lf 7822239225953552613400))) (node (node (node (lf 5570207763) (lf 7896026204447548293148) (lf 5570207763) (lf 5570207763)) (node (lf 12685058205) (lf 8043735281518988918842) (lf 12685058205) (lf 12685058205)) (node (lf 15906726059) (lf 115460130095146) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 14966841503) (lf 9298113863140357341214) (lf 14966841503) (lf 14966841503)) (node (lf 12249124504285802504266) (lf 1157555955514064908) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16712098005) (lf 6862963493724590800912)) (node (node (lf 97318390243469) (lf 9371873823335123632168) (lf 97318390243469) (lf 97318390243469)) (node (lf 65427317907539) (lf 16778215457) (lf 65427317907539) (lf 65427317907539)) (lf 140204578824383) (lf 8043492068447412797464)) (node (node (lf 6936804533563976614036) (lf 9371900848231422787630) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804045) (lf 93467883945996) (lf 14832804045) (lf 14832804045)) (lf 3326251) (lf 9150485864056349065240)))) (node (node (node (node (lf 2483134469) (lf 9298122867041077215256) (lf 2483134469) (lf 2483134469)) (node (lf 3825541145) (lf 7822338320538517733428) (lf 3825541145) (lf 3825541145)) (node (lf 17114587351) (lf 111060607123476) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 17044108140563) (lf 8043735265026314502172) (lf 17044108140563) (lf 17044108140563)) (node (lf 17114325167) (lf 9371900864724097204300) (lf 17114325167) (lf 17114325167)) (node (lf 1080994218401956012) (lf 15838576710) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3383707)) (node (node (lf 12282355881) (lf 7895990182247599030312) (lf 12282355881) (lf 12282355881)) (node (lf 122059751022794) (lf 141303082745878) (lf 122059751022794) (lf 122059751022794)) (lf 136905775308983) (lf 7896026197850478526480)) (node (node (lf 3288719405) (lf 9371756731943835041836) (lf 3288719405) (lf 3288719405)) (node (lf 8120901717) (lf 1157555960211685458) (lf 8120901717) (lf 8120901717)) (lf 3260675) (lf 6641602569237720039448))) (node (node (node (lf 1155085) (lf 7822176177757792567324) (lf 1155085) (lf 1155085)) (node (lf 12685107379) (lf 9371927873127721943092) (lf 12685107379) (lf 12685107379)) (node (lf 1810593) (lf 15838576662) (lf 1810593) (lf 1810593)) (lf 3539279)) (node (node (lf 118757994471572) (lf 9150341752166807830558) (lf 118757994471572) (lf 118757994471572)) (node (lf 1515681) (lf 9371909876321398472788) (lf 1515681) (lf 1515681)) (node (lf 132507191861423) (lf 16778215528) (lf 132507191861423) (lf 132507191861423)) (lf 6198808649475800924176)) (node (node (lf 32438747504683) (lf 7822239234749645635624) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448465) (lf 141298653528106) (lf 14027448465) (lf 14027448465)) (lf 69827243499579) (lf 7896161305839299887120)) (node (node (lf 1466419) (lf 9371873825534146887724) (lf 1466419) (lf 1466419)) (node (lf 12765696389844770185290) (lf 9932275720) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3326223) (lf 9371729699350954491928))) (node (node (node (lf 1216014783430656010) (lf 9371729701549977747484) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 4094124061) (lf 7896107285733515526202) (lf 4094124061) (lf 4094124061)) (node (lf 2023655) (lf 909817291662245924) (lf 2023655) (lf 2023655)) (lf 3473761)) (node (node (lf 10478164998020239958028) (lf 7379535385880762466334) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14497218761) (lf 1056776) (lf 14497218761) (lf 14497218761)) (lf 1153054011597390000) (lf 9297870661063897497616)) (node (node (lf 59926403964965) (lf 9298059825442386935848) (lf 59926403964965) (lf 59926403964965)) (node (lf 133055538446547) (lf 13557309514) (lf 133055538446547) (lf 133055538446547)) (lf 14020102025498287898684) (lf 9371648634557661675544)) (node (node (lf 11363464594523139899412) (lf 7822320302841473335342) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6241869901) (lf 15972810760) (lf 6241869901) (lf 6241869901)) (lf 3440925) (lf 9150404799263056248856))) (node (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9298122885732774887482) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 135251339690026) (lf 16846250187) (lf 16846250187)) (lf 3252619)) (node (node (lf 270361) (lf 9372080983420424912926) (lf 270361) (lf 270361)) (node (lf 114912724082829) (lf 1157515274120101908) (lf 114912724082829) (lf 114912724082829)) (lf 16980582581) (lf 7822194185559232315408)) (node (node (lf 130304812884133) (lf 8855401018067335692328) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426781003799) (lf 115459526115398) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099733975230) (lf 9371657641756916432920)) (node (node (lf 65424633258007) (lf 9372062977818008420398) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832738461) (lf 115458116829196) (lf 14832738461) (lf 14832738461)) (lf 3277107) (lf 7822338305145354944536)))) (node (node (node (node (lf 40133852209157) (lf 6346391615862070296604) (lf 40133852209157) (lf 40133852209157)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 17114587295) (lf 130851816718356) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 30238650327059) (lf 9298122869240100470812) (lf 30238650327059) (lf 30238650327059)) (node (lf 1056829) (lf 8043744299713359953998) (lf 1056829) (lf 1056829)) (node (lf 69826572574799) (lf 115462277578826) (lf 69826572574799) (lf 69826572574799)) (lf 3539327)) (node (node (lf 15503646889) (lf 9371729708147047514152) (lf 15503646889) (lf 15503646889)) (node (lf 130856783569098) (lf 765702099425329185) (lf 130856783569098) (lf 130856783569098)) (lf 9372063017957968232630) (lf 7822257235954015617040)) (node (node (lf 3288702993) (lf 7896044227642150830124) (lf 3288702993) (lf 3288702993)) (node (lf 14564384969) (lf 141303216980072) (lf 14564384969) (lf 14564384969)) (lf 3350935) (lf 7895981166252251250712))) (node (node (node (lf 42334217805837) (lf 6862963500321660567580) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325107) (lf 7896107283534492270646) (lf 12819325107) (lf 12819325107)) (node (lf 2105553) (lf 115454224416790) (lf 2105553) (lf 2105553)) (lf 3293523)) (node (node (lf 14698143901) (lf 7379481342685233922078) (lf 14698143901) (lf 14698143901)) (node (lf 2105505) (lf 9298140915524447191126) (lf 2105505) (lf 2105505)) (node (lf 140203773255855) (lf 135255903092846) (lf 140203773255855) (lf 140203773255855)) (lf 7379400270195359711248)) (node (node (lf 102816082665643) (lf 7379535391378320605224) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948553) (lf 97867339972658) (lf 16174948553) (lf 16174948553)) (lf 139105067032763) (lf 6198808653873847435288)) (node (node (lf 1378133375302656018) (lf 9371909854331165917228) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16846135515) (lf 11006148616) (lf 16846135515) (lf 16846135515)) (lf 3522833) (lf 7600869289869380583448))) (node (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 3288473609) (lf 3288473609)) (node (lf 8389107765) (lf 7822338323837052616762) (lf 8389107765) (lf 8389107765)) (node (lf 8121032777) (lf 9076743930354720194596) (lf 8121032777) (lf 8121032777)) (lf 3211631)) (node (node (lf 14832345237) (lf 8043681222930297585694) (lf 14832345237) (lf 14832345237)) (node (lf 1486237360156401674) (lf 115459526115336) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1990835) (lf 7379454313390888255504)) (node (node (lf 90671650296583557193433100) (lf 7896125290236420390952) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1531274456747122708) (lf 1056872) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 2089087) (lf 6641539518842936737816)) (node (node (lf 99517816152213) (lf 9150485876150976970798) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 6051198665889813790732) (lf 6241820701) (lf 6241820701)) (lf 3440927) (lf 7822257240352062128152))) (node (node (node (lf 46732801187861) (lf 9298059818845317169180) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 9371873840927309676616) (lf 4228309023) (lf 4228309023)) (node (lf 7584194605) (lf 11945951282) (lf 7584194605) (lf 7584194605)) (lf 3408249)) (node (node (lf 1319065) (lf 7527046293573482151976) (lf 1319065) (lf 1319065)) (node (lf 990906280989769868) (lf 88520618721300) (lf 990906280989769868) (lf 990906280989769868)) (lf 138555110080692) (lf 6641611572038928285712)) (node (node (lf 8707709976289488486540) (lf 6862972516317008347180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415315) (lf 141303216980038) (lf 135804250415315) (lf 135804250415315)) (lf 1056895) (lf 6715371531134182948888)) (node (node (lf 12819292339) (lf 9371765743541136310324) (lf 12819292339) (lf 12819292339)) (node (lf 8523604059) (lf 135249326424076) (lf 8523604059) (lf 8523604059)) (lf 3424565) (lf 7822347312344609701912))))) (node (node (node (node (node (lf 155653) (lf 9298086838244058185752) (lf 155653) (lf 155653)) (node (lf 3825655861) (lf 7527172400960118521908) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 9932292116) (lf 6375989279) (lf 6375989279)) (lf 3473723)) (node (node (lf 117110136316053) (lf 9298077833243826683932) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325103) (lf 9150548940839411433544) (lf 12819325103) (lf 12819325103)) (node (lf 139104127639757) (lf 130853829984306) (lf 139104127639757) (lf 139104127639757)) (lf 3277179)) (node (node (lf 3020201989) (lf 9371720700947792756776) (lf 3020201989) (lf 3020201989)) (node (lf 61028197556295) (lf 10805100566) (lf 61028197556295) (lf 61028197556295)) (lf 69827109511223) (lf 7379508356586416799760)) (node (node (lf 11879702699) (lf 6862999537914772619308) (lf 11879702699) (lf 11879702699)) (node (lf 135254830153943) (lf 111061479784522) (lf 135254830153943) (lf 135254830153943)) (lf 2105597) (lf 7822176175558769311768))) (node (node (node (lf 9740205152083120300036) (lf 7895918118056491204636) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16711622825) (lf 7896161325630509187124) (lf 16711622825) (lf 16711622825)) (node (lf 1827033) (lf 11408850966) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 10256777044238889312274) (lf 6641584558137745408030) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1564833) (lf 8855419053356566134862) (lf 1564833) (lf 1564833)) (node (lf 1648386740299874350) (lf 137452510462026) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6641512492847125954576)) (node (node (lf 126456052433064) (lf 7822230227550390878248) (lf 126456052433064) (lf 126456052433064)) (node (lf 5436448841) (lf 90166933094433) (lf 5436448841) (lf 5436448841)) (lf 113643749955258445145505848) (lf 9298059812248247402512)) (node (node (lf 16174686383) (lf 9371846803936382615596) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 1157560360003092588) (lf 14564368537) (lf 14564368537)) (lf 3547567) (lf 7379481339386699038744))) (node (node (node (lf 112160656195725) (lf 7895981168451274506268) (lf 112160656195725) (lf 112160656195725)) (node (lf 138001260109995) (lf 7896134305132256542774) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 115459727441956) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 119859250970780) (lf 7527082316872943042590) (lf 119859250970780) (lf 119859250970780)) (node (lf 179226167328839) (lf 9372081032898448162936) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129856946281) (lf 945866979402203210) (lf 62129856946281) (lf 62129856946281)) (lf 8043483056850111528976)) (node (node (lf 128654538801323) (lf 8043618178033072422952) (lf 128654538801323) (lf 128654538801323)) (node (lf 1522263958689046546) (lf 1157555958064201778) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9372081034554964132026) (lf 6862891440528599253016)) (node (node (lf 133053390700723) (lf 7896026214343152943150) (lf 133053390700723) (lf 133053390700723)) (node (lf 16846151899) (lf 11408850952) (lf 16846151899) (lf 16846151899)) (lf 3326231) (lf 7379517368183718068248))) (node (node (node (lf 114361021759633) (lf 9297969746852769595420) (lf 114361021759633) (lf 114361021759633)) (node (lf 12685107373) (lf 9298086856935755857978) (lf 12685107373) (lf 12685107373)) (node (lf 16040960235) (lf 97867943788586) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 4228112407) (lf 9298086841542593069086) (lf 4228112407) (lf 4228112407)) (node (lf 128657491869899) (lf 10805673996) (lf 128657491869899) (lf 128657491869899)) (lf 16846315699) (lf 9371702673355143708688)) (node (node (lf 95119232770189) (lf 8043708250025619996712) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217428) (lf 17248927854) (lf 990910679573217428) (lf 990910679573217428)) (lf 140204578889967) (lf 7600770210677578252312)) (node (node (lf 103915996881045) (lf 8855364992568851546158) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853197) (lf 90169349013516) (lf 14832853197) (lf 14832853197)) (lf 3244331) (lf 7896107267041817853976)))) (node (node (node (node (lf 1409359877) (lf 9371900836136794882072) (lf 1409359877) (lf 1409359877)) (node (lf 3825639465) (lf 9298059832039456702516) (lf 3825639465) (lf 3825639465)) (node (lf 17114587355) (lf 97866467393556) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 116560313385109) (lf 9298086840443081441308) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292319) (lf 9372081006510169096264) (lf 12819292319) (lf 12819292319)) (node (lf 139104127393965) (lf 13556596806) (lf 139104127393965) (lf 139104127393965)) (lf 3441021)) (node (node (lf 11544101029) (lf 7527055300772736909352) (lf 11544101029) (lf 11544101029)) (node (lf 100949364644900102929465414) (lf 141301337702422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204444672231) (lf 7896017190651223769104)) (node (node (lf 16040583343) (lf 7822230229749414133804) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 1157562556744679498) (lf 8120901719) (lf 8120901719)) (lf 3219847) (lf 9150341748868272947224))) (node (node (node (lf 352267) (lf 7379454319987958022172) (lf 352267) (lf 352267)) (node (lf 67623924949035) (lf 8043744285419708792884) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810649) (lf 13556596758) (lf 1810649) (lf 1810649)) (lf 3457357)) (node (node (lf 84628054252200188107210760) (lf 7527028273677414498334) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 9298239990318203011150) (lf 1548449) (lf 1548449)) (node (lf 132507192058063) (lf 15838576744) (lf 132507192058063) (lf 132507192058063)) (lf 7895891089861657165840)) (node (node (lf 12416524453) (lf 7379517376979811090472) (lf 12416524453) (lf 12416524453)) (node (lf 14027448525) (lf 93469293461546) (lf 14027448525) (lf 14027448525)) (lf 69827377979483) (lf 9371864802941729341456)) (node (node (lf 11879653521) (lf 7822347323339725979692) (lf 11879653521) (lf 11879653521)) (node (lf 1794139) (lf 1157562559697469558) (lf 1794139) (lf 1794139)) (lf 3211535) (lf 7895990173451506008088))) (node (node (node (lf 5301854225) (lf 7600842270470639566876) (lf 5301854225) (lf 5301854225)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 892965) (lf 135250937036836) (lf 892965) (lf 892965)) (lf 3375457)) (node (node (lf 10478020867438799912972) (lf 7600878300367170224158) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1704137) (lf 90168610816008) (lf 1704137) (lf 1704137)) (lf 1153054011731837136) (lf 7526983229984559317008)) (node (node (lf 26941055131661) (lf 7896107275837910876200) (lf 26941055131661) (lf 26941055131661)) (node (lf 119861130461395) (lf 1318982) (lf 119861130461395) (lf 119861130461395)) (lf 14020102025499227553884) (lf 7822122132363240767512)) (node (node (lf 93089501971846011145191444) (lf 8043618181331607306286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16846119115) (lf 14093533192) (lf 16846119115) (lf 16846119115)) (lf 3522841) (lf 7896026202248525037592))) (node (node (node (lf 3422740499) (lf 9297978754052024352796) (lf 3422740499) (lf 3422740499)) (node (lf 12684992669) (lf 9298113878533520130106) (lf 12684992669) (lf 12684992669)) (node (lf 16846282987) (lf 11409358890) (lf 16846282987) (lf 16846282987)) (lf 3506545)) (node (node (lf 122058542678175) (lf 8855401012569777553438) (lf 122058542678175) (lf 122058542678175)) (node (lf 100344827939109294114947084) (lf 1107974028415385612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712097973) (lf 7379472327789397770256)) (node (node (lf 130304007577765) (lf 7896161319033439420456) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470487) (lf 16778535034) (lf 52232641470487) (lf 52232641470487)) (lf 140204310388927) (lf 8855148807692109463576)) (node (node (lf 1499191) (lf 9150548926545760272430) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 7453250294686092181516) (lf 16980353237) (lf 16980353237)) (lf 3440941) (lf 9298059816646293913624)))) (node (node (node (node (lf 13745036271621) (lf 9371909843336049639448) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416639157) (lf 7896125296833490157620) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 115458653700116) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 30238650343447) (lf 9298113862040845713436) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 9298122895628379537484) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413930401964) (lf 15972810822) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408255)) (node (node (lf 1433769) (lf 8043564134837543878696) (lf 1433769) (lf 1433769)) (node (lf 130855844045002) (lf 141303216979990) (lf 130855844045002) (lf 130855844045002)) (lf 140204310192311) (lf 9297978747454954586128)) (node (node (lf 3288719377) (lf 7600878308063751618604) (lf 3288719377) (lf 3288719377)) (node (lf 5973385241) (lf 1108000967859552338) (lf 5973385241) (lf 5973385241)) (lf 3293443) (lf 7379472332187444281368))) (node (node (node (lf 24740957921293) (lf 7895963154052764991516) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107371) (lf 9372080995515052818484) (lf 12685107371) (lf 12685107371)) (node (lf 1777873) (lf 15972810774) (lf 1777873) (lf 1777873)) (lf 3195219)) (node (node (lf 972878685320454292) (lf 7379472335485979164702) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105529) (lf 9372081013107238862932) (lf 2105529) (lf 2105529)) (node (lf 140203773485263) (lf 130857722298476) (lf 140203773485263) (lf 140203773485263)) (lf 6420169578360718196752)) (node (node (lf 1342097980676988938) (lf 7896026211044618059816) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027432137) (lf 1107978977626996778) (lf 14027432137) (lf 14027432137)) (lf 1702428837122097210) (lf 9298113855443775946768)) (node (node (lf 32439284441139) (lf 8043735273822407524396) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 81368558239752) (lf 121510733439179) (lf 121510733439179)) (lf 3440913) (lf 6715425574329711493144))) (node (node (node (lf 1216014783430770698) (lf 6715425576528734748700) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 8389107771) (lf 8043681238323460374586) (lf 8389107771) (lf 8389107771)) (node (lf 8121098345) (lf 8707773020082839044132) (lf 8121098345) (lf 8121098345)) (lf 3490145)) (node (node (lf 85837127663781805736230924) (lf 7600959365160463040542) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 2105352) (lf 1663051) (lf 1663051)) (lf 2023667) (lf 6346436645261274316816)) (node (node (lf 33538124898317) (lf 9371846801737359360040) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 17248632906) (lf 1744981) (lf 1744981)) (lf 16980599021) (lf 6198817661073102192664)) (node (node (lf 11363464596172608667668) (lf 7896107279136445759534) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6241869853) (lf 16509747208) (lf 6241869853) (lf 6241869853)) (lf 3490077) (lf 9371765728147973521432))) (node (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 9371909862027747311674) (lf 4228341815) (lf 4228341815)) (node (lf 16846250155) (lf 137450362978346) (lf 16846250155) (lf 16846250155)) (lf 3277175)) (node (node (lf 270353) (lf 6420241649148895789096) (lf 270353) (lf 270353)) (node (lf 130306960629963) (lf 10805739540) (lf 130306960629963) (lf 130306960629963)) (lf 16711852213) (lf 7895981161854204739600)) (node (node (lf 130303739076749) (lf 9371909852132142661672) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907479) (lf 141301337702470) (lf 65427317907479) (lf 65427317907479)) (lf 9445881521099197104318) (lf 6346436649659320827928)) (node (node (lf 65425170161687) (lf 7379517383576880857140) (lf 65425170161687) (lf 65425170161687)) (node (lf 16980353181) (lf 9396092940) (lf 16980353181) (lf 16980353181)) (lf 3309875) (lf 7896125281440327368728)))) (node (node (node (node (lf 22541666230281) (lf 6715326497336932417564) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622761) (lf 7822347327737772490804) (lf 12416622761) (lf 12416622761)) (node (lf 1056861) (lf 135249863294996) (lf 1056861) (lf 1056861)) (lf 3342663)) (node (node (lf 47830836371475) (lf 9371909845535072895004) (lf 47830836371475) (lf 47830836371475)) (node (lf 96718788214909369626001440) (lf 8855401038958056620110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574767) (lf 13556842570) (lf 69826572574767) (lf 69826572574767)) (lf 5756068777307456864272)) (node (node (lf 1892521) (lf 6715425583125804515368) (lf 1892521) (lf 1892521)) (node (lf 1712209) (lf 11007172644) (lf 1712209) (lf 1712209)) (lf 9150697582724241866934) (lf 8043618164838932889616)) (node (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 16711885015) (lf 135250735710312) (lf 16711885015) (lf 16711885015)) (lf 3416479) (lf 9371720692151699734552))) (node (node (node (lf 81000834017446539126980612) (lf 7379472334386467536924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819325099) (lf 8043681236124437119030) (lf 12819325099) (lf 12819325099)) (node (lf 1712289) (lf 93469494558756) (lf 1712289) (lf 1712289)) (lf 3342675)) (node (node (lf 14698373277) (lf 7895990176750040891422) (lf 14698373277) (lf 14698373277)) (node (lf 9445588753034933305504) (lf 9371927891819419615318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9372026984762366017742) (lf 137454926381166) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7526974222785304559632)) (node (node (lf 129204361732267) (lf 7527109343968265453608) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948497) (lf 909824992068845618) (lf 16174948497) (lf 16174948497)) (lf 140204578660539) (lf 6346382606463792283672)) (node (node (lf 1378133375436873746) (lf 9371927868729675431980) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 122610245066955) (lf 90164651393032) (lf 122610245066955) (lf 122610245066955)) (lf 3277077) (lf 7822230218754297856024))) (node (node (node (lf 5435957257) (lf 7600869292068403839004) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 7822347331036307374138) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642313) (lf 9224317882944665042980) (lf 66528037642313) (lf 66528037642313)) (lf 3244399)) (node (node (lf 12684861581) (lf 9150485867354883948574) (lf 12684861581) (lf 12684861581)) (node (lf 1486237360290619402) (lf 135250735710216) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16846348531) (lf 7527028265980833103888)) (node (node (lf 90673421238059478307602444) (lf 8043699242826365239336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564368595) (lf 2105448) (lf 14564368595) (lf 14564368595)) (lf 69827243729007) (lf 6715326495137909162008)) (node (node (lf 12148170917) (lf 9371846805035894243374) (lf 12148170917) (lf 12148170917)) (node (lf 8389369933) (lf 6567707499954620760076) (lf 8389369933) (lf 8389369933)) (lf 3490079) (lf 7896044216647034552344))) (node (node (node (lf 83417800140907063963435012) (lf 7600977378459460927516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341879) (lf 9150539933640156676168) (lf 8523341879) (lf 8523341879)) (node (lf 68727060930605) (lf 111062620389426) (lf 68727060930605) (lf 68727060930605)) (lf 3424633)) (node (node (lf 1319057) (lf 7600833269868454576168) (lf 1319057) (lf 1319057)) (node (lf 1062963875027697804) (lf 909815645347594260) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136355683926196) (lf 7379481334988652527632)) (node (node (lf 8707709976289488437388) (lf 7379481350381815316524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804653068499) (lf 135250735710278) (lf 135804653068499) (lf 135804653068499)) (lf 1056893) (lf 6862945483724127797272)) (node (node (lf 16577388723) (lf 7379535397975390371892) (lf 16577388723) (lf 16577388723)) (node (lf 6376054863) (lf 137448349712396) (lf 6376054863) (lf 6376054863)) (lf 3506485) (lf 7896134288639582126104))))) (node (node (node (node (node (lf 155659) (lf 9371873814539030609944) (lf 155659) (lf 155659)) (node (lf 3825655849) (lf 7822320306140008218676) (lf 3825655849) (lf 3825655849)) (node (lf 8523603999) (lf 90169885884436) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 117110136348821) (lf 9371864809538799108124) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325087) (lf 9298122893429356281928) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091597) (lf 135251876560946) (lf 139104396091597) (lf 139104396091597)) (lf 3375485)) (node (node (lf 3557072901) (lf 6641611585233067819048) (lf 3557072901) (lf 3557072901)) (node (lf 5302214727) (lf 17247551510) (lf 5302214727) (lf 5302214727)) (lf 66528440148023) (lf 7527082309176361648144)) (node (node (lf 16040468655) (lf 7379508371979579588652) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145746) (lf 141300801011786) (lf 135254830145746) (lf 135254830145746)) (lf 2105593) (lf 7895963151853741735960))) (node (node (node (lf 106507) (lf 9297870667660967264284) (lf 106507) (lf 106507)) (node (lf 16711622809) (lf 8043735278220454035508) (lf 16711622809) (lf 16711622809)) (node (lf 1827025) (lf 11945787414) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 10256777044239291965458) (lf 6715371534432717832222) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2105535) (lf 9298140911126400680014) (lf 2105535) (lf 2105535)) (node (lf 140203907735787) (lf 14093713490) (lf 140203907735787) (lf 140203907735787)) (lf 7379382255796850196496)) (node (node (lf 1384489) (lf 7896017203845363302440) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 1062939679260966945) (lf 5436448785) (lf 5436448785)) (lf 16712130777) (lf 9371846788543219826704)) (node (node (lf 11879686313) (lf 7600977387255553949740) (lf 11879686313) (lf 11879686313)) (node (lf 16711885001) (lf 1157562559026380908) (lf 16711885001) (lf 16711885001)) (lf 3383707) (lf 7527055291976643887128))) (node (node (node (lf 112161729937549) (lf 8043555121041219354652) (lf 112161729937549) (lf 112161729937549)) (node (lf 16845856947) (lf 9150512902146787754038) (lf 16845856947) (lf 16845856947)) (node (lf 16242262246) (lf 11006705700) (lf 16242262246) (lf 16242262246)) (lf 3359067)) (node (node (lf 14631256220) (lf 7822230222052832739358) (lf 14631256220) (lf 14631256220)) (node (lf 57729259986953) (lf 88520618311688) (lf 57729259986953) (lf 57729259986953)) (node (lf 111225898279995991998988336) (lf 1062960569982451786) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9371648630159615164432)) (node (node (lf 128655344107691) (lf 7527172394363048755240) (lf 128655344107691) (lf 128655344107691)) (node (lf 1522266157712302098) (lf 1107983375673507890) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 9298289549712696230074) (lf 7379400274593406222360)) (node (node (lf 1482805) (lf 9150404811357684154414) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 11945787400) (lf 138003407855819) (lf 138003407855819)) (lf 3375385) (lf 7527091320773662916632))) (node (node (node (lf 1543675923) (lf 9371756723147742019612) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 9371873833230728282170) (lf 12685107357) (lf 12685107357)) (node (lf 16846266603) (lf 11409080362) (lf 16846266603) (lf 16846266603)) (lf 3375473)) (node (node (lf 6375596055) (lf 9371873817837565493278) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 17248124940) (lf 1679437) (lf 1679437)) (lf 16309182643) (lf 6420241635954756255760)) (node (node (lf 130303739125925) (lf 8855364989270316662824) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 16509747233) (lf 1761367) (lf 1761367)) (lf 140204578889951) (lf 7822131139562495524888)) (node (node (lf 12685058213) (lf 9150512897748741242926) (lf 12685058213) (lf 12685058213)) (node (lf 16980353243) (lf 7453223273088327909388) (lf 16980353243) (lf 16980353243)) (lf 3260715) (lf 8043681219631762702360)))) (node (node (node (node (lf 2483101701) (lf 8043744270026546003992) (lf 2483101701) (lf 2483101701)) (node (lf 3825639449) (lf 9371846808334429126708) (lf 3825639449) (lf 3825639449)) (node (lf 14967070879) (lf 801722102230433812) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 116560313417877) (lf 9371873816738053865500) (lf 116560313417877) (lf 116560313417877)) (node (lf 17114325175) (lf 8043735291414593568844) (lf 17114325175) (lf 17114325175)) (node (lf 1135039063399416012) (lf 14093533254) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3506557)) (node (node (lf 12080971941) (lf 7600842277067709333544) (lf 12080971941) (lf 12080971941)) (node (lf 131405666967755) (lf 10805379094) (lf 131405666967755) (lf 131405666967755)) (lf 136905775440087) (lf 8043591143241168617488)) (node (node (lf 1071961176731410602) (lf 7896017206044386557996) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 5973401625) (lf 141301337882706) (lf 5973401625) (lf 5973401625)) (lf 3227907) (lf 9297915701458217795608))) (node (node (node (lf 614411) (lf 7527028272577902870556) (lf 614411) (lf 614411)) (node (lf 11585104751533025091634) (lf 9298122882434240004148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1810641) (lf 14093533206) (lf 1810641) (lf 1810641)) (lf 3490125)) (node (node (lf 84628054252200188107194376) (lf 7600815249972386922526) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 9372062995410194464846) (lf 2105533) (lf 2105533)) (node (lf 132507192058031) (lf 15972810856) (lf 132507192058031) (lf 132507192058031)) (lf 9371630615761105649680)) (node (node (lf 101166882300068) (lf 7527091329569755938856) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027448521) (lf 141298653249578) (lf 14027448521) (lf 14027448521)) (lf 69827377979451) (lf 7896134284241535614992)) (node (node (lf 16174686377) (lf 7896134299634698403884) (lf 16174686377) (lf 16174686377)) (node (lf 67626072694859) (lf 9395339272) (lf 67626072694859) (lf 67626072694859)) (lf 3244303) (lf 8043564126041450856472))) (node (node (node (lf 5301985297) (lf 7895990175650529263644) (lf 5301985297) (lf 5301985297)) (node (lf 4094124085) (lf 9372062982216054931510) (lf 4094124085) (lf 4094124085)) (node (lf 16577847527) (lf 137449960325156) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 10478164982626875768844) (lf 7896026205547059920926) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1769673) (lf 97867339808776) (lf 1769673) (lf 1769673)) (lf 1153054011731837104) (lf 7822131135164449013776)) (node (node (lf 33538124898341) (lf 8043681228427855724584) (lf 33538124898341) (lf 33538124898341)) (node (lf 133055269994707) (lf 1056838) (lf 133055269994707) (lf 133055269994707)) (lf 14020102025499227422780) (lf 7895909108658213191704)) (node (node (lf 11363464596172608782372) (lf 7527172397661583638574) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675210) (lf 851976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389) (lf 8043600154838469885976))) (node (node (node (lf 5570224147) (lf 7527109337371195686940) (lf 5570224147) (lf 5570224147)) (node (lf 16980091053) (lf 9371900854828492554298) (lf 16980091053) (lf 16980091053)) (node (lf 16040943819) (lf 129753781469226) (lf 16040943819) (lf 16040943819)) (lf 3539313)) (node (node (lf 270367) (lf 9298122870339612098590) (lf 270367) (lf 270367)) (node (lf 12249124504285802504204) (lf 88520618328084) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16980533429) (lf 7527046280379342618640)) (node (node (lf 130304007577741) (lf 8043735271623384268840) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426781003847) (lf 17249026170) (lf 65426781003847) (lf 65426781003847)) (lf 140204310257855) (lf 9150296712871999160344)) (node (node (lf 31339772796951) (lf 9371909855430677545006) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832803997) (lf 97865930522636) (lf 14832803997) (lf 14832803997)) (lf 3506477) (lf 9371846792941266337816)))) (node (node (node (node (lf 22541129293829) (lf 9372062965723380514840) (lf 22541129293829) (lf 22541129293829)) (node (lf 12416639145) (lf 8043699249423435006004) (lf 12416639145) (lf 12416639145)) (node (lf 17114587343) (lf 9932963860) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 47830836387863) (lf 9371900838335818137628) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371806279240076607646) (lf 8043735292514105196622) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1135039063399170220) (lf 16509747270) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3441023)) (node (node (lf 15503581353) (lf 8855220874082240544808) (lf 15503581353) (lf 15503581353)) (node (lf 1071978771065200842) (lf 135250735710230) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372063017957968363734) (lf 7527109330774125920272)) (node (node (lf 7583703087) (lf 7600896322462261133356) (lf 7583703087) (lf 7583703087)) (node (lf 5973286937) (lf 1157560358258262098) (lf 5973286937) (lf 5973286937)) (lf 3318163) (lf 7527046284777389129752))) (node (node (node (lf 42333143965709) (lf 8043537106642709839900) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393259) (lf 7379535399074901999670) (lf 138001394393259) (lf 138001394393259)) (node (lf 2105561) (lf 16509747222) (lf 2105561) (lf 2105561)) (lf 3227987)) (node (node (lf 118759605141657) (lf 7527046288075924013086) (lf 118759605141657) (lf 118759605141657)) (node (lf 1450145) (lf 8855419057754612645974) (lf 1450145) (lf 1450145)) (node (lf 140203773485231) (lf 135255768875116) (lf 140203773485231) (lf 140203773485231)) (lf 6641530507245635469328)) (node (node (lf 1342104577746755594) (lf 8043600163634562908200) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16174948557) (lf 1157560355573907498) (lf 16174948557) (lf 16174948557)) (lf 1702429936633724986) (lf 9371900831738748370960)) (node (node (lf 11289668611578937106450) (lf 9371900847131911159852) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 138003542139091) (lf 180232) (lf 138003542139091) (lf 138003542139091)) (lf 3457297) (lf 7379508360984463310872))) (node (node (node (lf 1187857) (lf 6862999529118679597084) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 9150485882748046737466) (lf 4094074925) (lf 4094074925)) (node (lf 7584161865) (lf 9076707901557701165092) (lf 7584161865) (lf 7584161865)) (lf 3514795)) (node (node (lf 10537312397) (lf 7822320294045380313118) (lf 10537312397) (lf 10537312397)) (node (lf 50033081294923) (lf 10805100552) (lf 50033081294923) (lf 50033081294923)) (lf 2056435) (lf 6420223621556246741008)) (node (node (lf 59926403964941) (lf 7600977385056530694184) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531274456747122770) (lf 14094180434) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 16980484317) (lf 6346391613663047041048)) (node (node (lf 101716973740197) (lf 8043681231726390607918) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820749) (lf 16778215432) (lf 6241820749) (lf 6241820749)) (lf 3522845) (lf 7379535382582227583000))) (node (node (node (lf 46731190542357) (lf 7822320292945868685340) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 8855365006862502707272) (lf 8523341883) (lf 8523341883)) (node (lf 15772246187) (lf 909820588183830570) (lf 15772246187) (lf 15772246187)) (lf 3309943)) (node (node (lf 1319071) (lf 6641602578033813061672) (lf 1319071) (lf 1319071)) (node (lf 130305886871693) (lf 9933168660) (lf 130305886871693) (lf 130305886871693)) (lf 16980287669) (lf 8043555114444149587984)) (node (node (lf 130304812884109) (lf 9372062974519473537064) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426780905495) (lf 17247830086) (lf 65426780905495) (lf 65426780905495)) (lf 9445881518900173848766) (lf 6420223625954293252120)) (node (node (lf 11437512784544570728498) (lf 7822239241346715402292) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 3326259) (lf 9298077831044803428376)))) (node (node (node (node (lf 40133852274697) (lf 7526983236581629083676) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622745) (lf 7896134304032744914996) (lf 12416622745) (lf 12416622745)) (node (lf 761889) (lf 137448886583316) (lf 761889) (lf 761889)) (lf 3195211)) (node (node (lf 47832447049751) (lf 9372080982320913285148) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 9150548944137946316878) (lf 1564861) (lf 1564861)) (node (lf 62129856700463) (lf 129755928952906) (lf 62129856700463) (lf 62129856700463)) (lf 6198790635077291409424)) (node (node (lf 1499311) (lf 7379508369780556333096) (lf 1499311) (lf 1499311)) (node (lf 5436465229) (lf 17248321572) (lf 5436465229) (lf 5436465229)) (lf 9372063017957162926262) (lf 7600959357463881646096)) (node (node (lf 7583703057) (lf 7527172396562072010796) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 141303753916520) (lf 14564384921) (lf 14564384921)) (lf 3449251) (lf 6641611576436974796824))) (node (node (node (lf 112711552868493) (lf 7527046286976412385308) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001528610987) (lf 9150485880549023481910) (lf 138001528610987) (lf 138001528610987)) (node (lf 9445732885817342951584) (lf 97867541135396) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 14698373279) (lf 9297942726354516951070) (lf 14698373279) (lf 14698373279)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 9372026984762366017710) (lf 137455463252086) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7600761199080276983824)) (node (node (lf 129205167038635) (lf 7600896320263237877800) (lf 129205167038635) (lf 129205167038635)) (node (lf 8855378520966094717072) (lf 945853789087875122) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9372081034555501134042) (lf 6420169582758764707864)) (node (node (lf 102816619602099) (lf 7379508373079091216430) (lf 102816619602099) (lf 102816619602099)) (node (lf 14967070931) (lf 1071946878649925640) (lf 14967070931) (lf 14967070931)) (lf 3211543) (lf 7896017195049270280216))) (node (node (node (lf 82209907429036952849055752) (lf 7822230220953321111580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 7896134307331279798330) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642281) (lf 1062939679261524004) (lf 66528037642281) (lf 66528037642281)) (lf 3260783)) (node (node (lf 14832345229) (lf 9298059819944828796958) (lf 14832345229) (lf 14832345229)) (node (lf 120410416455883) (lf 725160913262510092) (lf 120410416455883) (lf 120410416455883)) (lf 16577880275) (lf 7822176171160722800656)) (node (node (lf 97318390292645) (lf 9371864816135868874792) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832804051) (lf 15839010924) (lf 14832804051) (lf 14832804051)) (lf 115457138711704186634616894) (lf 6862900447727854010392)) (node (node (lf 12148170901) (lf 7822338317239982850094) (lf 12148170901) (lf 12148170901)) (node (lf 6241755165) (lf 81373255860236) (lf 6241755165) (lf 6241755165)) (lf 3522847) (lf 7527172385566955733016))) (node (node (node (lf 83418980840614172431630340) (lf 7822338307344378200092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 9298113886230101524552) (lf 8523341871) (lf 8523341871)) (node (lf 62129722466349) (lf 115460666966066) (lf 62129722466349) (lf 62129722466349)) (lf 3449251)) (node (node (lf 1351717) (lf 7822194198753371848744) (lf 1351717) (lf 1351717)) (node (lf 1062970472097464460) (lf 945844442366623764) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 138554707181748) (lf 7527055287578597376016)) (node (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 141303753916486) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056889) (lf 7379454317788934766616)) (node (node (lf 16577454263) (lf 7527109350565335220276) (lf 16577454263) (lf 16577454263)) (node (lf 8523604055) (lf 909804095509413900) (lf 8523604055) (lf 8523604055)) (lf 3424567) (lf 8043708241229526974488))))) (node (node (node (node (node (lf 141838208024580) (lf 7896161310237346398232) (lf 141838208024580) (lf 141838208024580)) (node (lf 3825655833) (lf 7896107282434980642868) (lf 3825655833) (lf 3825655833)) (node (lf 14967070935) (lf 9076536755975767752724) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 98966516727957) (lf 7896134290838605381660) (lf 98966516727957) (lf 98966516727957)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 137450899849266) (lf 139104396091565) (lf 139104396091565)) (lf 3391869)) (node (node (lf 99517413531813) (lf 6715398561528040243240) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731147) (lf 111061479538710) (lf 7449731147) (lf 7449731147)) (lf 69826975031351) (lf 7600869285471334072336)) (node (node (lf 12819226795) (lf 7527082324569524437036) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1157555959674814538) (lf 1777753) (lf 1777753)) (lf 2105585) (lf 8043537104443686584344))) (node (node (node (lf 2885787659) (lf 9371657643955939688476) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 9298113875234985246772) (lf 1531963) (lf 1531963)) (node (lf 2105567) (lf 97861232902166) (lf 2105567) (lf 2105567)) (lf 3375437)) (node (node (lf 13745439023113) (lf 6862945487022662680606) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 9371927887421373104206) (lf 1548473) (lf 1548473)) (node (lf 132507192090831) (lf 129756465823826) (lf 132507192090831) (lf 132507192090831)) (lf 7526956208386795044880)) (node (node (lf 10920724719606218129416) (lf 8043591156435308150824) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436416017) (lf 1157555957124677668) (lf 5436416017) (lf 5436416017)) (lf 1153058410315055288) (lf 7600977371862391160848)) (node (node (lf 11879686289) (lf 7822338316140471222316) (lf 11879686289) (lf 11879686289)) (node (lf 14564270233) (lf 1157560360137310318) (lf 14564270233) (lf 14564270233)) (lf 3211529) (lf 7600842268271616311320))) (node (node (node (lf 918828892453732493) (lf 9371720694350722990108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16845856939) (lf 9298086854736732602422) (lf 16845856939) (lf 16845856939)) (node (lf 893033) (lf 129753378816036) (lf 893033) (lf 893033)) (lf 3391835)) (node (node (lf 14631256222) (lf 7896017198347805163550) (lf 14631256222) (lf 14631256222)) (node (lf 14497218761) (lf 10804707336) (lf 14497218761) (lf 14497218761)) (node (lf 111225898279994892218925104) (lf 1062964968028962898) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6346391609265000529936)) (node (node (lf 128655344124075) (lf 7600959370658021179432) (lf 128655344124075) (lf 128655344124075)) (node (lf 1522266157846519826) (lf 1157560356110778418) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9372076526007534436538) (lf 7526974227183351070744)) (node (node (lf 29140480991253) (lf 9297978763947629002798) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569931) (lf 573448) (lf 14698569931) (lf 14698569931)) (lf 3408153) (lf 7600878297068635340824))) (node (node (node (lf 3422724115) (lf 7822239228152575868956) (lf 3422724115) (lf 3422724115)) (node (lf 12685058221) (lf 7896161328929044070458) (lf 12685058221) (lf 12685058221)) (node (lf 15906726091) (lf 111062083518506) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 10551960982613844549654) (lf 7896161313535881281566) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59928551710733) (lf 1062926485121409036) (lf 59928551710733) (lf 59928551710733)) (lf 16980582643) (lf 6641602564839673528336)) (node (node (lf 130303739125901) (lf 9150512894450206359592) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106587159) (lf 16510099574) (lf 48934106587159) (lf 48934106587159)) (lf 140204578889919) (lf 7895918115857467949080)) (node (node (lf 12148056213) (lf 9371873826633658515502) (lf 12148056213) (lf 12148056213)) (node (lf 14832853149) (lf 9076536751577721241612) (lf 14832853149) (lf 14832853149)) (lf 3309867) (lf 8855337958876459368472)))) (node (node (node (node (lf 1409392645) (lf 9150548914451132366872) (lf 1409392645) (lf 1409392645)) (node (lf 8120639541) (lf 7600977391653600460852) (lf 8120639541) (lf 8120639541)) (node (lf 14967038159) (lf 9932685332) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 954862087519273109) (lf 7896161312436369653788) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819226783) (lf 9298113888429124780108) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399415980) (lf 852038) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359103)) (node (node (lf 12081004709) (lf 7822203205952626606120) (lf 12081004709) (lf 12081004709)) (node (lf 1071978771065200842) (lf 17247830038) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 136905775440055) (lf 9371756716550672252944)) (node (node (lf 1450033) (lf 8043591158634331406380) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 1157554860700041298) (lf 5973385289) (lf 5973385289)) (lf 3252619) (lf 9371702677753190219800))) (node (node (node (lf 5033517067) (lf 7600815248872875294748) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751533025091626) (lf 9371909858729212428340) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 2105565) (lf 851990) (lf 2105565) (lf 2105565)) (lf 3539277)) (node (node (lf 101165808427156) (lf 7822176178857304195102) (lf 101165808427156) (lf 101165808427156)) (node (lf 1515697) (lf 9298122900026426048596) (lf 1515697) (lf 1515697)) (node (lf 140203907735759) (lf 16509747304) (lf 140203907735759) (lf 140203907735759)) (lf 5829873768000938803216)) (node (node (lf 1400875) (lf 7600878305864728363048) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 1157540564364312618) (lf 16174948559) (lf 16174948559)) (lf 68727731871803) (lf 8043708236831480463376)) (node (node (lf 16174686353) (lf 8043708252224643252268) (lf 16174686353) (lf 16174686353)) (node (lf 12765696389844770185298) (lf 738671705165299720) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293455) (lf 9150368770466037219352))) (node (node (node (lf 5301985311) (lf 9297942725255005323292) (lf 5301985311) (lf 5301985311)) (node (lf 4094124077) (lf 7822320309438543102010) (lf 4094124077) (lf 4094124077)) (node (lf 1958119) (lf 7748542328248197529636) (lf 1958119) (lf 1958119)) (lf 3440993)) (node (node (lf 10478164998020239958036) (lf 9297978755151535980574) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14497218761) (lf 1318920) (lf 14497218761) (lf 14497218761)) (lf 1153054011731607728) (lf 7895918111459421437968)) (node (node (lf 24741897609229) (lf 9150485872852442087464) (lf 24741897609229) (lf 24741897609229)) (node (lf 133055538430163) (lf 2105414) (lf 133055538430163) (lf 133055538430163)) (lf 114852675792889672121417788) (lf 9297861658262689251352)) (node (node (lf 11363464596172608782356) (lf 7600959373956556062766) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6241869909) (lf 15838576648) (lf 6241869909) (lf 6241869909)) (lf 3391773) (lf 8855256894083166552088))) (node (node (node (lf 5570453523) (lf 7600896313666168111132) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 16040943787) (lf 130853293113386) (lf 16040943787) (lf 16040943787)) (lf 3211639)) (node (node (lf 270365) (lf 9371909846634584522782) (lf 270365) (lf 270365)) (node (lf 130306155323595) (lf 738678859507204116) (lf 130306155323595) (lf 130306155323595)) (lf 16980582613) (lf 7600833256674315042832)) (node (node (lf 103915460010125) (lf 9371900844932887904296) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 111061479538758) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099734106334) (lf 9297870665461944008728)) (node (node (lf 34638307680279) (lf 9150666020136072118318) (lf 34638307680279) (lf 34638307680279)) (node (lf 16980353229) (lf 9395814412) (lf 16980353229) (lf 16980353229)) (lf 3195187) (lf 7600977376260437671960)))) (node (node (node (node (lf 40133315338245) (lf 6198817663272125448220) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416639129) (lf 9298077846437966217268) (lf 12416639129) (lf 12416639129)) (node (lf 14966972575) (lf 129752305074196) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 47832447000599) (lf 8855401011470265925660) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 9371900865823608832078) (lf 516153) (lf 516153)) (node (lf 1957999) (lf 16778215494) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 1499305) (lf 9150368779262130241576) (lf 1499305) (lf 1499305)) (node (lf 130856783577295) (lf 141303753916438) (lf 130856783577295) (lf 130856783577295)) (lf 9372063017957968363702) (lf 7600896307069098344464)) (node (node (lf 3288703017) (lf 7822257251347178405932) (lf 3288703017) (lf 3288703017)) (node (lf 14564384981) (lf 1157562557281550418) (lf 14564384981) (lf 14564384981)) (lf 3326211) (lf 7822194189957278826520))) (node (node (node (lf 42334217707533) (lf 6641602571436743295004) (lf 42334217707533) (lf 42334217707533)) (node (lf 16845873339) (lf 7822320307239519846454) (lf 16845873339) (lf 16845873339)) (node (lf 1777825) (lf 16778215446) (lf 1777825) (lf 1777825)) (lf 3277139)) (node (node (lf 12550660253) (lf 7822194193255813709854) (lf 12550660253) (lf 12550660253)) (node (lf 2105521) (lf 9150566962934502342742) (lf 2105521) (lf 2105521)) (node (lf 140203773452495) (lf 137454792163436) (lf 140203773452495) (lf 140203773452495)) (lf 6862891436130552741904)) (node (node (lf 1342104577880973322) (lf 9371765736944066543656) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027432081) (lf 11946696754) (lf 14027432081) (lf 14027432081)) (lf 140204713140411) (lf 9371927853336512643088)) (node (node (lf 1378131176279400466) (lf 8043744281021662281772) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14832853203) (lf 765702099425329160) (lf 14832853203) (lf 14832853203)) (lf 3490065) (lf 7527082313574408159256))) (node (node (node (lf 1140957193) (lf 7379508363183486566428) (lf 1140957193) (lf 1140957193)) (node (lf 4094074909) (lf 7600977394952135344186) (lf 4094074909) (lf 4094074909)) (node (lf 7584161833) (lf 9224281854147646013476) (lf 7584161833) (lf 7584161833)) (lf 3539297)) (node (node (lf 12684861589) (lf 7896107270340352737310) (lf 12684861589) (lf 12684861589)) (node (lf 1486230763086635018) (lf 111061479538696) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1990867) (lf 6641584550441164013584)) (node (node (lf 59926403915789) (lf 7822338313941447966760) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731860) (lf 1319016) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445872513899808129212) (lf 6420178589958019465240)) (node (node (lf 103915996995749) (lf 8855337970971087274030) (lf 103915996995749) (lf 103915996995749)) (node (lf 8389369941) (lf 129749620408328) (lf 8389369941) (lf 8389369941)) (lf 3359007) (lf 7600896311467144855576))) (node (node (node (lf 46732801155093) (lf 7896107269240841109532) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 9150512912042392404040) (lf 4228309039) (lf 4228309039)) (node (lf 1941613) (lf 9076861027243566923818) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 1319069) (lf 7379472340983537303592) (lf 1319069) (lf 1319069)) (node (lf 1062970472298815690) (lf 17248190484) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 138555110080724) (lf 9371720687753653223440)) (node (node (lf 6936768500368374268044) (lf 6641611587432091074604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215052822) (lf 141303082745926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105473) (lf 6641584554839210524696)) (node (node (lf 11437512784544570728470) (lf 7896026217641687826484) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 6376087639) (lf 130851279847436) (lf 6376087639) (lf 6376087639)) (lf 3391797) (lf 9371864807339775852568)))) (node (node (node (node (lf 40134926016521) (lf 7600770212876601507868) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622837) (lf 8043708256622689763380) (lf 16711622837) (lf 16711622837)) (node (lf 106390194915959185433296928) (lf 945837291111759892) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 10256632915856673923090) (lf 6346436652957855711262) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1564857) (lf 9298122896727891165262) (lf 1564857) (lf 1564857)) (node (lf 69826438094895) (lf 130855440597066) (lf 69826438094895) (lf 69826438094895)) (lf 6346364587667236257808)) (node (node (lf 15503646895) (lf 7527082322370501181480) (lf 15503646895) (lf 15503646895)) (node (lf 5436465225) (lf 90164651393057) (lf 5436465225) (lf 5436465225)) (lf 9372058511608756486326) (lf 7822320286348798918672)) (node (node (lf 11879702701) (lf 7822320301741961707564) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 141304022384744) (lf 14564368585) (lf 14564368585)) (lf 3482023) (lf 6715398552731947221016))) (node (node (node (lf 112711552966797) (lf 7600833263271384809500) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845889723) (lf 9371846809433940754486) (lf 16845889723) (lf 16845889723)) (node (lf 1925351) (lf 11006427172) (lf 1925351) (lf 1925351)) (lf 3424597)) (node (node (lf 12483543196) (lf 6715425577628246376478) (lf 12483543196) (lf 12483543196)) (node (lf 179225630408775) (lf 9372081014206750490710) (lf 179225630408775) (lf 179225630408775)) (node (lf 9372022478413690945710) (lf 111057654333510) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7822122127965194256400)) (node (node (lf 129205167055019) (lf 7822257249148155150376) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 97867340251186) (lf 1728595) (lf 1728595)) (lf 9372081034555501134010) (lf 6641530511643681980440)) (node (node (lf 133053122248883) (lf 7527082325669036064814) (lf 133053122248883) (lf 133053122248883)) (node (lf 138003676356811) (lf 1107975676205760520) (lf 138003676356811) (lf 138003676356811)) (lf 3227927) (lf 9297969744653746339864))) (node (node (node (lf 96767761850508) (lf 7896017197248293535772) (lf 96767761850508) (lf 96767761850508)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 62129453998121) (lf 9224434976534976888868) (lf 62129453998121) (lf 62129453998121)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 7600977379558972555294) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128656686547147) (lf 1157506477490077708) (lf 128656686547147) (lf 128656686547147)) (lf 16577880243) (lf 7895963147455695224848)) (node (node (lf 97318390292621) (lf 7822347321140702724136) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916693) (lf 17248911468) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186097745982) (lf 7379409281792660979736)) (node (node (lf 101716973625493) (lf 7896134300734210031662) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 9076464693983683182604) (lf 8389369885) (lf 8389369885)) (lf 3424553) (lf 7600959361861928157208))) (node (node (node (lf 99516339658901) (lf 7896125283639350624284) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 9371900862525073948744) (lf 8523341855) (lf 8523341855)) (node (lf 68726792233005) (lf 11946229810) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)) (node (node (lf 29140078370853) (lf 7895981175048344272936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472298815628) (lf 93469293232150) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2023543) (lf 7822203192758487072784)) (node (node (lf 4228243499) (lf 7822203208151649861676) (lf 4228243499) (lf 4228243499)) (node (lf 122060287959250) (lf 141304022384710) (lf 122060287959250) (lf 122060287959250)) (lf 1056881) (lf 7527028270378879615000)) (node (node (lf 1107989974287311026) (lf 7600896326860307644468) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6376054815) (lf 7748542315054057996300) (lf 6376054815) (lf 6376054815)) (lf 3359035) (lf 8855364980474223640600))))))
set_option maxRecDepth 524288 in
private def p17779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c1f2878c8a3b036c149828b050a0a94138837301ea005c009805901e6002c004851d14aa294c20b893494a70a4c147828b050a0a845294a558e8a1fb43ea87c30af2094406585cd0b9e16942cd85ff0c120a6c10481ed0fd208b429684f10fd524d649a839f00aa002c004808914a924d6196843d00aa002c0048935018a0f840444a5380aa1ec43d0873d0af2094451d812d020e01040f381db17b525d6400804d0f5d147606d8293051e0a2c14282a506e6005c009805901e6002c004800d0a3a24cc20b8974926724cc3f6497581ea294c4ba4a5597ba35140214a53873e023c196805500160024062892786220b744934975865a01540058009087a021c49ac0c507c6249e0218bdc8a3b03cc45987a10e7a1d241018d1c81b70dcc07a80170026005402c800b001200340758423084a109c20b8419124e02dc06d851d05921df228ec2691269146628c84410a39036e07980db0eee1e3c3c0877b0af201341398775128304743bc40db92ea03cc06d81a10e921e8413981171165036e15d80db01ae2f72493c0f501d61064209840d07ea0dcc009801500b603cc0058009124e250439c878f0f0e1e142bc83d31a8e03343c185cf0b36193420f838b09e61e2a4bac579059e1fb24a0c013002e0dcc493897501ea25040754a3b81e61ec439e88b3019609ec0f68d1692eb03d40758417084e10942118261126b0aec0d082cf0fbd249e07a80eb0832104c20683f506e6004c00a805b01e6002c004800d126a205449387770e721e2c3c3878504ae25d240ac5790afa205251bc22b037525d61e980cb0716241a4a1c5a30cad249e0068009001601541b980f501d6109c4938941881a031249ac0f501d61064209840d07ea03cc49a87770e721e3c3c3878504ae032c2bc83d30b9a173c6a385a50b361e0c322864d06ce0ebc49fc52b09de1e3249ac0f501d610342138055124e0312499c5790f861ed413987d4924f03d448d81a504c60aea48dc04117b10dce07a80e1002e005402c805b01e6002c004800d06e6080414f821d0442085c11280eb084610942068413083202c44ba891b016e0204493893f04e624d44998d47126124fe4a089431a8e24fa493c9271246351c492491b802a25d400b801300b203cc0058009018a089c167891d1056095c48d80ca92eb15e42be897494130e2c0f9491b8016003400185cf0ba2166c2ce86090bf20a6c48d81cb03de027c0dd85bd99c616f248dc92904f6246a49bc0cd120f107c2e786890c9917de49b827d120d0dce07a80af1a16108c1d183a707520e740758271050a0a2c14985f7017201fc5298a3706e615e42be8a8886e728241e78357140e0dcc51c4a0994120dcc51d4a3794f6281451b857d06e5294e52a857d149e29445298d47879e0d5a2fbc2710bee24e44a7892b105609442be82090cf3345c06545f7811a0a840f3812c86af0fdc1ab427384e60dca0f9c57d03a617dc2cd86090cf20a6c0f985209a8b0ccc165415b82b61d821abc3890682107c1ab8d438c9a18f6344863c8ca71684329841e9a830a0c3ae827105120a443ad87711a7f15e41b94d3d8ec634ee19682ce82b70f5423e815a9a73108c188462d84d617b6087812c82b7056c17685ed0caa18b269bc2030a0e0a6c67e8d358c0e34ce348868e8fbf1e8c02687de9a63140c283880e86e7093410181b305360dcc0e54d2f8d1217da3d8c7b1009a2012459c79f009a1f1a3a4c79d009a1ee239ec73d009a1d222f5c1d305360dce2fb86890c1105fe2be83590c7a166c3268679083e0dcc2904159834a06844598d1304aa074c2fb85f90b36167430485eb053605fc0ac4d2d874a149a58ecb1d16360aea695c46509252f66043810f17b1347612b8d1c9a5303e468584350575349e083812c9a4b034c691c1d30ba2348633e85f89a3f136c2224d1d836609cc679ccf30395346e13381a50575346623284448f431f5c02687a0914f229c110875c9a2f174c14d85a10c19077e0ef8d1582560432687c0871a1e0232689c8b9016a1d5a688c65f0bc9343e1d18d0a83b307640434d0d889e048a05ac0f9074e02d2685c0f9016916ae2d5867f0c39342630f86349a0f0dac30a46338c660d1a5f3c47508892bae26f8aeb17be2f9c0ec808d010e04341d18d05844202d2681c46f1a010dae33885ac86cf0dac1b3841e9a0311342224cff88e6090c0a345618af210042b04cfd8af2158267dc6890b9d1a06338868099f3058c0204cf789be111266bccd705b133d60f3810e99e717dc2fc859b0b3a18242e8829b0836034a2e0c65f0b8100f621c82b9056e00f403046198c92186255ec2db19ae04da2f4c5870b0a2af22ccc5990bd116562f38593800e16542c94cd199a20afa678c67f0b55162e309858b0c3a0b6a677c34719db18cc1614abd88be118455e46338c2619fc319461f8ce2187a674c5870b0633a2525c453149533960dc8ce5068918e6324863899d7197c31b4ce982ca123a673c3470376339631c86490be5338e33f85ee99c3197c2f84cdf800e187c338858c93e3141c4f842d9805e0b6266ec507155b14145564cdb8b0a160c0ed84f899b3188c16d4cd78bce188e324862299ab0c0c669c2db05863346666861c999f179c09b4ccd8cfe184a2f1c6710bc52a8e553849b1545332e18182c29993161c2c081890979) (ReplayFast.packedGroup 6 0x10ac21983a9073a035c02480e301d2068414f811102b2032c101820f1479032e0ac81ef019615f4541809d14790a7e13282831a5107be51a809d14a105664f9809d140d03a607980db13a2274c4de89d9041e15f40bf8d4707aa27544e682dd01aa0be206bcd0b073a0ea407b80af010201fc05a88d711aa230446d80d7041e15f40ac8d471a52236413880bb11a2032e12685ea811b036400b8013002a0164079800b0012023410080cb01d21df4454882b043a0894071891d0eae253a074c2010436088411187b50ebe1d143d387e881970234157829f04020364009801500b203cc0058009001a03a406587530e720124071804b0eea1e040e5867904a2095c12d877b0eee1dcc109821f02721de40c6809d09721e141cc840f0f1a0e0a0e5c32d05660abc2bc857f0f1e1e2425c84ce8197080407983a7043a085c11280cb01c6012c69d892112ce1d5c41740cb902e228c45888a504ae15f406585cf0ba2166c2ce86090bf20a6c0f781ca81d30234005800d01d204ac60247a781c61d5e12b857d0cf10d9e026804b0ead03a604682210436021a046c0d9002e004c00a805b01e6002c004808d01d21df4454882b1a1603941c383a3075225244a783d90afa24da074c08d01b2004c00a80550016002405a87530092012c3ba878101d20d9c5ee476385060aea1b3c0b50ea61e04196804306ce0a8c15282830512030c3bc840907c6027421e83990f091d2626a844486cf01040cf8367017d03a605a87630111023606c801700260234074873d8ebe012408987a281d3036402a800b001203a439e87490f4e2f723d8c61305811e9e14e8041020e07a411c80be8e931cf404680d9002e004c3a4479f881210f23a4c089017e0a0c3d341d183a219da39ec74901d201540058009001a1cf40d2879e8e7b1cf43cfc04117b91cf608382670e791d26074808d01b2005c0098055001200343a487b103421e7c09647c3880e10f23cfc1a10f3d1ec604487a783a21e863b186768f3f078c5718ae505751d8e196839f059d1d2602081a5020e099c58e462788120cb416e862689a3161c268436780161d220e8c04d0096344a074c08d01b2004c02c800b00120744074808700aa030405f828706ce0cb4204892686cf0d9c2bc87b083a3023406c801300aa002c004800d03a2068404380bf12361d261318af715e60aea0e8c08700aa030405f891b04c6069439e81d115be2b7415d473d95e22bbc15d41d180aa010c1b9826319f205cc0e84373866610241b941d187c60ccc079873d0e92095c06585d10b3a17e40e881b104920f2c17b46778ec601243d3436784e203cc39e874906ce095c06583a50b9e25d42cd820f0c8b182414d462783160c52290c4c3094112ce04e87c686cf0a9413880f30e7a1d2412b80cb0b9e166c304829b0406083c459897503fa149a06ec75b00921e7a046c0d9002e01540058009001a342c2118433074e0ea41ce80dd011a0d9c06080bf04720a04259851917da2fe40f88a3d1472140451f44b380860dce16e831086cf036c074c283017d023668583a3086a03e40578055001200340468d1b008203a4004800d02522f8a074c0f9015e342c1d1808d1a52078c5f140dd80aa03740748287017d03a668583a3086a108c07c80af011a346c02080c1017e03a429d84b90ae503a607c80af1a160e8c046839d075210d421180c1017e14ec13085710ae613fc22684b306ce146c0de80e886cf2bac074c1430491037668583a7074610d407c80af00aa036c0d082911a52023468d81e300822f8a06dc0db009a012c45c40db91a601244e740d98026005402c805b01e6002c004800d01ea0dcc06c8201053e03ac1fa840d0826105c20c80db016e03743c787870f0a1dec2bc82750a6203a410c82130f161ddc280824d0aba07b669a829a81d31e3c2bc87851a8e1e0c3bc850704e61ddc10f80850a32306a06ec21b042a088c40a811301e61d2445982730f41036e07a829f01d61064209840d07ea03cc06d87390f1e1e1c3c2857907a6351c06687830b9a173c2d2859b0c8a193420f836707160ebc49f878a81b703d414f80eb0832105c100821b042a088c40a811301e61ec439e87491166095c13d8a3b19e503661b980170026005406d828b051e03643be8775009a1e0420b832d1a1a0c5a06cc1ed01b60a4c147828b050a0a94150827106e603d400b801300b2016c079800b0012003406e8417017203a43f687d50f461f0c49987e50af214c41fc80d90c4e10f41c387df0fd2140c104855d0d1e169433b85208fbf0e841cd87e11a8e1f8a313c3f90af20cbc19587e70fba126c1e8855f0d1e169431382ed08fa349c3c940e9865a0b2a06ec0db01d2004c1b980db051e003400580f300b20a143d0828b11660a4c3d8857904e61d2400b87df03da0a9407a8009017203741cc83a51a6224d628c8bf90a3b035460d40dd8f6222cc02a851d01ba25d43c683330a0617fa3c6c51908a2145c26e837e8bff17fc6038bdf020e01122ffc0d517f1037621e80d981ba03645ee451d8a4e13cc27584510a3e0d3c1bf41ed81b60a4c147828b050a0a94138837301ea005c009801500b203cc00580090a3a1df439c878f0ef61de43ba857904a2013406587810b9a173c20b832d0b4a166c2ff8609053608240f6878b045a0e94298852d087a)) (q (ReplayFast.packedGroup 6 0x2041968a8686e703c4056805d0b9219f42d94367920e0342196cad3169e0b145ad43158b3e16d2168c5510d1a16842e980ce85931a442eb4273969e2d8c1818b5284cb02b40bf80d284bb19fc337421783e20392107cb77171e0db45d141598b0616042c28ac30b0e2b0421c8435059205645454209849202fa101c5a30b7107ce0778d2483a3074c69785c6839711bc6644185848e14fa0bfc5cf0d12171a0adc59f0ccd056622d8b5a82731a2434340e581ca2d6a074c5a30b9503962c08585149a161c52540dd89ca070a06cc4e3048a070a06bc02d05ad032e26c8cda816b01bc67340af868e028600386370cbe1642046c245017d020621c843505a101fe2c18581079214f202dc3ad0689016611581b880ab161c2c184690919005e13b82030535005648380d28027005c009801500b2016c079800b001a03640468055040201fc04087530efa012402587750f02072c05087831a760e1c1cc83a50f0a1e2c6a3878702fe0f541b9877e81430cb415980f707da0e7c21e840f01410206089821500fe0d9c06e86770102012404e87a30f560e6469d408180fe0d9c33b821501ba088c10d80f30ebe1d643b6857d04e6229c04087651a760e643b38d4701761da2040c3670f4101fe15782a7040203dc079821d0442085c112807f016a012c065891d1256253c04e857d129609cc1ce8939016202044a4839103e6095405788f68197089410b8221043a03dc1d380b1010234ec15782a70402259c490892f12be15f41c8827303e624f412a80af11f502d611282170442087415782a7040203dc45488a3114a22c41d3857d016209cc04088a7115e0e440f98255113e02be09c80d5021a05da03fc07f11520124484407f80fe0e9c69d407f80fe0124025890c80ff228402688ac80ab023406c80170026005402d800b00aa01fc3a9877d0092012c3ba87811a760e64050c785013a250203fc0f701e602bc68580b500fe02041c38423086610d41d4839d115224744a4894f12960124025857d041e02746a38909128e05fc495894d07ae0f541448951128a09bc16e82bb030a0c5202ac08d01b2005c009805900b6002c004800d01961cf400680090016016c02c8013002e036404680cb01ee03cc02a80a104d2056c07180e50096035c1c3843507320e941cf80e9034212cc15d829105060a2428c815903a21f2c40987db1a620f0440686270bfd074614882890a32205404e851d0fa61f4431385010bfd03a6024838a81af012c07280e301e6074406b85770b0616140748d3b1002200c3fc839104b905663e4809d100d03a60428af681af068413480f705760a44141828901ae20540ac8d3b100a1f5c3e388010a06082413287f907220f043fe83e7080e10f419983390fde1ffc1ea841f0c96193432785a50b36167434786290cf633f407482ec82b309a407b81a105760a0c259832d02b2031a28ec09d0f92351c3e640d789e6149c2788d3b09fe200c40287d70ff215ec06b41d19a7607421c5c7ab013a045c06e425d87ae092e20f8d4306b1056e13480f701e601540ad81a102221d6c125843507320e9415d87670eda0a442828934849734f4088875b0342092c2bb85810b0616142c387710ede1db43b5840104f60824281849919fa1a3c2d28607053609746938754849704443ad81a104d203dc15d827105220a0c3b8875d0802092c1c5876d0a0609943b283910a460f043b483e70f850f062bc83cf0a620a7e20f829f0ab90996132878d080e031a1c5c57909e6149c278876509fe1dbc06bc2530a5a0f5c06b424b84d203dc0d082bb05221dc42bc827102221d6c3b3850704961db428c838b04ca1d946a3876907ce148c21e83c10bfe147417c4523880215e419983390ec21dac1ea849909d7107c67e829f9a66192a132c0851835092e2758527022a147a0adc0f300aa074469d8423086a0e641d2839f0ece1db43b2857d1a8e1da40ad81170eda1d9c3ad8505049609920adc76504d203dc15d8d1b035a1d543b580bb0eba0dcc127815a84cb02ec14a424b865a0dcc2ff856b062d056607b829e81430034004800b00b60164009801701b2023406580f30142038c025852302b20e1c21a8399074a0e7c2a684b30222068407b82650f96203c101857d04e607cc3ed824b0ec509960d080f7013a1f443e4857d041e09946a382bb02fe1f341ea86270f8912ce3fd8111096505662c78d3b02b10a7e1f3879e84cb083c2be824b0bd505660d080f702221f1c10185ad02b220042be82730fae099415d8583053e200a2d6c2910506201469f87d68b1f34ec3dc454d8f7a027408887b28a47012407981d10f3a34ec1c38399074a0e7c3d587af0f5215f41078d4702fe1eb41ea83730f490a7e12c85ea81d3130c29140a1801a0024005805b00b2004c00b80d9011a032c079875901d205f40d08d4102221d6c05081590ed9028604680f701b2004c02c80f30016003400180010afa083c139829f0eba014c13285ad0576163c2c185bf0ede028412c8a08853f083c2be80f704e61d7413282bb0b02160c2c387710ede1dac13d850304b212640f7c1ed0ac1056607b85850c5a0aea074c75901e6074469d838707320e941cf87670eda1d942be820f1a8e05fc3b483d506e61d8206bc55d0a9a1a3c3488684819703dc07980af1a1602d403f8081070e) (ReplayFast.packedGroup 6 0xf3409e877b041e16bc261813f0716156c31640cb8d0e032c05a847b086a109c1be81cb08720c5c17183ab0b22156c5a38b9500de173e1848cee8b2316041848aa088f710d4213837d0a5210bc1e68687027b10e40e58427061e09cc3ab40b5819610d4213837d03962e445a18b99174e19ec09e806f08f602d4297814507561c9c1a38ce902ce18dc5938ae90cbe009400885038b22001a05ac22703962d0c0378439084e0c5c17183ab016a339a23dcb9100de14a42c28581085e109c1e68b870a5e0eb41138ab71576140c673413d885e109c2948475079a11a421a837d0396161c2c18b910cf62e845c3852f075a04f455a8ab908f626da065c0cb086a109c1be81cb08720c5c34383090ee1032e0e580cb173116be21784270a520f3421c81cb061e09cc2e781590b5d16c60b382f88b1b0e2c2c385830b1916be2c185810ba51636530852d1555114e18b84528a0b015c0284501964233a45bb445b999a17ba1e0c2470a85072e01e81ca842f00f422241218c0a16c208fc6490b5d04561ba82c281cb160c2c084e30ec500f608d803c81032334025871080ff16142c0807f155a039203fc5010a0e291201ec439084e0adc15682a5023e113c18b818d024200f4124807f0102116c59881150c4e2e7a090c441087e160c2c0867901020adc08f82a5089e06342138439062e11442c0807f08b62e6408a8b9d173e156c4f3407f889e047c2828b3103022e6201ec03d088210fc03f411f8242113c08f850508a22e7421f8147048e2e7c1e0821688c31634003445f8d220dd42618b10823f109c21c844f062e1144040811f173a2df45d3830908bd047e3b484270872113c18b850516ea2e6408a8b9f0ab61d540be811f09460394330861908c1141601e8081084e10e42278317087e141422f44618b0a160466e82c288bf161c305845f08c2117453a445f8b0e1614554845f14ed14161398453878e0b8a0c2c65f0ce5046632f8682807b10e421a8427056e0a94227845106fa00f40c681850ef61dbc33d818108a60c245be850502320b1c22d4453889e11440c2867b007a1dbc0c0877b056e0a940c6842708720c5c21a82c70bf106162278427086a11441be82b7054a00f40c6811b084e10e42278317030a045421a82cf08a50616228844f0b0e16142c08a9b15422a7424d8ba71732140c22e8a430232258201ec441087e160c2c08185007904565ba8309173102d65d38b4303e22c4a01ec4510d0e10fc01e8147022a047c3ae8435084e11441be844f010202d237ec6fd154100f62288687007919ee3af8ba6807b048401e40b596da114c33b403d8eba089c21a842708a20df421c844f062e10fc0a180b504e60b7c171803d017a19ec026804f0d9d02d62c285830b022a8454e8a9f09362e9c5a18b911752140c05a445b8b0a116a305c5870b0a182a3b7c76f16691d865bf876117551dee5ba8b9d06da2e3233dc2b908720adc4ef88bb0096018c3804679848a14fa22dc6790cf6245c22d89088ee3160c2c08aa1153e14b41208a5c8edf2cbc1b68b2c8edb0b0c66685e08ed709040e14769888210fc2c185810ec7090c29f476186da2e5a3afcb7906da2e423aec441087e09040a3811f0385032e0658449164d14ae2c38583071614ac555475b858612842f4c65b0c29114e2c284530bd116e62c385810b711d5e2c18581153e2a842958a988a5f160c2c0852f02b229cc2958a708e3b1c7416146c58d8a185232dc6710cb51d5621f873c8c5b161c2c08ba717122e5418183ad0ea9115e66f82da88a7114c22b862c8eab2a8c4f0452f8b0616042978a6e8e7b09040a34727888e2e8233cc5870b0a19e205ac52b01691c7630a855b0d8b19c432d84a28d232e9c1ba8b128d0f1a1c3628b7c8d0f1a44343449b8b0e160424d89de8dfb290c2818a9c8d8b2dcc1b88b048d230db41ba8b0a8bd3161c2f4468f86de19ba343cb9506de2c5a2f4c9710bd22a0233dc45d08be276233cc9ef122a11844eb4677842e2e72337c2c30ccf001c309867f0b11196633f87b08c5b11544a74627968208ac4e4460b92ca259c22d89468c13156c25145ff86ea07c452145058b0a160428245f98b0e16144f289e308b6273a2d2c375161d085e5cc8b0f1682156c10b449b9542126c54d45058b4a14142818501138514162c085850b4a039428289ec8bbb19fc32c452f957214b455d41598a6214bc0ac45d7888e2d7a2e9c5cf154e14b455245cf8b06160452f8a650a56298a2e5ccd70269172624f849d071516fe37e8727009e1b2a2dcc9cf14f2126c53a45b781b61c720ccc01d033200cc1b945b589420b5c31186608b5b102c2ba45a5938a27c44f542cd867606bc03142cb859610cc16645a384de155a2d0c33307c610f2262c1950989037e07b80de8b3f137c1a8454f84be153a291c463097d0bb619182ec88ff09642bd819108fe005e00b85230b3516761c680950151034e077825b0066034a2cdc57b07ae15422c7c4d706be0d3a132c07507b209922bec6550b6d0b461ef825f05a115de32a85d28a9b134c22245238272182228ec5a30bb9146628c86c500721bda28cc035006e211a259c59d0c7e0d621e0c2b3054a11440ff40cf81de033a1d3c5850b0211440fd84df0a2d09960788264873f0a6c055860b073319f42e443918c160a6a1c5c5810b0e))) (q (q (ReplayFast.packedGroup 6 0x29416185910c3518361cb840f881e10f22ebc3c505c117061cd83c08b4301cc1c680a8819b00d406645878752089405945838eee248c03a88288b03136c6804549831219b22a1c3e307d20d3a01ec03d0ca908de01e82368a5f00f42d0443d807a10f215dc03d0575132e1d5830105c512ee0aa867a853f101413f829e813f189c2e0809e88730f24060443588e6091c0a2403d807a2d6a213c3ab018d0d9e2398548865b00ac028411f823e014a15bc60d00a50a9600e837282230c1466880d680ab00d41b3403d8bae0cb415b82a500aa044401e437d805e2af2088c1110872109c18842d780de339201ec03d0319085e0178216807b00f42c3858109750ab62318444842f150c16b41118222119c19682b7054a085c26580550319085e02a84670b06161c24682dd0a520ab4152821709b2092426984d7086a109c1be86870a5d0446233811116d9085e23382168cef11a4222466d88d2059c0a1466b82721402332ccd90bcd172601782d68a93091c0a344c59a6633f20cac195098a1994335866d1a66083c32985490abd16e623287488933119c17a82de865b19e433b843508720b1c1968b630b0e16042dc85c913ae12644ed467b804e04ca33cc42708720c5c33bc03d0b0e160423184bc8977118c25d44b9897210ba339c219078105e613581788ce313841e4834e8cd3199c15f447d8cb6187c2f1802f060e060423e81328cbf165409a4659879218a232bc1f100d606ea32ac267033e0aea328c4d509ea1512327c595026519362238c8e8c970cd4268464980ce304a323c1db0219190e2238ca48c7f09f40f6c1ed0abd00ee0aa803a8a87150c312447d85ae11f4250463786060452316cce10a0517f603285fc8c57151429f828d093518a627083508c4f002c281461385b634241a246118ab21422307c06d1849183608f85e68c1701bc30540a181420d0a305c06d184d181e2238c448a87166409945418a86110c2a04605830204ca300c3ab05b517f6053800b0146170428145f98b2617cc0db4237846e17e20f0c1e11a2917e611f82ba8beb0ea404541e383c6043a2f8c28b01d5176e22385da8bbf01bc61e45db889631122eac4e3048a07022e9c149038a043a2e1c45b058116f632c84cc8b77035406245af836e16f405145ad85ce0b5a2d4c3050585169e28483470ab20eac2a345a584f634da00ac0ef00290666193819883e7095c0f9426587260992168c0ef05a113162bf84c48b3b03c42ce42ed87aa0bb22a7c57b0a9d034607780d0819b03bc066455d8af215722afc5790abd0176079805c898f15fc26340ad81e202b2054c0f1015102ae07880aa8aa315ec2a8454b8af6152a2d1c6110ba9166e32a85da800f181400345978c0a17d22c8c6050b851636334862a8b1719f432145898cfa18fa2c2c67d0bf915d634486468ae71a2431445718d1218022b7c65f0b75155e33885a88a5719fc2d3441f8cae107a293c651083d1456327841e8a03193420f44cf8c96107a14dc60d0535001e2cb8006899b162400344cb8b0e00f42c084ba81cf03b4073449b8b0216b223dc5851a59117e2c185a288bb09642cd405f81f6017a031c0fb00c5018607d806081d703d407544598b0e133a22ac5870999114e2c384ca816303e405840b381f202ca217c5810ae90f062c28526874f16042b9438b8b0215c218cc5810add0c4e2c18556859b03ec16642b98cfa177a0acc1bb02b204d2159c29b083e250c307413d827a11242258cc4827b04f462842738c0e0a6a107c29b0c22183a0e5c1bb026e056668885f0827f0d4c1d58344827b11242238c52816b0b6c6848346800b0db41d680b5000a33ba072c449088e311a05ac36d075a334a03fc319084a0c4a02ac05516ea01fc23485d680ff01545ba8449088e140202ac1cb007a16142c0805500fe137428b851503d60d9405a847308d211d41d382730586184c33f85ef0c3a175c5cf8b41161e2e14016806b05b605640dd40b5807a015403f84dd088901fe21a842706fe015401e85850b02134c28a405580fe083c02a407f80aa11d405a81cb01ca0b8c1e5807f1751044601e874881cb109c0e58439062d01fe184811080ab02d40e5803d0872109c187807f04e603945cf8b8b027a035c172844700aa2e92072c473019501fe07280b50872072c213830f0b06160421a837d04e6044423982470a86051c1d5811d00fe2e745c4802d027a0b6a088c435084e0df42c3858517562e7c3b0807f153a126c54d845d02222582072c0b5039600f45d484730196072c5d3847301ca2d0c2c185810ebe2e44037827319de0eac1e040cb89c2111203fc07f0b0a160437e40b5816a083c21384350706072c09f8439084e0c3c15c827301960acc15281ff0cee01fc5c4802d027a0b6c06b852b05ca015422a40cb8b022a842ad8b89005a032a15cc0b5027e10e40e58427061e0ae421a842f055a0a94272824103820e0c1a680eb017e021406f82730b1a0e2c22984550b4a2e7222ac4c308be2e8a229c46902ce05121c5c5830b022a7c52e852d154104fe05a81cb173204fc107c475039610e42138452827f072c5c38439084e0c3c139813d01ae0b942238055174104f62c385850c3a19fc30982bf08b2115455440cb8eae0b0c1d5858a816b14a40e58439086a10bc213837d016a032c2348475061e) (ReplayFast.packedGroup 6 0x17d61d085f493b3102c0d049d7824607ec1c149d589ca126c0ed892e89370f042e083a106990e8e217849b082206821cec39d07460d32041c3a30105274e091843f028d273622c87d509a114de29b838a93932724592814f15cd27260a8815515c105e60d28178837b06f41cb80850189203613480de885b09a4216476386ba25022fec213101a1d8c67f4101820206e22ebc4d903810cc627285fd0c4e07ac2b781bf038a01f2059c3310bad020e04180b2938b11cc2a349c388ea1d7a4dbc1ad02150e5e272834e861b0c341cb497589be07ec228851e92e318744b3c5dd0c112536094894c92a309344a8496589ca06fa4a8c20b04e5253e26f8d02929b0574085494389b2076c0df82150381250626b834e8fb706dc2f78ccd0fb501f6053800b00f9103e220843f05c20d3c1a883e9072f0e5c207493f858a19a249cc5f509f50ce619c848c844b0ea411283c0926f05f439e450586d614123d5c1e702190fc63d583f105fd24d61f284fc9267186c31d84ca8b4b0ff42d24829805a20a214fc579053d0f1623883c4925f13741f0480d88e62032178c46d05e106562bd81948a7b154c29e45e98aa634aa290c5210bd20afa495c553091d22ce26a88b2914711c4451481388e2204a493c1d10159246e086810f025605a248bc3ad060619ea3e5c46d0f95245609c85508fa3134c3e8416782ce1e1a483c5530919236e0b98cf4835706ac03148d988220c6246ac4d90889124e22085530f5214fc24988d38542126a468c1490cbd22be2a988af0f5122ce2a984fc914322cc0ef82ba868f0eb43dc88a1068d23361d587a8918f060409b4771805e08ac3b8449f893e14d2460c02f05b51e8601687a0874f10441d348bf88d6032a45dc0e90d3122e60c287b8916705840f1451d8a3a1a62458c4711a3d0fae27d83eb09f122be29e88ad850e10ba454c16103ca043a453c227037522960a88132836b33840da48a387960b823e9c3dd0fa5193e0c0864e823f047c29048a18c7219d244fc1f10f7120ae02e8203083d20a61828cd28ccf08ac09b42c18cce0b0240bc1550269158e2b18546902b0dd40f880a490270f2c171475b83020c243ad480f8ab2128a1a1cced068518ce1b7863305812036121814490070dbc161454386de33b42a142c186de0b02400c36d05851266210842b06fd125624a82cd0089059e17a816709311ffe10e839d1a151ff6036867a8ec70a2401e475980361c0a207c2e30f56103a2ebc9f7117e02543d943318662231c04987bc8663027404b8758862f03e407b808682eb05d40b682ba82cf10242a4816706620c5a2a1c06d0ec50f860fd81be861b0f841f482e085e30c3417882de89970b0c2658346878b0f142eb854305c51fee1d581a08ff309040e047d381e61f4a2d2c5790b49066e079819a870b00b41c242b780560ada14fc0ed053d05c607981708077009c01d462780ca189a0ccc3950331172e01785ca8b0311ac2c040cd87ba03322d0c20d0b410b462bd82d0834313941a8416582ca06822ebc4710bad1fbe12080c68fd303e4682454f87be153a29dc47505c11066143853a85270a4c20c40eb852603aa3abc2870ead1f9e23a81468fcb13940e0445f87e6117a3efc3ab06ca0d421f5c26d07d60c4a3edc375058118f60b9810a8a7714ec20583a68b8f02b41ac863d0b8d1f5e1ef85508fab134c3e347d3864a00d4280857305d51f462288444897315142a084db09711bd637a803510891f3607a80f701851f2e226854c8f8f113415647c3856a0a8c227818c8f73156c284478788ce0bd4170459f80d6164a0cdc2110335085e1838181042d066e00d819b0f0e02b2289c4df0386144c2cf47b183f603620bdc19f02f508c611881c08943060425047af88ea0b7a3d6c06f015d0ade15b81368f570b8419582e28f53119426a85530a891e9e255832f08b11e861838456883310641c5460d8382084c0e141a188d2068210ac281021e08540864543865613842a184e10c5218341a7479f86da0dbc58a479d81f603dc020478d81f603dc021478b965200bc5a84789819e039c16485cc8f0f0e641c8477b89b206fa3b8c62d03751dbe0b9810e8ed302fc1f380de870b0c143374381870a108c1c04171864a0f5428a40eb883203aa0b7c17102d60aea0b4c16902de0aea3b3c4511a3d1d8e1b783428ec30bd40b98044823f047c33043e587ca0c4a3afc145028e05840ae818705751d5e205853b07151d5623a82890502051a141c4750436043c085814504c20a0a396c28d07151c9e0d184d08c270eb430941a1828a050c085810f043609840d0471188de050a380c24701890a0e23a86870286068614181a1057510b61f680de8437043c10d810a85fb0e5c1c142fb85fa10b417d44b9882a12e205ac3ad01691bf618382da8cbb061432e416782ce011210ac21504c51b3e0a3826302851a4614585ab882603aa25fc30705b616ac029441788de06242278417097e1a2614280ea897f11bc0c48146882f105c20c84be8d0f11d40a24263834a098c15d468381ea03dc12080be83b303dc07c81d88cff00ac003467d81ea03dc05f467b86de33ba08ec0fb0e5a03d4367804f0e0219e4049811d010119e607d80f501f21fec355804b0ecd19b6272834c89630cbc25881a308b1124e21f8493091e195619a8458814b)) (q (ReplayFast.packedGroup 6 0xc5e23a881306ce0f2c12384b883b32534048823b03b10c361b685ce826f14d409b855902fa148a17ac3ad00de08ac30983450c6a178c340849f026d09fe2bc838d01e209fc04a839e85af2f14167cc7f05770b1463c42b584a2096c12b8982856303fc0f942ab92d60f544ac42298452101411580e70a3a1572117c0770159055603781b881cb039462e414f81a208bc0aa814f18bd0a8e1c685008307103420981a082bf057c0c1814085070c1c4b882da84c7136c2358562846f01bc0168305016900a60148942842b00a418642098052103a0ecc0291385063601485fc82ef00a448d4175805222820b7c029078905a6014817482cb00a40b4413580521d7a099c02902dd04be014816481f700a410a40f980521b3a07bc02904c503d60148282807b00a401e40db805208da06bc0290a5d02be014843c812300a415d408d81b2138c12281eb0c22151a040c02d060a19a203dc45119ed012e232876680870c1406b40418c4e15bc03d402993d6012c571804316aa00a407d80f7059e0204020404b80862d54014843b086200c416782f88087010c07a80f7017e089c046800f00962bca046c043004a2c0403680af06de2d2a021c02915c6010c3ce80818b620202025c0f701f20c5c04481c506a60b5c0ee8b3680872b8c01482f5031900a602188a3008600a407a80f7011900a6021802901220202014cb510f1a2b8c025812f00522cdc0218b01096a17a45ae82e701b6024c04a82a30d922d52097c4350085024607a80f70872277a025c04b0121036e07b80f90e8e03ec07c879500661a9a025c0fb01ea03dc025881d00661b2a025c0fb01ea03dc01c80370d5d010e02580430d062ca2025c04b0f1a2b8a025c13316a2010c214802716d604bc580804b01b613945b38b5500da0eb41b880ae80972c0409781330102010c21480270cfa012c048814f02aa2c6c5ae81d915e60194295818101962d82048c0fb01ea03dc45a8819006a1b1a025cb01004e03ec07c804b02ee06040248b61089e024409a82ab0d3d02460aa82ad16b9012e580802701f603dc07c804f009614ac10480910b5a1a7a099c0430cfa0ac421480270a5605f40c0813316c20c0415a8b4a8853003c0088af303b22c6a15acb01004e118433f85e30c3604d408a815516ce2d7426f87c685632c0403682cf16a90aae2f380910b2505de580802701ee03e409b852b056e17840488cf1065a05dc01b82b082ef03dc07c873b006a1e52099c027006204cc09782ab056a05240bb813503b2179c21485928b5b00e434d452b8b26333a158c0330e8d082658080fb01ea03e436580910d4d010e58080fb04122d440168b3700d603dc5a5830510960eac16d8625000e010c1588ae284132c041048b3700d614ec1d587af078e14aa282c50508c114ae5808b55060219ec5a544b58022003c58d8cf515e510de0c4871088530b3c2db43e180e61f821c1c0290b59008e29580228687242436a801d0ee90cc6236844d19ed04ce07d80f501ee04cc2df833112fa00cc42443318092013446f431183d6089c06e430f906e1cec03b8840859f0f1c42542b180122b3a151c06f0f5a164c1d585f3114e1f320c6cb5d088e2d5a0acc62d037104ce07d80f5026605640c680390d8e013c372418d81f603d407b86b3009e1aba0acc0f501ee00dc0258035103104ce0998035103d04ce07d80f70dde00e435e40db89be0562040c0db010211444f0843708520ac42c089ed13c6137c0fd89d519ee0f8428d8517020e12d44eb40db856a0a8c214843b061e063421b82cf0266036a0ffc4db1a31056626e84db13c9047618381810c11020604089e103b21e2c0ac85b7023a2b1c5838aed16062c24182800b0f3e19ba08ec9e1010207640ac85b7086e10a41c1843b062203dc0ff8331023a2b5c56c8ac5060a19e444380750685047619881d90f1617fc57d8305023917fe19880a70cf10cc61b78375172507fe56a8b7b15f22dc405383710cf1076e032833082b302044f0864703b6045c4b2413393de2d2a065c44f0559020615182b103fe27b43c58149086e10a421d82b506220e0c300817d031a1f0c23580cb02b202045838aff16120c14099879f0ed902063c5808116762b345a28b3d060a0dd4036811d823a004c33740818f1605240408adb16662e4c099836f023a179c009859e810303ec07a81f106ea02042ff4159886e10a41c182a3056207fc3c580fb01ea2ce45bd8b2b16de2c0c5b8806b03e20dc404081588c032d2c311830515ae18045c14623885210ec18884370706188c15182b103fe180459f8b0d0bfe2e6a311c2a3056207fc5668ac70bfe2b6a300c437085210ec1628311059e036a0acc1590266089c2f387cd0c461802295c52b099927be5ab82c5159d27b636489e48cfb089c33e49eb8756212e07a80f70181207e07a80f71096012440f49e789b20ab24f2c429055610c41518249079a1f32364c0f501ee1b224f1c42901ea03dc21883cd01811996332813293c32c6c2248b5693bf10a407a80f70862030405f824707990b0e18482c28b6310ec21885b105ed276e01086a881b703ec07a80da8d9310e4104c0f501ee0aac15182088b6f1b242db8aec8d9316dc0348b088b6f01b40328afc81b7036c2db86fb009e1b222dbc0fb01ea16da1f9c3f301bd075609581d50219) (q (ReplayFast.packedGroup 6 0xfd40e78957123e242c3bf895511f224b44ae838f01e20c7c0c882550b4a15e41598959080e0f4214bc3a5058d09de0d68273889e1162124c45109e208943be891d01e208341248945090a192c3938453031e0aa40d48909092e12a425588f712a6251c12a857904fa09cc69983ef06261004128c5290abd092622882250efa13bc4a4839301e213c41ea824909a211643d38487095212b447b894712a6242448e877d08020c742bc827d01a7064410680d284930a840c782af0352068c0d781ad0b820f0423d890911ee252c21183870752247436c877d041a0954079832503de254c0fac4a9085d07be2bc827d07fa0aca0e7c5f704f609dc48c41cd87aa0e3c293858d05d906fe07f8bb8829f00dc152413d872603c436b86db0dc61b6403b83d5064615e412540d384aa0aca068c0d113b61c7a068c01f00361f8201cc03909ce154c2c084528073139c2698038815301d405440558af20ff419184ea807313c427384ff09de273429784450542063c15481a9034606bc24084830212114c22f83e5092e129468187cb094e011c1a58579007201544be8987107a23e44d2827d01de095c10581ee80ab15e41e984ff01a20fe402a8249036206fc28880d3109221f435d887b10fe09f4079813c81a703bc12d814f01a61b6c4ab8033039d053e2bc89bf142628443828a0f04fa04f61c4832109d5034e12d80ef0af2082c07f81cd0bf634bc2bb8645019e09f403c89dc80ab015406940d187a6220450a895b151a1464394405581a20152069c9fd1276296443685190e2903462bc82750a6215843498d3319f615c40a7882d027a216202ac95510f6283c52b820b04ea094201cc04707a6042427f805501a2034c01c82d503ea1c5c4ff8a5b10de0ac449e41f585aa0fe42bc82750a6233f43498d3319f615c40a78297027a216a0a7c24f029d00e61fb8039006e1adc35a86b10a6203fc62b40d3856a034c13a827d1395034e2bc85610d2607d467d8873140229a438d807901a50ad63978889143e258c54a82b1806e0ac20facd3303ea04f4370804d122507d6386804d138104f607f895113922c62068c57909fe0344422899b131e24044d780ef04ea1004262895081a313fc0688511027a1ba44ca804d12f104f61fc82750a6233f434986950aea16141d882d5131223ec4c9820b036607d2068c3f90af2034413a853119fa1a4c2ba83b1075e0b544d68341135503464cc86e9130620e44cb8389064a0ad401a80790029015602383d3021213fc12481b1072e06fc2888055027a0d5c1fc80d11082210c41f834105aa2ffa068c57901de03444bb8989131a262c13e831d071213aa068c25701a2073c2e6897f1a6609f467e4357908a26cc4c78257039d04f61ab86f505aa04f21abc83f006a1bba02ac055007200dc35f86c10d861ad435886bd068203fc16a8c4e80ab15e41fb8be306ae14e44308a2514561c34077825b07120ff402a45398af20fe416a885b143a286c38380ef04b60e2402a435784aa03fc14b81cf12da0b544af4297906a0b5441741cf80f203442e685d11a6634840e78297041633f42b083fd12c10d2e091851106960d5a1fbc5c917d50d5e1e98357132228645188a29145e1c3c4328a2107120d041fb80f304b60b545c0805486af011c1e9835712ba221439589a91522146610580ff00f207ce01981f286af146421283570b8e2464105853886af1bdc42389bb137226d44d880f3064a01e41a082d517020d5a2e3c5c70b920b544468a9712d20ac603c820b05611726600815117c9171e553804d0e6d14e64c0885113d203fc03c81f289cf171c1e0842b09ce111424084d108a60aa423585388b8f0abc268848109ce11121e8c5c707a20f544b645c792b60f3c4ab458787fa15e413d850716ca13aa29cc31309ce0ab2241c3ef09060c4a214c53907c90c3e214830e884b31b42258c3a86ff1094219837e8a7b1354232853c89f701b448b43a78a36145c14383a6861f13ec2c3830e8b7f0e4c2e345b783ba1dea2d0c3ab1051021e06a80868a430c242904491859a018c19bc3370921003e0078bb100122f72007c00f00162eb222dcbcb0016304a204cc6b088e31b21bcc4331a710a6e01686fc807b138c01e4197832e095414d4207886610ac17c40a9840e025c05442a381e20a8a02ac32500a905fe03982570b4205fc067432b88120cac05742bf80da1332121c02b118d070618282be807b090c0e0803d0385045608a845b0cad084e26e834f069a0ecc1bc80ae807b084c3f386870eaa00f22d8c06f00d630b22d6c0c10d1203122b1c0e1018115761e587008a9f068410a83968a6f04541ba8617030a227a29ac06d0d1d14760e0860d0079063627180d9031a1fe2207c3fd081d09461fc857901de094428e452f835a27320fbc20503ed147629881ec89b70f7c12f80d085030a0407b44b9864e0e5400e820d00e60dca25ac5c9005e337a259c4d706be0d3224fc25f0fad10f607783df0cd6153a21dc38f049510e62d180ce8863325c1158c64885310a43c88075131510a603c80730f2d0f4e1e9842910fa0f3c440442987a20f5444843d387b20f741e98a8c881f141c2ae440d87fe02743c443c5850e14da1cfc45d00ee0f5c259868a845f083411742a580ee0a92055c09501550a96193820d05490e3626e837b06a1) (ReplayFast.packedGroup 6 0x17401b80470dd501761058a7f13a2267c12a80ff02ae0ae40934047845e17141cc8d33006e26844d1897b07fa15e413e81710332267201bc20b04aa03fc0a7401b83ea034c50287b5137a281c3818a0d130a09f41fe801b0af200dc03883f300620744501832507aa20aa01bc01b042210fc056819b0732093c0b889fb1406121422982f7085212ac17140218042034401b87590f6900de10580330f261a943a280ff00f20f640f940338416006c03b87250df61bac2bc827d04aa03fc2f5402180421a9438181310dd500860478021006e28143da88570422096c0198264806f03fc5d7803710ea01dc3a2403780f20f82010c08f0f2626144d1897b061e20ec2bc827d04ae066a00fc45105420abc1e0842303ea0e1c215829704ee08940d784f1035204242e0801d09de1104010801f0156017404781c9090a13242a98047175a00dc1878bb0806f00dc07f8033177e2ef45e0855b1109017622882af078210ac15481d101560074228822509e213bc14b82af0b8209dc0d48109035e0f042158423070e008400f8327054207d406981a30552063c09e80b702a2017410181bf0f321e5c3cd83d50af20ff420f4151864e00c401b80df0f321e5c3cd807107aa15e41fe824a816f082c00f8151006200dc06f8071015a0e6405b83d50b7d02de4da897f02ae012412688b7016e265a0a8c01f008a2eb209ec20b003e0c9c15783c1070e068c0d4818f044a04f40a8803100ba15f40e682a5134e27740cb8a90839b082c3fb87950f4a065e13e819682a30abc1e0842b0552073209ec579159603fc4d440ab803a114411284f109de0a5c15785c104ee06a408481af078210ac21183870042007c19382a103ea034c154818f088204f40a881d114221edc5098a19042215e41fe80ab006207362fa80de815701742d983150732149c05583cf118602e450a4151803e06bc0d48151175a011c24281c9889e114a0a8c03102a2121417f4151930e00cc42c413d803e06a40d7810901a60b9409e8047175a00dc01a8836827b007c19381a90552063c09e80df00e20d340a887bb1316084401b837282a30c9c1ea8bd3175a2b445e5824b006e0da44c6413d835e06a4172804480430a840fa81a9035e034c0d182a9031e10fc09e821100420724098870f0e121be4385857907fa09f40e7807100ea1ad41f98031028607443828323039a2ee40a88bc283a3121422983130956204c17b41cf8af202b40c885c50e0a34cc0cc41c98de21b9c37286f30dee01dc117857907fa09f42e28d3303221bb40ccc48508a60c4c24b825083230c8c1ea843a82af15e413e83908263084412a80ff029e1bfc49380730d7e050c5db81310e320f1405b87350d9a09fc398414f80ee0744117413d835e068c0d482a9031e0a8435586a30d521a7c350820b04aa04f424b84a909921ab418983fd04fa14a40e4413d88a610bc24286ad0d4e15e41fe827d06460f5415940d381e603c4351869f0d4a03fc5918ac9058a2c7a00ec29704ee114427784f1044a092406982af035e17041e0842b0846007407980f10d3900760d781a303520aa40c782a1056a064400e82e50646053c0ab8477099210bc09e8199125223d42bc83fd006e07320ccc199039d04f634e813d07fa1b8a0ccc0370331073e1ea832312061dcc2bc83fd00ee10ea0ccc3d506460a94176878f0ae615e41fe8500829f23fc3c28925029e1b7a00ec18f055206a40d181af03220ad400e878512b2249436f8485054a00c417f401d835e068c0d482a9031e0a8415a8157090a132448f890b0efe23e436d842f041a01dc12a8327003a25740cc81ef04fe20b41e880b91155055e08484530626125c25484ab02ae2414490804d0dad055e29481cf054e0ad40ab890311e61b4c13e801d0abe22ec11741cf8f021dd4026869c82af095415a820d00ee073c4b486e3057a00741528bd702ae2eea0e7c2a70a52072413e8343121a0af40458bb2839315e40f64191856a1e0c487892311fa25ac10682550322255c24284530626125c25484ab0a5225bc15385790c7d064636e801d064e248c10688fd05ca00dc1b984b900e220c402283f281a7114411284ef04ee0a5c12482b509e2110426884590f4e12142438497095212b408481cf0856108c1cd820101a6255c4b78783121e248c4af88fd12d60c8c2bc827d07fa064410682bd04aa083c2d281ef0d3218c449883d10abe0c2c10c852905a6126c1e640d3844a13bc10082b509e2034c48f890b0efe255447c895d12b2083403b8191063e09542bc827d03de16941c883d9125a0e6441682190b3a09bc455828b0121034e19183d503920ac44b988ff122224944b0857904fa100406942b187aa0c8c15582bd11f625a4486892104aa064410681ee8557323c2248c3e854f0fec1fe896883930f5419187770f021dcc3c787750f0a10040c882550af209f415e8515056630fc2c481c906b1080607887810f0a0af45a441cf88ee089427782b509e20f0433982a70402155405782b106460aac0e780ed01e210743a987790f1e104c2c38784855715e420d896f12521e3c03b85bf169a0b145ac41cf86460fd415a81cf07aa10ec0e680710062037c2c1807700f21ce20e7c3f5039e25bc487892311fa09540c882ab05650ad61c783950f050aae1ea83d11262101c2d282aa8563))))) (q (q (q (ReplayFast.packedGroup 6 0x13542a984f708ca01dc459805d04ce13542a984f7043e05ac12281e900e2069c0d2819f0a4a119427f848d08ee14a429e807907720f0c05d80af0656035c18d80490a1e1112024c0b30712013c02480b7011e09ec2078693027202e445e88e3009a1b42024c38901da0ffc04e80ab138e0124389404f871201d404780ed07fe02ac523804f138d023e047881a80eb01d405b827b081e0ff41c486930d2a04e42c583770172237415e88e281730f5c2a540b791e20b444134075871203b41ff82790156039c03a82c907b2103414c84ce816702cc1ff80b7013a09e407385d90b36161434b840f03ee25ba05bc86705a22922059c82105a223a2055c57b07ae02aa056c29706660ce2055c5010272152a054c16905f1025e2b383c0810711942a984d50352036c048853f0ad2159c22c8433078101e6232855309aa14fc05e853c80eb222c412804f109d017623284d500ba1112030c8d308b10176232855309aa13dc03085450a7e142c02e406189aa154c27b8465091e17a419a80610752089428580750a790186041823f1166098426a855309ee1194247821f0122132403080790a79020e12285e9116613542a984f708ca123c130821f03d2020c26480da811f232c46488cf07f60c7c2bd843c81070cd44db845880f3142c1e08423115d01de285844480eb0f8c1e180ae80e70f641eb889880c302ec044405d88ca154c24787570952124a02ac2410e7a14740a24047879219c42ea824501b213d43288541051a11ac28983a28083090c0c089670bc100e626e8350806f08740414035847a0242019c00b014e0194020403180562292010c4dd0f8d00761b68cee8037091c1b380c7051e16aa00ac223002a06b42f64015835a11642688223003600541c387d50781006e11187d508f500560d684d1091211dc22c82230036008402e84fd1166134c26b83c10b8210ac2118225008e00740478033002a289c50887bb140a288c42e857b04be154407883230d1a194c1fe83fb145212bc50d4015835a1344244845908c611dc0548015101620243f0874b100e1fc43ec85790a5a0ff4191843c802b06b426884890066116424b8477006e093401c8a8f14fa2acc4498aaf064615e41fe8073002a00c401a80610e6500e612685510d0a34cc01c8ab1111e14b40398c1c807300e444a82750a5a0ff42af403980e60b4201bc03310e229b452c8a6714d6293c12b857907fa154419181390545007602e84fd044604b407e80f704e20a1414384d3078210ac2e084970072034c00e8047006602ac01b880b0fc2201c02a87f080bb088c27483a10f8e0f0200eca27142223145028a2907b61014191801c8073088c14080f7050e13fc1e085c108560e840238033025a03f401c805d006e288c514850713e9017640588070a0e1f2201cc867111e141c44a4037841a095c0398076804306b4268848908b2118c23b822300360d4c27e88b309a6135c11283c10b8210ac2118037008e023c019803901ee0a1c1428281025a03f402e80750042095c03c820d00ef348c0674075816601dc03a8c0280ef1ef43e085070f65017606880ad0a0e0172023c26b008d00e603b803906a600cc03c825706b210e4320402180f203bc04b802110222bd41258369182500e60778353006600e43db87bf0f6a1ef42bd849f06461a2c34686530b120da41aa403986a6023c03a803905a228cc149872d0166300a01cc07501de15e401c8a17141628b41fe819080ef0d4c01981ad01a202dc39680ad0af20ff403b885910c6215c39f88550646094c48a82a280ef15e405c80f100ee030c441819110f1030e03b820d08ba09643458d21025a03f40e940b98af20d4c01987470e8a1d3c3a1832308ba14b45b4866a816f034402e8507015a02a6257829305be0f34061405d8e8221ac1cf8852806f088c0d684d1006e09c402e4037822e00da02ec133025900de111801b035a13441a984fd09a60f04211842b0b82089426b84411166122422c8463006e0e2c2578293050e0a7416f83cd0186011e04580df0ede04b201bc423085606b4268848906a61164231849708ee01741e682d305be12c405c808f059a306c01980b701de00dc0548075008d02a607783d5064a00d4175862f0b46136c06680790151011e07783d50d5a011c35540b7816e03cc078869a817309ac05d80b9052a0242069c0ed01e21d92055c87d111e225402a887480bb118c09681330316148c1708378808f15e41fe805d0fa60c8c05580970e4500de023803681570c8c05540b7815a02dc068c85f11320e7c3a640b787fa017467e8693027202dc01b845d10b102de19183250d7102b63a88865073e2272054c863141602a451640ab941a1c0c192805c81530c8c174805d0c5e1f044fc80e90151025e03c82d080bb0ff400e404784be00e43fb87f30f8a1e9435387b70326169201cc07505a100de50b87f51526220c520809702fd00ce019803707ae0f644414037806621f41ef8a8e80670f541ed83dd112500863fa83230fd5007e0d4848709a100762bc84ea803700e4139801d052e09dc22884ef09e20894220843f0542063c15482af0352068c0d785c1078204242158423070e034c0fa801f0042006c10580330f461e4c3f087e30d4a1fb413e825507fa15e410781d10fba0c941ea841e806700dc01980d0806f) (ReplayFast.packedGroup 6 0x313415c822b03950aee6108c3d189a14dc62542b9984201ac61e42a786ea1c7210ac39705fa06820edc21506a10106184804081ff0a746208c21054e2ee401583c7072e06841a9836503b603ec60282270b7603fa15ac0e518960ace23387d0854f30f4035816f189a08ac153800103020c240e5c0fb056e02740e542a7987a01ac15342b18606308427d8543189a0d4c02480e4855f0c2433742ad88ce153214ecc491876310c5dc8c21061200ac14e4299804e0c240c082988553177c62142a7987a09cc62642a585461c7462542a398860db4625429f875a03a214ec5350612060400988031a0e014214dc30903021c7214cc0090a090a4601382910012165214bc009051d0a4e1158291804e205a0c7c36f01f505ee184880081a311b4178818f02f60342147c2c50b790a3623f8532846708cc0a0428988ca311a142ccad088e32ca141c283195904b60968bf28507112462441f583ea30ba140c275189909fe6588447196d013e32c83c9009d09f6075827b9936111c64e427991b2276418c4277878e153a13ac449196109ce115817e84e307c451b426f80162f32136cc1900162f42073c0e7184109ae5ea800b1839099e5da800b180509965e1800b18110986626800d17a9097e5e1800917d109765f080091769096e5e2800917d9096665a8447195d095e5ea800917f509565e9800917f105e60758200821b04340bc810e849f13941de824e81cb176c0e880e4809b013463f40bd830202f208ecc0b00ca3092026c449187900ee1c182e70976013401d40b9823a06041b287fb01710936210824c84a711944954251889632da02ac76b00aa0a2439e424f84821fe43b580850be202fa08ec307023a0c44020424d876e09341cb411d8f72197408e424d87da16b2125c353009109261f48362847f0db41b78c34847b112c659422f8756158a09fc1d10f5204fc024422581c2109a00dc01b0cb1088e3b480c6843f0c14401421d88ca17a449582e5098216d2027c7a9009e14f210cc4c1094103be2c780ef0965084e1d5829a84231854107c5e3015508362248cbe841711246614209801224fa102c8a30aba00fc21a40a586de0292101c3cb102611c410140ed8796228c1238367086a03b418b82910a81080e2718245040610542a3420381b209142f880c682ff00ac0bf42018c0e311a0fbc6390c320db426541f5888e30c20f9cc81088e31fa0f7c449185d05b6006816c8263112409841ed889632d20f4c449182907962248cae83bb112463541d3889631da0e8c449089632aa0e7c64d192107362258c908393112465241bf8892323a0dec3ab044e03a202ec58f00ba12ca0d7c66d00ba0e5a0d6c36d070901761b2805c83530eb422b403986ca0eac01c41a783e217e20d2c4df074e070a0d1c8b90c2d067e0f8806b0fb5066e66583030d8905ee1ad817a83330ed43b14197858a2fba0cac4491935064e205851e832308ac07d418f89ba0d3c10a803881d7113c075417f830214aa047c53d082a023a058c39d016105ee26e821307760d3a0bbc5970cad03ae26b82ac80ef03ac03b417586de20a20b8c3c7041105b62248bcc82d3111c5e74157829e002c0a8cbcf088e2f320a7cc15088e305a068c3bb01a105163218ca6802305140088009177105165f1800d175904ae094812b012104f6094812b02ee0794048413983ba175a098c44b198d04b62238bf4824f0db42d44109805a164a05ac06d016903fe1cb80dd0fca03140de842c81f70c243b6824281ef0c1400240f380de03c61b6893281df0d942d040ed84da122c0bd40e9860e06041be40e7801a2ed206bc25d19d6169a03ec6270ade01f2069c02f0ccd03461d980ae819f00bc17a40cd86c224e2061c02b0c9d006e1e4801a817b00b425f40b9805a0a0a05bc2bb1789023e232808e816701b416040ad80da18ca03ec06500f902ae01586048153079c07d408f89aa22ba041c94d02e901e6017845680ef147c28b849906fe104c1cd80ae80eb0cec19b4073805e1992038cccd0b5101761d58cd4809322cc02e804909aa154c27b821f04ce020a027c411115901262a98465091a22cc26a84f7043e01241e0822500e2013c4098072809f09142a98465091a017445984d509ee012410f804f078210cc21585450796036414680a880e3013c2a980491166135427b8225043e0f04232848d00e2151416e8073088a12dc31580d880e722cc02e826709aa154c27b821f040e05cc01f808903d101c602784d50aa613dc459821f00920f042118287085e12dc156404f89aa154c27b88b3043e01241e08465091a14f42a9846509aa14fc459805d09ee087c1e580db02da081a024c55308ca1234459805d04ce135427b821f0a4a013c02480910ace08fc29f404f85de0bcc05783bf0aca14f2024c4d50aa613dc232804900ee14fa024c4d508ca1114027804900ba06940cf816b02da13542a984f70a4a13fc232848d1166099c10f84770a52142c287850d0a7a02b41dc80bb0656091417c81e9063601c403a8aaf150a2afc039838f053d01d607682d1106621dc4438869111e225c426889b040a0e3c2018279093a0652027c04900ba05b426a855309ee1494232848d08ee14a42dc850b0a1a14f405683b9017a02ec19582f911d6238441188ef11ae23b4473831b0afe10041c7843c8093)) (q (ReplayFast.packedGroup 6 0x60c063822701f608f201bc011000600dc050836501260262050c1fb01ba068420c89748133004400181fb09ca1dac0468c67005a31bc0088451008e33541d580a681270044001803700f705bc22883c7014d00de0468011000600dc03d8c7109ca09043b587f90c1a07e4126809306ca19b40d083bd049e17c405f8269101a057c04840938142328203dc0370006004413b847508ce074a01bc08d000600441ba80ad05a601fc05a80a106ea20a41d5821503060e5c13c84e518e602640828c6f060a0dd42ad807b0172288404980371009026607f8c6f06ea01ec04c80b8814313943b580a1105102b622580ad032902e6184855b11c902b6008800309ca03e2046c011011a113c05640a18756068434887ee811b324c04680030022028405c80d718ca325422881fb01ba06f405340d789ca1dac0fd8c948173028404680030022035c6498c650172325a06bc4e50eba19dc0e640b5808e0042053c397125e07ec27981a4814300440238002811b0044001820d04ee119c0e6401d86e201b415f80d70a05000e0e480a7037e0044001808d0f620074008894f02120654182853503dd023600180a7037e023409f801d835e0074073408d802207ec26f87b10ed6070c0848227011a0c1429a8c33186e0a7c611408d993e08746154003837e029c050800d000606545e980f705010076182800106de02d413040038142003400181bf014e0044072846b047e06bc1828bd3024e007430b83ab030a0232052c30500060292072c0a1014e06fc0728123186a30cc6158c23042e04c2091c011037e029c050800301b209140f581af060a02960ba8225014902860df80a70142048c61a8c3701ee30aa0b6c3050169048e0368122814300440c6823f014230ac2ed88291862091446640a180da02841c28ca08143042415f8ccd00da0284093844b04963272076c385055e327a053c1c9014e03b20b3cbd105362f52076c011009a03b2078c19717e50136227804c81db06fc078801101da07740f2828102ce0a0a076c47501d9059e1b6829a827f1ec400840f184060042072c18d002102b64f381cc811f0624237873c809b279c0e84011809a0044155808f003705e400d403f86ea170c32b4011811e04fc1558c4d0552310c0088c41046e0dbc61040118556023c09f803f189a006c2368011187608ac61080ad0569004600d80110a92039201fcc4d0352310401f8c44815b05dc078403f803611b46108bb906de0b14499828f015a19fc01283ab187600fc5f1413f8556023c00d844f0b720392098c1270c2a040c212820f047901a663e80691815048e0ca81c9035a0792084c02b020300b4633408f82da023c026404f81d6013a047c2ab011e040426b844901fe019c0778c1481ff0c1401680fe8203023c26b82ab020206540b78171078e08a4222835108ce0d9412881910479040604784d70896065407cc17117ce11142338c6c81e70b1464d408f855603e404781c9060a01bc03c83ad04ea01bc33f861b024e0c1403c83ab096a0b940bf802b01e60404113823d04c607b2079c7a90bd2089c468408f843203e401582ab01e6023c080822b1951023e098820b009713541e588130452012c04740f38cfe18ec0158101044e08ac09f82511946119c07940f9889203e40378ca481f307740e482ab01f200b4182810908ae19841d583ad04ea0d9c0c484d508e60d9c12387a90a8e05f4407823c81f30aac0b3819508de1f4411f8189028e08ec113844f089224cc2cb8007037206ec01281c5038e07ac0f4812301f208840438bf282cf0aac0ca844908ea1f440e8816703ca0a0c5f9836d004a0aba0d4c02d060a06a2114c44f08da111210ec3090a69076e1b7828e82ff01bc01584cd19e219fc331861b061206040bf817b0a6a128c114805281e732a43e880f3197903061e380c0807f105c01f84368203164c32f85f30201030626b81db128100fe29d803f0181086603781c880470094011421788ca0c1c0c0802b043a052405582170bc20b942ee8219120d013e025804e8047015c011421388e20f2c45183f101890816033806f183d0806035806f187107de22788be83970c0c1c141af801a2f220d1c22b0521029e22882ad03a1027e03280a7013d066e0348c0c822b0f9c1e64055987e006e00d807d007a139402a84690401006e624803d00fa006c03e811501ca11a43e8411586120aea01cc66f0072115a042c303010a0aba07fc385010b1f7c22b407b8346332a01ecc49010a01f46218c3d007a310461084fb031a313201ec085187a01f423a803d189a0c2403d8937054903b626c8054810b021462180ed05623102076c07d08ea1f42074c42b08460f32042c07d1842021407480ff1896310418180ec81ff316462781f106ea0c0c31b81150c2a185c113861f030a14242ac84d504262712076c115044e01ac3fe8225102903a603580ed06de03a40f88c4d068e3102076cc5b18b2313c181853681d3318427d8c54810b01f4042807d08ea30840358c430546312c626889f03ee19d2042c20501d901f66248c3b053a03fc03e818109c20f24314836501f616a40cd82270c2a15642a3847d051101f607f829d0396060401781af06a60c0c6108c4d054e312c49781fb1772071406e807d044e301407482b7010a08ba0e5c0ff005e0c0c0c08c21187a) (ReplayFast.packedGroup 6 0x17400e8039009a019c03a876f038a042406240678006007402f805d007201340338071038a043c0a484090186135c114828480e30314015840880cf00b401c804d00ba0dd402f838504f5013626b802d000600cc01c805f003a31c40498259007f01d46504039805a000c019805d00be00e403a876f038a00fc05c8087183500fe1ba81f100ce067c0db80190bde01c45e44039806605440058087029d00d66558bcd03462fca019c003006601940074033805a000c019803f00be0074039803509ba11440ff802100ee0224026803918cd00d601f803300e6004407584d7005a01742cf85f300be007403b8083010a00d41388c6e8107319c1388ca080ef328c0428cba8067017401f859f0bce00cc00e807700f2020c2238c6b052605bc6584083807e01dc0418079993a0074636805f000605bc0448cb680ef00fc019805d005a017c230861f00ee01e40e5828480f313346668cb3010a18dc26e8cb480ef0b4c024406d803a102201fc01d004900ce019801d17d100ce0198bf3088e00445fa40338056017c001808917f500b601f8bef005a000c03a81ce805b0074632803f17de000c0168bc700ba322c02f808700c2303c0448077192e07dc019402d805600740168c748067017c115803307560f2403c8307198100fe01f8011039d00fe00e803f18c901ae0728bc6807f02fc61f802700be00fc045406786ea01b202ec05d1856019c0b78c3680cf019c12e808704cd019e033805f04e630cc26b822880bb019c0178c2900be0b4c0248c33003a030402e826680cf0074611405f80d6019c02f8c02812719fc05a40498092024601480028093000c03280eb02ae0122046c26f182901560538c16809309f4024809100aa00bc2668ccd011a31fc05b80dc811b09f4024800300aa03ac0fb802f0119024607581ce81170074218807680c3024c607405580be0154035811c80ab300c0338c24809300740758408806b32540428cb88047323c0428cac803f07e40e1401d800625340f0801f003a22a4001401f8006078401a812f129a0124030843f088611bc04f816102c604ec048801f03fa274c08383eb0a4a008c045809700aa02ba00fc003129a078404f81610122018409d8163088600d4097801f009202a44e9828b044502a608383eb09360f04215842301d2037c2d6409f8006042c0898140812f0e341bd81928117135c3b1819906ba24d2041c4471935007e001809f00be01240978cf503c21eac0418035030e08ec00f843f08860fac06683c1022e008a02fc0650005015617d805f05960152024c00300920784001406d80d6039a025c06d03b5007e025801e80f708140454061826a000a027c1390b6e02a40014035929a11cc01a404b82c208ca024c0f502c20762008c04b0006018402780ed002205ac06a804880c305cc31e85e9043604a406d863d025205cc23280e08093077c06b846509aa01242a981e706c213e404b853e8023000c23284d50aa60124027816b02e601ec00881e10266036c05e853f0772159c2b480c700c103b602485e919ea01ea070c4d50aa6011c129853f0ad2195206ac1df01b50326099812b0215031e2198362818b01ac0d34087800603540f387ab010e0884687409f83ce000a047cc8d02aa31e2019c227018a031c06480e1006606cc04f400d860e06040064069811e01a206bc1df0266035c08540e783e216ba072c02700120222071c181061203ec12182b70bca02740da40dd838231ea06cc06f0411011e0f0813d008d00d609a82350069035e095813303c503066158c2f18462ed4181802f127d02fe07e8002814300bc05040bd8a7a0a1c3d440bb99061f5464240b980162f4a05ac3050c3618942d487df118102b60148c78814b02945e440a780162f3a052c00b182101d63b0863d02e6119c03a81aa8143009c5fe409b83ae08c204cc0f11759024e0058bc6811f01bc324408d811209fa045c19b19110226115807780ee056203dc207049101de2e9865e80e7119c060406586be079c3d584d7019a1fa4045405588aa01fc19e4053860a0c1c649402380ee0a5406380bf0ada045200fc1470046050a00ac46309a611342b58523097a0cbc00f801509f10136633830318dd0096015802517d1011e0b2810a807f00245e3403d80de0d1201bc3ad05b100c6115803e8047057400ec23b0121006e004802280231194483400d801a2302001c003187e000c008801b188500460018011003a0cfc018803d187d00c63d8894f187e30841b78c4d187600ac198816d188100760018c4b0062000c00880370556023c023846b048a138c06c81eb0212308462080a50039011e62680f7188100de018846d089e2354008403180060152006c61d19e20cb2001c011009a07bc0468011000600dc0158031125e11440fd80a10ffe03741b2822701f6011c03d80a7069202ec0448bd1193e0034182866f00ca3062018c093006e0234008800300620d941ba81a1075632e41ba83090302328405e80730136040c3d04031806e024c0018011008e02340188cb900a600340b340538056327c076806501de3062018c02b03620c240c082c30eb603ec30a836b0bc6196c0298051015600c425180e3029a0264116829b0a623354650409986520674301815b0892131a049c037011a00440018277078e119c0d0821506ca))) (q (q (ReplayFast.packedGroup 5 0x44425a862105ae09ac6708058804700840438011005e0114248802308c6185430d80530c3e0b6c33f83ad04d5008e00080450356125424884ed09e210fc00b837f022e16a428d823e804300740008c690042077461d825f04ca236c2044021802e31ac0108bc30096308a010c409004a00840804017800601245f780ad0046322c01d81b1039e004463c806f039e00e401180490142007400b8431192e0eb401b805b0c26033c31a83011926178c340844f026d00de00e8c7908622f1c004803900460124050852b192e31e45e3800900721dc400e8c7908622f1c004803900460124050865f003a31e42188bc7001200e401180490142140c64b8b4919c20464146804c802f31e403781cf08ee00e400e8b49169a10c464b83ad006e172c31086250296054c6708ceb0232166451b804d007a14cc00b80d28093008c64580870052012401c802f039e18f43b7811b038a01842dc85930be60136000801d18f210c404740498002021c03d4039803a3192011c01d18ca00a4011803918f1008e0148022807700046464039839e01d40088bef00d6325a01ac035196100b60008ca500de00746358bf3004e118430f855702b2089c1158cb1005a004464d803b195500ce2358748805b00441094023800208043058c88803f043468740018002135c11480488003000400f81ce800300cc01180910002007c6408c7f016e00b2019c01f050900b60c085208047007c036402180ea000a00fc003004213940118239003d008e01084e5013607540644021800231e4000802101d6320a010c07318f6008c05f801d092e01f40108c7f178a096c181802f127e019408e40238606008405f801d092e01f431e807f059631fc0c080b70226273a010c01d18c5000600080330046021c0464001800200e401980d1009100060118001004200e426e802d000600cc02e801d008e0a840fe845500ca0994136805501620c240c084c3023e1d6c04a809d0f9d008e026802b0006017c028802302de0224658402380a20134015803909ba017c64d804900450146026802b004200e426e802d00be024c2238078809b01b4010c039005a000c01084dd08a23464019807500be007402680510102327c651827318cd0146019801d00a2021c132405180ba00b40018033003a017c01c845109ba3464010876f038a019c009800100ea01c46518cbb060a02d40c0812100a101c6016800300661dbc0e28039004201d426e805d00be08ac0dc80e30b2e02d464f404d805a000c019876f038a00e401084dd08a2346402e805f003a019c1628cb118d60134656406797aa2f0c5e8804d8456038a01cc0030066) (ReplayFast.packedGroup 4 0x5464f82b3197100560008021005201a4015801706120a6400a8451055a03cc0528668802b00fc5fc4011802e006c0088021000205cc007802b005201a401640118042006c0b9802b002e008c06b818b009e1eac0f38015002200c4006806f0c1d00c6010801704b6002412b825504ba0264018401b821e079c00d402d8022003200dc029000200840858125021e07140158017004601a401d800f0b26179c00d82c5005a0b3a00dc021000201a4015801b007100ee010802b002e008c03a8c9b014a012c6154039801e02cc5f04037804208440bd4025800600940148bc4804b000c0028bc90046005c012801117a90096010806f08ce08ac0128bd101962ed41b789330b2e195c2698bd2804b008402087d117a5008e0008c990052000403a8bf118fa2f2c2d88001004231f40138009011200446544005800a000a006c021000200340448c7d178a30940258c7e801b00046548bd51962012c61b4005805200040108023002e0c14008802f004a00dc63e8bc517da0eb40028057001a02ea01bc0010b6200840008017005e022401b8bcb00122fc201bc3ad02ea0972012c0011952321c5ea8cb101b22fea011c001004200a404380690c7a04a43b781c502e60044017802505ca008c63e8ca908b60222012c001004201a400b83050086)) (q (ReplayFast.packedGroup 3 0xd414b812c801307cc13d8009002232ac0008021195e329400b823f006e11e43ad40118012003c0088017000200840a2844702fe021c02a4011802e04b40b480210002009c14b8447194e0db465a400f800216c2004c001004211444588017028a00242238cb7045600840c78c3080130084658822b031e30ba002c003000a005c011800906de08fc1598c2a801300840018005004a003c008802b002e008c00a8c9f195a01d41628bf7001202cc61940158042000c00b82c30c2a178c055814919e9003e0108001002200ac00b8023005201a400a836d00360c3415783ab001e1e1c052401b995a09b414740158022) (q (ReplayFast.packedGroup 2 0x140058001004200a40348009005e001c00b861b043e07d2006c0010006001401480690012005c5e78bb506de0e14223808c801300a40f9800904f6003c1428151004200040a280170f9609641b6802b089e0b2c019846d00220bc402381f5001a0e0449982a103e2004c2c880630146006439040118042) (ReplayFast.packedGroup 0 0xc0028001003a077c0f38087003d00060008005028a00140a7800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17779 : (runProg 6 (evenMask 217) (s17779,get4 s17779 0) p17779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h7 h34 h50 h66 h67 h71 h77 h83 h98 h116 h122
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u83 (R u67 (R u65 Z117 65) 67) 83)
  have u75 := (R u83 (R u67 (R u65 Z128 65) 67) 83)
  have u99 := (R u83 (R u67 (R u65 Z130 65) 67) 83)
  have u13 := (R u77 Z618 77)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s17779 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5033,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1413,Z5603,Z1413,Z1413⟩,⟨(R u48 Z2409 48),Z7011,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3591⟩,⟨⟨Z498,Z5160,Z498,Z498⟩,⟨(R u96 Z1599 96),Z5775,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2762,(R (R Z7692 u34 34) u98 98),Z2762,Z2762⟩,Z3869⟩,⟨⟨(R u50 Z901 50),Z5322,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1977,(R (R (R Z6254 u34 34) u75 75) u98 98),Z1977,Z1977⟩,Z3005,Z4820⟩,⟨⟨(R u7 Z1164 7),Z5430,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6603,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,(R u112 (R u96 Z3300 96) 112),Z4944⟩⟩,⟨⟨⟨Z161,Z5066,Z161,Z161⟩,⟨(R u96 Z1456 96),Z5631,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨(R Z534 u3 3),Z5194,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u96 Z1645 96),Z5827,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7746 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4737⟩,⟨⟨(R u83 (R u67 Z981 67) 83),Z5344,(R u83 (R u67 Z981 67) 83),(R u83 (R u67 Z981 67) 83)⟩,⟨(R u48 Z2039 48),(R Z6368 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3075 u58 58),Z4862⟩,⟨⟨(R u96 Z1232 96),Z5467,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2280 112),Z6676,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337,Z4968⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5095,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u77 Z1509 77),Z5678,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u113 Z2512 113),(R (R Z7523 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5237,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2840,(R Z7793 u99 99),Z2840,Z2840⟩,Z4762⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5367,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2084,(R Z6512 u116 116),Z2084,Z2084⟩,Z3154,Z4909⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5516,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u77 Z2336 77),(R Z6805 u68 68),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3427,Z4990⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5122,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1546 96),Z5728,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2648,Z7566,Z2648,Z2648⟩,Z3824⟩,⟨⟨Z724,Z5286,Z724,Z724⟩,⟨(R (R Z1922 u69 69) u97 97),Z6045,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2936 113),Z4794⟩,⟨⟨Z1126,Z5391,Z1126,Z1126⟩,⟨(R u122 Z2178 122),(R (R Z6554 u34 34) u98 98),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3236,Z4928⟩,⟨⟨(R u122 Z1348 122),Z5561,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2375 112),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3519,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5040,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1420 32),Z5612,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2429 112),(R (R Z7228 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5167,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),Z5787,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2776,(R Z7698 u99 99),Z2776,Z2776⟩,Z3875⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5330,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u7 Z1996 7),(R Z6266 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3025 u51 51) u57 57),Z4831⟩,⟨⟨(R u83 Z1187 83),Z5435,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u48 Z2243 48),Z6624,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3319,Z4948⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5075,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1477,Z5637,Z1477,Z1477⟩,⟨(R u112 Z2476 112),(R (R (R (R Z7353 u34 34) u75 75) u98 98) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3672⟩,⟨⟨Z588,Z5198,Z588,Z588⟩,⟨(R u96 Z1649 96),Z5832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2818,(R (R Z7753 u34 34) u98 98),Z2818,Z2818⟩,Z4744⟩,⟨⟨(R u83 Z1016 83),Z5351,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u48 Z2050 48),(R (R Z6454 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3105,Z4871⟩,⟨⟨(R u96 Z1242 96),Z5480,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2287 112),Z6700,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375,Z4972⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5106,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1514,Z5691,Z1514,Z1514⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z7527 u34 34) u98 98),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3756⟩,⟨⟨Z671,Z5248,Z671,Z671⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R Z5973 u68 68),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,Z2870,Z4774⟩,⟨⟨Z1095,Z5375,Z1095,Z1095⟩,⟨Z2110,(R (R (R Z6533 u34 34) u98 98) u99 99),Z2110,Z2110⟩,Z3168,Z4913⟩,⟨⟨Z1321,Z5534,Z1321,Z1321⟩,⟨(R u77 Z2340 77),(R (R (R Z6840 u34 34) u68 68) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3434,Z4995⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1557 96),Z5733,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2714 113),(R (R Z7645 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨(R u77 Z766 77),Z5296,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R Z1945 u34 34),Z6088,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u122 Z2975 122),Z4802⟩,⟨⟨Z1133,Z5396,Z1133,Z1133⟩,⟨Z2201,(R (R Z6565 u34 34) u98 98),Z2201,Z2201⟩,Z3252,Z4932⟩,⟨⟨Z1354,Z5571,Z1354,Z1354⟩,⟨(R u112 Z2385 112),(R (R Z6972 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3525,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5045,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1430 32),Z5618,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2433 112),(R (R Z7249 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨Z513,Z5173,Z513,Z513⟩,⟨(R u96 Z1607 96),Z5801,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2783 u114 114),(R (R (R Z7736 u34 34) u98 98) u99 99),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3881⟩,⟨⟨(R u83 Z967 83),Z5334,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z6276 u75 75),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3035,Z4843⟩,⟨⟨(R u32 Z1203 32),Z5442,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2254 48),Z6640,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3323,Z4953⟩⟩,⟨⟨⟨Z247,Z5081,Z247,Z247⟩,⟨(R u77 Z1498 77),Z5646,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2480 112),(R (R (R Z7357 u34 34) u75 75) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3688⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5205,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1653 96),Z5842,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2823,(R (R (R Z7758 u34 34) u98 98) u116 116),Z2823,Z2823⟩,Z4752⟩,⟨⟨Z1044,Z5356,Z1044,Z1044⟩,⟨(R u112 Z2065 112),(R Z6472 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3121,Z4883⟩,⟨⟨Z1254,Z5487,Z1254,Z1254⟩,⟨(R Z2319 u13 13),(R (R (R Z6754 u34 34) u68 68) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3390,Z4978⟩⟩,⟨⟨⟨(R u7 (R Z323 u3 3) 7),Z5114,(R u7 (R Z323 u3 3) 7),(R u7 (R Z323 u3 3) 7)⟩,⟨(R u32 Z1522 32),Z5711,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7540 u116 116),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3761⟩,⟨⟨(R Z695 u13 13),Z5258,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z5991 u34 34) u68 68) u98 98),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,(R Z2892 u116 116),Z4782⟩,⟨⟨Z1102,Z5380,Z1102,Z1102⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6538 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3184 u58 58),Z4920⟩,⟨⟨(R Z1332 u58 58),Z5544,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u48 Z2350 48),(R (R (R Z6844 u34 34) u68 68) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3454,Z4999⟩⟩,⟨⟨⟨Z459,Z5141,Z459,Z459⟩,⟨Z1572,Z5741,Z1572,Z1572⟩,⟨(R u113 Z2724 113),(R (R Z7650 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3854⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,(R u122 Z2985 122),Z4806⟩,⟨⟨Z1139,Z5404,Z1139,Z1139⟩,⟨Z2205,(R Z6574 u99 99),Z2205,Z2205⟩,Z3260,Z4936⟩,⟨⟨Z1376,Z5585,Z1376,Z1376⟩,⟨(R u112 Z2389 112),(R (R Z6994 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3559,Z5022⟩⟩⟩,⟨⟨⟨⟨Z156,Z5058,Z156,Z156⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2437 112),(R (R Z7253 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨Z524,Z5181,Z524,Z524⟩,⟨(R u32 Z1635 32),Z5823,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2795,(R (R Z7741 u34 34) u98 98),Z2795,Z2795⟩,Z3886⟩,⟨⟨(R u83 Z971 83),Z5339,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R (R Z2029 u71 71) u99 99),Z6353,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,Z3048,Z4852⟩,⟨⟨(R u32 Z1215 32),Z5458,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2273 112),(R Z6660 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3328,Z4960⟩⟩,⟨⟨⟨Z267,Z5091,Z267,Z267⟩,⟨(R u77 Z1504 77),Z5666,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2484 112),(R (R Z7363 u75 75) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3704⟩,⟨⟨(R u77 Z648 77),Z5225,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1657 96),Z5855,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2833,(R (R Z7764 u34 34) u98 98),Z2833,Z2833⟩,Z4758⟩,⟨⟨Z1070,Z5363,Z1070,Z1070⟩,⟨(R u112 Z2073 112),(R Z6498 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3141,Z4905⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5498,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u77 Z2331 77),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3399,Z4983⟩⟩,⟨⟨⟨(R u7 Z359 7),Z5118,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R u32 Z1532 32),Z5718,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u50 Z2642 50),Z7550,(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3820⟩,⟨⟨(R u77 Z704 77),Z5272,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6002 u68 68),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u122 (R u113 Z2928 113) 122),Z4789⟩,⟨⟨Z1116,Z5384,Z1116,Z1116⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R (R Z6547 u34 34) u98 98) u116 116),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3211,Z4924⟩,⟨⟨Z1341,Z5548,Z1341,Z1341⟩,⟨(R u48 Z2361 48),Z6903,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3463,Z5005⟩⟩,⟨⟨⟨Z478,Z5155,Z478,Z478⟩,⟨(R u32 Z1578 32),Z5767,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u50 Z2747 50),(R (R (R Z7688 u34 34) u98 98) u99 99),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3859⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5318,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1972 u98 98),(R Z6198 u99 99),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u122 (R Z2994 u114 114) 122),Z4813⟩,⟨⟨Z1145,Z5420,Z1145,Z1145⟩,⟨Z2218,(R Z6588 u99 99),Z2218,Z2218⟩,(R u48 (R u32 Z3274 32) 48),Z4940⟩,⟨⟨(R u83 Z1397 83),Z5597,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R u48 Z2404 48),(R (R Z6999 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3566,Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5034,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1414 32),Z5608,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7178 u34 34) u75 75) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3594⟩,⟨⟨Z501,Z5163,Z501,Z501⟩,⟨(R u96 Z1600 96),Z5776,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2768,(R (R Z7693 u34 34) u98 98),Z2768,Z2768⟩,Z3870⟩,⟨⟨(R u50 Z902 50),Z5326,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1989,(R (R Z6258 u75 75) u99 99),Z1989,Z1989⟩,Z3006,Z4828⟩,⟨⟨(R u83 Z1175 83),Z5432,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6606 u116 116),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R u112 (R u96 Z3306 96) 112),Z4945⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5067,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1457 96),Z5632,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨(R Z536 u3 3),Z5195,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u96 Z1646 96),Z5828,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7747 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4738⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5345,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u48 Z2041 48),(R Z6377 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3077,Z4866⟩,⟨⟨(R u96 Z1236 96),Z5472,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2281 112),Z6684,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339,Z4969⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5096,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1510,Z5681,Z1510,Z1510⟩,⟨(R u113 Z2515 113),(R (R Z7524 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5238,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2841,(R Z7797 u116 116),Z2841,Z2841⟩,Z4763⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5368,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6520,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3155,Z4910⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5526,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u77 Z2337 77),(R (R (R Z6819 u34 34) u68 68) u98 98),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3430,Z4992⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5125,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1547 96),Z5730,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2708 113),(R (R Z7633 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨(R u7 Z741 7),Z5290,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6062 u34 34) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2937 113),Z4798⟩,⟨⟨Z1127,Z5392,Z1127,Z1127⟩,⟨(R Z2184 u98 98),(R (R Z6556 u34 34) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3248,Z4929⟩,⟨⟨Z1350,Z5562,Z1350,Z1350⟩,⟨(R u112 Z2376 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5041,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1424 32),Z5615,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2430 112),(R (R Z7238 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5170,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1604 96),Z5788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2780,(R (R (R Z7733 u34 34) u98 98) u99 99),Z2780,Z2780⟩,Z3876⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5331,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1998,(R Z6268 u75 75),Z1998,Z1998⟩,Z3030,Z4832⟩,⟨⟨(R u83 Z1192 83),Z5436,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2248 48),Z6628,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3320,Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5078,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1484,Z5638,Z1484,Z1484⟩,⟨(R u112 Z2477 112),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3675⟩,⟨⟨Z590,Z5199,Z590,Z590⟩,⟨(R u96 Z1650 96),Z5833,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2819,(R (R (R Z7754 u34 34) u98 98) u116 116),Z2819,Z2819⟩,Z4745⟩,⟨⟨(R u83 Z1017 83),Z5353,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u112 Z2058 112),(R Z6458 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3108,Z4875⟩,⟨⟨(R u96 Z1244 96),Z5481,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2295,Z6712,Z2295,Z2295⟩,Z3384,Z4973⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5107,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1519,Z5704,Z1519,Z1519⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7529 u34 34) u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3758⟩,⟨⟨(R Z692 u13 13),Z5250,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116),(R Z5975 u68 68),(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116)⟩,(R Z2887 u116 116),Z4775⟩,⟨⟨Z1098,Z5376,Z1098,Z1098⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6534 u34 34) u98 98) u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3179 u58 58),Z4914⟩,⟨⟨Z1328,Z5537,Z1328,Z1328⟩,⟨(R u77 Z2341 77),(R (R (R Z6841 u34 34) u68 68) u98 98),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3439,Z4996⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5136,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1559 96),Z5736,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2718 113),(R (R (R Z7646 u34 34) u98 98) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3831⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5299,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1948,Z6094,Z1948,Z1948⟩,(R u122 Z2976 122),Z4803⟩,⟨⟨Z1134,Z5397,Z1134,Z1134⟩,⟨Z2202,(R (R Z6566 u34 34) u98 98),Z2202,Z2202⟩,Z3255,Z4933⟩,⟨⟨Z1360,Z5574,Z1360,Z1360⟩,⟨(R u112 Z2386 112),Z6974,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3530,Z5019⟩⟩⟩,⟨⟨⟨⟨Z152,Z5046,Z152,Z152⟩,⟨(R u96 Z1440 96),Z5619,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2434 112),(R (R Z7250 u34 34) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨Z518,Z5176,Z518,Z518⟩,⟨(R u96 Z1608 96),Z5805,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2785 u114 114),(R (R (R Z7737 u34 34) u98 98) u99 99),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3882⟩,⟨⟨(R u83 (R u67 Z968 67) 83),Z5335,(R u83 (R u67 Z968 67) 83),(R u83 (R u67 Z968 67) 83)⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z6280 u75 75),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,Z3044,Z4847⟩,⟨⟨(R u32 Z1209 32),Z5446,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2255 48),Z6646,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3325,Z4956⟩⟩,⟨⟨⟨Z261,Z5082,Z261,Z261⟩,⟨(R u77 Z1500 77),Z5652,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2481 112),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3699⟩,⟨⟨(R Z614 u75 75),Z5212,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1654 96),Z5852,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2827,(R (R Z7759 u34 34) u98 98),Z2827,Z2827⟩,Z4754⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5357,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2067 112),Z6486,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3130 u53 53) u57 57),Z4887⟩,⟨⟨Z1255,Z5489,Z1255,Z1255⟩,⟨Z2326,(R (R Z6755 u68 68) u99 99),Z2326,Z2326⟩,Z3394,Z4979⟩⟩,⟨⟨⟨(R u7 (R Z326 u3 3) 7),Z5115,(R u7 (R Z326 u3 3) 7),(R u7 (R Z326 u3 3) 7)⟩,⟨(R u32 Z1523 32),Z5712,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u50 Z2639 50),Z7541,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3762⟩,⟨⟨Z697,Z5269,Z697,Z697⟩,⟨Z1871,(R (R (R Z5992 u34 34) u68 68) u98 98),Z1871,Z1871⟩,(R u122 (R u113 Z2921 113) 122),Z4784⟩,⟨⟨Z1103,Z5381,Z1103,Z1103⟩,⟨Z2136,(R (R Z6540 u34 34) u98 98),Z2136,Z2136⟩,(R u122 Z3189 122),Z4921⟩,⟨⟨(R Z1333 u58 58),Z5545,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2352 48),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456,Z5001⟩⟩,⟨⟨⟨Z471,Z5143,Z471,Z471⟩,⟨(R u32 Z1573 32),Z5742,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2725 113),(R (R Z7651 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3855⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5313,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1958,(R (R Z6194 u34 34) u98 98),Z1958,Z1958⟩,(R u122 Z2988 122),Z4807⟩,⟨⟨Z1140,Z5407,Z1140,Z1140⟩,⟨Z2208,(R Z6576 u99 99),Z2208,Z2208⟩,Z3261,Z4937⟩,⟨⟨Z1379,Z5588,Z1379,Z1379⟩,⟨(R u112 Z2390 112),(R (R (R Z6995 u34 34) u98 98) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3560,Z5023⟩⟩⟩,⟨⟨⟨⟨Z158,Z5061,Z158,Z158⟩,⟨(R u96 Z1450 96),Z5625,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2463 48),(R (R Z7255 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3651⟩,⟨⟨Z525,Z5182,Z525,Z525⟩,⟨(R u32 Z1642 32),Z5824,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2796,(R (R (R Z7742 u34 34) u98 98) u116 116),Z2796,Z2796⟩,Z4733⟩,⟨⟨(R u83 (R u67 Z972 67) 83),Z5340,(R u83 (R u67 Z972 67) 83),(R u83 (R u67 Z972 67) 83)⟩,⟨Z2030,(R (R Z6362 u34 34) u98 98),Z2030,Z2030⟩,Z3049,Z4854⟩,⟨⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2274 112),(R Z6666 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331,Z4965⟩⟩,⟨⟨⟨Z270,Z5092,Z270,Z270⟩,⟨(R u77 Z1506 77),Z5667,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2485 112),(R (R Z7502 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3706⟩,⟨⟨(R u77 Z654 77),Z5229,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1658 96),Z5856,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2834,(R (R Z7765 u34 34) u98 98),Z2834,Z2834⟩,Z4759⟩,⟨⟨Z1072,Z5364,Z1072,Z1072⟩,⟨(R u112 Z2076 112),Z6502,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3147,Z4906⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z5502,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2332,(R (R Z6797 u68 68) u99 99),Z2332,Z2332⟩,Z3417,Z4984⟩⟩,⟨⟨⟨(R u7 Z360 7),Z5119,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨(R u32 Z1533 32),Z5725,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2645,Z7551,Z2645,Z2645⟩,Z3821⟩,⟨⟨(R u77 Z705 77),Z5274,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6022 u68 68),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u113 Z2930 113),Z4790⟩,⟨⟨Z1121,Z5385,Z1121,Z1121⟩,⟨(R u122 Z2165 122),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3222,Z4925⟩,⟨⟨(R u122 Z1342 122),Z5550,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u48 Z2362 48),Z6906,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465,Z5006⟩⟩,⟨⟨⟨Z480,Z5157,Z480,Z480⟩,⟨(R u32 Z1579 32),Z5771,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2749,(R (R Z7689 u34 34) u98 98),Z2749,Z2749⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5319,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1973 u98 98),Z6202,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u122 (R Z2996 u114 114) 122),Z4816⟩,⟨⟨Z1147,Z5421,Z1147,Z1147⟩,⟨Z2227,(R Z6594 u99 99),Z2227,Z2227⟩,(R u48 (R u32 Z3280 32) 48),Z4941⟩,⟨⟨(R u83 Z1401 83),Z5598,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u48 Z2406 48),(R (R Z7000 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3569,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5035,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1418 32),Z5610,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2411 48),(R (R Z7205 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3613⟩,⟨⟨Z504,Z5164,Z504,Z504⟩,⟨(R u96 Z1601 96),Z5777,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2774,(R (R Z7695 u34 34) u98 98),Z2774,Z2774⟩,Z3873⟩,⟨⟨(R u50 Z903 50),Z5327,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u7 Z1990 7),(R (R Z6260 u75 75) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3009,Z4829⟩,⟨⟨(R u83 Z1181 83),Z5433,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z6608 u116 116),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,(R u112 (R u96 Z3309 96) 112),Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1458 96),Z5633,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩,⟨⟨(R Z538 u3 3),Z5196,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u96 Z1647 96),Z5830,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2815,(R (R (R Z7748 u34 34) u98 98) u116 116),Z2815,Z2815⟩,Z4741⟩,⟨⟨Z989,Z5346,Z989,Z989⟩,⟨(R u48 Z2045 48),Z6381,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u122 Z3081 122),Z4867⟩,⟨⟨(R u96 Z1238 96),Z5473,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2285 112),Z6688,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3341,Z4970⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5097,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u77 Z1511 77),Z5684,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R (R Z7525 u34 34) u98 98) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3733⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5240,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1828,(R Z5962 u68 68),Z1828,Z1828⟩,⟨Z2864,(R Z7803 u116 116),Z2864,Z2864⟩,Z4767⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5373,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6526,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3156,Z4911⟩,⟨⟨Z1307,Z5529,Z1307,Z1307⟩,⟨Z2338,(R (R (R Z6829 u34 34) u68 68) u98 98),Z2338,Z2338⟩,Z3432,Z4993⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5126,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1548 96),Z5731,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2712 113),(R (R (R Z7643 u34 34) u98 98) u99 99),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3826⟩,⟨⟨(R u7 Z742 7),Z5291,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1924,(R (R Z6064 u34 34) u98 98),Z1924,Z1924⟩,(R u113 Z2939 113),Z4799⟩,⟨⟨Z1128,Z5393,Z1128,Z1128⟩,⟨Z2189,(R (R Z6561 u34 34) u98 98),Z2189,Z2189⟩,Z3249,Z4930⟩,⟨⟨(R u122 Z1351 122),Z5563,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2377 112),Z6951,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3522,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1425 32),Z5616,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2431 112),(R Z7239 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5171,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1605 96),Z5797,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2781 u114 114),(R (R (R Z7734 u34 34) u98 98) u99 99),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3878⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5332,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2006,(R (R Z6270 u75 75) u116 116),Z2006,Z2006⟩,Z3033,Z4833⟩,⟨⟨(R Z1198 u71 71),Z5437,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u48 Z2249 48),(R Z6632 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3321,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1489 u13 13),Z5641,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2478 112),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3677⟩,⟨⟨Z591,Z5200,Z591,Z591⟩,⟨(R u96 Z1651 96),Z5836,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2820,(R (R (R Z7755 u34 34) u98 98) u116 116),Z2820,Z2820⟩,Z4750⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5354,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u112 Z2061 112),(R Z6460 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3109,Z4877⟩,⟨⟨(R u96 Z1245 96),Z5482,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2312,(R (R (R Z6721 u34 34) u68 68) u98 98),Z2312,Z2312⟩,Z3385,Z4974⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5109,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u32 Z1520 32),Z5706,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2612 113),(R (R Z7530 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩,⟨⟨(R Z693 u13 13),Z5252,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116),(R Z5986 u68 68),(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116)⟩,(R Z2888 u116 116),Z4777⟩,⟨⟨Z1100,Z5377,Z1100,Z1100⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6535 u34 34) u98 98) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3181 u58 58),Z4915⟩,⟨⟨(R Z1329 u58 58),Z5542,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2342,(R (R (R (R Z6842 u34 34) u68 68) u98 98) u116 116),Z2342,Z2342⟩,Z3451,Z4997⟩⟩,⟨⟨⟨(R u1 Z421 1),Z5139,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1560 96),Z5737,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2719 113),(R (R Z7647 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5301,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u34 34),(R Z6170 u75 75),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u122 Z2979 122),Z4804⟩,⟨⟨Z1137,Z5398,Z1137,Z1137⟩,⟨Z2203,(R (R Z6568 u34 34) u98 98),Z2203,Z2203⟩,Z3256,Z4934⟩,⟨⟨Z1363,Z5576,Z1363,Z1363⟩,⟨(R u112 Z2387 112),(R (R Z6982 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533,Z5020⟩⟩⟩,⟨⟨⟨⟨Z153,Z5055,Z153,Z153⟩,⟨(R u96 Z1444 96),Z5620,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z519,Z5177,Z519,Z519⟩,⟨Z1624,Z5818,Z1624,Z1624⟩,⟨(R Z2786 u114 114),(R (R (R Z7739 u34 34) u98 98) u99 99),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3883⟩,⟨⟨(R u83 Z969 83),Z5336,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R Z2027 u71 71),(R Z6286 u75 75),(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z3046,Z4850⟩,⟨⟨(R u32 Z1210 32),Z5456,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2260 48),Z6648,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3326,Z4957⟩⟩,⟨⟨⟨Z262,Z5083,Z262,Z262⟩,⟨Z1501,Z5653,Z1501,Z1501⟩,⟨(R u112 Z2482 112),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3701⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5213,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1655 96),Z5853,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2828,(R (R Z7761 u34 34) u98 98),Z2828,Z2828⟩,Z4755⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5358,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2070 112),Z6488,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3131 u53 53) u57 57),Z4888⟩,⟨⟨(R Z1275 u17 17),Z5493,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2327,(R (R (R (R Z6769 u34 34) u68 68) u75 75) u98 98),Z2327,Z2327⟩,Z3395,Z4981⟩⟩,⟨⟨⟨Z353,Z5116,Z353,Z353⟩,⟨(R u32 Z1530 32),Z5714,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u50 Z2640 50),Z7544,(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3763⟩,⟨⟨(R u77 Z702 77),Z5270,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1873,(R (R Z5994 u68 68) u99 99),Z1873,Z1873⟩,(R u122 (R u113 Z2924 113) 122),Z4785⟩,⟨⟨Z1105,Z5382,Z1105,Z1105⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R Z6542 u34 34) u98 98),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,(R u122 Z3201 122),Z4922⟩,⟨⟨Z1335,Z5546,Z1335,Z1335⟩,⟨(R u48 Z2359 48),(R (R (R Z6847 u34 34) u68 68) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3458,Z5002⟩⟩,⟨⟨⟨Z472,Z5150,Z472,Z472⟩,⟨(R u32 Z1576 32),Z5764,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2726 113),(R Z7652 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3856⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5314,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1960,(R (R Z6195 u34 34) u98 98),Z1960,Z1960⟩,(R u122 Z2991 122),Z4808⟩,⟨⟨Z1141,Z5416,Z1141,Z1141⟩,⟨Z2209,(R (R Z6580 u99 99) u116 116),Z2209,Z2209⟩,Z3262,Z4938⟩,⟨⟨(R Z1382 u19 19),Z5591,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2401,(R (R Z6996 u34 34) u98 98),Z2401,Z2401⟩,Z3561,Z5027⟩⟩⟩,⟨⟨⟨⟨Z159,Z5064,Z159,Z159⟩,⟨(R u96 Z1451 96),Z5626,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2464 48),(R (R Z7256 u34 34) u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3663⟩,⟨⟨Z531,Z5192,Z531,Z531⟩,⟨(R u96 Z1643 96),Z5825,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2797,(R (R Z7743 u34 34) u98 98),Z2797,Z2797⟩,Z4735⟩,⟨⟨(R u83 (R u67 Z979 67) 83),Z5342,(R u83 (R u67 Z979 67) 83),(R u83 (R u67 Z979 67) 83)⟩,⟨(R u48 Z2032 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3050,Z4860⟩,⟨⟨(R u32 Z1221 32),Z5464,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2275 112),(R Z6668 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333,Z4966⟩⟩,⟨⟨⟨Z289,Z5093,Z289,Z289⟩,⟨Z1507,Z5669,Z1507,Z1507⟩,⟨(R u112 Z2487 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨(R u77 Z660 77),Z5233,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨Z2835,(R (R Z7768 u34 34) u98 98),Z2835,Z2835⟩,Z4760⟩,⟨⟨Z1077,Z5365,Z1077,Z1077⟩,⟨Z2079,Z6506,Z2079,Z2079⟩,Z3152,Z4907⟩,⟨⟨Z1281,Z5511,Z1281,Z1281⟩,⟨(R u77 Z2334 77),(R Z6802 u68 68),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3424,Z4985⟩⟩,⟨⟨⟨Z379,Z5120,Z379,Z379⟩,⟨(R u32 Z1534 32),Z5726,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2646,(R Z7552 u116 116),Z2646,Z2646⟩,Z3822⟩,⟨⟨(R u77 Z706 77),Z5275,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1899,Z6034,Z1899,Z1899⟩,(R u113 Z2933 113),Z4792⟩,⟨⟨Z1122,Z5389,Z1122,Z1122⟩,⟨(R u122 Z2168 122),(R (R Z6550 u34 34) u98 98),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3234,Z4926⟩,⟨⟨(R u122 Z1343 122),Z5552,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u48 Z2363 48),(R (R Z6907 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3467,Z5012⟩⟩,⟨⟨⟨Z483,Z5158,Z483,Z483⟩,⟨(R u32 Z1581 32),Z5772,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2750,(R (R Z7690 u34 34) u98 98),Z2750,Z2750⟩,Z3861⟩,⟨⟨Z883,Z5320,Z883,Z883⟩,⟨(R Z1975 u98 98),Z6206,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u122 (R Z2997 u114 114) 122),Z4817⟩,⟨⟨Z1148,Z5422,Z1148,Z1148⟩,⟨(R Z2236 u99 99),(R Z6596 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u48 (R u32 Z3283 32) 48),Z4942⟩,⟨⟨(R u83 Z1404 83),Z5599,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2407 48),(R Z7001 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3575,Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5036,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u32 Z1419 32),Z5611,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2428 112),Z7213,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5166,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1602 96),Z5785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2775,(R (R Z7696 u34 34) u98 98),Z2775,Z2775⟩,Z3874⟩,⟨⟨Z920,Z5328,Z920,Z920⟩,⟨(R u7 Z1993 7),(R Z6262 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018,Z4830⟩,⟨⟨(R u83 Z1185 83),Z5434,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2242,Z6616,Z2242,Z2242⟩,(R u112 (R u96 Z3310 96) 112),Z4947⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5072,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1466,Z5636,Z1466,Z1466⟩,⟨(R u112 Z2475 112),(R (R Z7344 u75 75) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3671⟩,⟨⟨Z567,Z5197,Z567,Z567⟩,⟨(R u96 Z1648 96),Z5831,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2816,(R (R Z7749 u34 34) u98 98),Z2816,Z2816⟩,Z4742⟩,⟨⟨(R Z1010 u19 19),Z5347,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u48 Z2048 48),Z6388,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3103 u116 116),Z4868⟩,⟨⟨(R u96 Z1241 96),Z5474,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2286 112),Z6696,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352,Z4971⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5101,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u77 Z1512 77),Z5685,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7526 u34 34) u98 98),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3735⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z5241,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R Z5966 u68 68) u75 75),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,⟨Z2866,(R Z7818 u116 116),Z2866,Z2866⟩,Z4769⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5374,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6528,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3157,Z4912⟩,⟨⟨Z1315,Z5530,Z1315,Z1315⟩,⟨(R u77 Z2339 77),(R (R (R (R Z6839 u34 34) u68 68) u98 98) u99 99),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3433,Z4994⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5131,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1556 96),Z5732,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2713 113),(R (R Z7644 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨(R Z747 u13 13),Z5292,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1934,Z6081,Z1934,Z1934⟩,(R u122 Z2973 122),Z4800⟩,⟨⟨Z1131,Z5394,Z1131,Z1131⟩,⟨Z2193,(R (R Z6562 u34 34) u98 98),Z2193,Z2193⟩,Z3250,Z4931⟩,⟨⟨(R u122 Z1353 122),Z5565,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2378 112),Z6957,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3524,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5044,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1426 32),Z5617,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7248 u34 34) u98 98) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨(R Z511 u66 66),Z5172,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1606 96),Z5800,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2782 u114 114),(R (R (R (R Z7735 u34 34) u98 98) u99 99) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3880⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5333,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z2024 u99 99),(R (R Z6272 u75 75) u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3034,Z4837⟩,⟨⟨Z1201,Z5438,Z1201,Z1201⟩,⟨(R u48 Z2253 48),Z6636,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3322,Z4951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5080,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1490 u13 13),Z5642,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2479 112),(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3679⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5201,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1652 96),Z5841,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2821,(R (R (R Z7757 u34 34) u98 98) u116 116),Z2821,Z2821⟩,Z4751⟩,⟨⟨Z1042,Z5355,Z1042,Z1042⟩,⟨(R u112 Z2064 112),Z6468,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3115,Z4878⟩,⟨⟨(R u96 Z1247 96),Z5483,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2318 u13 13),(R Z6750 u68 68),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3388,Z4976⟩⟩,⟨⟨⟨(R u7 Z320 7),Z5113,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u32 Z1521 32),Z5710,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z7539,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3760⟩,⟨⟨(R Z694 u13 13),Z5256,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z5990 u34 34) u68 68) u98 98),(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,(R Z2891 u116 116),Z4778⟩,⟨⟨Z1101,Z5379,Z1101,Z1101⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6536 u34 34) u98 98) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3182,Z4919⟩,⟨⟨(R Z1330 u58 58),Z5543,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2349 48),(R (R (R Z6843 u34 34) u68 68) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452,Z4998⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1561 96),Z5738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2720 113),(R (R Z7648 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3852⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5302,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1953,Z6178,Z1953,Z1953⟩,(R u122 Z2984 122),Z4805⟩,⟨⟨Z1138,Z5402,Z1138,Z1138⟩,⟨Z2204,(R Z6570 u99 99),Z2204,Z2204⟩,Z3258,Z4935⟩,⟨⟨Z1372,Z5581,Z1372,Z1372⟩,⟨(R u112 Z2388 112),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555,Z5021⟩⟩⟩,⟨⟨⟨⟨Z154,Z5057,Z154,Z154⟩,⟨(R u96 Z1445 96),Z5623,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2436 112),(R (R Z7252 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨Z522,Z5179,Z522,Z522⟩,⟨(R u32 Z1628 32),Z5822,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2787,(R (R (R Z7740 u34 34) u98 98) u99 99),Z2787,Z2787⟩,Z3885⟩,⟨⟨(R u83 (R u67 Z970 67) 83),Z5337,(R u83 (R u67 Z970 67) 83),(R u83 (R u67 Z970 67) 83)⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6288 u75 75),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,Z3047,Z4851⟩,⟨⟨(R u32 Z1212 32),Z5457,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2269 112),Z6652,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3327,Z4959⟩⟩,⟨⟨⟨Z263,Z5089,Z263,Z263⟩,⟨(R u77 Z1502 77),Z5665,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2483 112),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3703⟩,⟨⟨(R u77 Z647 77),Z5215,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1656 96),Z5854,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2830,(R (R Z7762 u34 34) u98 98),Z2830,Z2830⟩,Z4757⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5362,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2071 112),(R (R Z6494 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3135,Z4897⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z5494,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u77 Z2328 77),(R Z6794 u68 68),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3397,Z4982⟩⟩,⟨⟨⟨(R u7 Z354 7),Z5117,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨(R u32 Z1531 32),Z5717,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 Z2641 50),Z7545,(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3764⟩,⟨⟨(R u77 Z703 77),Z5271,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5998 u68 68),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u122 (R u113 Z2927 113) 122),Z4786⟩,⟨⟨Z1114,Z5383,Z1114,Z1114⟩,⟨(R Z2158 u34 34),(R (R (R Z6546 u34 34) u98 98) u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3208,Z4923⟩,⟨⟨Z1338,Z5547,Z1338,Z1338⟩,⟨(R u48 Z2360 48),(R (R Z6851 u68 68) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460,Z5004⟩⟩,⟨⟨⟨Z475,Z5151,Z475,Z475⟩,⟨(R u32 Z1577 32),Z5765,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2734,Z7680,Z2734,Z2734⟩,Z3858⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5317,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1971 u98 98),(R (R Z6196 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u122 (R Z2993 u114 114) 122),Z4812⟩,⟨⟨Z1142,Z5418,Z1142,Z1142⟩,⟨Z2214,(R Z6584 u99 99),Z2214,Z2214⟩,Z3264,Z4939⟩,⟨⟨(R Z1385 u19 19),Z5592,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u48 Z2402 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3564,Z5028⟩⟩⟩,⟨⟨⟨⟨Z160,Z5065,Z160,Z160⟩,⟨(R u96 Z1452 96),Z5627,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2471 48),(R Z7258 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨(R Z533 u3 3),Z5193,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨(R u96 Z1644 96),Z5826,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2807,(R (R Z7744 u34 34) u98 98),Z2807,Z2807⟩,Z4736⟩,⟨⟨(R u83 Z980 83),Z5343,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u48 Z2035 48),(R Z6365 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3051,Z4861⟩,⟨⟨(R u96 Z1229 96),Z5466,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2279 112),(R Z6672 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335,Z4967⟩⟩,⟨⟨⟨Z293,Z5094,Z293,Z293⟩,⟨(R u77 Z1508 77),Z5671,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u113 Z2511 113),(R (R (R Z7522 u34 34) u98 98) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5235,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2839,(R (R Z7770 u99 99) u116 116),Z2839,Z2839⟩,Z4761⟩,⟨⟨Z1083,Z5366,Z1083,Z1083⟩,⟨Z2083,(R Z6510 u116 116),Z2083,Z2083⟩,Z3153,Z4908⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5512,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2335,(R Z6804 u68 68),Z2335,Z2335⟩,Z3425,Z4989⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5121,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2647,Z7560,Z2647,Z2647⟩,Z3823⟩,⟨⟨Z723,Z5277,Z723,Z723⟩,⟨(R (R Z1920 u69 69) u97 97),Z6036,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2934 113),Z4793⟩,⟨⟨Z1124,Z5390,Z1124,Z1124⟩,⟨(R u122 Z2172 122),(R (R Z6552 u34 34) u98 98),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3235,Z4927⟩,⟨⟨Z1347,Z5560,Z1347,Z1347⟩,⟨(R u48 Z2364 48),Z6915,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3510,Z5013⟩⟩,⟨⟨⟨Z497,Z5159,Z497,Z497⟩,⟨(R u32 Z1582 32),Z5773,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2754,(R (R (R Z7691 u34 34) u98 98) u116 116),Z2754,Z2754⟩,Z3868⟩,⟨⟨Z894,Z5321,Z894,Z894⟩,⟨(R Z1976 u98 98),(R Z6246 u75 75),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2999,Z4819⟩,⟨⟨(R u7 Z1162 7),Z5424,(R u7 Z1162 7),(R u7 Z1162 7)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6600 u99 99),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,(R u48 (R u32 Z3284 32) 48),Z4943⟩,⟨⟨(R Z1409 u75 75),Z5600,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2408 48),Z7009,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3589,Z5032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17779 ok17779)
