import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40867 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3211529) (lf 9224317877447106904090) (lf 1155209)) (node (lf 3288703013) (lf 9150485866255372320796) (lf 3288703013) (lf 3288703013)) (node (lf 128657491869899) (lf 882782501436162060) (lf 128657491869899) (lf 128657491869899)) (node (lf 9445732885817342951584) (lf 9002650696090946486284) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175837705) (lf 3309881) (lf 8560172046994641551398) (lf 26939175837705)) (node (lf 34638307581975) (lf 9298059825442386935848) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948553) (lf 1157516374705487908) (lf 16174948553) (lf 16174948553)) (node (lf 1925227) (lf 882783596853772302) (lf 1925227) (lf 1925227))) (node (node (lf 3959676955) (lf 3539297) (lf 137453047332946) (lf 3959676955)) (node (lf 12685107357) (lf 9371864819434403758126) (lf 12685107357) (lf 12685107357)) (node (lf 135804250415303) (lf 17248977012) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 7231889370199221420052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12148088997) (lf 8043492064049366286352) (lf 12148088997) (lf 12148088997)) (node (lf 14295867589) (lf 9372026965513663807564) (lf 14295867589) (lf 14295867589)) (node (lf 9224371956933029609626) (lf 7453151213295266594824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243696219) (lf 14093533206) (lf 69827243696219) (lf 69827243696219)))) (node (node (node (lf 1188989886728896521) (lf 3490065) (lf 8560054952304818077732) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 6862963501421172195358) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 10805690382) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892455) (lf 891789696731103244) (lf 1892455) (lf 1892455))) (node (node (lf 221207) (lf 3227973) (lf 108863060230186) (lf 221207)) (node (lf 8120639543) (lf 7600842279266732589100) (lf 8120639543) (lf 8120639543)) (node (lf 120410953392339) (lf 1125990077601628196) (lf 120410953392339) (lf 120410953392339)) (node (lf 7181279277) (lf 108861181181966) (lf 7181279277) (lf 7181279277))) (node (node (lf 51129237069845) (lf 3285391) (lf 9224480030123436720196) (lf 51129237069845)) (node (lf 8523341879) (lf 9371864823832450269238) (lf 8523341879) (lf 8523341879)) (node (lf 5973385289) (lf 1157536168196784198) (lf 5973385289) (lf 5973385289)) (node (lf 1117027413064843444) (lf 7453367392674450538516) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 26940786663461) (lf 9372026932528314974224) (lf 26940786663461) (lf 26940786663461)) (node (lf 126457663258823) (lf 9150666044325327929434) (lf 126457663258823) (lf 126457663258823)) (node (lf 14832803997) (lf 7231817306008113594376) (lf 14832803997) (lf 14832803997)) (node (lf 1144052309766652090) (lf 1099005860212703254) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 1207006484530069517) (lf 3408159) (lf 9076680879959936892964) (lf 1207006484530069517)) (node (lf 3288719401) (lf 9297996769550045495326) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157559254585868308) (lf 114912858300615) (lf 114912858300615)) (node (lf 15503777959) (lf 8560036924712169029644) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3195211) (lf 8560199070791429079082) (lf 117110136316053)) (node (lf 16711622809) (lf 7379535393577343860780) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 1098969579348983846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114685647) (lf 693635708220522516) (lf 17114685647) (lf 17114685647))) (node (node (lf 17044242358287) (lf 3375481) (lf 9224471030620763357266) (lf 17044242358287)) (node (lf 466993) (lf 8855419042361449857082) (lf 466993) (lf 466993)) (node (lf 9150562459341049888920) (lf 1157559258746617938) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113039213249465437307715638) (lf 10334978070) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 128104447402149) (lf 8043618169236979400728) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 1157502079175065608) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070927) (lf 9076545756577952743432) (lf 14967070927) (lf 14967070927)) (node (lf 2089087) (lf 9002758790178584969242) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1215997190170869775) (lf 3424553) (lf 9224471005331995918372) (lf 1215997190170869775)) (node (lf 16174686353) (lf 7822194198753371848744) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 141304022384662) (lf 5436465225) (lf 5436465225)) (node (lf 136905372803301) (lf 7305793435686459179020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 48932092846101) (lf 3539285) (lf 135253084520516) (lf 48932092846101)) (node (lf 1126004373065261226) (lf 9371864818334892130348) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9002984002601856041108) (lf 17248583748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 90169885884436) (lf 16175145169) (lf 16175145169))) (node (node (lf 270367) (lf 3506557) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 8855419050058031251528) (lf 1450145) (lf 1450145)) (node (lf 121510733439179) (lf 7231754255613330292744) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 882796790993436694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1342130966965354539) (lf 7527046286976412385308) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8560262142083443769480) (lf 1157559253780561928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1056857) (lf 137448081276936) (lf 1056857) (lf 1056857)) (node (lf 2105599) (lf 134150754304026) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1220749) (lf 3195149) (lf 9224480007033692536858) (lf 1220749)) (node (lf 103915460059301) (lf 8043744272225569259548) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458688581) (lf 945844441829752844) (lf 51132458688581) (lf 51132458688581)) (node (lf 194621209395302) (lf 81373255860236) (lf 194621209395302) (lf 194621209395302))) (node (node (lf 82209907429036952849072140) (lf 3506491) (lf 8560181054193896308774) (lf 82209907429036952849072140)) (node (lf 11437512784544503480342) (lf 9371864816135868874792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728595) (lf 17248321572) (lf 1728595) (lf 1728595)) (node (lf 8255266891) (lf 7231817309306648477710) (lf 8255266891) (lf 8255266891))) (node (node (lf 102815008792731) (lf 3260771) (lf 135256305746036) (lf 102815008792731)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068487) (lf 891820489163980868) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724918087124272185396) (lf 8560054943508725055508) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9372026966613175435342) (lf 1630279) (lf 1630279)) (node (lf 6241869853) (lf 9224038644374604775432) (lf 6241869853) (lf 6241869853)) (node (lf 114248139091603013227069530) (lf 16778215446) (lf 114248139091603013227069530) (lf 114248139091603013227069530)))) (node (node (node (lf 13490135177) (lf 3408153) (lf 107763145932836) (lf 13490135177)) (node (lf 97318524510375) (lf 7527055295275178770462) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989769868) (lf 1157552657113350158) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798663) (lf 7231817308207136849932) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3162439) (lf 134151828045866) (lf 1220629)) (node (lf 3825541145) (lf 6862999537914772619308) (lf 3825541145) (lf 3825541145)) (node (lf 14631485651) (lf 11140382753) (lf 14631485651) (lf 14631485651)) (node (lf 8389238829) (lf 134149948997646) (lf 8389238829) (lf 8389238829))) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 9002956972751445442630) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 9372026953419035902006) (lf 12819325111) (lf 12819325111)) (node (lf 5973286937) (lf 1157552660871446598) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511271) (lf 8560181044298291658772) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 57727112241161) (lf 8043483061248158040088) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9372063002007264231514) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826911) (lf 9002704737087451774984) (lf 1826911) (lf 1826911)) (node (lf 8389615709) (lf 1126035154961088534) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 13758505101) (lf 3522847) (lf 8560181053094384680996) (lf 13758505101)) (node (lf 3288670225) (lf 9298077834343338311710) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 141298250317846) (lf 14027448463) (lf 14027448463)) (node (lf 62129454243881) (lf 7305676342096147333132) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954862087519273109) (lf 3342667) (lf 8560235099588448108586) (lf 954862087519273109)) (node (lf 67624059232299) (lf 7527172396562072010796) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510330785989) (lf 11408850977) (lf 121510330785989) (lf 121510330785989)) (node (lf 15503843503) (lf 882786895388655636) (lf 15503843503) (lf 15503843503))) (node (node (lf 52228882915343) (lf 3473785) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 9150666026733141884986) (lf 1564861) (lf 1564861)) (node (lf 52232909905995) (lf 1157562557281550418) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310192311) (lf 1125984577425457174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128105521160359) (lf 9372026936926361485336) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 141296371154952) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587351) (lf 7453250292487068925960) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634616894) (lf 7231889373497756303386) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 113810124972175) (lf 3244331) (lf 8560054953404329705510) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 7379517376979811090472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 10805788698) (lf 7583965261) (lf 7583965261)) (node (lf 136904835899561) (lf 8560181039900245147660) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828750302635262088) (lf 3539287) (lf 127556637229126) (lf 828750302635262088)) (node (lf 1126004372998013082) (lf 9150539918246993887276) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65426915254355) (lf 13556596769) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986913395) (lf 7748371182666264117268) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319071) (lf 3408255) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 9372026963314640552008) (lf 1613893) (lf 1613893)) (node (lf 138003542139035) (lf 9002641686692668473352) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238745) (lf 1098969576328445974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 129205167038635) (lf 6862999529118679597084) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 1157506477490077708) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827025) (lf 9002893888271801679880) (lf 1827025) (lf 1827025)) (node (lf 3187075) (lf 7748515301152875118618) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1613973) (lf 3326221) (lf 7748380198661611896868) (lf 1613973)) (node (lf 846773498580123788) (lf 9298140883638609985564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5167996941) (lf 1157560353560641548) (lf 5167996941) (lf 5167996941)) (node (lf 15705358564) (lf 7748299120674179547148) (lf 15705358564) (lf 15705358564))) (node (node (lf 114908697059469) (lf 3408193) (lf 9076743931454231822374) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9371927866530652176424) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 63228026200147) (lf 1157536165915082788) (lf 63228026200147) (lf 63228026200147)) (node (lf 1925323) (lf 7231862345302922264590) (lf 1925323) (lf 1925323))) (node (node (lf 102265185861787) (lf 3211625) (lf 7748524331441874059332) (lf 102265185861787)) (node (lf 9298010295745849426076) (lf 9298140896832749518900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108004270019068102) (lf 945863684692525124) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641205973) (lf 108861583835156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1324114369164197927) (lf 9150359758868735950864) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1468220762757857351) (lf 9372026969911710318676) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369933) (lf 9126985736) (lf 8389369933) (lf 8389369933)) (node (lf 140204713140443) (lf 1098986069003108374) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 110512261177481) (lf 3522841) (lf 127554355527716) (lf 110512261177481)) (node (lf 96218744414351) (lf 6863008537417445982238) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 693635715132768276) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577798375) (lf 7231862344203410636812) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704491029) (lf 3293511) (lf 7748515309948968140842) (lf 5704491029)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 1157532867514368038) (lf 46734814781461) (lf 46734814781461)) (node (lf 1639378441197944876) (lf 7748515294555805351950) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 121506572230805) (lf 3178869) (lf 9076843028238220197958) (lf 121506572230805)) (node (lf 12819292335) (lf 9150503897146556252218) (lf 12819292335) (lf 12819292335)) (node (lf 16711885015) (lf 1157540566511796298) (lf 16711885015) (lf 16711885015)) (node (lf 69826975260759) (lf 9224317874148572020756) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57728185999397) (lf 6346436649659320827928) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 9372081032898448162936) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376087583) (lf 7305649318299359805448) (lf 6376087583) (lf 6376087583)) (node (lf 139105067245789) (lf 7748371185964799000602) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13758603405) (lf 3260709) (lf 9002920925262728740900) (lf 13758603405)) (node (lf 11879702697) (lf 9150566932148176764958) (lf 11879702697) (lf 11879702697)) (node (lf 13893197967) (lf 1056790) (lf 13893197967) (lf 13893197967)) (node (lf 66528037642281) (lf 107761535320076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 30238650343447) (lf 3457359) (lf 9003056036550084984874) (lf 30238650343447)) (node (lf 67623924883483) (lf 9150485875051465343020) (lf 67623924883483) (lf 67623924883483)) (node (lf 117112149942421) (lf 1157532867782803498) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080992568866095278) (lf 6125012668180596998164) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 86441664369572614550798350) (lf 3219847) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 9372062984415078187066) (lf 2105535) (lf 2105535)) (node (lf 67626072694859) (lf 1157560360539963508) (lf 67626072694859) (lf 67626072694859)) (node (lf 1117028512710705334) (lf 891802890870751254) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6789194545579406164104) (lf 6862900449926877265948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 9127075848) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587295) (lf 9224137723566407106568) (lf 17114587295) (lf 17114587295)) (node (lf 17114816735) (lf 9002776804577094483994) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 113260302041231) (lf 3359023) (lf 111061815083046) (lf 113260302041231)) (node (lf 1098981675520925860) (lf 8043618178033072422952) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 891797393312587802) (lf 7583965201) (lf 7583965201)) (node (lf 132506789159081) (lf 9002956940865608237068) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7969822190145161560200) (lf 3539291) (lf 115462277578826) (lf 7969822190145161560200)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 65426781003799) (lf 14093533217) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896979) (lf 91269397528596) (lf 7986896979) (lf 7986896979))) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 9371900864724097204300) (lf 178125984563269) (lf 178125984563269)) (node (lf 122610245001371) (lf 8559928836122088685576) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854496202495295672) (lf 882798990016725014) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1417261) (lf 7600896313666168111132) (lf 1417261) (lf 1417261)) (node (lf 1486246157188956235) (lf 738678858970333196) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1810641) (lf 8560235080896750436360) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 7748524308352129875994) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 22541666230281) (lf 3326223) (lf 7231889378995314442276) (lf 22541666230281)) (node (lf 26941189349415) (lf 9372080982320913285148) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1157509776159227918) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 738667307118805004) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252833928) (lf 3522881) (lf 9076897053841562697766) (lf 7674638256168252833928)) (node (lf 135252682399910) (lf 9372062974519473537064) (lf 135252682399910) (lf 135252682399910)) (node (lf 6107619411) (lf 1157552658589745188) (lf 6107619411) (lf 6107619411)) (node (lf 15772246187) (lf 8560036925811680657422) (lf 15772246187) (lf 15772246187))) (node (node (lf 119859250970779) (lf 3195245) (lf 9002956971651933814852) (lf 119859250970779)) (node (lf 4228341791) (lf 8043618185729653817398) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 1098986072023400516) (lf 5973401685) (lf 5973401685)) (node (lf 134705544077493) (lf 134150351650836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 126455515512999) (lf 8855355968876922372112) (lf 126455515512999) (lf 126455515512999)) (node (lf 118211393167559) (lf 9298239994716249522262) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853197) (lf 1044909887320145928) (lf 14832853197) (lf 14832853197)) (node (lf 1144052860663447770) (lf 1098987168514752534) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 42333143965709) (lf 3473693) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 12819226791) (lf 7896044219945569435678) (lf 12819226791) (lf 12819226791)) (node (lf 43435743043599) (lf 9933168660) (lf 43435743043599) (lf 43435743043599)) (node (lf 1892551) (lf 91268860657676) (lf 1892551) (lf 1892551))) (node (node (lf 46732801155093) (lf 3457353) (lf 7453376411968333201450) (lf 46732801155093)) (node (lf 12416622761) (lf 9150395803058917769260) (lf 12416622761) (lf 12416622761)) (node (lf 64327672045589) (lf 1044926379994693665) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114734823) (lf 7748524301755060109326) (lf 17114734823) (lf 17114734823))) (node (node (lf 8117414157133615939732) (lf 3211639) (lf 9076843030437243453514) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 8043735281518988918842) (lf 17114325167) (lf 17114325167)) (node (lf 14564368537) (lf 1157562556744679498) (lf 14564368537) (lf 14564368537)) (node (lf 113039213253971786519593046) (lf 9224470996535902896148) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 89464347826477860678565896) (lf 7527046284777389129752) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 141300800765985) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523604047) (lf 7231871349203642138632) (lf 8523604047) (lf 8523604047)) (node (lf 1153060609606975708) (lf 91269800181786) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1171471) (lf 3211559) (lf 9076743930354720194596) (lf 1171471)) (node (lf 11879686289) (lf 9372026940224896368670) (lf 11879686289) (lf 11879686289)) (node (lf 14966972559) (lf 141301337702422) (lf 14966972559) (lf 14966972559)) (node (lf 13282196226605860044840) (lf 127552744914956) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5838921751) (lf 3293523) (lf 111063828348996) (lf 5838921751)) (node (lf 138001528610987) (lf 8043699245025388494892) (lf 138001528610987) (lf 138001528610987)) (node (lf 134704470204565) (lf 1157559256062263338) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 7453178241490100633620) (lf 1974385) (lf 1974385))) (node (node (lf 999903581619609754) (lf 3391869) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105533) (lf 9150503904843137646664) (lf 2105533) (lf 2105533)) (node (lf 104575551798932480008470554) (lf 6051162634893771505672) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393785) (lf 1107975676205760534) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8560118009301034123400) (lf 9371657643955939688476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 1157533965012746248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1056863) (lf 115457848393736) (lf 1056863) (lf 1056863)) (node (lf 1056895) (lf 108861986488346) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1187857) (lf 3506485) (lf 135251071254566) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9371783751342576058408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027448465) (lf 1157540563290570778) (lf 14027448465) (lf 14027448465)) (node (lf 8855486620552901755048) (lf 9002677718788222386190) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 50029859676187) (lf 3440993) (lf 137452510462026) (lf 50029859676187)) (node (lf 4094009373) (lf 9298276000423524368428) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038939215151126) (lf 15570108449) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 8560036929110215540756) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 160532187676709) (lf 8043483056850111528976) (lf 160532187676709) (lf 160532187676709)) (node (lf 13758963909) (lf 9150566957436944203852) (lf 13758963909) (lf 13758963909)) (node (lf 138003407790235) (lf 6272559592575707807752) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827377979451) (lf 1044928579017981974) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 9395511308) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2105561) (lf 6051171644292049518604) (lf 2105561) (lf 2105561)) (node (lf 3514795) (lf 7748542322750639390746) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1220745) (lf 3293449) (lf 9076843004048964386842) (lf 1220745)) (node (lf 4094009381) (lf 9371864809538799108124) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 1157532865769537548) (lf 1679437) (lf 1679437)) (node (lf 876647) (lf 5682263784414951669772) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3359035) (lf 9002893904764476096550) (lf 44531361882121)) (node (lf 65425170161703) (lf 9371846801737359360040) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027399313) (lf 1157518573728776228) (lf 14027399313) (lf 14027399313)) (node (lf 1007723) (lf 6051225688587089690638) (lf 1007723) (lf 1007723))) (node (node (lf 6107160603) (lf 3162467) (lf 134155988795496) (lf 6107160603)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 122609976631495) (lf 17248993398) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329169461) (lf 7305676346494193844244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15369314469) (lf 6641602564839673528336) (lf 15369314469) (lf 15369314469)) (node (lf 15369609413) (lf 9298276018015710412876) (lf 15369609413) (lf 15369609413)) (node (lf 1810525) (lf 7748299118475156291592) (lf 1810525) (lf 1810525)) (node (lf 69827243696187) (lf 15570108438) (lf 69827243696187) (lf 69827243696187)))) (node (node (node (lf 1188989886728962057) (lf 3522833) (lf 9002776810074652622884) (lf 1188989886728962057)) (node (lf 34637770743823) (lf 7527046288075924013086) (lf 34637770743823) (lf 34637770743823)) (node (lf 990906280989769924) (lf 9530515470) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986815079) (lf 1044912086343401484) (lf 7986815079) (lf 7986815079))) (node (node (lf 679959) (lf 3260741) (lf 111062083518506) (lf 679959)) (node (lf 3825639465) (lf 8855220876281263800364) (lf 3825639465) (lf 3825639465)) (node (lf 119861130461395) (lf 1157562554194542628) (lf 119861130461395) (lf 119861130461395)) (node (lf 8389533773) (lf 111060204470286) (lf 8389533773) (lf 8389533773))) (node (node (lf 33537051025421) (lf 3375473) (lf 8560199086184591867974) (lf 33537051025421)) (node (lf 4228243487) (lf 8855419040162426601526) (lf 4228243487) (lf 4228243487)) (node (lf 8120901717) (lf 945864778902454305) (lf 8120901717) (lf 8120901717)) (node (lf 1135041811574325428) (lf 8560172037099036901396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31338833174565) (lf 9372080975723843518480) (lf 31338833174565) (lf 31338833174565)) (node (lf 126458200129735) (lf 9298239996915272777818) (lf 126458200129735) (lf 126458200129735)) (node (lf 16980353229) (lf 7305604282303086018568) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1108013059601661974) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1207006484530167821) (lf 3440927) (lf 9224254832549881741348) (lf 1207006484530167821)) (node (lf 3288719377) (lf 9371783745845017919518) (lf 3288719377) (lf 3288719377)) (node (lf 14027448523) (lf 1157560354097512468) (lf 14027448523) (lf 14027448523)) (node (lf 1908841) (lf 9076545758776975998988) (lf 1908841) (lf 1908841))) (node (node (lf 14295474325) (lf 3244363) (lf 9002920928561263624234) (lf 14295474325)) (node (lf 9150418326558640242840) (lf 7527109346167288709164) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311307530437) (lf 1157559255793827878) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114685615) (lf 747678904554274836) (lf 17114685615) (lf 17114685615))) (node (node (lf 34636696870935) (lf 3408249) (lf 9224480037820018114642) (lf 34636696870935)) (node (lf 1056825) (lf 9150566947541339553850) (lf 1056825) (lf 1056825)) (node (lf 1794139) (lf 1108000964973576225) (lf 1794139) (lf 1794139)) (node (lf 140204444672215) (lf 882790193923571734) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97318121824393) (lf 8855355973274968883224) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 1157503178686709768) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587355) (lf 93467615510536) (lf 17114587355) (lf 17114587355)) (node (lf 69827243728991) (lf 9076545766473557393434) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1216014782356914191) (lf 3522857) (lf 9224480012531250675748) (lf 1216014782356914191)) (node (lf 1482805) (lf 8043555127638289121320) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1157515274522755098) (lf 7583965263) (lf 7583965263)) (node (lf 132506789388489) (lf 7748515293456293724172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84628054252200188107210772) (lf 3359063) (lf 137452107808836) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 8043708252224643252268) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003002017000365523092) (lf 13288128545) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 7231862348601457147924) (lf 16175145137) (lf 16175145137))) (node (node (lf 270365) (lf 3539325) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 9150566955237920948296) (lf 2105521) (lf 2105521)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 891803990382395414) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1342130966965370923) (lf 9297933718055750565916) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8560262142083443753096) (lf 1157560353292206088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106390194915959185433296928) (lf 7305793433487435923464) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105597) (lf 135250265948186) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1351821) (lf 3244301) (lf 6272640672762163413028) (lf 1351821)) (node (lf 95119232770189) (lf 8855401011470265925660) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 1157540562351046668) (lf 5167996997) (lf 5167996997)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849072136) (lf 3522875) (lf 9076689888258703278118) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 8855419032465845207080) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033618231379) (lf 882795697723179044) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255266859) (lf 7748326143371455447054) (lf 8255266859) (lf 8255266859))) (node (node (lf 120407194837147) (lf 3309923) (lf 137455329034356) (lf 120407194837147)) (node (lf 12684992669) (lf 7527172400960118521908) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 1157533969039278148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781667380) (lf 9002776801278559600660) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 30239724216359) (lf 7895981161854204739600) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9298276019115222040654) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820749) (lf 738665108095549448) (lf 6241820749) (lf 6241820749)) (node (lf 114248065300118170422165562) (lf 891820483057057814) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 13490266249) (lf 3424537) (lf 108862657576996) (lf 13490266249)) (node (lf 97318524477583) (lf 8043564129339985739806) (lf 97318524477583) (lf 97318524477583)) (node (lf 990904631520952460) (lf 1157559254183215118) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798631) (lf 8559982881516640485388) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946361877) (lf 3211591) (lf 135251339690026) (lf 1946361877)) (node (lf 8120639529) (lf 7379508371979579588652) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 11141128230) (lf 1744981) (lf 1744981)) (node (lf 1639378441600843852) (lf 135249460641806) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 85837127663781805736280076) (lf 3482023) (lf 9076743949046417866822) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 8120901657) (lf 1157559257941311558) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511255) (lf 9002902902068126203924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26940786647049) (lf 6862900447727854010392) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 9298276037806919712880) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087639) (lf 6272631650169745866760) (lf 6376087639) (lf 6376087639)) (node (lf 8389615677) (lf 90170288537626) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 112710479126669) (lf 3178789) (lf 9076689887159191650340) (lf 112710479126669)) (node (lf 7583703081) (lf 8043708244528061857822) (lf 7583703081) (lf 7583703081)) (node (lf 13893198023) (lf 141298653020182) (lf 13893198023) (lf 13893198023)) (node (lf 66527500755017) (lf 7453250294686092181516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2080579607) (lf 3457357) (lf 9002956957358282653738) (lf 2080579607)) (node (lf 67624059232283) (lf 7896107278036934131756) (lf 67624059232283) (lf 67624059232283)) (node (lf 134705007206611) (lf 11409825834) (lf 134705007206611) (lf 134705007206611)) (node (lf 17114456239) (lf 945837291111366676) (lf 17114456239) (lf 17114456239))) (node (node (lf 52231030431771) (lf 3506553) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9298239979323086733370) (lf 1564857) (lf 1564857)) (node (lf 67626341195859) (lf 1157559260223012968) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144050661371723990) (lf 765702099425329174) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 128104447402121) (lf 9372080980121890029592) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 747672307484598280) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967038111) (lf 7748398197666958622728) (lf 14967038111) (lf 14967038111)) (node (lf 14093889002893577273406) (lf 7305676349792728727578) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 113811198713999) (lf 3260715) (lf 9076563787469136674854) (lf 113811198713999)) (node (lf 11363716799950966136852) (lf 8855256902879259574312) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436448785) (lf 10335821850) (lf 5436448785) (lf 5436448785)) (node (lf 128108474212521) (lf 9002902897670079692812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972865490711117960) (lf 3359067) (lf 134153707094086) (lf 972865490711117960)) (node (lf 1548349) (lf 9298113870836938735660) (lf 1548349) (lf 1548349)) (node (lf 65426915254295) (lf 13557309514) (lf 65426915254295) (lf 65426915254295)) (node (lf 8255348851) (lf 8560027921910960783380) (lf 8255348851) (lf 8255348851))) (node (node (lf 1319069) (lf 3441023) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9298276015816687157320) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 5682236760618164142088) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854497302812360920) (lf 1107976775717404694) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128654538801323) (lf 8043591149838238384156) (lf 128654538801323) (lf 128654538801323)) (node (lf 58829979623499) (lf 141296639590412) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105567) (lf 7748524298456525225992) (lf 2105567) (lf 2105567)) (node (lf 3219847) (lf 8560172040397571784730) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1613989) (lf 3211535) (lf 8560036937906308562980) (lf 1613989)) (node (lf 846771849111306380) (lf 9371927859933582409756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241755205) (lf 1157562552583929868) (lf 6241755205) (lf 6241755205)) (node (lf 16443580645) (lf 8559955859918876213260) (lf 16443580645) (lf 16443580645))) (node (node (lf 6493974569610265067656) (lf 3440961) (lf 9224317884044176670758) (lf 6493974569610265067656)) (node (lf 135252682408119) (lf 9298239969427482083368) (lf 135252682408119) (lf 135252682408119)) (node (lf 6107603027) (lf 945846092506480676) (lf 6107603027) (lf 6107603027)) (node (lf 1925291) (lf 7748371179367729233934) (lf 1925291) (lf 1925291))) (node (node (lf 119857371906203) (lf 3309929) (lf 8560181070686570725444) (lf 119857371906203)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 1108007568621101254) (lf 1157540566109143108) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641074869) (lf 111060607123476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100617059377319) (lf 8043618164838932889616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468229558850879559) (lf 9298276022413756923988) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 6241755165) (lf 891787497707847688) (lf 6241755165) (lf 6241755165)) (node (lf 139105067163867) (lf 1126007667169984534) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 110512261243017) (lf 3375389) (lf 134151425392676) (lf 110512261243017)) (node (lf 11745452199) (lf 7527091324072197799966) (lf 11745452199) (lf 11745452199)) (node (lf 44535523139599) (lf 1157518572655034388) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257863) (lf 7305649320498383061004) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704687637) (lf 3342663) (lf 9002893906963499352106) (lf 5704687637)) (node (lf 12416639145) (lf 7896017206044386557996) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158293) (lf 891803990382395425) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114734827) (lf 8560172033800502018062) (lf 17114734827) (lf 17114734827))) (node (node (lf 121506572230797) (lf 3277173) (lf 9002956974950468698186) (lf 121506572230797)) (node (lf 12819292319) (lf 9298077849736501100602) (lf 12819292319) (lf 12819292319)) (node (lf 14564384921) (lf 1157552661139882058) (lf 14564384921) (lf 14564384921)) (node (lf 65428660084791) (lf 9003056024455457079316) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 141296371245064) (lf 57730333745223) (lf 57730333745223)) (node (lf 6376054863) (lf 7748371176069194350600) (lf 6376054863) (lf 6376054863)) (node (lf 139105067245757) (lf 8560027925209495666714) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13758734477) (lf 3309861) (lf 9224281854147646013476) (lf 13758734477)) (node (lf 11879702673) (lf 9298140884738121613342) (lf 11879702673) (lf 11879702673)) (node (lf 14966972615) (lf 2105366) (lf 14966972615) (lf 14966972615)) (node (lf 62129453998121) (lf 108861046964236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47830836387863) (lf 3490127) (lf 9076897056040585953322) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 9298059827641410191404) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134704470319253) (lf 1157533967294447658) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262452601006) (lf 84672327663636) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 105014032031887) (lf 3244411) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 7600977402648716738632) (lf 1548473) (lf 1548473)) (node (lf 50033349713947) (lf 1157562559563251828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144050110474928310) (lf 909817289648668694) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8560118009301034123428) (lf 7526983236581629083676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 9127862280) (lf 128107668906181) (lf 128107668906181)) (node (lf 778333) (lf 107761266884616) (lf 778333) (lf 778333)) (node (lf 17114816703) (lf 9076563780872066908186) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 113261375783055) (lf 3457327) (lf 115459861659686) (lf 113261375783055)) (node (lf 1098981675520925844) (lf 8855274917277769089064) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448525) (lf 891797397272313882) (lf 14027448525) (lf 14027448525)) (node (lf 136904835670185) (lf 9003056020057410568204) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 3318163) (lf 127556905664586) (lf 1269787)) (node (lf 4094074925) (lf 9150666019036560490540) (lf 4094074925) (lf 4094074925)) (node (lf 65427317907527) (lf 14094180434) (lf 65427317907527) (lf 65427317907527)) (node (lf 8255332435) (lf 7231871355800711905300) (lf 8255332435) (lf 8255332435))) (node (node (lf 29140078370853) (lf 7526956208386795044880) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 8855401037858544992332) (lf 178126521434181) (lf 178126521434181)) (node (lf 138003407855819) (lf 9002650693891923230728) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 891806189405683734) (lf 2056315) (lf 2056315))) (node (node (lf 26941055131685) (lf 7896044218846057807900) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486246157188972619) (lf 1157515273583230988) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2105565) (lf 9002956938666584981512) (lf 2105565) (lf 2105565)) (node (lf 3416479) (lf 8560181047596826542106) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 40133852274697) (lf 3375377) (lf 7305676355290286866468) (lf 40133852274697)) (node (lf 26941189349391) (lf 7379454321087469649950) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 1157515273717448718) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 747674506507763724) (lf 16443547813) (lf 16443547813))) (node (node (lf 188437) (lf 3547567) (lf 9224471006431507546150) (lf 188437)) (node (lf 3825655861) (lf 9372080988917983051816) (lf 3825655861) (lf 3825655861)) (node (lf 7718232147) (lf 1098968479837356068) (lf 7718232147) (lf 7718232147)) (node (lf 7584178253) (lf 9076545759876487626766) (lf 7584178253) (lf 7584178253))) (node (node (lf 1286173) (lf 3244397) (lf 9076743947946906239044) (lf 1286173)) (node (lf 8523341883) (lf 8855337975369133785142) (lf 8523341883) (lf 8523341883)) (node (lf 5973401673) (lf 1157559257807093828) (lf 5973401673) (lf 5973401673)) (node (lf 1135043461982748884) (lf 135249863294996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 126456052383911) (lf 9298077826646756917264) (lf 126456052383911) (lf 126456052383911)) (node (lf 127008023109831) (lf 9372026971011221946454) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980353243) (lf 6125012661583527231496) (lf 16980353243) (lf 16980353243)) (node (lf 1144052860663447738) (lf 1126008766681628694) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 42334217707533) (lf 3490077) (lf 7748515306650433257508) (lf 42334217707533)) (node (lf 11745419407) (lf 8043618172535514284062) (lf 11745419407) (lf 11745419407)) (node (lf 52232104534031) (lf 17248190484) (lf 52232104534031) (lf 52232104534031)) (node (lf 1892519) (lf 7231871351402665394188) (lf 1892519) (lf 1892519))) (node (node (lf 46732801187861) (lf 3490121) (lf 7748524317148222898218) (lf 46732801187861)) (node (lf 16711622837) (lf 9297969755648862617644) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 1044926383820439590) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734799) (lf 8560235084195285319694) (lf 17114734799) (lf 17114734799))) (node (node (lf 8117414157133615939724) (lf 3228023) (lf 9076897073632771997770) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 8855392020763685584954) (lf 17114325151) (lf 17114325151)) (node (lf 16711885001) (lf 1044950569250865185) (lf 16711885001) (lf 16711885001)) (node (lf 113039213253971786519593014) (lf 9224480003735157653524) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 97318121824421) (lf 7822194189957278826520) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 141302814277665) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6375989279) (lf 7305658325498614562824) (lf 6375989279) (lf 6375989279)) (node (lf 1153060609606975676) (lf 7231871359099246788634) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 25840603766799) (lf 3260711) (lf 9224317882944665042980) (lf 25840603766799)) (node (lf 16174686381) (lf 9372080983420424912926) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 141302814277654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13282160193960348811304) (lf 134149814779916) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447049751) (lf 3391829) (lf 115461874925636) (lf 47832447049751)) (node (lf 138001528610971) (lf 8855355984270085161004) (lf 138001528610971) (lf 138001528610971)) (node (lf 9003002018649834406084) (lf 1157560355573907498) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584161873) (lf 8559982885914686996500) (lf 7584161873) (lf 7584161873))) (node (node (lf 8191210140627843104910) (lf 3416479) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 9298077857433082495048) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357961242) (lf 6124949611188743929864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 1125990074983677974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8560118009301034107016) (lf 6641584557038233780252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 1157536164036034568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 761945) (lf 127552476479496) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 111061009776666) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9346855575561) (lf 3359031) (lf 137450094542886) (lf 9346855575561)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1157552657918656538) (lf 14027432137) (lf 14027432137)) (node (lf 9150634525732254580904) (lf 9224038647673139658766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3959660571) (lf 3473761) (lf 127557442535506) (lf 3959660571)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 103367511432038939215052822) (lf 15570313320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 64329148440629) (lf 9002758786880050085908) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99517413531813) (lf 6346391609265000529936) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295834821) (lf 9298140910026889052236) (lf 14295834821) (lf 14295834821)) (node (lf 9224371956933029675210) (lf 81372987424776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732068443) (lf 13153894422) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 3020251173) (lf 9297996768450533867548) (lf 3020251173) (lf 3020251173)) (node (lf 119860593524939) (lf 10805673996) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777825) (lf 78074720927756) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 8560235090792355086362) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1351817) (lf 3326217) (lf 9224416956638909235226) (lf 1351817)) (node (lf 3020201997) (lf 8043708243428550230044) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 1157533965281181708) (lf 44535388921925) (lf 44535388921925)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183))) (node (node (lf 44533509398537) (lf 3391803) (lf 9076680881059448520742) (lf 44533509398537)) (node (lf 65424633159703) (lf 8855355982071061905448) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 11006148641) (lf 16174948497) (lf 16174948497)) (node (lf 876619) (lf 6272586617472006963214) (lf 876619) (lf 876619))) (node (node (lf 50031738740763) (lf 3195235) (lf 135255500439656) (lf 50031738740763)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068499) (lf 16778215457) (lf 135804653068499) (lf 135804653068499)) (node (lf 13724936103172250681428) (lf 7453250299084138692628) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12148121765) (lf 6862963493724590800912) (lf 12148121765) (lf 12148121765)) (node (lf 15369674949) (lf 9372062994310682837068) (lf 15369674949) (lf 15369674949)) (node (lf 6241869909) (lf 8559955857719852957704) (lf 6241869909) (lf 6241869909)) (node (lf 69827243499579) (lf 16375513110) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11342585993) (lf 3358995) (lf 9076563786369625047076) (lf 11342585993)) (node (lf 34637770711055) (lf 7600833264370896437278) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1157532865903755278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274567) (lf 6125012663782550487052) (lf 7047274567) (lf 7047274567))) (node (node (lf 679963) (lf 3293509) (lf 115460130095146) (lf 679963)) (node (lf 3825639449) (lf 9297942734051098345516) (lf 3825639449) (lf 3825639449)) (node (lf 14363033811) (lf 765703206922960934) (lf 14363033811) (lf 14363033811)) (node (lf 8389533741) (lf 115458251046926) (lf 8389533741) (lf 8389533741))) (node (node (lf 51129237069837) (lf 3408241) (lf 9076707920249398837318) (lf 51129237069837)) (node (lf 8523341871) (lf 9298140897932261146678) (lf 8523341871) (lf 8523341871)) (node (lf 5973385241) (lf 945864782056669254) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200178887) (lf 9372026973210245202010) (lf 126458200178887) (lf 126458200178887)) (node (lf 14832738461) (lf 7748326140072920563720) (lf 14832738461) (lf 14832738461)) (node (lf 8389615733) (lf 1108019656671526934) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 10537279629) (lf 3473695) (lf 7453376408669798318116) (lf 10537279629)) (node (lf 7583703087) (lf 7600977379558972555294) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 1157562553120800788) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642343) (lf 93467883945996) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136348821) (lf 3260747) (lf 9076707904856236048426) (lf 117110136348821)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 134704738771155) (lf 1157560355305472038) (lf 134704738771155) (lf 134704738771155)) (node (lf 15772278959) (lf 765693303332192276) (lf 15772278959) (lf 15772278959))) (node (node (lf 52228882915351) (lf 3424633) (lf 9224471042715391262824) (lf 52228882915351)) (node (lf 1056817) (lf 9298140900131284402234) (lf 1056817) (lf 1056817)) (node (lf 51133398278219) (lf 1108000965712068690) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204444672183) (lf 891797393312530454) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 128104984289447) (lf 9298077831044803428376) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 666607520298729480) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967070879) (lf 7231889363602151653384) (lf 14967070879) (lf 14967070879)) (node (lf 14093889002893577470046) (lf 9224119719063502241818) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 1216014783430770703) (lf 3162411) (lf 93469628776486) (lf 1216014783430770703)) (node (lf 64325524299813) (lf 8855211866882985787432) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 1157518573057687578) (lf 5436465169) (lf 5436465169)) (node (lf 132506789388457) (lf 8560172032700990390284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84628054252200188107210760) (lf 3424599) (lf 111063962566726) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 8855364991469339918380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003002018649834291348) (lf 13288611910) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16174948529) (lf 7305649324896429572116) (lf 16174948529) (lf 16174948529))) (node (node (lf 270361) (lf 3359103) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 9150666034429723279432) (lf 2105505) (lf 2105505)) (node (lf 121510733439131) (lf 7748263089678137262088) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554777) (lf 945847186716147734) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102816082665643) (lf 6715398554930970476572) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1157503178955145228) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 7748515291257270468616) (lf 1827037) (lf 1827037)) (node (lf 2105593) (lf 137449289236506) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1613965) (lf 3260685) (lf 91270471270436) (lf 1613965)) (node (lf 846773498580123812) (lf 8855419025868775440412) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 1157552656979132428) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925349) (lf 7305577262904345001996) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429036952849055752) (lf 3350935) (lf 8560235097389424853030) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 9150566937645734903848) (lf 135802505322663) (lf 135802505322663)) (node (lf 63227757764691) (lf 1157532867380150308) (lf 63227757764691) (lf 63227757764691)) (node (lf 7181262891) (lf 9224065669270903930894) (lf 7181262891) (lf 7181262891))) (node (node (lf 120409073885339) (lf 3342691) (lf 137455463252086) (lf 120409073885339)) (node (lf 16980091053) (lf 9298077846437966217268) (lf 16980091053) (lf 16980091053)) (node (lf 999917878962176198) (lf 1157536168062566468) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139104933028053) (lf 9076563777573532024852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1324114368627277863) (lf 8043555114444149587984) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 56630151028807) (lf 9372081009808703979598) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389369941) (lf 747672307484508168) (lf 8389369941) (lf 8389369941)) (node (lf 114248139087094465260372026) (lf 945863679390810134) (lf 114248139087094465260372026) (lf 114248139087094465260372026)))) (node (node (node (lf 92919001391241) (lf 3473689) (lf 111061680865316) (lf 92919001391241)) (node (lf 11879702695) (lf 6862999530218191224862) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 1157560353694859278) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 6912794663) (lf 6272631652368769122316) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704458261) (lf 3227975) (lf 137450362978346) (lf 5704458261)) (node (lf 8120639513) (lf 7527082324569524437036) (lf 8120639513) (lf 8120639513)) (node (lf 51132995625029) (lf 17248337958) (lf 51132995625029) (lf 51132995625029)) (node (lf 1639378441600843820) (lf 137448483930126) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 85837127663781805736230924) (lf 3506545) (lf 9224317901636362715206) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 14564384981) (lf 1157560357452955718) (lf 14564384981) (lf 14564384981)) (node (lf 69827109511223) (lf 7748542319452104507412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 57727649128485) (lf 7526983234382605828120) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 9372063014101892137072) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376087631) (lf 90169080578056) (lf 6376087631) (lf 6376087631)) (node (lf 8389566525) (lf 7231862351899992031258) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 112711552868493) (lf 3195173) (lf 9224263839749136498724) (lf 112711552868493)) (node (lf 7583703057) (lf 8043744273325080887326) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 270358) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500754985) (lf 9002776796880513089548) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3691192343) (lf 3539277) (lf 9076743933653255077930) (lf 3691192343)) (node (lf 67624193450027) (lf 8043681230626878980140) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510330785941) (lf 11409563690) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144046262452797646) (lf 1125981278890541076) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 52228882882575) (lf 3539321) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 9372026955618059157562) (lf 1564849) (lf 1564849)) (node (lf 67626341195851) (lf 1157560359734657128) (lf 67626341195851) (lf 67626341195851)) (node (lf 1144050661371723958) (lf 11006148630) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 128104447385737) (lf 6346391615862070296604) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 747672313591545864) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587343) (lf 8560054936911655288840) (lf 17114587343) (lf 17114587343)) (node (lf 14093889002893308837950) (lf 7748398207562563272730) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 113811198828687) (lf 3309867) (lf 107763280150566) (lf 113811198828687)) (node (lf 93091568025198314593222676) (lf 9150404808059149271080) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965257) (lf 17248239642) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803273) (lf 9076689873965052117004) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 972878685320454292) (lf 3391835) (lf 135253218738246) (lf 972878685320454292)) (node (lf 4094124085) (lf 8855419034664868462636) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003847) (lf 13557047370) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679251) (lf 9002749779680795328532) (lf 7852679251) (lf 7852679251))) (node (node (lf 1319065) (lf 3473791) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 9372062992111659581512) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356819) (lf 78074452492296) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445854497302812229816) (lf 1125991174495322134) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128655344107691) (lf 6863008536317934354460) (lf 128655344107691) (lf 128655344107691)) (node (lf 12175328519692063703115) (lf 725164211797442572) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1826977) (lf 8560199052099731406856) (lf 1826977) (lf 1826977)) (node (lf 3252619) (lf 9076680874462378754074) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 882795696851353736) (lf 3244303) (lf 9076545771971115532324) (lf 882795696851353736)) (node (lf 846773498580074636) (lf 9298239962830412316700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5167947789) (lf 1157506477624295438) (lf 5167947789) (lf 5167947789)) (node (lf 15638241477) (lf 9002677717688710758412) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252850316) (lf 3473729) (lf 9003056034351061729318) (lf 7674638256168252850316)) (node (lf 135252279746726) (lf 9372026945722454507560) (lf 135252279746726) (lf 135252279746726)) (node (lf 7718215763) (lf 1157540563961659428) (lf 7718215763) (lf 7718215763)) (node (lf 16846250187) (lf 91268994875406) (lf 16846250187) (lf 16846250187))) (node (node (lf 981886983952629915) (lf 3342697) (lf 9002902928456405270596) (lf 981886983952629915)) (node (lf 4228341815) (lf 9372026952319524274228) (lf 4228341815) (lf 4228341815)) (node (lf 1108007568553951430) (lf 1044942876494856260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 115458653700116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875314855) (lf 7822320286348798918672) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229559387750471) (lf 9372081013107238862932) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8389369885) (lf 909801896485765128) (lf 8389369885) (lf 8389369885)) (node (lf 139105067032763) (lf 945864778902454294) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1155085) (lf 3391773) (lf 135250937036836) (lf 1155085)) (node (lf 11745452175) (lf 8043600158137004769310) (lf 11745452175) (lf 11745452175)) (node (lf 44535523106831) (lf 9932382228) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257831) (lf 7748371178268217606156) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 3408201) (lf 9076680883258471776298) (lf 29139004497941)) (node (lf 12416639129) (lf 8043591158634331406380) (lf 12416639129) (lf 12416639129)) (node (lf 64327403610181) (lf 891803994342080550) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175161551) (lf 9002893891570336563214) (lf 16175161551) (lf 16175161551))) (node (node (lf 6936696433977169445004) (lf 3309941) (lf 9076743951245441122378) (lf 6936696433977169445004)) (node (lf 17114325175) (lf 9371864826031473524794) (lf 17114325175) (lf 17114325175)) (node (lf 14564368585) (lf 1157559258209747018) (lf 14564368585) (lf 14564368585)) (node (lf 69826975162455) (lf 9224416953340374351892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 89464347790445215167578120) (lf 7379454317788934766616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729259986953) (lf 141298384551969) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604055) (lf 6272640657369000624136) (lf 8523604055) (lf 8523604055)) (node (lf 139105067049149) (lf 9224110711864247484442) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 112711552966797) (lf 3326245) (lf 8560235096289913225252) (lf 112711552966797)) (node (lf 16174686383) (lf 9371927861033094037534) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 141300532297750) (lf 122609439662223) (lf 122609439662223)) (node (lf 66527500509225) (lf 111060070252556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47832447000599) (lf 3227987) (lf 9224480015829785559082) (lf 47832447000599)) (node (lf 138001394393259) (lf 9371846803936382615596) (lf 138001394393259) (lf 138001394393259)) (node (lf 134704738771141) (lf 1157540564364312618) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262184165550) (lf 7231817312605183361044) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 122606218076303) (lf 3277179) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 7822338331533634011208) (lf 1548465) (lf 1548465)) (node (lf 67626072694811) (lf 1157562559697469558) (lf 67626072694811) (lf 67626072694811)) (node (lf 2039929) (lf 945846087204503574) (lf 2039929) (lf 2039929))) (node (node (lf 8560081976655523119240) (lf 8043492070646436053020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 882794046778015752) (lf 128106595131529) (lf 128106595131529)) (node (lf 778329) (lf 108860778528776) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 9224137733462011756570) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 927837191354318991) (lf 3391797) (lf 127554489745446) (lf 927837191354318991)) (node (lf 1098979476296204436) (lf 9150422822457658785832) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14027448521) (lf 1157536165243994138) (lf 14027448521) (lf 14027448521)) (node (lf 9150666052579048063176) (lf 9076842996352382992396) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080612379) (lf 3375457) (lf 134153975529546) (lf 2080612379)) (node (lf 4094074909) (lf 9298239971626505338924) (lf 4094074909) (lf 4094074909)) (node (lf 65426780905495) (lf 14093918290) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 7305658332095684329492) (lf 2007157) (lf 2007157))) (node (node (lf 160531650773029) (lf 5829873768000938803216) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 9298122895628379537484) (lf 178126521466949) (lf 178126521466949)) (node (lf 120410684874907) (lf 5682263782215928414216) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827377979507) (lf 909820588183601174) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 3288703019) (lf 8043618171436002656284) (lf 3288703019) (lf 3288703019)) (node (lf 120410416455883) (lf 1157516373094875148) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 9076743914961557405704) (lf 1810593) (lf 1810593)) (node (lf 3449251) (lf 9002902905366661087258) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926016521) (lf 3440913) (lf 7453250307880231714852) (lf 40134926016521)) (node (lf 26941189316623) (lf 6420241643651337650206) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849541) (lf 1157518572252381198) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 9395421196) (lf 15369543845) (lf 15369543845))) (node (node (lf 221205) (lf 3178821) (lf 9224480013630762303526) (lf 221205)) (node (lf 3825655849) (lf 6641611587432091074604) (lf 3825655849) (lf 3825655849)) (node (lf 7718264915) (lf 1157559255659610148) (lf 7718264915) (lf 7718264915)) (node (lf 8389484621) (lf 93468018163726) (lf 8389484621) (lf 8389484621))) (node (node (lf 15944730714125) (lf 3309933) (lf 9076897070334237114436) (lf 15944730714125)) (node (lf 4228309039) (lf 9150485880549023481910) (lf 4228309039) (lf 4228309039)) (node (lf 8120901719) (lf 1157560357318737988) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982748852) (lf 137448886583316) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 126456052433063) (lf 9371864802941729341456) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575865450695) (lf 9298276023513268551766) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14832804045) (lf 6272586614173472079880) (lf 14832804045) (lf 14832804045)) (node (lf 1144052860663316666) (lf 945866977925742614) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 42334217805837) (lf 3522845) (lf 8560172045895129923620) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 8855274911780210950174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423588720623686) (lf 1157532866306408468) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16577781959) (lf 7305658327697637818380) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147957909) (lf 3539273) (lf 9076689890457726533674) (lf 12147957909)) (node (lf 12416524441) (lf 9371756731943835041836) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 1044926381672955942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114734767) (lf 9002956941965119864846) (lf 17114734767) (lf 17114734767))) (node (node (lf 8117414157133615890572) (lf 3252619) (lf 9003056058540317540434) (lf 8117414157133615890572)) (node (lf 516153) (lf 8043744288718243676218) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 1044950573076250706) (lf 14564270233) (lf 14564270233)) (node (lf 113039213253971786519461942) (lf 738675003700232214) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 101716168335525) (lf 7527055291976643887128) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 137449759055994) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523603999) (lf 7748380183268449107976) (lf 8523603999) (lf 8523603999)) (node (lf 1153060609606779068) (lf 7305658335394219212826) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 43432789811215) (lf 3309863) (lf 9003056033251550101540) (lf 43432789811215)) (node (lf 11879653521) (lf 6641602578033813061672) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 134151224066070) (lf 1712209) (lf 1712209)) (node (lf 13282196222757367775272) (lf 135249326424076) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1253401) (lf 3424597) (lf 127556503011396) (lf 1253401)) (node (lf 138001260044443) (lf 9150503889449974857772) (lf 138001260044443) (lf 138001260044443)) (node (lf 8117540287063797563540) (lf 1157562554597195818) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161841) (lf 9224065672569438814228) (lf 7584161841) (lf 7584161841))) (node (node (lf 999903581619609742) (lf 3441021) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515681) (lf 9371864833728054919240) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357895706) (lf 6272523563778688778248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 765703198936973334) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1157540562082611208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 761937) (lf 134149546344456) (lf 761937) (lf 761937)) (node (lf 1056889) (lf 115459056353306) (lf 1056889) (lf 1056889)))) (node (node (node (lf 26939175854093) (lf 3522871) (lf 7305793449980110340134) (lf 26939175854093)) (node (lf 31339772698647) (lf 7600959370658021179432) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 1157559254988521498) (lf 16174948557) (lf 16174948557)) (node (lf 9150666052579047833768) (lf 738668406630432782) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6107144219) (lf 3490145) (lf 134154512400466) (lf 6107144219)) (node (lf 12685107381) (lf 8043618181331607306286) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 17248878696) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 9076545763175022510100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11611218085) (lf 6862900443329807499280) (lf 11611218085) (lf 11611218085)) (node (lf 15369576645) (lf 9150666036628746534988) (lf 15369576645) (lf 15369576645)) (node (lf 8191345281055680184474) (lf 7231790284410349322248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732068411) (lf 13288128534) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 4094009387) (lf 9371783744745506291740) (lf 4094009387) (lf 4094009387)) (node (lf 128656686547147) (lf 9396297740) (lf 128656686547147) (lf 128656686547147)) (node (lf 2105553) (lf 7231763265011608305676) (lf 2105553) (lf 2105553)) (node (lf 3383707) (lf 9002956948562189631514) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1613961) (lf 3178765) (lf 9224470999834437779482) (lf 1613961)) (node (lf 97318390292645) (lf 9298086840443081441308) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 1157536164304470028) (lf 5436448843) (lf 5436448843)) (node (lf 942187) (lf 6124985642184786214924) (lf 942187) (lf 942187))) (node (node (lf 82209907356971112272592904) (lf 3473723) (lf 7748524314949199642662) (lf 82209907356971112272592904)) (node (lf 11437512784544570728470) (lf 9298077839840896450600) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8855378520966094717072) (lf 11006910500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 876587) (lf 84671925010446) (lf 876587) (lf 876587))) (node (node (lf 6107389979) (lf 3228003) (lf 137454523727976) (lf 6107389979)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 135804116164807) (lf 17249026170) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681396) (lf 7748398204264028389396) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1026919682631073957) (lf 7379472327789397770256) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964864197) (lf 9372081008709192351820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6241869901) (lf 9076464691784659927048) (lf 6241869901) (lf 6241869901)) (node (lf 67627683373115) (lf 16509747222) (lf 67627683373115) (lf 67627683373115)))) (node (node (node (lf 13490069641) (lf 3391763) (lf 9224137738959569895460) (lf 13490069641)) (node (lf 11142112670088899641358) (lf 8043555122140730982430) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 936861435992506508) (lf 1157540562485264398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7047274535) (lf 84671790792716) (lf 7047274535) (lf 7047274535))) (node (node (lf 1234031379621265428) (lf 3342661) (lf 127554758180906) (lf 1234031379621265428)) (node (lf 8120639541) (lf 6715425585324827770924) (lf 8120639541) (lf 8120639541)) (node (lf 14631469267) (lf 1157518573862993958) (lf 14631469267) (lf 14631469267)) (node (lf 7583932461) (lf 127552879132686) (lf 7583932461) (lf 7583932461))) (node (node (lf 85835946946058649289785356) (lf 3441009) (lf 8560235114981610897478) (lf 85835946946058649289785356)) (node (lf 8523341855) (lf 9150666024534118629430) (lf 8523341855) (lf 8523341855)) (node (lf 8120901705) (lf 1157540566243360838) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511283) (lf 9076680871163843870740) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 57727112241189) (lf 7526974227183351070744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9298276025712291807322) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 8559982879317617229832) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084797) (lf 1126034055449444374) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11611021453) (lf 3490079) (lf 7748524313849688014884) (lf 11611021453)) (node (lf 7583703085) (lf 7896125284738862252062) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 90170758299670) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454243913) (lf 7231889365801174908940) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295670933) (lf 3293515) (lf 9224281857446180896810) (lf 14295670933)) (node (lf 33539064422427) (lf 8855274919476792344620) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311307530389) (lf 1157562554328760358) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114652879) (lf 9932292116) (lf 17114652879) (lf 17114652879))) (node (node (lf 34636696870927) (lf 3449251) (lf 9224480056511715786868) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9371927876426256826426) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978075) (lf 1157560358258262098) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775308983) (lf 1044919782924828694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101716168335497) (lf 9371864807339775852568) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1157506477221642248) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038159) (lf 7305676339897124077576) (lf 14967038159) (lf 14967038159)) (node (lf 14093889002893577470014) (lf 93468823470106) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 96217938927759) (lf 3195179) (lf 7231889380094826070054) (lf 96217938927759)) (node (lf 64324987297813) (lf 7822230227550390878248) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 10335035418) (lf 5436448841) (lf 5436448841)) (node (lf 136904835899593) (lf 7748524300655548481548) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84628054252200188107194376) (lf 3490135) (lf 115462009143366) (lf 84628054252200188107194376)) (node (lf 1126003273486385306) (lf 9298086849239174463532) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1761367) (lf 17248600134) (lf 1761367) (lf 1761367)) (node (lf 1153054011328954544) (lf 7453223277486374420500) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9298239987019668127816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 121510733373595) (lf 8559919828922833928200) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 1044926379994693654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 129204361732267) (lf 6862972507520915324956) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 666609719321985036) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 8560172030501967134728) (lf 1827033) (lf 1827033)) (node (lf 2105585) (lf 7305793443383040573466) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1351829) (lf 3293453) (lf 7231871364596804927524) (lf 1351829)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6241755211) (lf 1157559254048997388) (lf 6241755211) (lf 6241755211)) (node (lf 1925351) (lf 7453151215494289850380) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3375425) (lf 9002956955159259398182) (lf 79724190736521)) (node (lf 104465954168998) (lf 9298140890235679752232) (lf 104465954168998) (lf 104465954168998)) (node (lf 5839167571) (lf 1157533966891794468) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 90169483231246) (lf 2056427) (lf 2056427))) (node (node (lf 120409073901723) (lf 3178857) (lf 7453376426261984362564) (lf 120409073901723)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 1108007568621101266) (lf 945863679390810145) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104933028021) (lf 107762072190996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1324114369164148775) (lf 8855211853688846254096) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 12027736550504854519879) (lf 9298140914424935563348) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6241820701) (lf 765686706262425608) (lf 6241820701) (lf 6241820701)) (node (lf 140204713140459) (lf 1044942872669356054) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110511187435657) (lf 3490073) (lf 115459727441956) (lf 110511187435657)) (node (lf 11879702671) (lf 8043591150937750011934) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 141297176461332) (lf 1695823) (lf 1695823)) (node (lf 1908967) (lf 90169349013516) (lf 1908967) (lf 1908967))) (node (node (lf 3557007381) (lf 3260743) (lf 7453367404769078444074) (lf 3557007381)) (node (lf 94300641405253634983526424) (lf 7600869300864496861228) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 64327135158341) (lf 882796797234806822) (lf 64327135158341) (lf 64327135158341)) (node (lf 1639371844128178220) (lf 7305793436785970806798) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 86322065875085) (lf 3539313) (lf 9003056051943247773766) (lf 86322065875085)) (node (lf 17114325179) (lf 8043699252721969889338) (lf 17114325179) (lf 17114325179)) (node (lf 14564384969) (lf 1157562556476244038) (lf 14564384969) (lf 14564384969)) (node (lf 66528440148023) (lf 9002956945263654748180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31338833158153) (lf 8043492068447412797464) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 9372081028500401651824) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604059) (lf 7231862342004387381256) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792889672658288700) (lf 7305649328194964455450) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11611119757) (lf 3227941) (lf 7748542328248197529636) (lf 11611119757)) (node (lf 11879702701) (lf 8855419026968287068190) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 1318934) (lf 14966972619) (lf 14966972619)) (node (lf 66528037642313) (lf 9224137725765430362124) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5838675991) (lf 3359055) (lf 9224317886243199926314) (lf 5838675991)) (node (lf 67624193450011) (lf 8855337969871575646252) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704470319301) (lf 17248370730) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262452797614) (lf 6051225691885624573972) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 9298276008120105762874) (lf 1564833) (lf 1564833)) (node (lf 67626341195803) (lf 1157562558757945448) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144050661371592886) (lf 882795691481792534) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 128104984289417) (lf 6641539521041959993372) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 1157518571849728008) (lf 128106595147913) (lf 128106595147913)) (node (lf 14966972575) (lf 9076563770976462258184) (lf 14966972575) (lf 14966972575)) (node (lf 17114816759) (lf 8560054946807259938842) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 95668115996815) (lf 3326251) (lf 108862791794726) (lf 95668115996815)) (node (lf 846777897163456660) (lf 7379535391378320605224) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436416017) (lf 1157532866709061658) (lf 5436416017) (lf 5436416017)) (node (lf 136905372803241) (lf 8560235083095773691916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 972878685320454280) (lf 3490139) (lf 137452242026566) (lf 972878685320454280)) (node (lf 4094124061) (lf 9150566939844758159404) (lf 4094124061) (lf 4094124061)) (node (lf 47834326425623) (lf 17248632906) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255365235) (lf 9076536755975767752724) (lf 8255365235) (lf 8255365235))) (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 9372081006510169096264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 122610245066907) (lf 7231763262812585050120) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854497302006923448) (lf 11408850966) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128655344124075) (lf 8043600157037493141532) (lf 128655344124075) (lf 128655344124075)) (node (lf 1486246156383649867) (lf 1157509776025010188) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1810649) (lf 9224281838754483224584) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 9224254827052323602458) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 93469494558756) (lf 1122313)) (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 141296773808142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241445) (lf 9224038646573628030988) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850312) (lf 3506497) (lf 9076843010646034153510) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 9298275998224501112872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 63228026216531) (lf 1044925284308811812) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250155) (lf 7231871352502177021966) (lf 16846250155) (lf 16846250155))) (node (node (lf 119859250954395) (lf 3178861) (lf 8560235113882099269700) (lf 119859250954395)) (node (lf 4228341807) (lf 9372080995515052818484) (lf 4228341807) (lf 4228341807)) (node (lf 1777753) (lf 1157552660737228868) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 127553281785876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981531660455) (lf 9150485859658302554128) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468229559387799623) (lf 8855419057754612645974) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 14832853205) (lf 945830694041600008) (lf 14832853205) (lf 14832853205)) (node (lf 140204578660539) (lf 1044943972181000214) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 24740957921293) (lf 3440925) (lf 137449960325156) (lf 24740957921293)) (node (lf 105015105872015) (lf 7600896314765679738910) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 10805739540) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023655) (lf 8560027917512914272268) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 3424585) (lf 9224254835848416624682) (lf 46731190542357)) (node (lf 16711622839) (lf 8855247897879028072492) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 945847186716147745) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175161519) (lf 9076680867865308987406) (lf 16175161519) (lf 16175161519))) (node (node (lf 8117288054694580748428) (lf 3342709) (lf 9224317903835385970762) (lf 8117288054694580748428)) (node (lf 12819226783) (lf 8043708259921224646714) (lf 12819226783) (lf 12819226783)) (node (lf 16711885013) (lf 1157560357721391178) (lf 16711885013) (lf 16711885013)) (node (lf 69826975031351) (lf 9076897043945958047764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 89464347826477860678582280) (lf 6641602569237720039448) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120437257) (lf 141300398063649) (lf 44535120437257) (lf 44535120437257)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815)) (node (lf 139104664395965) (lf 6272640667264605274138) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 918828892453732493) (lf 3162407) (lf 9002956954059747770404) (lf 918828892453732493)) (node (lf 11879686313) (lf 9298239963929923944478) (lf 11879686313) (lf 11879686313)) (node (lf 13893165199) (lf 115457378631702) (lf 13893165199) (lf 13893165199)) (node (lf 13282196226605860044872) (lf 115458116829196) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3691241495) (lf 3277139) (lf 108864805060676) (lf 3691241495)) (node (lf 138001394393243) (lf 7600977387255553949740) (lf 138001394393243) (lf 138001394393243)) (node (lf 134705007206597) (lf 1157552658992398378) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144042963649282222) (lf 7305604288900155785236) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 999887088878043278) (lf 3375485) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1548449) (lf 8855355999663247949896) (lf 1548449) (lf 1548449)) (node (lf 67626072629275) (lf 5460866824533992112136) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528440393833) (lf 1044925280483049494) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8560118005452542083208) (lf 9297870667660967264284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 1157532865501102088) (lf 128107132035209) (lf 128107132035209)) (node (lf 778321) (lf 111059801817096) (lf 778321) (lf 778321)) (node (lf 2105473) (lf 107762474844186) (lf 2105473) (lf 2105473)))) (node (node (node (lf 113261375897743) (lf 3424565) (lf 134151559610406) (lf 113261375897743)) (node (lf 1098981675319459988) (lf 9297996775047603634216) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16174948559) (lf 945844442769276954) (lf 16174948559) (lf 16174948559)) (node (lf 9150666052579048063144) (lf 81373390077966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 32437673631771) (lf 3408225) (lf 135253487173706) (lf 32437673631771)) (node (lf 8389107765) (lf 9372026947921477763116) (lf 8389107765) (lf 8389107765)) (node (lf 103367511432038939215151174) (lf 17248698450) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415253) (lf 7748380189865518874644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 160532187643941) (lf 6862891436130552741904) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 8855419052257054507084) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003407855771) (lf 6124985639985762959368) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827377979483) (lf 945849385739436054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33538124898341) (lf 8855274910680699322396) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314784459) (lf 1157518572118163468) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777873) (lf 9224317867551502254088) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 9224263834251578359834) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926082057) (lf 3457297) (lf 7748398213060121411620) (lf 40134926082057)) (node (lf 34637770743847) (lf 6641602572536254922782) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 9529729038) (lf 112713566560397) (lf 112713566560397)) (node (lf 1099005867796758692) (lf 882782497342144524) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 679957) (lf 3195205) (lf 107763548586026) (lf 679957)) (node (lf 3825655833) (lf 7527055302971760164908) (lf 3825655833) (lf 3825655833)) (node (lf 12470512453668972429395) (lf 1157560355171254308) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8389484589) (lf 107761669537806) (lf 8389484589) (lf 8389484589))) (node (node (lf 33537051025429) (lf 3342701) (lf 9224471022924181962820) (lf 33537051025429)) (node (lf 4228309023) (lf 8043699250522946633782) (lf 4228309023) (lf 4228309023)) (node (lf 5973401625) (lf 1157562556342026308) (lf 5973401625) (lf 5973401625)) (node (lf 1135043461982617780) (lf 7305793440084505690132) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 117661570236615) (lf 9372081014206750490710) (lf 117661570236615) (lf 117661570236615)) (node (lf 16980353237) (lf 84671522357256) (lf 16980353237) (lf 16980353237)) (node (lf 1135045110511911098) (lf 1126015363751493654) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 1206988891270283277) (lf 3359007) (lf 9002893903664964468772) (lf 1206988891270283277)) (node (lf 3288719405) (lf 9150422816960100646942) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 1157552657516003348) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577781927) (lf 7748380185467472363532) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295441557) (lf 3162443) (lf 7748542331546732412970) (lf 14295441557)) (node (lf 16711622825) (lf 9371765739143089799212) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 1157552658723962918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16174932143) (lf 9076842997451894620174) (lf 16174932143) (lf 16174932143))) (node (node (lf 1302559) (lf 3277175) (lf 9076897078030818508882) (lf 1302559)) (node (lf 1056831) (lf 8855401027962940342330) (lf 1056831) (lf 1056831)) (node (lf 16711884953) (lf 1157552661676752978) (lf 16711884953) (lf 16711884953)) (node (lf 113038991888536552793096246) (lf 747682203089190934) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 92919941079177) (lf 7527091320773662916632) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 630578723279699976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070935) (lf 8560036922513145774088) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609204125884) (lf 8560036932408750424090) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 43433863553039) (lf 3326247) (lf 9076897052742051069988) (lf 43433863553039)) (node (lf 16174686377) (lf 7527046293573482151976) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 141303753916438) (lf 5436465229) (lf 5436465229)) (node (lf 136905372803303) (lf 137448349712396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13745439023113) (lf 3490133) (lf 134153572876356) (lf 13745439023113)) (node (lf 855787295844155546) (lf 9298077842039919706156) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9003002018649834406036) (lf 13154656324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577380161131920359472) (lf 6272631656766815633428) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 9150548940839411433544) (lf 2105529) (lf 2105529)) (node (lf 104576584816600607743361050) (lf 76974940848136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 113643749955258445145505848) (lf 11140382742) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1342130966160048171) (lf 6862963500321660567580) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8560262138234951729288) (lf 1157552656710696968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 729169) (lf 135249057988616) (lf 729169) (lf 729169)) (node (lf 1056881) (lf 127553684439066) (lf 1056881) (lf 1056881)))) (node (node (node (lf 44531361898509) (lf 3277113) (lf 7748515307749944885286) (lf 44531361898509)) (node (lf 65424767508519) (lf 8043681228427855724584) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 1157562553523453978) (lf 14027432081) (lf 14027432081)) (node (lf 9150666052578913616040) (lf 9529638926) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 50031738724379) (lf 3514795) (lf 135254024044626) (lf 50031738724379)) (node (lf 12685107373) (lf 9298077843139431333934) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415315) (lf 16375513121) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 93468420816916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905692598437) (lf 7526983229984559317008) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 9298239989218691383372) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224371956933029675162) (lf 7305577260705321746440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727731871803) (lf 13556596758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3020251149) (lf 7822320292945868685340) (lf 3020251149) (lf 3020251149)) (node (lf 128657491853515) (lf 882794047046451212) (lf 128657491853515) (lf 128657491853515)) (node (lf 1712289) (lf 8559928838321111941132) (lf 1712289) (lf 1712289)) (node (lf 3178761) (lf 9076743924857162055706) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p40867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x645ef48758fca1f845c287e7170221d4134928706b20d8c10a835f250700040ed4269801609a2940d1670c1121d6544865119f909b63f287e30e3909a60b887e50fc22e143f18b870fce2e042fe85f90be60d941b1835f06b209a4321864f0ca22d745449283133a4a040b39287042205ec58782f710ea04f45019289054e005c01989c70a5602d4073826d240620a243ac7e50fc22e1415387e3170e0bdc3f38b810ca22a243278b5d015209b443a87f310524a2c00b8033138e14ac073528b8c8617f42fc836306be4a261f081d90c824536349914ca50f1f843f38b810fc62e1c942c6a515c14a063f087e5170a1f9c5c082690ca22a243f18b870dfe4a02941c5fd06ca0d8c018809884d333f430b87e50fce49643f08269250306045874b718c2e1f9c3f28635038219da134c7e50fc6098c67e86170e3a1f843f18b870fca2e1415382f70dfe05c43eb826910ea1fcc4a187610a4646645b851538c12454c1f7527f86e249f68e28174818b1f943f08b850fc62e1c1af83590dea1bfc37e8b0f16e209e405480c50182280c4e381630b2a0bec096852b055a039c93dc83512b620a293cc7f7125149de1b18359030a000410a467f8fce1f946a58c9d039a19f633f860b0cf92f665ec8bd7075a2f7a93ac761077e2524939c92b117149c604b800101292ca6009800703b52c861b1835f03a600140ec4abf8ff6218a029c7e10fce2ca43f18b2b00a629cc3528abe80a717cc2fe87e10fc62cac3f38b290d462c8421686a500a62afa937c7e50fc6186438d526d8c5a49ae1ca926986e6499e8b888a8a4cb17e41af91eea4c7155c698526192b6256292fd15703c1497637e85230b1a1d8425f92091285496e92a8374a4b318bc33b52578fd2212c0bc5255914e494e8d98178a4a321bc0c751c590a6229647988a490ab21548e2837492bb251c4ae524f8ff620c2926c3712497182444e86d5929e240a369c6d50c1e1b4a924c5f906ca0d7c07652478fce1f945bc86a31741491631b86cca48718e41d25187881a461a52fc65114bd49062fe85f9001a00041f1523f90ae1ffe4a787fea3731f8c3f087990aee468a42fc85f23720e5291ec26702f148ee3f387e10c16183436652398fc2173430052378cde1dc291ac5890b5648ba919c25702f60742918c3470ebe483c449522fa41a04b290bc5eb0fc2485a916c7d90b0a1e14914c5e324521f22915c5e323ba48a64b288f4a44f05ac180832906cd48461989210a44b093c10846e78fce12043734bff97fe300c1b3522386ee167421252218fce1b9a90fc6930d9d22464488346a2ab18248aa81dea43311d490c8600a43b0fd4214521b90760b4c3fc8888a4330f0c22d521788b61a4436752158a3a4832909c7fb120148460c9828ea41f1fd44a2520d8bc620d44ad88f6a417332c093520992b6236a47ec7f911fa178a903c5e708b548161a391dd111e25964b38964a407256c43a5201868e21d44ad88908ce719cc3b851ff84ae0c140bd91fd97e62fc41b34ca19942328c1b351fb82da47bc2fc836690ef251c43b51f98d2e18428fbc6350c2103a60b680e8999720ec1a387f9112d329e6678ccb06cd32966528ca706cd47d634791eaa3e70fbc8c1d18303c147c60b6853d01dd47be0b680eea34f18248d3818ca3db453c46051eb8c7218428f4c69323cf18dc3084815927a20528f2c61d0c21478e34c8400a3c31f3c31b87529107259c44151df8d1e18423e6c7d90b721f328eec7d90f99476e4ad8834a3b31f7c36f8347125224ac44a51d78fb61f7c3564aff95fe22fa8eac93d12a5474e2f188eb12ce23d28e8c61b0c21238e4b388e2919f259c46751cf90ca245e4a78916a39b460c1f8516590ca2bfe3f489170d612a8e31b875094eb1f8c5518afe94e70d8c1ac8013001a0852537c7e70fca29d4537864f14e522c647988b08fdb1fb48b251cb842e078a8e4c22103c521be8ca88568fe31fc443751c790de0dc48e2c7f1114d470e34691c187e6460c0f151bfa2f60e4a8dec7f110bd46ee42f839723731fc4459481392a2204a8dac439236946de31687e70fca19d433b83a7033e0e4c0c688b111e62172593c7e70fca194c32a8b26a36b1a148c5d18b0c11230e49e88c2a3671fc442a51b183f605e48d7d19510c946b60cf865891b323cc46c48d79242235a8d5c3c50ce946a630491a790b2254448251a5834e05da8d1cc6d23430284629519f8fca1f848cec35f06a2466e147874ca33317e42f9800f002613928cbc4cf0e3546564a7884aa327253c40351918d0a463e3f783f0a2a7454c461518d8fca1f8c269871aa317242c552c8c707e52a8e3f387e3154a2a8a8c4c40b230f0fc48c2d17306e1460e43688c791e6231a8c0c40b07e11fbe46386090fde242a8bfc3f322fb0e5c8bdc8ab118145e6205917787e245d61ba9173917e45c64a7889c96071f943f085070e95023e0478072954b1f9c3f186a70d522c0a551caa50d462a8a3f5c8670fd621640c6516f850a063a8b6c11d008545ae2058374a2d318241cb9167920a22ae4a888aaa2cb21a40f051638c1245540f15161927a21a28afc7ed22bb241c304515b8fd621640c851598a1a1d2a8abc60922ab21a48a9c93d120d4546433914f92a221628a6c7e70fc208cc367514b88da092c32986dea2930d8c1af819303a5) (ReplayFast.packedGroup 6 0x3b45f488351391014e06092a70fce1f842fe85f90be617ac1b2835f06b202a407689c9016a02dc58a8b9104de09cc30d8611085a133c57b805301aa2e6c1cd850c95ef0d7c1a8828f0c7e0a4a570c5430fc61f8457b47f98fce1f8c3f085eb06ca0d440ac8a590ff22e9407c8ae118fe2bde34a879895c31f8c3f087e7175e0d641a88ae0906b1f843f287e7175a0ab429587e3175e0bec2ca8163254e1f5c2fe836506c604a441a87f3105223dc07385e3002e020c9324ae18ee61dfc1718b4c8ff31f8c3f087e7175e0bec2ca8163254e17f42fc85f306ca0d7c57b91a1139203b4054929b025231f441d88750ff22584570842ca34303043f087e706a217ac1b28159019629626a0c7e70fc20044003837907022da45c892b325612bde05080c095c30bec2ca87d70be617ac37a8619232e4a5a060d2a717d61f843f392a706b20d8c060821515ee081462440c1800a03024acc9c70189030695787f3106a1f8c3f087e7175e16540b192a70fca2eb42fe836506c602644d088db1722256437a86ff162a3504947803715ee05ec8d08b6915c2030495851a18fc21f9c95787f311b646845c84d418fce1f8446d8b910bfa0d8c1b292a70132268441a85f90be60d7c05492b501e213944e48377018a00e495b49598fce1f8495787f311b62e444ac88350fc62ebc17d85950fae1ebc6a091a125694ade4e38bc102f6006454a52b58fc21f9c1b2835f0bf202a407889c9016a2c542fe8363254e02644d08b6915c24ad40bd803715ed35063b987e10fce17f41b18365254e02644d087e3175e0bec2ca81630be617ac9478129007203cc062842d06ee2da495884d909a215fc6a0855517494ac63f087e70bfa0d8c1b292a7013226842fc835f01e22f1c00d89c891b71f843f385fd06c60d9495380991342236c41a87e3175e16540b187e5175a17cc37e852325664a3c260803906d24ac2959c7e70fc217e41b2835f015202dc95952b58fc21f9c2fe836306ca4a9c04c89a10fc62ebc17d859502c617e41af812d178202a400d92b381e227228d0c7e10fce17f41b18365254e02644d092af0fe620d43f18baf05f616540b192b306ee031401c91a102554ace3f087e70bfa0d8c1b292a7013226842f98beb00724ac621680c4a55f1f8c3f087e7175e058c95387e5175a1f5c2fe85f90be60d941b1882912864abc58a92b1139214ac15680e501c6005c05480b701322e444d0801900362a545b492b502f62bdc95b83e32566139295bc3770d52031295ac7d706c60d7c1ac827903b64ace37a86430ec14abe3f087e50fce2eb441492af13924ac6924836306be0d641a8800323f54abe15381630a5602d4071528d82ca4a328cbc7e50fc6465a956c94710554aae2fe836506c601ac04b52a984de09b2953d2990fce1f843f18baf0fca2eb41b1835f06b2002c004800104de2c5437f8d0104da184c92081db15c14a4e9498d2aa54b224c1a352a38c2a19d290fc7e70fc218e490f52a18fce1f842fe92170da54a7e0b280e7011a4a7641589471039237e3fc88dea5371f8c3f087e7175e1f945d686fd0dfe2e440608b1490fb1fec43e487b92ce21ea94cc36306be0d641a8800123f54a5e2bf87730f5d4836906812aa52b23fc417529397c20ebc68d4b858ca62e12948c7e70fc218ec11d86cea51f0bec0964bd9854e1d82580cb0117b2342c1da8d16a50b1f9c3f2819f0ca219f46a54a838fce1f84541864f25092a0e3f387e115062da2943c651250d2c3e2f180890fee23ea40fc82b128e23e23fbc7f7103d25763fd88f0907f259c41f480792ba23723f4c8bf0fd2201c021487590ea000c587528d81ce49ec096493992a224e269bc27b0e812c065ec83b916012c3e9468d36938f1f9c3f187e1138e2c3c5d7528d8c261f943f1871d018e1c6a945c36306b208544e38b34a513098c38e52658132268269bc0c524ca34da942c655152934de1b1835f1a6e003c0ed4d378bfa17e41f187e50fc61f8457086a317622dbc4e58a899536193c5444bb39a3a102c69b4a838ca22a0a5c2c01d17bd2e063f187e10fca2ec43f38baf0bfa17e41f18b6f0c9e006c5ef4b5d8fca1f8c3f08bb10e5e2e7a59ac7e30fc21f9c5d7836306b20854587c6a715f5271e3f387e1138d2c061d78d2895c31f9c3f2867d0fc22eb44e48a9516d21954544c01f17bd271e35186a915ed26763f387e50bfa17e41b1835f03a20f6c31a867490eb13649374269a38a05da0f3c7e70fca18d40e58676818b09a43f087e3170e1f9c5c0836306b24a140f388750c8609a43f287e1170a1f8c5c387e717021f5c2fc836506be00d40008009018a2ecc07886a5138e2b8429582ad008e1d844ce894d049a11c40468a038ff6208a0f3c7e10fc62e1c3f38b81251a4a243f287e1170a0d941af80170bf24a3400480f1138e0ab4295816510ea0d8c134928b1512074431a87e3170e1f9c5c0824d00362d7433586a515c2013c50182fb03ce2c3c13686ff016a31020f3c35906c609a410688750c861f843f28b850fae0d7c13c86f50ec218444a281e703d21fd45808b3511260c5c1a3528d86c609a43f087e3170e1f9c5c0835925094a2e13487e10fc62e1c3f38b8106c60d649459285842a4a12945c7e1002e1f8c5c387e7170217e41b2835f001203c44e38019251326740239284a50f)) (q (ReplayFast.packedGroup 6 0x30ac6148757185924a626d84af1729208e00787e30fc20d942fe83631046268c00280969047001441148638c7a2c0a411c00b0fc21f8c1b2835f0bf203c44e58171029a061402985f306b204f45448a19016e02d45ca8b1709ca1874411803700722bec5c3817b06ee2a6c4e38a5890470da43f187e10fca2ec4029835f06a22f04411801916de2a6c1bb91ff12b10536431814d0022003c2fe87e30fc217cc2168b35170d053643187e10fc617f41b18365029a025c4d185f90be60d7c1ac80f1027a272c50c892900262084544cbe9178e01ec60a48638012053443148238a5611c412681670c9e006c04683bf104629e644d88bc92531f843f1836506be17e407889cb030a17f42f983db09ca2dbc5ca801b016e2f1a431c1850fc61f842fe85f9001a002c1ed867f25262dba0a6c7e30fc21f945d88053160a0532410c1850fc61f841b285f306be0d64054813d04f2286405a8b16829b1f8c3f087e517620534544814d170a2e6c1ea804b0fc21f8c5c489a302ce005c53c88ff104202345d6892f1136218c494892b129220bc3f28bb10fae2e9454d8033039a272c29580e70ec202a433f4bad80a61f5c36f4ba5806a1f8c3f085fd0be60d8c1ac81b902e210b410a8b8700762bea53cc14d17360f540258b8500a61f5c53c4b89804e05322efc0b70b1e4a32025c017030a1f8c3f087e51762014c1b285fd0bf217cc1b185df0bba11c423489a3170e0254018802f009a012c01a8a9b13962bec50c82ab05f24a3405b8b88973717f42fc814d000e0f625c8cc3f04f2099c58b4b8580a61f8c3f0824b049a2a6c01889a2942f06143f187e10bf217cc1b484bb170919fe0c287e30fc21f945d885f90be60d7c1ac827909ca12e658b8701172905363f187e116de005c0c283650bd60d440ae8a5b1722272c25c8d4b1852053462d44b98fc21f8c5c889cb16de005c3f387e50cfa073433f80030fc61f843f28bb1055a061402987d70bf217cc1af835904f22c5c25c8a1718820da405c8b848cff1f843f18b91139617ac1a8836502ba296c5b78017030a19fc624814d183512e63f187e10bd60d441b2815d14b6099c6178c15029b053425c423d88b608f43694b9186ca17e41af800301d912e60b087e30fc21f945d8852700a6193c23681850fae17e42f985eb055a034c5cf85130e4a1d7c4a289491296251c49588ff11f222e441785e3077e039c25c8369171302a45c2c4e517292da63f087e70da52d764968b4d91fe208252ac24d08e2022244ec37b24dd06161af8a55113a0d640c2800b25512d1e3f287e10c621d2a58ac9a3250e2a6a582c64f0ca22dbc0158a9a95130aac1568a9b0066272a50bc46d0c9e149c93a489d8c36184c5448619113a285a544c7e30fc21f945d8805306c60d7c920929900022dbc4e581db15111d3e595874f07352bde3098ae18c62184254ac8ff14f324b436f4a59970a2dba52ac0090309284e0fd8c98830b06144ac8a130fca18643f183810e35285e4ac8a138bfa27f62f9842c939318648cb439b8fc61f845ae89c9173d06161b18359073606124ecc961107723fc41d439f874a0e7c31983e2938f1f9c3f289d8830b22740c289c693b318cc33b4185830a09b24e4c0d518bd271e44e89a186be0d6495448db83d218423fcc7f9142627f408289d88ff31fe452180f9168d22761b183590c36085243ac377085920d66368d0705a2333a40dc2170da51fee3fd88488ffb014c3f287e116a2194453c47f981fe03dc52a47f58c3218422ebc2d103c1030631c86cc80a703043f087e70bfa0d9495385f306b2014c50b813d002210b2060c9590be64a9c1ac83650fc21f9c0298a17027a0d8c1cd4053a54e1f8c3f087e7175e1f945d685fd06ca0d8c1af835906a203042eb809923f626844e48053018a00e45e080df00322fa454a8875181e1bfc58a89c706c60d640bd821480a717f495380530be6350421245d7a54e014c2f985fd085203141ac8363138e001410a455f98ea10445f740c782c6175a029c7e30fc21f9c5d782fb0b2a1f945d685f906ca0d7c3fc80f3018e005c0298b910fe627242af80ec8fe7148c0b182ad016e175e073927b0251157e00180c680a7031c3fc87e70fc2014c5d28575254e17f42fc85f3000e137426d842d10e9031e3f387e10ff203cc2af80c71721157e3f087e50fce2eb41b1835106b20d7c8fd89c9055a14ac2fe8365254e02644d087e3175e0bec2ca81630fae17e437e80b711b604a43f988371052250c3fa80e70ec2237400d864309822da41b483e2818f1f843f3836306a20d641af80c123f627242fe8365254e02644d087f900a62e942ba80c716d2006c0518bdc84e722741ba40c78fca1f8c2fe85f90be60dec1f184dd09b6031c309871c80a71f9c3f080530b562e6c2fc85eb0b5a2e241a883650b6229640ae844d0a1a12243f18baf0b2a1fe407983e50bae016403489a100da2c14121881b0ffa23ac2af87730a86046c08b835905c21a64139481b81821f8c3f087e7175e0bec2ca816306c60d7c1ac8351103620cc0458129002e037c8fd89c880a7150c3fc811b022e150c570805284e74a9c2fe85f307fe350421640538ff203cc08d92a70bd60d941b1835906a20b8434c91e307fe014c139811302ba01b40f5839b801e0852139d2a70fce1f842fc836506be) (q (ReplayFast.packedGroup 6 0x29fe546864f14fd2e7e66a84ed19a52e6e1cb88ab10cd2e560fd81e09723102c8c84b8d89da3522148c63b05212e260238214970f05e436ac6090daa212a148c63905212e165c2926318f12e162aa855118e92a463f287e100a62ea43288a9097031f9c3f1805317461de45a04b6d85ba468a593d14f113d2c869258374963b10341ba478d8f1a254e8af8952852318dc1484a8b8fce1f945b08ba10caa2a2a148c62f05212c6e58d8b271a592c6e58e8b1a85230d441af829116422c1c534ca6b14d233f2593cd2709e2315258ec4ed09ea316240dc42f103529ae5358cac95271f9c3f287e315252c6e6a384ef18bd2a66458839695071f943f0805315062a643298b6c94db15d4254490992121822534c7e70fca29a45938b1b0ca22c72535cd03050a314a534c7e70fca29ac536864f14d12dbe8d4818e96d31de43bb91c095331f943f08a8315312d1e21783f2966b46ec0c84b339aa2351c4e48d1c965f46a40c8490d921a1822595c9050c112c5e2738396962b1f9c3f287e30d521a9c549cbab152619545b34b078bfa17e41ec800707c12c163778d0296071e143bf804a8f071e0c3be804a95f71f8c0628b330eee2cba561c40b18dd2a6e34691f293bf2b0c4ef803913092a56377915c951307fc5fa455f87ca157c2ab8a1694f30eb41b84a5ba39a078a52ccac30f0a2b6250ccac50ef22bc250bc411182527f604f8c3293972dec5bb86a515b1268e3049167072525760b180b70552039a418c0e7077a29e441849458e2a1842061c0c3061604f21efc48504c2025a1eec3dd0bee0f7a494c47b0b32180236fc7df0dbd22e60b6815c9093120c04a413d82d604f2415c1e52449208e2f285e90851208629785c708ea180240fc16305de03fc094481d829e156c4ae88488e9f147c06980e28cff059c01c8593025912e61338f10830b134c25340ef855a14ac2f1881f01c502f629980ec80971f843f180bd13964924001804a817b012c05e80030096208c0c28c41000a19fa05ec823030a1f8c3f083650bf217cc1ac80a909ca1d3c09e80bc80971f843f185fd06c60d943a780991346059c41187e517621f5c2fc835f01de272c156852b1702190c40e8947128a20ac3b0804b16de006c5eb80e70152285a025c7e10fc60d941af85f901de272c40e8947105617f41b1874f0132268c4118b810fca2ec429582ad02ce1f9c1ed863300962a6c33b80190c2e2084073404b8fc21f8c2fe836306ca1d3c04c89a310460d7c2fc80ef13962e041ed863300961f945d887d70a560ab4321881d128e25143af87250ec222e425c836306be0d440e882310526067225cc1850fc61f843f28bb10302466425c481d8fc21f8c2fe836306ca1d3c04c89a31046014c238824d02ce012c02c85f3103a022c00c8a9b085a2e1c4ac817d251522e645c874f9046000400580090e9d22e61b18359117208444ac48b98bfa27f4411c1850fc61f843f28bb106ca17f42fc85f306c60d7c1ac8007001a004c008813d013209e40788a1913462c5c4e580b518822f1c380801b10462e5242fc62d10be063a411c37b16dd053611881ee817b2e5405b8a1880971f8c3f087e51762014c1b1835f029a208c02580bd073630a4327865116de2a6c1e381da87371f9c3f28633078a4a8a05ec04b029a06143f187e10fca2ec41b285fd06c60e6c43189c7017a268c04b8017079e22e205ec0bd0956208c0258c1b184a0614615867f0fc61f840018009017e030c5e18be51396286400d8019006e20be93e8372817b06140258c2b104619fc1cd814d0fc61f843f28bb106ca17ac1b1835f06a22e543808b17094a057460b8a5b000602f45e189cb003600640688b6f15362cac1cc81d103262da21cdc04b184a061461587e30fc217e42f98929184d012e0a683650bf20d7c52c804b079e03bc3f187e113961f843f185fd06c60d940a68a5900960f3c04b89a30bd60d7c1a8815d14b6016c02e8b07171a0e645cf8b4701a60e6c5e48b2b00320a5c0c98a9a8e9f06143f187e106ca17e42f9835f06b209e4078867f09ca2c5c4e5874f1881012e52c8823029a06143f187e10fca2ec402985f90be60d8c1af8359009609e45448b170ca22a6c0ed83c7006630ec27289cb0e9f02e45ca404b94b2208c0a687e30fc21f945d8805306ca17ac1b1835f06a2012c3288a9b03b600c401989a31396057452d805b00ba2c1c5c6914907321d3a025c0a914b21f8c3f083650bf20d7c02589cb000603ba025c7e30fc21f945d8852b029a2a5400b83c7009620ba54ac8230fc61f843f28bb100a60d942fe836306be025c0ed8b14905f1f8c3f087e517620ab45dd80530fae2f7c0738b85152a20ba52cca5900a61f8c3f087e517622dbc32788b917be208c0018a89830a352c64c87e30fc20d7c1ac8b909173014c3f187e116de11b43f28bb10a4e05341c4864f077a22ec47f894b104606143f387d706be0d6431986750c2a22e413c867f17b22c5a45cc7e5029a18cc3f187e10746014c5b7846d1762149c1c4864f077a22e4495882d117623fc496894b030a0d942fc85eb06be0d44054815d14b60584544850700062f840778be313961d640734a898fc61f843f28bb100a61f5c2fc85eb0a1e1c943af83410dbd29663f187e116de0d942fe85f906c60d7c00b80971346006c07789ca938f) (ReplayFast.packedGroup 6 0xe82969c25f244134de0f081df058a085c69b52d1881612c41ba52cf87de4b3648286ae9a6f18ec4ae819d0f8234da95fcc7d232a07ec8ae916103be085c95f4d478e7619643e08d46a59706cc0ba52c99e56002473552c784f60672962c0a31f054b0e20592c186ea122c1f852bf8c764af60cc819f02e94aee273842f0749388e71186230c52028c7cb52b983f61044957884f02f1388e3118e229f1f45848ca92349c47388c95b80a303f61a3c31092b31f1d388e71192b781463d5a711c0a303f61a3c31092491c46104495783ef109e10bc0ba83a1033e0f1c0cc8ddb042e08ec753807b03be0104407886c9c47003471152b584760662959c40b24ca4abc21788a125630e841d38370a55f18848b088c325532404953c1df07de1abc10b8904a54306740cd8217033e4a5a94dc3a7085e0e8294bc1df252746bc0ba47b18f621e7a947c1df0d5e4a2e10b86d90da14a1e36886cd042e1f040ef873d127e21aa93ec85310da48d293dc4e7248610bc24c924907e549d62059271a30a0fba932c1fb0816498e92483eea4bb228448086b0a493188445f88c9232a48de3f8923582ea48ce0ef922f833e085c0cc522d8eae488e59589390e7d487e347863923a1485e0518f3ea42702947de521191fa25ba905c0a31ebd3da60518f68a3ff1e8c36c86aaa3f7122c8a551f383fe104435851cd885e0fba8ddc439072a45ec1f751b7825e045a6a0c41107dd2e3636c86ae968f1f0439c4967814a3efa4aec68f0c7235444adc6d70a862d1a4a8c0a31ecd253e21c8396928f49e447a48318a5220c240ec161103924f60b1922e9267058c905493182c648d2495c31b245924863138d4081df0594077491b856648422efc5250bbd1fce2c787f292231f6c92e490f8522485a47fc291236d23ce58d8b8c91df14944ae474f82ca1d3a44dc7e5246d19ce3f286728ec31f743b0475f8fba1d7a3adc7dd0eb504ae0b1812a8253058c094412782c6049a096c16302591f263ec87c88f971f643e547c58fb21f123e3c7d90f8d021e0b380868ebb1f743ae408d82ce0232044c1670111039e0b280e681c7059407140e582ca03923d7c7db0f5d222e44d888a907b226c41e48e791fe23ba469c8ff11cd22ee47f88d2911b23fc45d484791fe211a408c88d102120164468804901f23cc407480391e6200a468c92b11a1232e49588ca90e724ac43948e5928e239246ec94711b922de4a388b6904f256c41348ed92b623b2442c95b1109029e4b380a691d7259c47542af92420aba485c9211265240649e891a901724f440548fb92a22442400c951100123e64a7893091ef253c4874609921618222f1c9010bc523d647d85e2912f23e42f1489591ee178a440c8f50bc50d1e44b834690ff22541a342af90fe0aba412c881055d029e41280a6904f209c05348b98fce0a443f086cc829f05840a7415182c20542045c1670115030e2e588b8809f013c06151a18c5a0642424c16f109102f60b680bc90570bfc4154a5582ce295240fc589103d467e14892a0a32f0ae4919514d88f6488a04cc16f0131024e0b78092812f05bc04b413982d604e204ac16f012904de0b58136826b05ac09a413b82d604ea0aec16902b905660b48158a2971a341f84cfb8fbe452a078c16d01e103ae0b680ea81db05b407647bf8fc61efa3b8c7e50ee11dbe3f2876e8edb1f943b6476b8fca1daa0abc16902ad056e0b4815a8fab1f843ea47bd8fc61ef23ddc7e30f751ee63f187b887bf05bc1ef4cd3a43e2c6a643cb1b19a5321631d914c965f18e4368839d0db20e9c32b4893836e0d1c4498861928e2182483c7a30f3d241636c8903885e1b4244cc3470bc6484c44c48698a863542425c62b109643ec81781a710b307ec656484b8c56212c42c81fb22a921663158c85190e1824483893d10d2077c0f181f503fa2164141827f232d21663158b2e909718ac8b481fb0c122414483890312a224f44a7885910d2212c0f08cfb2333062c0ba4cfb83f6087c10c8d41031e33e467d81a302f20bb48cbc0a5111f0d1c1698883111d45fe1428f4ca2d3028c7a65167911e0d1a8afc347113622628a4c63908ae0e926a8c68f0f41351e36c86ce9a83069c0c74d039a06443437990fe9a4f1a2431484ed0aa245fa681c6f10dde44024cec40b06e1079e5b882910fce1f9433b81e71339339e491887192ce21c2667c8ab109932b636a817498fb240c3044c798802043c03b4c6f99ee028c6294c5f8fde0fcc2a184a909ce45a262dd26707293166012806e98ab45ec1f94c4184620672619c5f90bd61432139c8a9129e09ca617d269072530b61d683729857499c1b84c2785ba1f8c3f0879a96370a448a68b1b0522467a612c2910fca1f842fc85eb22b130561d68be5895e0dca58dc291229a2c6c6564b9f875a0db258dd1a30bfa1f8414887e70d261b342f586cf046a116c10b842f229a339c2fc85eb173e29ac58d8b3497bf0a443f287e10e9a1d2c5ecc27b09ce2cd240cc88d1031205e4798816966b18b459a4bc9875a22a48b8836c978f13d41cb4bc38fca1f8c5b5877716c50d961b285fd06c649c25ddc2dd0f352ec63288a80975f1d5c39f4bad8352063a5d2c57508012e863f187e10ae61e625cfc51314d924fe490893e92ab24844aa4b8d973e336a546cd2f171a3552545c7e51516)))) (q (q (ReplayFast.packedGroup 6 0x4bd29afc63926bd4d9626784a4a6c70fcc9b0c54309514d7e20781fb07ca1264273935d22ba45840f081df062e31f48ca88c30ee60e9421783f30b56041c0bc855b05da48664788d7391160b4a660c42f07e6150c10b81fb07ca1a3c4ae845308ae1f8466093370442486475a83c71ae548663fa879f26be3ac2660d3611982423c84184a3099248629b0c7f50f3e41fc9afc945094537fe6ff82211c814d76310862b0c460e941d1908d197e32ec840845308ae48642b184c909454d6e8ae86091186229497e535989260dd29abc1c903314d560518f3c893312648b452c783fe38ba54cc60908722a62116d2c725b5071631a834d06b608b40e28293032d498e45883949c471a3c3fa44998932388c931927aa6a7028c7bd527b83f649ea9a8c635045a4aa60e28198a4c7126471192a924c618d432181fb26a249241f88545262b07ec92483ef085e4a8413d87730d1e4abc427817502f2067c0cc821703be219448b86af0d621b64125846305ee4a1c36f86ff26294d46205841125524d329a7c1330c014d3604f8f0f001239429a5c6130c214cd604f8d7ca4c707ec931927ba2ba31f48b0919503be085c31a92bca4c713c427681fb24f6498c7c593350d1e4aba931d27b09ce18d40fd9263074949ee20584f109da07ec93d8f8aa627205c43652a98932388c989863503f61a3c9548629269218d40fd83c50742498e21792629f1f45747c78c7ca693028c7be53478d5e1aac0fe87aea68b0dc402093439022229a9a0c317232a45c448b817902ea0dc435782ed0546090423691d8a67f1fc40ef533d855a226299dc3c107414ce631983c507414cde0d28174a61f18cc9874ce799ce089a97ac1fb25e90186315915d22c2088403091c8a55318248ae88c722c24aa299ac8a1091e0dd2999c221050a0642994c62b0321018631580a5165624e48a788132652064421d828304fe0b4c4448885108e25a40a787cb00c21ce40b387dd11214cc63158609118e0fcc2a99328a65f1b5c29787d10a1d4c162a183f2895b10bc22b93271d21126698284ad093245a296dc8ab12724b6c1cb532d885e4b62995d20f12d54ca63158b2b0c12204c8a788c700ca06441f9831f050a1524169814f108e2222961c22103214666141827f11311266315862f0d1e07ec595860922ba31f44558939114a231c8b08901232a07840ef82c5042e088495384990816028c994919926563e2c1cb842f25854cae1d084571d3d466631583a723320e547c55199842e18ac8cc895ca6531a3c31781fb0c561824463915d22c22404953931388220034008809f1c114b0e36b91998f8239ae8cc87408933139c27684f1258639ac7c584e7093139ae347862f03f64a9c208930f001a00440bc87f51cd6099c70648d191a223d2987c3c5074512b62569305261e4c4c8065323a5020e52989c62f0d1e07ec992900f1656457463e88ab127245844809195014a07840ef91d7042e4c8c21793130dad4c8e993839720f94c7e347930ca01f18a483744ada61e4c1431784ad263e4c8c1d0842f264e4c9480753278816454a992c68f26214c8e1d383c5201e4c86925899ca63f07ec595860922ba31f449c88c722c224048ca80a503c2077c8eb82c5042e2574989c7c10e821ce415083170ee605e40ba82ed04820b4c6549312895b4c14256900ca63b19e433a82bf263714c43b65313910a2242256c62f26260e84217868f03f64c442568a9b2633102c83644ad8d1e4c443b9906d03f6102c95783ef2616213c45088bf02f205d41ba891705da12bc25686af0d624c5e67d93158f5e498449253138d1e07ec98883a7261641b2988c62f26194c3e2788f5ea61b1854308530b88160dc495788a0a61345cc1f7530782620052982c4890ee6212c9055303a2ba08848b081dea60306948d352ff88164bf61ba849307e14bee0ff841125eb241c2a183f0a5d708840ef52d7a4221f2a964c3b50729241e0f086b1058a241a947c40b222b0fbc2178e79874238061d3899c8cb34b14311915d22c218244638b2b127223ec4558e230d1e4a3c96e821703be07fc96b868f0cb21d5c31192dd04764bac97a91150816027c964917d1cf2002470046598c76188c39f865925e709ec0cf819aa22b44544a78eb4a5d71a3c31d91e4a5af188c8ae91610d1e2cac49c92dd042e077c304863b118e23ec39292d70eae4b9431d848900264bcc20592eaa5e7487c86f52eba5d60fba6d1c3b91b454a3e31d92f309da1a3c311915d1202458430488c7114a004c97d83f107de122c217928f03fe002c1ba8e60a5f7104420592f98016398297bc7570e114bd6347863b23a14bce27386230c12231c24cd243085e12628bec43922fa0fba0a9c19d0332054c16dc2b305250b5e16b82daa5df1a3c3d0879f0fa61ecc1b352c189da444c9778609114a231c96052f1885e454a16dc2db06cd4bbe208840b1cd2003488952ed88e24762975c42f0d1e490c1d0852f0dce143c974c7d10d994b9e38186b0a5cb18ec11692e38376066224cc49907e54b8620892df80f6010295fc1fb2595473613187209c47388c95f91689d073a0c4a78fae8cb31ce432c87c10db21a9c8e686cca5bb18ec0ce819904f61d043e086d70d9e4b4e23b92d2a5b710bc3a092d98f821b5a96bc73f04f6066c0cf865d0cb20e9c35392d5a39a) (q (ReplayFast.packedGroup 6 0x38da65bceeb01363d5a425c499207618e4315877322ba230c65b83ef085e0e841e2884a996f12642088cb5801a38d2659c37b20192ed69938609085e229495849478aee129a483c4cd094d0dee24c877303f60dec2058dff0c5218ac3118907196a32cc34792af2616213c450817902ea0dd4290889310da2194463891707de0fc435784610b5a16144a38cfa91271484151840b03f607840ef82ed062e4d0412088bf11260fbc1f883b70b5a161444c49078ee607ec205890710a6213c45288c722c224041b8837507de0fc40f081df0d5e11842d68585048a1b7c49188eb020e156a483c77303f637fc205817902ea241c4368865114a231c48b837106ea0fc435886af0a4202cc2c2870319f612fc46f892c920f32dc0fd81df03c21884205868f26160e9c1d083a3085e111427e83ef117e245c9a0890702be2ed474b4cb783f6077c0f08621081632dc3479341261622fc1d392d49bff102c8ae860918fa230c48088a5232a0fc435886af06e20dd40bc81750b0a0bdc381931690d321b48b088a5118e45741b883ef0c424a6a3d8cf6301363bd2363c439236a35441cb437b8f620dec363919518fa1884314862b263e41f2363c4990f620dec4348dff264a1b1a6a8c4e726c11b1e315915d1016230c48081fb22c207840ef831704321b1c1108217058a182445893371aa2150c1f9842f23713546317868f042e1e7c3d186ad0db235426ffc37b264a41b2687c68f195f18bc30848698c8607ec657915d0c1231f4405916111862404458919503c2077c8eb8217062e21a49b3907f1a1e4444347862f266e08649538de50d8e103c2038e63011e10bc1f983970726146c2d583bf24e623d2434ccaf18fa46544344caf8c5218ac843486983f641cc99b80071bb10dee3d88caf06f621a2363c1fb0822010c02091f302ea0fbc357816305f611940d381a323b10dee0fd862b22ba45840ef8221042e07841628c7d232a2cac49c860911622404461868f25ea4bec201837b0d8e150c1f9842f1cd607ec99b8dd28d8f18ac8ae88c31202458434792fb03f6077c110821703c20b1463e9195266e1824458879f0f461ab436c8dff0d8e46e66e98e6b9ca2023c74f4dff8d1e085c6a8c6d1085e12a431584e7072e435a1bdc68f2372085c99b862b1aa2150c1f9842f1bfe1b44305837b25460e1a1bdc3a706f61294273800d000e0e546b14dff9bfe4a8c1c38011000e186473552a389a2133c0038e6b801a355c91e8d689bff1b9c24083611bfe3a5a6a8cd510f8218ac25484e71cd53a5e2b1856d0c0121a60fd87b1198245748b081df042e07841628c7d232a2cac49c8609116224044618caf0d1e4bd497d8869210241f471d92bf1b723a5c2a183e71aa21e7c3e087a30d5a12a427387390c9e0e3a74bd15d11860fcc8da842f011e3a5a434c68f19824574480916111864bec0fd8c7d232a003400381751c8206cc6ad46c7885e1b1c43483f29bff130c29784a4998318a43119088995f12643b98caf109641fa657c4990ee6212c9ae8c7d232a001c6ff47b18c7233049af84990f6207ec34792a309fa140c9b5886d10ca4584463919522ba18ac9868f61195e32c49b883a1085e11141f986010a86129c26684cb1de648f48415371996232bc1e486010ac6026c25384cd1de54dae0fd81e103be0b1410b936b0c5645745958c7d118624e48ca895d266e1f043a082851ef64db60038d90a6d70b1428184fd0d1e4db41d08445261a32bc658936aa6db140c27e868f07320f241e288b9195e4dae9ba8600a5474a8c4369161118e4574315907f078a0e8421783ef001a104471f52a38d1e07ec0f081df058a085c9b6915d165631f44618901127246544ae92a70f82104439c875526d64cdc9b883a108ae1aec9519366a6e30f141e78de4a6d74dac83f536d8c5641ca65dc28512411ec6660935f09321a3c3d883a1117214bc9b6916122ba18ac311935d26e632ec28183c126e14db6660935f0f620e84297868f117207ec0f081df058a085c36886d70dce12043e883610c024db49bac5630f3e167c253536d89321dcc9ae8c7d232a212c83f83c71bff423495f8dbc8f6310bc3d8886d22c2231c8ae83ef26e610449ba47b188ae11142e3842f0d1e07ec0f081df058a085c9b684fd1bfe4dcc8ae8b2b118624e44ae87c10e721ec41108e9e8f6342043ab87b0a6e718ac31190809bff07ec0f082c503be4dcc1f783f30822150c3d0879f0f821e8c9ba915d165631f44808939232a1ab439c81750ca200346ff53758c56188c0068e40a6e7230c8ae862b0c4632ec65f93718c02158c9b7c4c9094d4db60fd81df09321dcc9b3935d22ba230c1f7841110964dae0068e3ea6bb18ac311908c998318e40fd8499074a0e8c217847519824c3c9b54cc187460e949af849907ca4d74217915d11860fcc2a181fb22c2077c0f082c518fa465459589391aa21f0439c84a908ae0b1424c8cc10eae3aec110908ca6bf07ec24c84e726be18cc98783a5074610bc23a936b879a0f3c9b5886d22c2231c8ae83f30c56150c254907ea6d707840ef82c50d1e114c22b936726d632bc65886010ac6128c2cf879ea6d718ac1108c7d1ade4da68ca93368f63420c6578cb10c02158c3d85367a0fe0884758535f89ce12641f2935d22ba4584461890126be0fbc21783a50c1e) (ReplayFast.packedGroup 6 0x18ec0cc89e38d7e19f20d5c1c306f607ec31d82990d1e18449a592490e4a348c6888407196a4d441d3866b06fa06640cd821704f6077c4329195122e0a641e681c306f618ec347934b0c2218540fd81ab17a9101e2a184a107e610bc92141ab83f605d40d5817906f618ec0e1868f0c220a6433183cd2696185432181dd0952139c281839911724a1c5eb923d04ca1bfc35886ad23e6103c20386df125a20ec09689e30b42167c50383e71421278e300835702d608343df89e297af34647c88601120e026c7924bd597ae2f546f48e97247a12a46be8503099a1802691c63b079e072c1d083a30332066c27e86bf0cfa345615b876c9a2307ec31d92491a2218ec0fd92a1196a1a3c30883cd0cd6066411c868f094e12941cc88b91d2e0d741494d11874210bc649cc9307e532d622283c907410a661bd863b03f63e3c14c837b0c76070c34781fb0c52188c65a91132492102c95783f111420dd42558585094a139c98a4cb58c4618a414c868f06f618ec3fa912f001a00447348f2904ce4ae2649c543094d0a661bd863b038607ec14c915d1656458446189391a6e139c9218e6b07450a661bd863b03861a3c30886230532187c64983a706fa4372659c42f088a0e641f983e30a8614d42514c9383f6492431d83a1074610bc222845309fa49941f98d171a2a150c30089618996129a1bec1fb26150a6631d868f0c2207ec92481c786fa0e8421783f30a860e1425341c386f612640e1863b038e40ec14c915d0c124c9c8b088c31202229421791b91c6a39e482384391d2608ec0478db312770ebc4ce44ad875a267214cc499038e40ec205868f0c76324c64a86290c46411c82a934b20ae0a640ff8e35095a0fbc1f8842f0a860e841d283c9079a380445091611126085c0f182c5020e3ec408c81170b964d3a449c63b033219c436844ad917e45c420583750976002477442998c52411c205863b255e228449d9115081618ec45f88c9122e1fc435886af03be1b6410b86cf033a1f0413d899d06ea0e9c37e83a309ce1cf20e3c68f0c7612643fa81c722ba458446189011969071e31d87250c52188c8239055261e0f1430a83a1085e003471a81ff08220fbc45f89170d5e1b6433c867503924c6a0e1c1fb0ee60a640e181c7095a18a444944ad83f61dcc25688939bfe436a256c6430d1e062425681fb1a4a348c888840b26164abc42788a102f205d41ba88930e064592256c68f0c7607ec95990da838f070c14c81fb0ee6071c3148dff22ba2cac88b916111f624e40ef82171965071e0e182990d1e07ec3b98d590c4612b46ff911083870a64347863b03f61dcc0e181c70c5225820e3c68f0c7607ec3b981c712c337fc9a59118838f190c347863b03f606243b981c71a4a348c89491110c26102c93292af24924c2c42788a107e20e9c230817902ea0dd42d6819f1126161429088fd0cf221944b086d9122e4d1a0e3c68f0c7607ec9a592b32231070e31d81fb038618a47c741c385321a3c31d81fb0ee635643118dff22ba2cac63e91111a22344c88c9161118624e48ca81e103be34dc95f82c5042e139c6f281992486071c0e1842f260a4bba6acc63b03f6449c88b92b31bfd0a6614c862922ba458446189012372351e0068e56996718a4347895d8eae18ec0cc819d033e09ec6a344ad8c7607ec311875722ba2cac8b088c3127207840ef82c5042e32cc4ae42998d1e18ec0fd930d053235642a184ad224e188c3ab915d1656458446188fb03be0fcc10b842f0da21b648d68198895b150c34781fb095a188c3ab915d1656458446188fb1272077c1f98d37042e10bc2738b2e9ab318ec347930d053207ec6ac84ac8fdb1fb44274d598d1e18ec311875722ba2cac8b0893903c2077c16282170f4232ce0ce87c104f61cea256c63b0d1e4c3487d42998d1e18ec3fa81fb225244f4311915d165631f48b088c31272465469b92bf09ce37cc1e383a2852b0a641a5829486f70dec659862b22ba230c94d840b07e2150c3158609114a35621bdd29b196612b41bd8499208e1a3c7aa837b093232cc315929b095a411c2058609114a18bc53c90549eab18ac3049327114a2cac7ab82851ea93d5e7ab838b13394a6e1bd929b20514a8e1ca872f0cb94a6e659837b0c5645748b088c3120246e40068e2e9eaf453c3158f57234132d665a91b98d1e4bea7abc21725b538de2058df9a2ba182446188a51b170fc4425c5431ab112b6659884b0959356625384ab06e9212e315840b0c722ed2256ccb306f612b240ac3c9079a3a5c25484a70a06132c30044ad909618ac5958939229e12643b9868f0c72356425683a51e9e139c14281910e82085c96c44ad8c562cac8a7915d1186458440a842f095a0fbc1f982212392103c0c8806505060a14082881d8b6220726acc62b22ba230c8b089010d1e4bec31c8b2b229e4c346c583ef085e0e841e38e37001a18ac70c8d59050a2eb26c5c6390c564574461868f261a458448092fb1656453c71b8f571bf208848d3819103520a140038d8a9bf318e41d08457001a37e27abc62b22ba230c8b089010d1e4bec31c930d1c6e2cac47d83a7078e39ac1d284e71eae1a9c32d81a9001a35627abc6390d1e18ac595893911f64574461916103c2077c162821712ba1f0436886d90e82062c32d4e6b885e0e649b14e37801a))) (q (ReplayFast.packedGroup 6 0x32de31789108cb3196490541c7965e071a5a3c53901d92cbe317868f0356185c308485b927e216a4aec635165d12b674483af1ad5101e74f83af1ad9071e4ae8407042e06ac5a38bb522ba18248b088c3120222c445291b90d1e32dc6918d190442071c21784ad1a7a26740058e62838f4c9c0e34d199a463464595893911f61824458863b25ba06640cf81bf1a6e4c9c6f283b50725348e88b8d23264e10e475d4cb7965623ec30488a5042e449c7339111264e10bc65b863b03321b440cf81bf0db237ac1dc865a9a7b0eb41da8e63011e3792691c609114a445c7378d23264e10bc0474d3ba3a6156a69bc42f07161b44692c6d90cb5348e88b893b1be112b675d84ad1d61346630488a520fe12b48464cb7a10e088475c808f191637aa64bc43907dd2d1e5da8217168e325a64dc3af1b4d2d1e8ae9161118624048dc86091162326c5a3839501463e0c1d68f7a968f45744618609114a2d1c86b4c9b89da13c49608f8b0c1222948ae88c3264e326c21783b91b26023c7104c9b881647ec1b64c97a2ba230c30488a511622ed432c920b0442326c64b83951d4e0eb474f4c9b844213b464bcb471d5d2fc6276839492bb2fc44ae4c4788ee0e825f8c1ab0c6624425a3c40b26b2452a597c1c1033125762038bf1042e06ac392868f0c72487c59588fb127225740c482210026311c9b38ebb1d7a4c9c3ab842f165e1b5c2738b4692bb06ac90f8b2b127223ec30488a522ba240431c868f192e25742059327085e0e841d286d10dae0e9c27386d90f820db439c92dd0d561bf48474c97835618e434791e492bb41fc88b895d2231322e1dc899c9893230c1f84bf18cb218e49058221080e2ed40e18407042e06ac3928c470c1245744639161120246e45f84c478d1e115c1d0932f07492fc60058dfc976b004c0d5475984be1b9a203c217035618843148623080e1d640cc81c1258a449a3acc4070eb11f4e04f8ef48eb318ac807473d914245aa363c8bf22e245aa203c6230c42085c0d586c7080e06640dd81c1258a3aec34784570eb11b1e3118621042e06ac10d82230d8e101c0cc819d037606f40df81c104f64b1488b8d3d1a7e34ec6f8868f243e102c89e873d07de10bc3acc3a10dce1b4239ec40b0d1e188c31088c1117e24e48b88917133a45ac1d383b707420e8c22284e724421b3c3e087d30e7a0d9c37e875905d64764355440783562ed42034bd7897645aa5dac6211223185c8ef489383fe0102363c1ab0c3a18848ef449983fe4b7a203c6230c56482c8464385a67e23221bec4e70e810dee1429328845b18cc1d041c7978e3e320e1c40b176906ae0e3837b03861a3c0d5838506fa182459588b1114a101c4498543094e12a425584e709321b1c8b5863b1d2208ec11648938c761a3c30886091162457446183f107e6102c21790390d8e3a4411d81990cca1b42203c68f165624e430488a51162101c25584990d8e45ac748823b25ba13d47a74499a2d640e2203c68f165624e430488b122ba230c25384a50a86139c1f892dd081608ec81c86c71d210df631d868f0e4a18a41be934b080e2f5c7a884a90aee02847d74407894e15dc7d780a11ea10e160e3837b0c76070c34781ab261a0df48ae9161118624048dc838509a2101c04d800d1c31101e0068e04870b0dec31d81c30d1e06ac0e3930d06fa2cac49c8609094e12942a1857709ce4b7411d88b11d0602847a891b51cf90df631486232091071e1bd81c303560df48ae8609118622940e383850c7632d420384ab22d62442203c4a7192e150c8c0438586f618ec0e1868f0c22071c30f837d165624e48ae88c322c206ac1c28715080e1e7c25482c509ce078c10b92dc870b457446184a70a8615dc1f8840b1f5a02847a741c786f618ec0e1868f0c220df48ae88c3038d0df61bd863b03861a3c0d58385269632d424c84ab1222102c1ba88691142230c20383ef095210bc27e88b90742224c10b81e3058a1e7c2cf837d06ae1efa488c63b196a1a3c9868c8b191a2444771809b1e9d244626684c706f91266392837b03860e1431d868f2696348c65a9351261a188c0d583e5094e12942a1856309ce13f42118c9708160fc443488c1117e24e48b8891706e20dd41d383a108ae025c24c81f103fe24440b5805717e1244625385771a1231240508c6289330dec31d868f035612640f081df0d620b1410b87a30f3606743e0923904f61cf46238c9b01361d644884c979916323468443858c460dec31d81c30d1e18440d58385207a187c64b84d3196d325e2058c971932129c6848543088a0fc41d088bf074e34468b8899c870b281c1c28623192e3264684c4a7094a13f474b4a07888a4cea1bece970c02140c25442999d12028474041ab83860dec31d829903f606ac7c7863b0d1e4d2c3928a0706fa2f5e34784a10a5a144c2f287d117ab1e843cc83030f7d0df625487250c520df40fd863b0d1e184430a92490a8615dc1f883f3081610bc7f38bd5098e027478f4bd58c761a3c30886151a1634249a58e970dc21b449508d15032619f2503c62903f6492431d868f0c22185425385430aee0fc42058fe701423e2a1bec63b0d1e184430a83a706fa435a0d5c37b053249ec392837b03860a6431d868f269618440fd81ab07420e8c27e92a11a2a281c0e481930cca1b3c3e98292940f) (q (ReplayFast.packedGroup 6 0x194c3238773074e190c14887e50fc617f42f9835906a21a0c5778d211a1a108c1dc8bdb074642045c186a706d6105457c8b93180e2a3c5d3877b160624345a791b302ea324410582e0a1031dcc3f287e30d4a1e943518add1a6a03143bb9247151e49dc38f4aef8c9e0e9c321908115de2ca454150818c862ca454b4aef8ee61f942f985eb0eee1a943d28d35139215ec5398aee9cc339841ba500f8d1a1f8c3f0900e97771f8c3f08775177639f281ec1a70319403e3cc879b0a860b148e04a97874e1f943f18a930ca6193c54b4faf84ce05da61fc013001a004464c8c0d187e3e460fc923c9ec3218c69f4f57a4fe320a7aacd4d0c56321465f4f51990a074a613cb1b10c617cc2f5857b184e15f2547c5f30bd612842bd4a77a4960db21c2c68d070a0fba3feca770ffa2c0c5484a778fce1f943f18a8f16061ddc5a58b4f0ca229da547c7e317023d3c3288a8f0ef229c27a7c7e50fc62e9c3bc8b429dd31bac7744ba98fca1f845d48b0316a13316311862719b63214662464d8fce1f94326864916c93ba637786f316653af631186251a593aee58d8c870c4a335a75cc7570e713ac692a83709d5f0a443f387e108961b32749c1f102e921ae4aa886a975f1ba45d74e838dda12bc24f4e7d9cfa354a740c09f187d3116622809b18c139f637486ed1aaa218c6a44e79a5260782733c17510a6399c4274e73918e0fc2738d261112939be93c88389cd70444022806e9cd3492c1b947419cd21d02552caa510d939a649f89089ccf231c8b083f31ccb2c0c0f04b2986c60d7c5944e6385ba07ba730cd3f095e352a71dc62303e9388692881749c3f2cac47d865c9c3346fc1f749a399ba336437589a29c2720144594e0da4f225b2702c1bf033134ce3ba8777231534866998d21075a34323c0c77522b91dee3bd8781009537fe1b1835f06b20d446068c05075a2ffa6fec3ad24fd37ce0fc8cac9be346cc0ba4de9875a30aa6f3d267072530ae61583929b4f03143bb83f094930c4c1938a4900da05726c9c16711ea225c3fb92ad01160d040734d8b8b2e160215ec033057a03c26b2c5350a5a0e726b0c90122b9356e03b80711ab3094c04c4d1980f2010267cc4ed072d32de7b0809b1de532ce46183ee981720444644bb5a4c22242597c3f101fe010a45dc1ff10d20782444c4e70eb312ac252406183561a3c0308617195d018634781ab176a018400580051176188c8ae8609165645844618901116222948a788fb2372222431c863b165e1d62444c005001e002c44448bb835600140058bb51176188431c8c0b0816457430491611186240445291b906e2359c1d78e689817356473248bb83560014007800b176a1a3c8e888bb1816457430491611186240445291b922d6384c25d8e729817102c3148c0b10da21a4452912f17ae3ca2605c1df03fe396245dce651bce07fc20881df117621b48b0880f22ba224c9b9807b04763aca604c4e70956128a49dc5770951221613d91a080c32ed40d580610c4645743048b2b22c2230c48088b1114a453c47d91b9110a002c0078005127618e4597cb2f0816322c1b883ad1ac52cbe3118d611cc206a41da92a3031d24ee452868f111347444448c8b22d635a425d8d569113382c04d8e1e910b188c8ae88c322c224048dc8609114a085c5da868f0356002c0028b2f0eb338ec6458d5a80c301843ac86390c562ed40d5915d0c1245844618901114a46e400580051cd2399449d8d668eb318ac5da868f035647448ae860922c2230c48088a52372002c0078e731cca2f5c709473d8816362a030c21700c22ed434781ab11121cf48ae9161118624048dc8759110a2cbe31d819903061842442c609114a42048448e41264e10e421788851d311d6659589390c1222948ae8901118618e43ac9081212a102c993842f0dae1b4492185530f821b6427383a70d561ce437e836c8eb318e40cc92dd037e1d642738cb307451cf610b868f03561884308873d03fe002c0c181991c811d6636887590aa51cf60d5868f0c4218445da821711121884005800f030606649b990951a323be495784bb0e7922ee432891710da231c96748898d1e487c8e886210c764204844932708724574304842f1d3245844618901114a4bec7208885811e24ec6df465982b201da2a9c639074101865978060838f384425d8e7080c32ed403081ab038e457430491611186240445291b9001600147378d651916398a0e3c061038e06ac3148623224e445c205800b10d239bc0ff81de83fb302c604836683eb1d5c32e4061835632dc0308659038e13b4314877322ba182459591a722c222c48a7893903be078c5f88397014a46840fa81fd086e0a0c13f82d3110622144b487cb0e721f7432a8cf922cd01865da86590c5606ac8ae860900c245844618901114a46e497c92d10016003c7064061838e19645da862b0ee645748b081df03c607d40fe806103fa18ac8ae88c312022cac49c868f1b260fbc8a5842f0a8615242a9924309ce0b1431587730f421e7c3e087a30e821aac141846305a610fc45d88889b2718ac8ae9161118624048dc840b26990186315915d22c2078c595914f2662064421782852486139c0304d7d8eae1c1a6b5c47d244135660ff91549a7b027c7884d378822102c7284d23895e3bea68cc411081638ea32cc1ab0cb2) (ReplayFast.packedGroup 6 0x2243428b1b0fce1f842f985eb06b20d44326842f0da622e410b868f0af6340c170915d22c2230c0f18d0716063d443538b808c9b0a443f387e10c9a1b76347900f0d8b085c367464d8bd617e4285868516361f9c3f1835906a2340c170915d22a6230c35386a907e62e645a58b031519015667781090c860a443f287e30bfa17e42f9871d00aa1b148c689c908460f6430886dd0c4a1934685840b134229ec0bd8ac88dbb1a148ae916103be085c34287e70fc21a3c84086d303d24bc2362c0550fc633bc34281090fce1f84044915d165642048b088c31156077c0f0881b042e0b142a186d30f3a10bc6979153071e07a45058a8c81130a443f287e10bf217ac8ac8ebc80ab190c14885fd0bf201541ec836913921844362868f01111b166128ee8811327246a48a0b0de2355202ac1090fce1f943f1805501122dac36e8b6681130a443f087e502122c6c3f1871d14de1c9c696874b19de1dd404486dd0d461b145ac40898fce17f42f980890846342c2058b5680ab042458d87e50fc61c7453787270dea33bc3f380550dba2d9c3ba87e7052218443628b570d1e299236ec10916361f943f1871d14de0d8c1ac86510dba2b4c5a78a808dbb1c9c3f287e30e3a2c6c1b183590eea1a8c3628ac90db72d3c53d46c58fca0a443f085fd0be6108c30880890e961b12044c9c91865015630286850fce1f943f1836306b22d945688b6b0db61b7410887750d4600d45ac8055009a28044cb859505f61ebc4ab895f12ca1fdc3e280890b6a46ea393c7e70fca1f8c2fe85f90be617ac39287310e4e2d7c5b28b6b0a161a8c4e4842316b129be3f0836306b22a0c5a78ad494cb34e40f4800d142d295e1b1835f06b20d4465081fb19b9285650a8c8303fe2fca50ac1fb040a2fda505c9c918491f0e4a089650f911b163478d5482130424683864b8522477a0f4cd390816347a084c3a70fca1f8c3b98a9700a61a0c08487770eea1e940f486c50c961f0c505918f0e3634d2505c7e70bfa17cc2118c7d22e22ddc02982910fca1f842558a8f0e962dcc39583751a391f0e4e38a0b0f86242446b84ab06d2272426c8a1509ce127c8c78d30942b014c14887e70fca1f845cb872b0e962ccc04f8c4294171dcc2f985eb0af627243e149c78bfa17cc1c388db801a10a23e1d18f1a691b163f387e50bfa17cc5be86ab8852003421141e982122a5c02987790ee61f9c3f286a90d562d24579829106b20d4430881e905c11aae08486a9152e014c3bb877305221f9c2f985eb06b20d4435580f30b022e0457688db05c91aae3218a9702121aa432a89c70c961e9434180530fca1f8c35585b90f86102c36292891a691f0e0298d331a191b163218a9702121aa432a89c700a61aac3e18bb30c961e943ba86830fca1f8c2fc85f30816348469a8b8710c6324438d800f09b91aae3218a9702121aa432a89c71416285429384670f521f5c44a86ab23b61b1250acbb708162ee2505cac318e9271e3f38a7316522992362c773074e2a5c02981090eee1ea43d586550d8a1e9432182910fca1f8c4e3840b1a4234d438d8a8f0745271e02982910fce1f943f187e11a1a346c208871b02562a3c3a58a0b0e562eca362c6430fce2a2c5068b29025610542088d0c8d5704243d485270fae119c47e86550f4a2a5c02987770ee60e9c32187e70bf217cc2f586ab0d8a15ec5458b2917661cac2878b968d8b04243548a9700a61ddc3f385f30d8a0434576804f094d1b1632a81090f4a2a5c02987770ef21dcc1d386430fce1f943f18a6f17022ca45d9872b167e2a3c38d8b3b06d6346a355c94b12de014c392875d067a4772084c683152e014c3b983a70c861f9c3f287e30fae17cc2f58a931756149c32586c50af62e8c3bd8b030b5e2e1463e8b4b01e6245c35586ad08ce161c59489c70e4a2bbc50a810914ea295a577c16305f200f49064a758fae0584193922a938f1f9c3f185eb00a61f945d585f917661cac2878b98933f053c3fd85e28d8b0a4430886930fc61f9c54b877306b20d4436282e116951b163f187e7152e0a4430887730c860e9c54987e51756192c57786830bd60d443c18b0318fa2e8c48b86ab0d5a100c0f88b3107460e8454784570d8a1c6c0ae836514ea271c52b805b133d2cc61d38a930c862cc2577c7e30fce1a0c3b9886315de2d2c3c18c7d122e1aac598cb291a422c0420880011bfd2bbe4318b1b06b20d441704a9795de2a5c5c98b3096a31824463890d0fe23d42598c64f0c8e1a943d286a316a22ea43bc8777212a1dcc1ac835105c21dcc3f285fd0be617ac5988f4f084627242bd4ba98ee617f42f985eb06b20d440628423212a2724170857b175142568408cd896a31dcc3f287e106b20d443c1877505c22d42601c69325e222e25c9c29121112a5e577864f0c8e190c3f287e30bfa17cc54b8b930d4e300a844c6930c213d4634487e70fc20fbc8a5842f1606472c3694b938fca1f8c32185fd0be62e4c601cb831652108a5c9c40b08222ca43f187e515f20d8c1ac8c0317263d441068cd1210205ec375871f1a354206344890d22ba1fc44618e659cca206a7a8c36306be082c7a8481b8fce1f840ef881b07e5301e21786d297271a242558b931a361bac3828bdb91f231f25c9c7e30fca2be4148836306b2184438e8693169f05ec1064aef8c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c41538ca118fe304c56a8205046a27840ad80f914450a9e1ac8363042a03143f185570eee318c56f820517dd09c63f387e31395074e0c187e10c1a0a443f386cd085e285c2af8a8b0d120fcc30e86150c3210446068c0f0dd609c20c1c18303a6285c5458619054e104460742a7951618643d2841100220d441ac835f06c647f410a87e70fc609e45f4826715761a9c58942718c1a1f9c3f082910d9e085c46488c30fe245743138bf5190a28540ef8bf683a70d641b18183042a01442fe85f308521f8430682910fce1b3421787e50fc60d7c1a881d304e232846098685040a0fbc56f8add121e22fa138c6f50dba190c3d280510bfa17cc21480c506b20d8c10a860d0fce1f8414886cf0d9a1f943f187d70bd60d7c5bf8adf1706091c50a8235012a266c0b3847104e21b7c586892f054e0bcc524915e8dbb0d641b182150eea1b7402885fd0be610a43d28a928eeb01442fe85f308521f8c3e241d380a217f42f98429018a0d641b18183042a18343f387e105221b3c10b86cd085e1f8c0e983650d12297c64c8c0d040a0fbc56f838511861ddc3ba8cd715b245746138f5494bf0d641b1821500a217f42f984290fc2183414887e70d9a10bc3f286150c26327468d8c0f040a0fbc56d8add117e46548b8817506e20e9c94241d386b20d8c0c1821500a217f42f984290fce1f941af83510c862a4c5468ca118262b541028c8515b62b740e98a5e9527190c1ac8363042a1f8c1af89a115be074c6428a14951b1a2402885fd0be610a4062860d0fce1f8414886cf042e1b3421787770eea2da41f688bf232a0d641b1821500a217f42f984290fce1f945468c83142a2b6c56e865102e92a363f0860d05221f9c366842f0fca32148a9919d1989060e02885fd0be610a430687e70fc20a4436782170d9a10bc30e861b0c2e2a2c0628183151a352c6a9868513421dd45b48cd9190a2a4c6614a8d8c3a2a2c30b87e10c1a0a443f386cd085e2a5c6a78a8d0d0a1e940f88aff07dd2a5e0c180510bfa17cc214861d1516268454b87a515ab18343f387e105221b3c10b86cd085e33746098ac383fe0e1254bc18300a217f42f984290c3a2a2c4d080c50c361f8430682910fce1b342178b1b190a2eec3d28cc70d0a2a4e3139152951b187454586170c3601442fe85f308521f8430682910fce1b3421787e31a2e30346a786850f4a1bac56f83ef03fe454c45f8cd71d763d548b888631cc12a2e1b1835f06b20d44208840b17fd2a063f18d4b1a2e31ec3d2840b0aae2dea53dc1fb14eb102c93f4a6f82ea0fbc532c8c710a5296e8ca8176948710348a94a3183f63362505cbf303662f02500c00d181927f6907889693bf22941b949a18fce1f943f18b7f150e19445c1495f8ca605d2487c6ff24ad20d60fd8c9e903718941c946dd9932081460646db92021aba029c0530d46012a1b2cd4f0c26354a028c05118dd09ce13983968273069442f40518db6206c306805107ea016436e85f306c60d64004800b06ca04e410680569037183402883f517420d641a886db0dba0b9441a836306b208442fe8059012a17cc09d890f01422fbc40d8c64921f0d8c1ac821118962fac40dc1ff13bd1b763068eaf16351b6e306805110360fd62ba83fe80a348ec36d84510bfa17cc91d83f5094e0dfc21685eb06a2057402881128db748ec1fa842f0c1a2e843f387e30fc217f42f5835906a2056436d8b1b05ca20d440d8059121e085c4af8cdd18ca312c0a086dc92bf257c6308c7f0d0e05040f1931300c9257e629868b03c6219c4098065028231b240dd23b103648ec22880a11831206e2288c168f3b28e451880d513551b7651d8a410eee290a36dc60d1d5d01563ce800d00a91b1621c8e1880ab01543ce8cef1636042414887e70fc217f42f984290db610bc36e8c87180a206c20881ff0d1e1b141c246dd8d0a189470c82910fce1f842088bf712be1b746094997842e403a4afc41112bd1b6e58d82910fce1f84366868f1036189436d8411142e257e5fb86eb2102255e0098a148db72c6c3218b070db523ce375915d231e458458181e290372c6c1b1835904221f8c6438c051a5e07fc20887c58f4a2b7a1c7c4e7071d015602a8d2b0c4a1e74677868502121f14208800d181d1f1658d8cd90f8a2c6c66c8d2b103610bc70c481b85221f9c3f086d30d9a085c3478d530f061dec52d47c585221f9c3f0915d22a64584461842f1ea21b343478d528f3b04242fe85f3084617e432183d900aa33bc58d879d0db6102c67046db8fce1f943f1836306b22d5c5ad8b590c9a1bfc3288ac90db62c2a3cec5f90bfa190c1ec8b1b06c60d6468d840b0c9a2b24106873180160842393c4d1094901566778b1b0212190c3f387e50fc617f42fc85f306c60d6402a872709b2108c66883d908162d5c5ac8ac90ca2083453d817b0e39136658d87e50fc6272466a871b09b227f2393c0550c861f943f185fd0bf217ac39383d913921c6c1bb8c250a1623cc39886a50d4e2dd2398c2910fce1f943f187e10e9623cc5cc86a916e51c9e02a8cef1636042439389c70702190c3268b2916291c9e2fe85f308463344044c40b0c99015608486430fce1f8c2fe85f90be6015404489c908460f6432686a70d522d9a326c7e70fc62d5c3528b5a81131f9414887e10bf217ac8ac8cef00aa) (q (ReplayFast.packedGroup 6 0xa443f387e50bfa17cc1af80590056136433b867505ca074400b83d5084600045458a15153e262456d824508e21b7c5ae808a89b300ac58d805100aa1f9c3f08cd71426301c0f3805100aa34a431680891a9e2c6c66b8cef21021e0c3e28a9a805702240f3805100aa2c6c67782170056136466b8d291426353c31683852102102c5ef8ee889b3014414887e70fca19dc47f819f190e323c697868503f6399a015c7e103ce2c6c14887e7085e1b3434082170112014402a8cef0056335c6948a131a9e1f1431681df210221b43bd8e728057079c0c4805105221f9c3f2836306be19dc33a802b03a102260f3805100aa33bc14887e70fc2022445c868f0d9e085c217818900a20a443f387e506c60d7c67e86770cea23fc0e88c87191e0f540fd8d0b08160e12172c05105221f9c3f2836306be19dc33a803103a102260e6805100aa1f1458d85fd0be60d8c1ac8b0700160014009842904222c040448ac8839b014414887e70fca17f42fc8677039a19d20f3cb1b19de0a443f387e10bfa17ac1b1835f06b20d4426c842f08b6079c34792910d9e265c65241e785ca192c3f287e7052201443eb8677033e13642178b1b19de331c66e8b7103ce1a34651800d142e29ba172c64b00a21f9c14887e50fae19d426c842f163633bc2f9836306b219345b881e7041a00341728011113a04f41ac8b1b0ee60d441708689022e150c1f988bf232a3404644923d18750b962fe85f308521dcc67787e30bd60d641a882e50b02256452c855f1431193602887e705221f943ba87d6839b073436e464b8fae2c6c677836306be0d641a8864d194a2a24005864a8c9b2c6c0288b710c9a079a3ebc05100aa33f23e2ccef0d47102c2088a011a2d1366028805509b232fc3e287d70d46243a45cc68f1171243e02880551636335c67785fd0bf217cc1b1835908460f6468b840b15ae0e145a98211042e2c04047919e8d471f5c3e28b1b0fce1f8c2fe85f306c60d64009820d15ce2b9435188db15ad1f5e02880551a5233bc3f387e108721b4c11d8c288f8b014402a8b1b19ae284c0ff800b181902262fe85f907c2014402a8cef0be6108c68b8b010111136626c87e50fce0a4402887758cee33bc1a8835f06b20d8c58d8ca50c9607342fe86750bf21b7600983da8c9701443f382910fca19d41d38677033e0d8c1af8c8103a207ec1ea8a751961136602887e705221f9433a83a70cee2c6c67787e116e2079c36988b90d1e085c11d81930d021d343258c87183a336c314843909b2268a325cb1b0c9619360068a148c972c6c1ac8363041a33bc32587e70fc60e1457286a315cd192e67782912542323c21c8c1a870713d4142885e86cb07fc60842cd8c5a063214bc629178d09e6028864a848f1bbc30441e98d2e398a0c1c051172505fe5a280f7142101460288cef02fe060c12381e916da002462241e98c9a091c0c1860d0fce1f8414886cd085e01443f1836306be0d641a8879b03da32840f8868504f20d946a7861503d2347c1f788bf232a45c448b817925ce0dd213cc2470d0a18343f387e105221b3c0c18c85198e19341b1835f06b20d446508b1b042e1b3421780510c4e069c81e91a710ba39f4463861903d20fba123c17f00160d8c0c18c8506be05fc00081d10fc20a443f28351048e466c3f0860d05221f9c3668b1b073232141af8351052e1f9c3f2867d14d1091e0bf800904f2091c3b98183190a2c6c02882910fca1f842fc85f30bd60d7c1a8874b07460a5c920861309ca12942bd8a6b059a154467b42cd8fce1f8c58f8b250d462c8a13cc00d02fd091e2fe80510be6091a0c1c0510bfa17cc0c182478706108a0c1c1830d1a18343f082910fce1b3421786cf042e403c0bf87e50fc6193413c838507de031452b88c916d21fc45bf8b8303c6091c16482cd16061e0c8c780012532191495589c51336059415692ec84f3060c30687e105221f9c366842f0d9e085c807817f00a209e400681e884f30d641b1864d041a060c346817f0c1a1f9c3f082910d9e085c366842f0fca1f8c13c86190c26102c0298d17191a2da40fd924115ea2be43278ad28cd70d8c1af80012482076c54142798c9a19ac30a87e10c1a0a443f386cd085e1b3c10b818306b20d8c106868d02fe1f8c1af840b00a6323468d8b69001207ec61e827904ce2aea335c64d02fe003430f464d801605fa153c2c51606074a0c1c17f001605fc0068cd10bfa01442f98423030618343f387e105221b3c36685f900024a649558bcf054e1b7435289c31332006c00c864d0cd62a1236ec7e10c1a0a443f386cd0d9e4aac2fe80510be6108c3f185f9138a266c00d80190c9a2a1c335c66b07c50a9e5e7835906c608344c489b9003600647ab41d38fc603145bd877915f5060e0bf840b001a33420bfc3510c1a1f8414887e70d9a10bc367821702fe403c1ac835f06c61f8c3cd91a305ba329a0bfc1d30be617ac02881830b0217f4214868502fe341c13882a70c2e186c30e80510bfa17cc21481d3018a17ac0c185810fc2183414887e70d9a10bc3f287e315021dec3bb8b7f170619148a9417f854e185c30d861d0be617ac02881830b0217f4214860d0fce1f8414886cf02fe20ac68387fd15010a9e0e985f30bd601440c1858106b204ec2fe84290c1a1f9c3f082910d9e0d8c1af8351042a) (ReplayFast.packedGroup 6 0x346c65887a50c56012c59591a7229e085c0c786d30e6e1cb40e9410980aa014c5b885fd0be600ac1cd842300a21f9c14887e50cea0f3c33b877319de1f8c2fc85eb0212347468d88630f4a15ec26d8d130aa22dec5d18ba7171e1a9c3808af1232e2c42084ccef00a6190c015839b00a21f9c14887e50cea19dc0cf83a70bfa17cc2118055081604242fe85f30056014c1cd842300a21f9c14887e50cea0f3c3b98cef0fc617ac5f18be110c61e942bd8bdd030715445bd410988161a244ce889f1142200446180230042369c3f387e50fc62dfc0848b8281130ab4295808882130ab42958471049a02263af86df24f2252202ac05300a21f9c14887e50cee0604136405380a600ac02a886300a20a44044908919b502260f18053005601544318089198a01440848cef0d121f943f186ef030633644e4871b19a212ac2058a7683cf06a40c641e380a600ac02a886301123314028810919de1a243f287e306c60d6437587a50306336c3ab8b6b1656242447d890b0cba35f40cf826303c6061c920821083c71f943f1836306b20834641817315f1074e1cc8b9c8113014c0c18cd680ab022469f805500123a02044c051021201542f987730bd615ec67785fd06c60d7c006800100160224335842303b615443bb8377134101562f987730bd615ec67785fd085201540f385fd0be610a40298cef03c6335c606841104e2074c4158cd283c717f42f9842919de1f9c3f281e30c4e07f42088b790c8a2dda0fecbf7190a2fd20f1c6f319de1a24015829103fa2a2c208823d22ba078c304423d895649bc0088c0f09662fa20fec689231d079e34487e70fca1f8c1b1835f06b20d4469f81fd082208f202ac5fd0be610a40298cef0d121f9c3f287e306c60d7c1ac83510aa21dec66a8d3f03fa1044062877717062dfc3228c0280a71dcc677835906a2077402a85430aa22c0c02982e103ce33bc2fe85f306c60d7c1ac8351085207f42088afa80a7014c1bc862300aa077401587e30bfa17cc1b1835910c60a9c0f3842904220d94062877715bd0de667780550ef62c0c344837922ba45840f0800d03ba255a1bcc0550ef633bc34481e715162d420f3c00b03cd0dde2058d1283cf0d8c1af928300a601542a1805102121f9c3f192410cd62f0c3bb8bb116cd01560298cef0d121dcc01582910be617ac02a857b10c6079c1bb82a70dde457446183f3085e0e841bc924115150de602a877300560a44677868900a617cc2f5857b10c6079c1bb82a70dde457446183f3085e0e840ee80132482285484042a7854e33ba1bbccef0c460a9e2088bb3001a30420f3c02b10c61224028810919de1a241f888bf22e2245c582918f0c460dc45998d1d0f4a00348f98c1080ab014c67786890fce1f943f185fd0be6015421181e7047b0fc40628b7916ee2dec46186450f01079e0298cef00aa2a2c028810901131f9c3f2836306be4904000800b16c62d840ed865114fd0156029802b19de0da40f3805510c63ba4006823d058a1a2420880890c46304211ec05316521ff20f3c1dd06c60d640f38271001a08420f3c5fd0be6236a02ac05300aa2ca454841e3918623641f992bb093d0156028800700a60774677841100aa12ac4e3801324822ca45398a0b142a298a02accef06c60d7c1ac83510822015400681fc811302248ae405599de1a2401582910de6079c24f84e7074a10bc1f988c51192230c4aa87f122ba078c162805483cf235446b890901120b140f1cb810c8a3d3a044d1d522c201560f086a90f15014e67781e300a61044500405383c6015467786890ee617cc2f583f1117e4654029857b139230fc6a5405399de1a2402a83f111921fc446289550056078c1b481e70522014c21783a101120de415341e78de63d8477441e380aa00ac1488053085e0e841d38cef0d12462468b405580560a44029842f074233bc34485fd0bf2150c1f3855116061dec69f886300aa345c1f188bb0002303202acd4d0d121f9c3f287e30fc227246a587a500961b4c10b84a711e60ddc3948b8280a733bc34480530d460fba029ccef0d121dcc2f985eb117e2314464891712aa1fc402a857b1a7e1bcc2a8808900a633bc2fe85f30846345c20582a680a733bc34480530ef200348f98c0c811307743b9835906a21e2c0f086a505c22e02029c5fd0be6014c46d80c480ab23243f888bf11f2230c677868900561f943f188631a9a1bbc8ae8089139201546a587a500961ca45c5408999de1a243f387e50fc617f42f984231a2e102c062872917062df43bc86a503c1015601588631a9a1bbc02887e50fc627246a587a500961ca439a8b9d0e0a0e6425589c6805733bc02882910fce1f943f08b1b00aa079c044802b19ae34a46a7868d0c5a078c10b86d3085e08f446088c311560e5c273874b152a353211ec7e703c6085c3f0805100aa2c6c0158cd70da610bc677868d0f8a0fba0f1c1e700a201540158d2919de2c6c66b868d0112353c1ea81e700a201540158d290c5a33bc58d8cd70d1a02246a781e3047a1e0c3f743d58c5a0a443f287e110ce1fc48a791a104f61d346a682e58dde243211eccef00a2015458d802b19ae02246a787c51ea1073616881e2805708f40e6802a847b079c0c48b1b0fce1f842fe85eb06c60d4411e402b96360d641b1820d03ce0624028805519de))) (q (ReplayFast.packedGroup 6 0x27f63ee82ad0a5627f43af477982de05a40af816b02da28ec4c98b4513ea27045a187db0b2a0ab4295875f1292252c93c851516821aec59b85bb08ca23f23bbc5ff06c20d46337922081eb05a40b587f90bea0d5c3b987bd06a21ddc0b48a3b02d603d44fa435182d205ac3c2877906a11dde0b4816b0eee0a461488a40967f1c443b84b3b8c5a063a127c24f04292cce0fc817496630eb4991403f82c6059c01f4b2984620662592c6930da12c8e33587d4963f172c0ac4b1b8a3616cc2f14b158d320ff2589c2590131135e26a84d706c52c463438b94961b1a4c11a81ee9617490c4798552960f0e8c23a83a48d3f1a7c3854b05a4d20e42581c3ff08e61002580c0c30a660d2c0764afb8ba21f521cfc5e70bd20e7a3bac47307aa12a43ba84a695eb180c1b883e907252bc6348840095df18c49864ae78c660f1430a867895cb08140ba4adf8f9e491256ec63b04661b4256dc16f02d211340384ad98f4a1bac25d82670e152b5e437817495ab0ebc0d2927e8e3b1d8c38e4ad38f4a1bac54fcd610d612a6e8a5868d23052a5e95692a4952b16f4193815095272fec0048c3695230bec3d74a8f8c262a363b1867a95170c5c1a34a89a2e246541b980b902ed295e23c8a56950f0ee43ab8373150219720e9c5970b7e074a109c3cf0741083e107835504252a1620693448a2b093423886de8a230ab429580e5253a022a204c5150bce1442202c4050812225a0c9c2b304a2064c0ec4a838a6a14b41d14a81914a244a53fc44d07f929de1d286d10da61a3c3254a758dce311c9104a738c764ad2537c63f0c2129ae348845107f929a631a819a94cf166c3de41818302066239ac63b0e69298e3de872294bf18d40e082b7033525760f2895c94b311dc35f81eb040e4882300c5a30c01295e129806b012929261d78db694631a64197c339065e07ba300c6010f7a0c0c0f64a218b9a0cd43ea4a198b9a285e19787d4942b1b3412ac6d704aa4882479c5bf11e5284e2068370941739c43d74a01842e07aa4fdc69303d52786206930906e9276e16e879e9397169409e49c99022247a4e3c3b906e1271603d8020938718ec11d819c864316e419088989367376c215d0e9075e4372213c42b0be2109a4d1c74d0ea614c43b849a1900a229a4cdc3af06e12666320819c932f037c01149898f0619724acc5c10b8e12a24abc2310d2618ec46ac8d5029924d62b984a8925307bc17f81ea845308a412f8198921f072c0cc48ff8d2618ec36b48f38a5e0dba46dc6970466398a462c641033223140f748d5833223160f583290566208245dc1ef104207aa44ec3330b9605723bdc693046618ec44e877b11730cb40ae477b8d261dea44ec5cf0ba21b5a431c69903d920d6217807900e520ae45887d69043095c17f82e8902b12ec1b947fd838218d433d47ef865207ba3f3c16f02d21f96118806e8fc70b8408847e1a6d2215a3ebc62907291f1631283ad0cb60e4c3c1c8b112251e0632083a08ef708cc0f747758a5a1d1e2e383628e7f18dc3e7874a8e6b1b3c36b92d303311cbe2b983fe8e53102c1f7410f865a171408781588e0b09645c446dda29e22ac1ca872f031d1a8e3a38d148ce714c43b7466b8d1e18bc9a5464d857e19ca325c5c9066a1d243ea46458d0e077a300c30d0f79098613080988bfb14fc07645f9a6961efa2f9c53f0ee117ae4d98a67016e276a2afc617030d13662b984a687ab16642ce84a687370724145819a805700ac40a4379805634221bbc02b1d2d0b5e01582d686df00ac4944367805620821b2c02b244d0d8e015860085d300ac1b342e785a23b4a13bc2e706920ba213ac27706a609d21afc40306b310bc1fe435182fe294a148c0f913f5014634c8610805700ac0288291054f1a443084279914a24d2138c70b24a624da134c26906e509b60df819a847b16f41939228805700ac13c8d0683fb15dc08941e3939a289c07f8a2083a712842be41838d2e0b740f64109813604a2062c12b00ab2954029c7f71071012e31188fb12721974979873e805700ac02980510fce0a443f286750cee0f3c1b1835f009607446428cef0212102c062804b0bfa17cc01580530736108c3b987e30bd60d8c1ac820d00aa2b7c0e981fb106a218c2bd81831929074e084805519de102c06285fd0be600ac029839b08461dcc3f185eb19b6218c2bd818319a90426029802b07363382062c7e50fce0a4402880530cee0d8c33a802b079e0d7c02581d1033e0e6c67786890dde03146468c8519a207ec0ba8f8f109e49248b08e64818b1bbc3f287e7052201440298675005617f42f9839b08460e9c67786890fc6102c062810917061ca492641098056014c3f287e70522014433b83630cea0f3c1af804b03a2321402ac05300961f943f3829100a219dc1b1867500560f3c1af81d119de102c3d280550bfa17cc1cd8423018a1ddc1d386890ee61f8c1ac820d04e21c6c2558a8f06de0e94450842f1965015602887e705221f9433a83a70cee067c64e927f190a28c2025c05300a21f9c14887e50cea0e9c677868916e2015408486ef0096074c3d28cc3133a18ac92541d38bfa17cc01580530736108c677840b018a1bbc02887e705221f9433a83a70d121f8c5c187292641012e37787e50fce0a4402880530cee067c33a802b073633bc34487e30fc2) (q (ReplayFast.packedGroup 6 0x1dde34c83fe8ebb0ccc58f47178c820e92109c63304250cee19d8afa8e1f19041d145f3858217ca351c5310d45098624282608bfb0b042fe45a18d3207ba15ec53d0579013e2d0804e8d4b0eb4326c6dd0cb917ee1dc83728bf313d41ca45558a4e193c3af45478a6e226a288c2450dbd0cf6156875e864f482441442f98f0a0be2191c891240609aa17cc31b0f910b3e07b89ea859731f447c870a80971d5c02542918f9e1e8211ec88b12c506e628384a882ff1144578417b8a564cf20afc4cf094d02160b4816b022a0214634414b80362b020a4c2a90595051e30987630ce9051611981988287184c3b18676828315448c74125834e37f2090c68315a5047e156852b246103f6737812881eb02a4094408581ea041c04240f5810a05a40b580f501fa274207ac103010b05a40b580f51476047c5a08085064e0c8c3fc86bd15f902160b580f513ea05a451d85ff06c2047c5a09221024205fc17d859502da27040dc8b430a560ab419e816f132602140af81250ff216f43e5896f12e223f48af846504862cdc35f8afc824b05bc4c981691476057c35e86bb15fa2cdc12185bb08ca2262090c3570bea1ef433587be823f05b407a89c103722d0c29582ad067a05ac4fa816f132605a451d835d02be0d5c2fa8361049a11c40a4817f0f7a1efc092812105ea0be408f812316122b1494f8717002e0064538817b232e076c106863523f104960b689c102de264c0b48a3b02d60c9c0a3814306460c7c3fc851115fa2c6414880170032064c5384121828a11c41268899068e04840928b4d252a29540a080e2828b09340a24149849a14ac15682fb047a05160a58149028a0d1c5a69295059d08f617d859508e2093429582ad1132178c0a381431406295408e80ee83730cf407a816d138205ac4fa816f132605a451d80850bf60d740af83570bea15540dc82a9053e0a945388b1916121ddc2a38b410ff211c42de85f90f7e1db4326817f0e4a2cb42ca8529047917e60b689c102d627d40b48a3b02be1bd4389870f167205fc2c7852514150cf607a8169147602140b583570bfe17d41b087df0fb21f6c5de8b410ff205fc3c792210d7217e20dcc0f50f4e15543ae816d138205ac4fa816f132605a451d80850bf60d740af83570bea0d841a38891254a2d3494a833d24c22184596879d14e200644778b390ef21efc3b8817f0c8619b40dc8b4102e211c4352808d158a00d410a479d81ea1e9c2aa875d02de264c04287770f3a11c45a047a782d228ec0b58327063e1fe42a38b188aab05ac07a89f502d228ec1ab85f505ea0bec584855502fd1e760b689c102d627d40b7899302d228ec2fd815f068e224494a9261067a2cb432687791672163c29280b711320514071433da52a2d34294833c8ef31bd4386817f0b2a1eba3aec16f132609241268a710eee2d023a2cb230ed9155638787be8a9f49e428a45478bf617b41ae834f0e8a1dbc5918d14867f1a5c3cf433d803611bc073811d011903d607d80f4859700641248a9701cd0a462f6834f0f1e2bdc59140f582d205ac08089d4810b17b40b5834f0ee603d43ea82cb0e8a1d0c0428291135e0cf407b8a0913de036c627433d82d228d452680d5189d0a460b4816d0bea0d5c3b987bd02de057c0b585ff06c228ec4c98b4513ea270459e8b190fb6165417d80db0a3e16dc14f831f0f4a31743b19221168209342388898810b1dcc2f6834f0faa1c942fa83570f7a05a40af816d0a8e15542a7833d067e0a443ed808501f21de43ce8a390a3e034644b88e509f102163ed816902de057c0b589d112ee27b44f980d1053e0c7c28f84f911d2238c3d5924f22ce220404280e4867b05a40b5875c859703d42fa83570ee61ef40b4816b05960cf43aec10501fe1dfc4eb433d8ee617b41a787d50e4a05bc0b58949067a1d743bc80f912ee11c423289f70d7627c23aec33f0a560ab42fa83570ee61ef414887db0a9e151c0b7815f02d617fc1b089fd11fa190c4a592210eba1e9c44c87a901f225dc12689f68f5305bc0b4897d049a28f219ec5f506ae1dcc3de8291067e17b41a787d50e4a1ea419e494982d205ac51f80f913f10a460b4816b05211ea60b7816b0ef203e4191897713ce11c435e89f68ef305bc0b4897d08e2119451e86bb146d0cfe0b4816b02da269407c89aa867b0cf419f854f0a8e057c29588fd12961ea2165c7730bda0d3c07a87d50e4a17d41ab87bd02de05a40af85ff06c205b43bc922112f20b2c51d8993168a27045a18b410fb60bec156852b049a2524501924f22be051c0a182cf94aa047407142cb82de05a40af82cb059e26bc07b8a5114a626044a68a4e92f305bc0af816b02da27d45088a0f12f226a450682cb059e25363ed82ad0a5609348af8949929a1ea63d2875c8ef31dcc2f6834f01ea1f5439285f506ae1ef40b4816b0c861de416582cf0f52252450780f714a125264d7872502de057c0b587dd055a14ac3af89411292253443d927922be29044fe8a2b01ee16ec2db814512f22814504828704861b2c3a489e4945705bc0b489810a2a090c52786bd145529060b78169148203dc4c0851508ca293c35d8a4a948305bc0b589790a2a119450686bb14091ea62fa83570ee61ef40b4816b14821ea45084b498d262bda520c0f70b2a294a4d7c16902d605b44d780f71351) (ReplayFast.packedGroup 6 0x7c4629c21715ad312e34288a711924a3a4d2c3a1134a0e925bfc26316fd31263aa91cc918b08cc34988c495b71d8c39049a595b611344d28a7e988f150c1fd4c458f461c8a469c8d310f1310e3b1874a98831bbc8834c3f88ae084a61ed0ab0dde42b261dcead0dd63aa2619c5a30859253622b823b129a270a614c7230e360aec339444b8d22112a613cfff0dde4002612d0590dde416a60ed0cd0dde433a60dd0350dde40da60cd0ff0dd243f260bceab0dde3ab2609d07b0dde41e2608cfe3181f1bbc7f24c0d8d0a45e25f0c68717c1257e20a820512bd301e1428f1a80c31ba40304c05a39e1aba601c68d17df2fbc5bd4bff83f6077a363c6c70e512fde25d8f0697eb102c3428be897e70ee44cb4bf1a1d6184c8744bef88162fa2470c83d11c1111e22a844706c51426284845507492fae4298be9914a231c88a4be38af20ffa5b8c1a716e1228e365857911452f860fd923497bf105408e8ba306e92f7637990ee979f1b6c1ba4bc7861a1e6a5e1c68721452f06378806087330e642714bbd842e10bc03248d1999619fa21ec8d108792eee08780768a0314041d14bb9856e1dc2196c32d02b12ede8548613214d1e8621c8c55129d1b9e30990fc85ab18343d0879905aa1efa372c82904aa1b943734bb3839629ca596c625075a2cb25d8d20f06792ebe8108613204506de65c81b7197a2afc2f14b858c4a2e125d5c80f10a52ea60ff81e0974f07fc5c44ba3a686010a58bc42f162d2e8620a820500852e760d38b3295af069c56b889a9733081491e4b85970a31f209ac13506020c2c0f64b9784761cd24a9c9530f152e56586823508a231e25c5c4b117152e4e25884af1c292e3e20a8a78971712bc7854b898d0e07825bcc62516f12e168b88a7884e312ec13382708d5312ec13386eb0d512e0e2bc84009703182c3b2874a96cf0ebc5b34b7f8f462b4a5bec6831fa92dee0fd927c86b3100c1ac839296f30eb445988a716ef0e4c1af8a7896eb1d5432e4b73834e1834429885d16e305d4500889a96db06741598198837f06fc5394b6b8dda440a5b4c28b03392356306860b046223546204b679bce266a0edc199033a0acc0ed4b65a06206a48064b63834e3eba350c1b30d412d861d7839296bf0ee40d9927e92bf18248ae8c7d114a24048ca895f06e12d6e51686ae96b31a6c32d4b578de63ab25a9c4af105d2d463769032969f0ebc40a4b4da3663eba4e0c7cf13812d2e31292c8968b14cc0754b438c5a189480946db8db622824afc95f0d5d2d0630982558c1a182c3e7825510512cf627783969673067c5394b37866e05624f3c9e70dad2cc61d6919522e223dc0ba8a790d4e196a596c4ef07292c8e119819c963f14b426e4b1b8b82362a58cc3a7085e1e021ccc213039606640cd86a307312c2e1d384e70e1d2c26584862b0c4e3afa584ce990c463a6a57ec1a7034a35c257dc68524951c2613c870895bf492c2fd4add84f22b62431c52d09c90c1618282fd10c51e2e3d2878a95a705e4517c6b1145b240442749e9871a0fba210c32905d1106e20d8420939f0ebc3eb42db833a0b6c0cc42cf86522b72082c60b15a503e607c8105139e03fc5174105820a0b3a07cc9e9161203e45164add86562662569c4fd15061292560c685075e4c823a3c40116061d1a54bc5f10bee1392548c7cf0f311aa634186a894974cac8ee459d8b3a166425149e394963aa21ccc39913c529de27e83cd0e1d29c64538374949f1b3c3708a4e94a7166c3dc4a51846624a2527c95908b529360f882c510c5292e1338e7694833a8c3468e9c8897112c2008b0b07f928fe1d78372947b165c2ce83fe87db102c1f64a3b834e216a0fac62b034e07d251cc68d07e5216e3158285031e216c4484a378c1a182c1e6866306c6170c3664a0994120ffa51ac3ad0f4d28ae221841b07f928461d68a0f86e6499c4454a0d875e49b2500c1f11401282e2b9872f14131dd42004a058b2e0d8a4fec90d04f646f40c749f98eaa1cfa271c3cf0745138627185ef09c127de28384a491470b743d0473d834e0eb4350c1770e02197234fc4ab094a139c4be469d8d0a1cf2138c6a904e20dd445388a32366242c34f817884e31a8434e82708d5324244868b21121646cc38586a902f127d63428e3693e722948b549f188164d6a249c493231d27be247837290a3242c42849ed8d0a27ae2058b2093cf085c44d49e58c4a275e1d68e6893ab102c75149d198922282134c1a7075a09a24e0c60d0c161b34330874c935f1d543a849ab8d7619f24d4c0a31cfd10862108362934b23cc200499392022282025c6e9009505ee0b2817a9303180c924411f82ca047a0a4c167029125f63128b3092f30ca414940618d0a01824bbc685264d20c60b28830925716bc495496382ca27f24abc4611635253631c8a768dbb18a436e48c5918a26624a4c6e925ed23fe3118eb883571a140d548f98d0a47ca077c7dd01dd17e631485f891c71a3c8f347298d0a1ca244dc627207922463118bae911718a45f84547857e151a19ec52b0679051e3188146828718c40a141d78b2a2a420eac1d706b60752430c69315b920a63478ade856b0ad407647fd92ae270a1cdc63107351cbe34a872e8ff307fc32247db8c2e1ff23d5c23311fd1ea634683ee8f4f18b41ca479d8c5633023bcc6391969)))) (q (q (ReplayFast.packedGroup 6 0x5c04c898b130e26e42c485ab13221f7444a91db01de02d4555801b130503be07780d3025203cc0ac81e293232b4400d899093732b3400d898c930f26e45678471130d26e600d846d131d262e565801b131526b63208717160e170417449a783f205e24bfc7f50f7d25ee6ee82671af50a46347829092eb129458d84a892e731843798c2691e71a1c3418685218d231623a8481105120860d48a86871f0e3c252403b807633123f6c03b193d1d1e01d87468fcb00ec504478b807632ca3bac03b1939108601d8420833700ec0cd45ff80762312223c03b088d17d601d8a0a883700ec20d45ed807628da225c03b0895135e01d84d688b700ec479442580761dd21bcc03b104100ae01d802a86ef00ec1bc436f80760dda16bc03b05ad0d9e01d836e86c700ec1b34361807648e2174c03b06c50ade01d82e882d700ec2cb860b06c632cc2e0875302d60e7415b8667167d0d7601d860b074a170458384a5020a2812026c04d162505560aa8d5a85bf188c590420d8c0e27820f2c56f095105be0bc816d97564b7a0b5c63d0e9500ee16f803b002230da0b4c5071275032e3418608810b18cc986403d8dd61e2a01dc03b18d2341c670403b807633bc627403b8bea17fc01d8009084900ee66f80cb03ca00ec04281e500762f8c01e40cb83ca00ec5f187770ae600f663b8c4e8077336401d803d06c22fb201ec03b03ca05bc0b5803d041a015c5fd403d82d205ac01e403b83ca05a40b5803b18d200f60fe8cda8077313c106803b02da032c01e416d881a33aa01dc03b06b900f60b5816d134e05bc0b689b9006e25ca01dc16f02d205ac01d89d3006e25fa01dc16f02d205ac01e803b12e90d860048cd486bb05bc0b4816b1446273401c897a869f07e43f68b3285c310348a542df8136313a0f2cc6903ca33846838cea83cb0794627809b1525079663482e106c2337c1ae816f02d205ac1a7816d081a28cc4df829305be269c4d68973006e26e40f28c2100b626f216fcc4f019605bc0b4840d14661f941f28361189e17b40b585ff12fe274c01b8a2303ca28a461082df08b6033c66d8507148d30860b781690fca30824dfccdf081a26fa519c35d069e0a3c4dfcc4f02d205b468a8a33019626fa68acc4f02d205b406b80cd13590d5e255917685c30d5c1a782e102d205ac0888c6998d2313a689c23313f5343634991ea9a0f15d46834d0b90a64cda63bc0a3014231da684c6851a8129168ca8fae915f1a4c9884891834a05da3f1c8af127e224216fc05b00be2912042c357069e15cc04287e305bd341e0b4816b02250e061c084a69a0308540f54cfd834a063267bc62324592b0e2088221158533ce34681de8e634bac8a892c286c305a40b58110841b08341ab83610e6133be04d8c3699c333cc0518c4e8fc705a40b58357069e07f43f14aa5954a077a106c36106ae083266ec22115ad336e2f6816902d617d4089811105ba15ea42ad23d0976215266cc0a1189d30ae1d7862d185531a60508c6899af08841664cd5986e02746344337a35e4baa0cdc19b033a0cdc1744cd3881a45da128ccd101d9066e0cd82510339299e3dd8a6712c21ef2668c5330a721292665c25d0131331e1688faa998b14b42cf8362998716e43ec824d24092a8e55187d499830f9c2c3889511da157221fc38b087d32fe36f8e0d0f9508f611e82d2997b0f9c2ae47c58916156a2d3c5a70f7d1a9e0d38c7b0d4e1f12210c2b1084132e611592e2980b30140ef4bf3964606a491f8bf2996b18cc3084cb38b2e170c1b1486f90de0b3264fca3d193d32c634c81ea994f16642c0450f8a1e41fc84184b31de5143e2878d231ded143e25d84b1211d1026204850f0a5e0e82652c6d70da618bc910413b8b4e04ea544c7ff034a2a24011476b8a761daa651c63908a64ba2650c73f11c6478415b86150ee128263078a08993f14b43a34a918d1e2a4264ec5970a5a16fc1b14c99881a0fc264ac625072932461d68af495f72bec4ce4bf7895e2fda500c1a5266e28040c648a391462e0a643c627190d323e30d861721a104e61d78138950f188c54348a38d2e228a63dc6251bd12eb63159332972b1a445ca4a0b8d2a282a47fc6e911fd1c76309871c9647189c5d642378c7e08da2ebc68b0bad29463098c7a945718ec59147fd8d2629420e6c68b0399118e23185108fcf1a4451544e38c66138a15cc7e70ff9074612f82b903a132363418fb4991308cc31d819894b329643674a7584be29d25b4c64b0e6917ee59385fa938b0ee40d989c4917722ec77280051afd22ee00780031b6108c631f82310fce2da445d4c87834e388246ac7e711a93216240852f07b50e6631a8398965318d434a934a829b1a5c31a814c934b4144346902291772ca4118823711750b6622689a4839311341d2414d8fce08c40a68b2903d60b640e4882099070eb45bbcc79116222945bb4be38d2a2f8a5c1c69517052cb61d69269165929a60e08a68846f0a3411b819c99030eb44ef8c7898ff1a448f34c7b8ec61c6a3c5c6830f1531e6429885d16e131d68de8b709147228c0f44c6f89e2216a546c19f151931b624183e298cb413c344905a98c7318c85f8689219d318e345868d226d2a6e20681f915352dd61318b750e41307660e86f30de24352630d0090de2309a62ec41506e12d6e5ad817498ab) (q (ReplayFast.packedGroup 6 0xc44778a5c8067277455682bd15522ad407f8ab102c6015c4c1803908d600cc06489b71c06385c5f38525112a152c2a68e111c1e153e34883f4806747c400b8033011a092452e42bd815202d407882bd002e00bc52e8983007211ac124808c86cf04ac0948039015202d44c1802f01e102ee072830d0612042405b8aaf06062aa418c830f13ba03dc0b182eb1082211c8ed896f025604a42e68367155613ec17485a30b3e2ab455880390176260a27dc5350a7a02d21b3c2eb01ca0c34181830915520c3c4ee80f71082476c09580350ff6042405b8aaf0fba058c1aa85270bc611bc2338983155a02542d18451085103961868309021202dc557830315520c6418789dd01ee0d542c185db0b1e164c2c48ab1155a2ad42e0877505d22acc29c8535136e2aac06982ad029e210c95680e5002e006c4c1804901310426186830306122aa418c830f13ba03dc2f485f70212164c2c48aad156a0d9c23f847d08e62aac4c18ab7155e193c02e81510a9e2112084c45d061a0c0c1848aa9061e277407b87dd02c60d4c1758109108220fc8ed88810252147429580a9024f13ec559410988ba17c4554831901ee1f740b181510212476c44a85270a3a2aac559836309062abc02e898282132aa418c80f7029e0bac08440db955203dc3ee816305d62ac429188950bc6476c3fd8129015201f405a40b7861a0c0c1848aa906320c3c4ee80f70fba058c1758355024e2acc06d80b71066476c4b2883f02a2016402e8983012e005c52b8ab10a461fcc44a89b708c200bc5554a57861a0c0c1848aa906321dd401d8ab50b922af445ac7850f95036e184830d024e2acc18789dd0b1e036c2968ab0816f0c24186812715660c0c554830f13ba03dc1a982eb025202a405b85fd817a02d205bc309061a049c55987dd06a61dd401d8ab50b922af405b852b09f702f44db40b7861a0c0c1848aa90f0a0c6418789dd01ee0bac1aa80b70f95049e186830306122aa418c830f13ba03dc3ee816306a60bac1aa851d024e210441f91db09f604ac440803508ca117c4c18aad0bfa026227dc35505d60d4c184830d061e27741818aa901ee0c64093884311ca14741a4858f0b122ac455a80db0bce14e429a89b71556034c1c584fb0e4a1cac55e87910fa9036e1868309061e27742c48ab50b06036c17441278a3a1f740b18151029e016402e80d3130626dc04a8097005a00d400b802f14ba2aac32a846107160ef445a927323b623d4093858f01522d1c55840b782c625a44b791db108e23f4095815108ca00d402c80b681b70c34181830915520c6418789dd01ee0bac1aa85bf0b862acc55e872b0f9a25a44b791db108e05440a7805900ba036c0698983154e26dc04a82b5006a02a409345cd8b5217342e085c7157a2ad455987850e561f220adc70d0ed903a607b80ff143e2ad42e2815a81770bac42091db025600d43fd883f061a0c2405d84ab016a02a41a9835501d203b248dc30d061211742338aad0bfb168c003842c81d317dc29f853d0a66026455c8aab156600b43ee8a5d12ae0aac557916714ae090454e407d95520c6407b816106a60bac1aa814f02a2016407680e90bfa02f42fb85170a7a2ae45598aab0fba036c553807d130600b404a8a5d006a0aac32a812b106e20ec41e920f068e255c3af8241155e1cac54e86cb157901f63ee8aa9063203dc0b082eb00b611bc54e889523b604ac03e88990556246c52e49bb88ce22548ed812b006a00e405bc095130502d605a89b7016e2ac205ac0bb016a26ea549c05b0486022a014c02923e1013623f804c951714fc160876c8e6f1cdc3e4443f8b6610fa0b2c1650a5623f2523c7750b2e128423e83fd0af51d0e3a1931a8ce71d0c29885c90ce5261e2388986946f28dc0fd82051c9128de71981ff20351d16239921c81cb034c07246738e8a19ca519c50509510506379814094531bcc2a8918a944f1de453b82e90a06114c1cf49db8d3215e44ed4a258c1a183c98e48f983fe23e4511c77f03c1287631486f12502222a505c19122a233ca504c4791995281604e8ee093c32d940d281b320e927660d38dac93a7374c1d68dd4939b10ac6e98dd5075a376a215c42b137f0ed41dc90d6937b069c6ed49b983f60e12222c44505d126464ec8128931b099c704498b882a39524c2cbf7216212cc7804931971642ca418cf1704ce440a1a1d20b20e5078e2d6845f1981052e04b814b00d201ac50e414b944a019c55040ef848a2a2a06ec5170bce17dc0b284e701ba02d405b8ab515522ac45558ab70b5603fc29b87df0bc6225c55c883d249e483c45b82ad0c9e04ac2aa803501de039427a83bc81bb145c2fb883103c6005c06e8aed13721f7c04b8099006a24f42db85b3144e01a457140dd802e145c2fb81650b56037449885e3006a20f404c881f0296261206ec0dd0fbe2b1c57980ff0a6e032408b8c3083c7145c0b281e30b56262c2f187df06862b1c07f80c6931720f4927881f01ce0a9455441e38a2e179c0b28ac5156a2b3457682a50fbe031c07380f301ee20b492781e30fee255c0ad8ae300b201a44c68987849a022a418c51702ca1f74156898701ce4a54956894b112e16ac5668aed0c9e15542798830930f1f743aa84e70a2e179c2fb801701de00d449e89310b6e16cc51389b915c601a404b40ef82ca) (ReplayFast.packedGroup 6 0x2af430886b50d1e2abc04a801f0f6e1da417440958b720c34181830915520c6c017830f13ba1c943b387630f9a0ba452989690b462ad44768aad01fe1e1465e407f955a2ac455a84671255007e186830306122aa418d830f13ba058c1a982eb26361db45458ab30a2e14dc4db80b50b6a2ac400f82a90292177c0738983006a4ab4130891b112d00ce32f835500ba0d2403f803281070c24186835506921f7c3ec87dd156e2af455c803300ba01f432f807f8ece1f543c7861080fb0d54910405d8cc24882019c35305d21edc3b8862f0d661984308402f86120c341818aa9061e277415e85e70b52179400c8aab02c60bac01789830066287c18c805d12e201f403f85e308c22abc1b085c1157a22d455a407f86120c341818aa9061e277415e85e70bca2aac1aa87df0fb21f7455b8abd15720d842e185c924422abc08a8ab30cbe0e2c1ce8c7280fb179c2d4830d06060c2455483530a42149c28d8ab115722acc0ad85bf0b921c9455a8abd0f0a1f2202ec2eb06aa20f43fd812b073e00d402c809480670af40b1807c805f0c24186830315520c3c4ee82bd00322aac0b1835305d611bc0178033136e14a402e8a1f00fb17142e885cf0b962ad455e8aaf15661e143ec831b1ae6255a02ec5e70b52179418c807d00ba2abc1b085c7157a2acc3ec80d3133d01f60a88845107e1fdc4408345011500ce175830f061a0c244ee830315520af400c8aab006604a40548353005e11bc2d4816306aa020c50f807d00fe211405d87f71572261c0458ab704920d4452e40838bce16a42e285d10b960ad455a8abd15662a9c3c287d90636146c908873680ff11bc2f385a90bca058c02e807d155e20fc1b085c7157a2acc3ec851b110100ce2378aa913ba179c2d485e502c620cc41e808312ca031c50f805d155e0d842e38abd15661f6428d85e2805f179c00b801b23de26da00cc30f061a0c244ee830315520d4c1758033005e260c00c82e9057a03a4094812b015200d401c8aad00fe005c0788875016901fe1758309061a0c0c554830f13ba058c019802f1306006417482bd01d204ac01c8aad00fe16a405b8abd0ba20d8450f8aaf0632054423288450fee261c5498ab70d7a2a7205bc2eb06120c341818aa9061e27740b18033005e260c00c82e9057a03a40958039155a01fc2d487d901de17142e0845b143e2abc5598a95016e1194422883f157222043fb85190a3e261c55889b7156e1c3433685f281df0bac184830d06062aa418789dd006600bc4c1801905d20af4074812b00722ab401a85a9156a1e14077855d07ca208a077c30d06060c24554831b11ce25bc3e5407f806a0ba42d4807f01ee287c2e285d10b962ad455e8ab306361e1490c80ee81ef0ba42d4831900ba2abc1b183610b822acc55e8ab50fb21e1407788f111d6239c3fd888112de053c27587c881df156c2ae848b07ca453455840e99552277417482bd0b5220cc4b2883f11d6020c0638a1f063201740a78aaf06c60d842e08ab3157a2ad43c287c909e2156a063c5a90b8a174455a8abd063622d2041c83311d620fc4b2883d1552277415e85a902c611ac559839f143e17142e885cf156a2af455787d906361e143e484650ab613a42f1401986120c34017898300660c3c4ee830315520bac1aa83490bce145c29d852f0a7a13ec55c8ab3136e0ab4041805900324a340738035007220b455687f7130e2adc91083d30859020e0188129106e4ab43a7815d143d00c607980e880330c24186853d136e14ec55c82ad0fba14bc559830f13ba13ec28b85e702c60c0c554835305d60d541a4805900320204041803100db03dc0944031906e20ec8ed92ad068e22543a783170b66287c54e806d155d006629e89b70032297400b853b15720ab42978ab309f6145c0968833106e20e443892ad0fee038c52a80d5156e2a9c338819303b22a740c483170486089a017c30f061a0c244ee816306062aa41758355069200bc4db80310bce145c29d852f09f62ae455987dd055a031c00b8099012e00d40968837107620f4956874f143e019c0348a9d155e0c5c07785b3068e2adc2f1824108be297455686711ad5031e15680c701ef03cc07b8159143d00c6184830d005e26dc019830f13ba0c0c175835505d203e4424809900b2005c0188a5d05520f6405481b701690f6655489dd057a031c094851f10662acc41f846a857b03dc07f8a1f0b8a2ad20dbc30d06120d5407c80990062297400b8849006600bc4db82bd036e001c272436791d6156a0dbc309055200cc17485a9061e0c344ee816306a60bac1aa83490dea1c342678ab9085a1f742958aad036e190c3b0894b11fa117c22c8aae836f14ac3ee82a90b520f6491084550a062adc38b84690496194414781b712c6466455342bd8066001c26e40f9800200cc184830d061e0c0c1a982eb06aa025c004805905d22774006804907b60af455685cb0b7e140c23580f909ba21048ed8366857b0af41ed446b8b522aa42e585bf143e03e41cfc31902a10af622a839e805f0d4c01791f080670c3c186830913ba0c0c554835305d60d542f785a30f6a167c2cd8aad156a03fc1b388371072476c95687f7057a00cc235802f01320024078446b9552277455a80ff15622ab406489b708d6026404b800d022e3b541ed840b1db211341fd446b802e))) (q (ReplayFast.packedGroup 6 0xc0c1758355069217bc03585310a7e2acc4db80dd0f221f543b287b880d70c34184806b1562145c0348abd00660064555801f156e11b40178083061e27740b183491572193c03e88fd1102252c49688eb00fe2acc04a87d50e4a1b7c1a0875e812b0c3c186830913ba0c0c55487730f222ad407f87c480ff0c3c186830900fe277203ec30d06120064555801f156e2ae4327806b00d22af4019830f13ba01f4559807f8a6602d40648f1680fb0c341848aab1572193c28b85ef08da16ac2d985b7156a2abc50f879106761c943658a9d0a22249c90780970eb501ae186830900d22af400c8aab003e2adc236802f069200ec29b80950a722acc55c8791136e193c3ea87250112258c12285b3153a1b2c5574069861a0c2400f8ab7005e0064555806b05d201a429b8ab90c9e01f2034c02f00d60ba4186830900322aac00f8ab708da020c18789dd06062aa4175834900fe2ae4327806880ff145c0b185310a7e2acc05a85b500db178c41e806c80d700bc041830d06120064555830f13ba0c0c55482eb06aa168c2cf859b155a2ac455a852100fd01a6186830900322aac293802f01060c3c4ee830315520bac1aa806905d2168c2cd8aad00fe2ad2034c30d061201f4558830315520c6c00c8aab0a4e007c55b846d005e020c18789dd02c60bac1aa83490bde02ec5598533136e02d407385b90b7a2abc50f8069154e1cb408f833d049a09144a18983153a476c03580310251039e1568163112e05ec49e92ad049a00d40738983002e026205dc5b50e5623f44b7894b0f921d6c3b980978dea1ee203ec30d06120064555801f156e11b4017859f00760ba455985390b6a1cac4b189b68067190c186830900322aac00f8ab708da00bc04183490176166c17480e9136e00cc03e8abd156200ec29b8ab3157216d4395896280fb0c241868019005e020c00f80bb0b360ba407489b70a2e01f45558ab708da0c3c4ee816306062aa41758355069200cc55e831b012e1da429887b915661dcc2da92d6812f2af418d862f0c862aac55b846d02c62ae433a82ad0c1a4764367824d130601ac04b8031002e1fca074c517061a0c245558ab708da0c3c4ee816306062aa41a4853f0a662ae45598033157a036e18d85b50e5648aa05dc07d0c860c341848ab50176034e186830900322aac00f8ab708da00bc041830f13ba0c0c554835305d60d5417485a30b3e2ab4558836b0a4201fc55e86cb153a1444496883b111a207c1df80a9016a005c07840bb861a0c0c1848aa9061e277455a80ff00fa10bc317864300322aac00f8ab708da00bc041816305d60d541a485ef0a2e025455880bb0a7e14cc33a8ab30c26122c2d587b911021dcc1b340bb9562145c55489dd156a03fc5558ab708da058c4db80b501ba207c559883923b614c493c88951572145428885b10fe6260c00b814a812b0c3418480191556007c55b846d005e0c3c4ee830305d60d541a4803b012901f6321830d06120064555801f156e11b40178083061e27741818aa905d60d541a48aaf00fa2ad4016859f00760ba404acab30a7203744db407d8b360ba42cd862f00661b34306868f0cea1da43dc40338b361e443ea81470f7100b6558852108da058c07f85ad11fa178c496883d19f6145440f812b14ba260c05a8035005a332a00fc02f01060c34184801915560c3c4ee816306062aa41a983550692007c55c852700662af435986bd0d762a74557846100fa48843218095156602dc55a85ad0bc620f440f80a90bf902de2cd87910faa2bdc3dc409588c20e2c2d98897110222dc46783bd087e005c02c805f017501f6186830900322aac0198abd005e007c55c808306aa167c01d82e9156614e44db82ad24420c3c186830913ba058c1818aa905d61acc35c86bd0d762a74557831712ae457c30882410cca2972019c30d0612007c55c802f06062aa41aa831b00fa0ba49108643006600ec29c8ab3136e16d439591dd26560cf2019c355061a0c2404a8aad2442190c017807d05d200cc1818aa906360064555801f1572149c05b8ab30b6a1cac8ee896b241e1d7c3ad82ab0dea29743dc86651a1d02de186830906062aa418789dd06a60bac1a48533136e02d405b80c78e5a0a4c55340bb87be260a05bc31b067a25044a1896523b61f3440f812d155e2ad401a8744812b00bc03e82e900660c34184801f15720064555830f13ba0bac1aa8403012a16f42dc85b5143e2abc559803b0a662ac44db80b501920dac0348aa70e5a3c9c1c38615244101a644e875d00d203cc4c1801b0fe50256186830900322aac233802f00fa0ba41818aa90636007c55c852701060c3c4ee816305d6178c440883d12ca4774395872d15662a9c01d853301b602d450f812901e61d7203fc46702c603fc3c281e30b5e26ec55785e300b220f43fd839f0256287c01c8069130501f6186830306122aa418d80191556007c55c8527005e020c18789dd02c6168c2cd8aad156a119c3c285af25ad00ce186830900322aac00f8ab90a4e00bc18789dd02c60c0c554872500660ba42d1859f0b3601fa019c7c1003e00bc184807d0c6200cc3098adb00761d2a019c6310c8617bc392830d06060c24554831b0f822ae43dc87730e961f1c299896b176226da00fc35524420d5402e802f01060c3418480191556197c3378a5d0066) (q (ReplayFast.packedGroup 6 0x146c2948ab9156626dc38686a30a8e2d1c5538a5d01520c54124829d11a100b6187830d0612277400c801f156e11f4556859308ee2abc242898309022aac2f4845d02c60bac01680a90cfe20e441e87f70066178c4ab85b90b5a2acc55e8ab50f221acc5234033861e0c3418489dd0032007c55b847d155a12144c1803909022aac22e87dd068a2ae4046870d0a8e007452e402d861e0c3418489dd0032007c55b847d155a164c2428983007211dc557805709022aac2fb845d02c60c0c554835305d60d24017802d119a00cc45e83690776105c21b85e3000e2efa019c34905d60c24186830315520c3c4ee801908ba007c55b8485130611f455680390b260d4c2fb8481155600bc0168477155e17c40b18a9709ba1c3455c87dd0bc6255c2d68ab309422ad2016c83d140604ac043802980b200c200fc0190bee1174187830d061227740b1830315520d4c3ef801f156a1624014847f08f611cc4c18aab155e16b40168ab312ae146c1c5883d112e207c45b80a9005e0eec1de83690c9e2a5c3868ab8805f005c00d80f1136d00b61868309003e2ad400c802908e62abc2d6847b155611fc4c1830f13ba16243ef845d02c600b455c85270c9e23f44968514805b0c34181830915520c3c4ee801f156a00b440f80a9003200a42398aaf0b5a11fc4c185890fbe17dc22e85f102c60d4c17583490e1a056c33984df0e4a2af418d8251198648ac07089b6805b0c34184801f156a00640148473155e16b423d8aab061e27742c487df0bee11740b1830315520d4c1a4883323b6259444a85271572056c339872505f22af2014c30d06060c24554830f13ba007c55a80ff0b12006422e82eb06922ab401485ab0b5a16c45598aaf143e11e423a8983155600e4126812b018a20e402c87f70186023400d89b680530c341848aad06062aa418789dd003e2ad407f85890fbe006422e816305d600b455c8109143e00bc0148983007200cc0959215156500a61a48309061a0c0c554830f13ba006422e85e90bee1f7c00f8ab5005e00a455e80ff0b1217c40b1848308f22aac55785270c9e0f9c47e888103c624b4475877308c615643ea8a9d091218dc361894509bd00ce3ef8163007204ac06291db00b22254580852b136d00be2c481630152207c8ed88950a5602fc4db402d861a0c245568029157a0c0c554830f13ba007c55a85890fbe00642fb845d0be2058c1a983490e1a19cc3b88ab3005a02a440f91db112a146c55583d10952136a016c5f70be212a426f4029861a0c0c1848aa9061e277400f8ab501fe162400c85f70be20d4c18d87850b5e00a455c870d02b61c943e4896923b623b440f855b0152122426f40298b5e0c34181830915521e1418d830f13ba16243ef801908ba058c1a982eb069200a405487cb12de23f40b2851d024d00a62d78785063600bc3e48725018d007e00c85f70be20c3c186830913ba0c0c554802d1572007c3b987b30f222af418d8029155a164c02e8ab30942136c00884de805f164c22e816312d225bc8ed88fd0cfe149c4c18483155500a622e847f08f611cc4c18aab155e093432785b9197d007e00c85f10f720c341848019005211cc557847b155600b455c85f70bd217c418183530e2a00bc2bd84d3099e12842138ab300d200042d980f1136e007c0198abc805f1c541868309005a2ae400c802908f62aac327847f130609342f4845d061e27740b1830315520d4c175834907ee01ac4a28abd0636476415082ab154e29740ca828e80530c34184802d157200642f485f1061e27741a98349155a164c017871500d212842bd806b157a01f4293852b155600a44db407d87ca1284187830d0612277455685930fbe00642fb85e908ba058c03e850b0712110455785b9087901f638a8c7e80d731fc3ea4069861a0c2455c87df003217dc2f4845d0be20c3c4ee816306062aa417583491566147402e8abd15461f548f386910d821b0c2c08aaf153a03cc2d98317048a178c0bd883d136e03d415a405d8a3a1f7c00c845d061e0c3418489dd02c60c0c06d8aa8805f00642f887b8805b1f7c00c85f10e1a1ee41a980190bee056c392870d0ee211742f8830f061a0c244ee816306062aa43b987910f262b8455e8aef0cce0c6c26d8aab09121284559851b0b6a1f244b5896f11ca23f427b859307162ab42398aae80330c24186830f13ba0c0c554835306aa00642e985dd0b1e16245588ab5005a2af418d802f157214dc386815b0ee21c94321805d156e47744b692790dbe092c5298a5d0f2619a4570405d80ba238c529402f861a0c0c1848aa9005a2af418d830f13ba00642c48ab50b1e2ac43ba8ab30b262ab42e9858306aa03943958a1f0b8a0ba429a8539136e00cc55b8d6b005e190c3b987c3067900ce1568aab15661cac554831b14961552017cd6b14a618bc4a284d70d22108a016c30d06120c3c4ee80190b122ad42c98aad0b1e2ac41aa83490b861e2c29a85370a722aac55c89b7003e2adc6b586b3016d007e1a4830d06120c3c4ee8589156a170c3c887d50c6e1c942c78ab10bba193c0448245153a1b0c4a28a5280330c3c186830913ba0c0c554835305d60064555802f0106007c55b803300d20ba42cf87b70b361dc455a8ab90c9e034c0168aae80d30c341848069157a0064555801f156e11b4017830f13ba) (ReplayFast.packedGroup 6 0x3e12235c5f91162091a160c53f05821dba192c7d9064a16d444c44699b1a028c6de44679d2206946b74465930a24c486544639e2a3c642578f0e88bb17a42fb850c88b7099c4a481a7169a24da22ac41905d111161d688148883189c0d38164887f1bcc63e42478c52091a21ec4af24d9108e1d6841688431054102925d06e9105e1b992670fad0fde25484a707cf140c1efc4c905d10f663748bdb12910f4e302926a877f0eb49348a34877b182c39043bb850a2dba1cfc3ad025628d21c0c619099e0e041c3439d8aea021a1cac5cb11710df69a1837486f31a143d043678ade28ca1b0c68914510d7e229844486bb1a2421c8a2886b318c43098a8c86af200444f899a86ab1a143438dc881971bac06543358b7e160211cc2390e6a0cd40ce41978c7e06f4145819681df1a140774351875a222a1a3c34522821bbc89f43458de61bc48a3434181463dc219ec0a3013e3b0219ccfff1ffa01847fc432f814a02740508eca86573d1404d8ed6865317dc903431b8c7a0c06283813b895212941d28b070b82165c54182e8821b0c04086813a86331ebc40384be85fb0bf42104207840e0cbc15b42f9878a18cc28383a285d7185c8fb42bf8c62310a15ec6e9035502ee37480ba80d718dc03542b5882a07fc35842ad88720e4a155c6830dd6254a154c4a7094a158427f82e8854315d420f8419083a134426182e9051e172c536428f8232044c18089ca84ef10544cd42738c461ba43ab8e1e84a307e4679408981120632125c25d01250926217886083c7060c62a81e883b3103493841b79c26008a0cac195075a326a0cacda31fe5064e4e79267133505ee20a8b2082cb49440bb4163833e05120adc4a9094a150c2558c0c82a3044c45c8116829f04b4304414b8872317a05ec8a5017905263139130825b22c445283950257139c3ac8372824f1a1c08fc1ff24bd045631489f4821312942a1835681f3251c2bb804f83060b74027811681ef229446389e906e103d616e8b0c81e31a142058b8481df102c36240ed882a081475840e9916222941c9835f06e1039e5958b8511560d62072c85d10ae453c45288f716562d641b840e194f20dc41dc8dea81bb200445583b501120e4a041c575010612a206dc565120d034e26889f6818f141c062c35d0951030e2688946812b0eb404a8a78817f134c4a340bd918e1a7205dc6290c1102de1198b69145502d630483b511623252041c60d0aea020a04bc3ad171e02569338c94811b0ee40d98625166222a464a408980be0082043c4a901071fb4253407f8822048203ec6d7074a1f041be406d84be0acc15b406b8f9e1a3c36740698e221daa02ec2e304ee0cac0f5405786721f5202ac61523562b9c15f931b261d00e629782e880670ca41bc40318de63f92017c51516ba261a016c6070c0a45f2014c60504e5007e3768ddc8037134c2524019861a0c24187835313ba00642fb801f00660c3418480190036260c2418aab003e2ac423f8aad06d6121455b87df08f20d24175835306062aa418789dd005a163c2f4845d0be2058c01485e3112e20f446e8129103e12f40798ab5091215f42bf879307f900a618683090032006c4c18479155e120c5558485156e0c3c4ee801f1562163c2f4845d02c60c0c554835305d60d242dc85b30b5a16ec55e8ab3156a287c3c886730c961f5455c8aa70e4a0a8432783150aaa47644a1824523b62a7409480670061006e00f801906120c3418789dd06062aa41a982eb0692017400d85d900522aac23d847509022ab45578ab7007219fc2dc85b30b5a093441c8abd15662ad43fb87910ce629543258ab900b22a9c1508031062a24ca014c34905d60d4c1878309061a0c0c5548019003e017400d89dd005a2ac42c7845d005200c409488371072483c46e88cb24f200bc55b824d00aa2abc2398aad00720dac25e84c1082e1a6c37685492316191c36f4055803217a4184830d06a60d242dc85b30b5a16ec55e8ab3156a287c3c88673113a1f5455c8aa70e4a0a842aa402f85d60c3c186830913ba007c558858f0606006402e8349155200a40188129106e23741a9801b005a11dc23e8aaf155a16e42d6836b157a2ad426087910dea294a014c34905d60d4c1878309061a0c0c5548019003e017400d85d90bd211742f889dd02c601640148aaf0b7216cc2d68abd15662ad43c886730c962ae455382a1062a00bc55b847d0d7a2ab45358a9d0072160412180f3126500be126864f23b100a62398477155a2adc01c80550cfd006e4ee802d1562163c2f4845d02c6006c0148ab70fbe01b2014c07913ba2ac42c7845d090211f45558aad00ae0dac01c893d0022300200dc9dd005a2ac42c785f7005203c44db802f0fbe2f1455b801b09022aaa017c5f708ba058c49e85e3007220f4556812908f600c45558059005e364a014c9dd1562163c22e8163002e01a455b87df11ea178c3fb883d130e00a4094406980f22ac44ee848108fa2aac0038aad00ae0dac01c8e0a80bb0d4c4ee85f7006702a407680b4805b2ac42fb85d50a42148c292851915562ae44db8ab308f6120c2408673155a260c55b8abd063600b433f80a9017900b6419883912ca49e48ee85150e4a190c3b7401f80320c3c186830913ba058c1818aa906a60bac00f8ab70902121423e8aab13062ab401685e10a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2847c348bd840a391245cc0a11efd22de83980a51f710b9e168889d05cd22d64118fdc913b099c7f048979f8e027477f488f9fca027478e488d9fca222e0508f88910310440ff868502ea214c73c880f118e2cba43ac6870d4521861e582e881d7334407547538e962ee43a9476f8b9a46bc95f42a9855215ac25343f98d220fe4336c4430cd90cee36b833b00ed0c262b0936e85771a441fe83ff088617ca12ec7a521f10266024876f06a60aec5314049877a0c2438d402584ba11fc024802501311ef68508fd905a243ba184c3090f790a3e20f8011051d0f7e29683de87ab0f242f982e907aa0fea424c2e9147a0aa2423c1850b361c6a422c6191852166c0af4843840a099c569484183f613a2239c20515ad0f061e0838708e64cea32cc479013235641a68658907f18cc9a54455883a115223ac38708ea0ff241ec8e1025120de34288c9114e4bf235ac8c90d69042628381090371178e32084a50bc612a21e6c633160e0f341d147e58c7e06e428385e30949159e2ba87e48803159c200482d81423e4a415c0a31e91208e0518f40903f02847c046718ce229d240cc4150fbd201e20a865a8db71a0c34390ce8cb71b6c1b841e783ce4a2c32d47fb964e271a2f9c56b0be51fb63f68a148fef438c3f9d09f05a23f5a3f6c0570faa1b441a68d6a8fd70a145f947e3813e3c0232bcba306e1030649c88fb0c461d5c47f86570f821b6406047dfa38e1fe229cc0a30a711f7684f8e9f044241b232dc1a90c4e196a3eccdc31ada08846db47d79bb21f360518d908f973d7c3e4c0a11f711f1e7c180a321f51f1605293548f8707fc0fd8e30879b0f3417447bb880629aa3dbc86d10ca203c48b8041037b00bc35741bb837606f415b47b583f246cc91b4791878a16da3c7c1f9081a0074128478b84e62c2c2ea47858b722dfc528477b88161ac200ec86d10ca203c452919500820dc400e81748eeb13b44a747718dd20d1a3b6d111013e3c7a3b5c76b1c8618a471e476b8c5a18ac7364765a35246823b0c6870cbf07ec73c40d7850a13d43f18a3480971a342ea890d165609ec06b8819009626641d3865e8ebf1bbc344890c8ebb06cc543474f834e189c11091a68e8b085c1bd45dd8bba1cde6678b4a8e5f12bc507472b89e62262390c62503660ed44c48b4a819f033c01147179c3a028471347159c0e026c70d470d8dd61a2c63e46b38d0a45ac205925c8ceb129425486310c262bdc15f8763098a1acc3c583d70ce9192e3258a2107491c069b2815f09ce1bf62a187a08dcb07ec343862919591b2e1d78be48d8b48bc12846c397d2067c43681990d83085c12846bd90a6217450046bb881a2fac59946b98c5a2d8235ac8a70d390c36186824e809b05fc5358451161a08d408789fb009a01d2351c62b23524b0a34dc4d109a6187a33fc60d17a9095630c861504aa17dc650467b88061ea21e1c3c309fa0e8a00cc0190f7519be20f8a6a8cdb113c17446698cd219b4574870315f119b638086ff15d519a655d8ab90dfa2ac2280c3c30a01199e37686f3221519860ce8b6d03b60d34149465f977a0e822d3d20f0ebd0c3e18785a68ad3026c7c545098a1216dc46282910ad20ba2328c5b708ae1b92327d1b318e917f61ad8353042a017602e81ec8be715841744533881645ac1b884ab074e14ca2f6c3b5035218a447d864c8bc7165c54189ac8bc31d8c309863102860f6e33d848107b5177e1d68b9f111232522eec1b302ed03de30180f681bb189406e45db8c1a25fa2ecc687180917563748cf689671bd425942398d0a4622071c52501c5082631d8238840f082410341418d1205022e9c9bf13a505562f481548ba31894598454d85f615322e6c68717fd0ad634382b487db1a141f645c9991e2eba1a2c6ed068901a633380688b8318d49ab45998b321d122dec639140d16ee3478ca28b73184c56d4033856600ca2dbc4570aa516d631a890e8a1318f428445af85721dea2d5c68716f516a61e485ec8b4b1d8c309871b06122b6a151c22108720b348f687a8836f0ed40d481b7169509060fd885310da05d40bc81e10c8a0a8c1208265062e223a2a2c40b03f645dc8b585451142229c8b089012366078432286b102ea05e418b824105e21ebc1518bb488bb11743ba45a38a620ba20f3c62703cd164e1029336885311fc02484288b0702847af457f814239fa29fce07013a3892242c449090a14fa2bec4770dad120e297848305d115ee3468aa48a7f01c422c853e8967118c25984bb21b512e687584b9205515762288b828ab711b476345599cb626347174555999e05d22a6c1d70b2a26422a5c28522111526606909e890b1214366454786de12a229fc44905d10cbe19780a1067a3f72197c32f1e8114f62d281508a7702747a14539814a3d0218cc58d063114ce52891ff028d14ae41582468a530fdc2b782e88a2f16fc28985ef0b0114362b284cd0945142e1d787a685170a3414582b681cf0eb431280e689f7027479f44f79a12104403d88bf2326224a278c62b22dd13ae5a791c51f5d13a611087eb25d5137e320819889bb096c0a144db9cae135e0518e1c8983027471344bd9c12026c70e448b8e5e1a542b98403080210bc63d447980e22cdc0394327840a4b82152c1fb19e5038e05c82a5097e0c9c071446f9f0602847ef446d84ce) (q (ReplayFast.packedGroup 6 0x1a3c59d82cd04f6085c8f08b170dad00e6411803902d604b409b862712ca3fec1e08336826f3f744da803902d60f8409b80071fb61a147d58fdf1fb23f846cf8969165631f445591951696261c181c4e70e4d04de0b58007026d074e4c18ed2826f05ac09683e1007207547d58fdf026e132424881d305222a4447183030bb504de0d384a5094e158c008800d04ea2d1409b8ed3113a17aa1f0c12d136a00e40b589bb000e18641c0815f07c24d924ddce2302d526d67ee803902d604b44da83c10a0e06e425284c30b86362a4dac16b025a00e41e085070919170e2e18752891b124425243e18a0a13fc1f085f10b010cde28381b9094a130c3a985c30922362a01cc82300710cae3f88b88807305ac30a812d0072180c316832b1f623fc400383c51b4a16dc0d28e8b23d23f340fd833702e90cae17c8011065500e60b5812d1fba12344da8fdb00221a1401c8fe112d231f48ca8ed31f5e06941e8c0071b3d00e630a84cf070229441e89365094e166c01c49b58c2a238a4c1c09b1e8105ae411816a8717154430488a511b22f948c5838b1d0505ae0b58fd69287037c46bc0eb136905ae7ee816b1fb604b47d5830111ae3f644a191e891af3f1c0fd86b5236605d40d38fde82d705ac7ee45ad840a28bc0ba416b8b5a04b446b816b169225d67f089698dd63f920b5c16b1fb61a147ec862d130517a6452869c82d7141c25484a512ea362c6b285e902d647a246bcfdb1f56235c7ec862d1f8e07ec3598968932f06941d78996935b0ebc54446518ca247d24b5c49506e5259631686271fe516b641185ac927b12bc49bc9f3048123ae0fd86b28e7f1a1425786ed13d516b62d68fdc8ba30eb453c8c7b113e10bc47d8d25105116b67eb8fdb025a16b47d5873f23be1f3c3068fdf034e102c7ec85d118f6215c21789e68e7f04b42d691df0a0e129430f87118e221cfa2d6c8eb1fb91186205893d114a231c8b583710e52452c25a84b708c216b469d48eb8cd63eac47591df126e3f5c7ed8fd9128718b430686b5236646f47a0809b1da628040018d9e926f3f6c7eb87731f8e02f46358c67127a3f8248ccc7318e23fd449b8fca91d704b47eb88d791d63f6a3d1c1fb0442235c2e647858d0a227c48c85328d67102c342878509561acc92d87a304c61c7246bd1af266d1e4e3098ae109a606143c98a50867b3f0c19e8fc10c32235a415c0071b350cf67ed8fc31f7e188c7e2875f236606cc7d780111da104b619e882b0259235e7ed8fc50d120e044b5936490570044768809b1e7d0cf67f1812d1056004419e482b91ae20ac09689651285267e315890d2366261e7ef8fe116c63b4a4c2ced71f5e3fd24b2cfdd105604b446b89650669250e7ed8011000e250a4b2d30d000e1a046cf8c0f0c5625944984381899e0e049b283870b7e329a4a1cfe51b3e18ac0d28fe10ebe46cc7d78ed2814f029c8b343a18d12182446383a122950cd6267936502be211419a48d7825a1236008848c90573f8c4158fab1fb6235c499894292e70ed413948d79c4604b2415d31f02591fce378862b165624348a791b3130d127e0d28df287830f049b2412d825a3f5a21fcfc90fe62c421d0c1fb14462a7a096c12d1fc50dae2a88b90825b2614096921686c31a2431484ed048e23641b5412d825a26141b0848912e63f6c4158fd90c561a2448488d70aa213b41b5ca1d093e0dac0a043618c5604b44c28fdb10561a2421f91711c020e842178360930b3f8c4c28fb89333366c00085451c49145e2538517094926462058c96930b04b44c28fdc931b10bc52149878c5628024c2cfdb181e1a1431589839c6e3f6a4bfc62b16561a9647d862b1fbe3f640d386a492e3103453c496f8dde38da4b6ccc722c525a67f089691fc925ae27383a70a5525a620581fb024125961428f4092c7102c0fd8b91153e1dfc92f49498d121a347ea4545881a37e2249c62d08161a142a28495092524de05e893c888f1ba44fa43a3888e0e8a096cfe3126e3ee44118fd71fb625247d589571f8e1a5c7ec8fdd0c563f7c1d6812d18f1255e7ef8fd9034e0eb453d49499fae3f6c335894892a706ac7e349498d0a24cc3158c7d0c1245c4463869d1fb924de4118fe31fae24dc7d589491f71252e0fd8df10d6925267ed8fdf1fba3d04142892b1241250e3158fdf1e82069c34283ba9283367c0008e26927b1a1412049379fc619ac7eb8fdb1f7224cc342862b038524ce3748fe0926306945b7492ba37a1ad235bc1a514f5050e0e084df02861adc41f491b921a31f473491b311ee12ac5ba81768f0713b41da8b4b0f0638ea487c6d50b2523fe5f28a811c7523f630b8ae091eb492c5a747db800a070400985e08cef18d40e08677190a1f6a390c72118921772137c5a504de16e20dbc0df036d0f06283850309fa1864267884507820ba22fdc5fb1645111e22383a091e3131415445538ac625821e5c2e906be0f2c2a948ef8c4a23b61d680ee91d71a14473c40b0211079e21781e691cb1a1c9814497a6aa3ec2248c6370f9e1cfc29b8752891b3b3c04d8f3c86db181c24887a7091a125c4e8836c892322a4456917111860db4248914a91c30ffc5818c3291bb128458f45a38b7e168a01cc5bf0071173e6038ec6888f13f422341578b9e055a468c2211cfd233e7e388cd81423dba465cfe3118b) (ReplayFast.packedGroup 6 0x25a44b2895711c22f8c2018b83085e15e40fc862d1f0e33e44549193089e010c08d815091c315e434a88e115210c360f4830d030525a6225934892cb028c7b74957906e208a186c30d13b5254e1d780e885b318cc16c494d91621af24a4c9f90cb921be0d2886f266d13ae6e181a509d524ce0018dda9233085c039490780f60ed401048e581423dea46ac1fb11c921660508d90908f18b40d28b61075e0222420c62d190520de2fa87f2905718dc09647f3814a207a3f7c2210b991e5631381a70e6f1a1c42041498c560522393c6f121d91c3e34388588d4b43ec72b8ea507a24292325c09d01423b1a2f5c0a11ef9125e343817a87f313c47ca43e986fe13241fc43d183f2337219ec23513f500e619a802d067a18dc01c433d805a20dc40e8fdb005a145c19a84970e4e0e243108fdd0c6e3f8c1f48fd70fde3f1c342860f0fe60f4216fc40d05bd0cd619a863700590cd601686a50f2a0cd431d8fc30dde3f1219acfdb005a1a943ca83350d1218ec7e243358bd61e543328fab0d4a145c01686211fb631f48ca864b0e1e004419a8737130a20ac31d833c905700443108c7d232a001c6ba8faf1b511cde3ca8fab0cca00b40d9882a8c97192c39b47959fc63f6c342802d1fb6145c35286651f5617ac3ca8011182223523cacfd71822211a332c5170f2a199246ac335133d1e567ed86a50a2e3ecc01686370c7618e480290030dde3efc344897e8d4b00b441b8399805a18dc40e8fdb005a0e647d586390d4a235419c860f0c163f8c7eb8fd9099e193c45984a7120e1104643826303e21c8c3ca81ec920f1ccc5a583d091ab1884307889d8d0a21ae327890c8d4b00b47ed85171f56207431c8fe31fb21a941d6889f1339211e31083e9834e3f8c7ec86a5075a213444f8b2b06e205d41f486a6903b145c7ef43998a2e00b47ed8fab103a19943938847073218fc7dc4399903a19947e383991f8e211c310869f1fae20ae31d882a908f3f1c31b87ef07330ce47eb936503f6139c1cc83d08e4f1c9c01646658cca3faa40ec81d106f18ec7dc481d8e4e3f1c1c489568fdf1a3431081a70d3e37cc4a047378c7618e47de47278c723f62387c63b1f751a7e346867198fa465495f466580223b6c04d8f468c97188430489e5116212ac25284e7169618ec4cc45eb8c7200b22c0c40d0bbd145e317802c895b0ebc35c8a89115100e601c8fdc863f0c7c40e443f8dd21512018c0311fb9108e349823314562db43f78292879f08cc00386608743200c45883b50366033c5a541d3854a085c95e402d805a00440e943998e6e4b2a19cc9331fc50c062de83e706ed021634780848457102c41b4195919232620b1c22b255105360e585b507320f3c10986130d7e19e205bc5b7129a19c453940398de23f8a016c8231fba3f5c01c80b71fb605340168163067218147ef83ad01de0ae4743402d816e00b40a680391fb625247d58163032a3f7c7e383ad0c0a05ac21c8e8714e6067c53d416b985e05ac1c9419592923f7c34f89e482c70c047ec414d829a00e47ed8fab0d6a46cc4c18ed30012389c0b18ae4829b00b405b814d12d23f843b1861303a6134c0c2801b108e14142c0414d80723f6c7d581951f8e27d420580f70b5500b605b8fd7007205341d08fdb032a1a3c3e78b9700590e860a68fdb00721f947ec833981e23f7a0cac7e51fb105367ed80391f561f940ca8339029a3f64016c40b02b63a1c273802c86733f6c3b98fc711d631ac63384611fc10b3e6a88a38832b00e47d587e5032a1a5c0a687cf0466293c3d541959fb61f944fa86850ee63f1c20588eb03f61ad448c87f1054a085c07b891d171a01aa0a2c66500d504563f886b4816f3f747f184ad022a00e47ed8685028a3eb47f78feb0dde188c304890d11621fc405b8fe70c461bbc7a184f50bd62d2c7e48da1074200042088e28816f3fac3118fad1fb61a147f786ef121a1fc401c80b7087d05162568115028a0ce47ed85170956065421186ef13d905167ed8039022a12b416780b7816e1a4c0a28a2b04661c3c338864b0d9d0b3e1678faa816f1a4c05b4711842e19820cad0050d120652211cf491fee13d4211419586723d1c7f9900509ea105c37781950a8a000471544ad895a3f8a2b1c563120d12b608a80391fb612b48fc88d50e223f5c7ef8e8711de3f62388d1f90c3e154c08280c50a0608cc1e58660895b045401c8fdb1f563f5c167840b1fbe3d047ec84f501290ce631486231fe5045619c81151f5600e47ed84ad1fda3f9c7f786290d121bbc3af8b2b0fe222ac21f8f430bd718a427a894f05723a22256c339022a3eac01c8fe31fb617ac34287111fb2091c45288c708160dc464b8233057216d425647118d0a3fdc314840b1e9213d48be82b91d1917ae7ed89491fca17ac7ec86290ebe1c2e8d987f117c117ae7e5824708162294463899b192e36745d98e8486733f5c01c8fab0bfe3f6c167c68517de3f1a08acfdd1fc619ac1678fd71fb624cc08a8fd8859f00e47ed866b059e0ce42ff8fcc859f3f8c53b85eb0d2e47e406285030ef208cc515837706de2db4149803b059e1e7a2f5c93312a5176e17483c9074512465c4886b007909e68b582790e150f862738674807300e47dc43378db201aa166c711094905ae45684ab1186324a09bc61923cd04b68a788ab0f9e))) (q (ReplayFast.packedGroup 6 0xf6422d8a3b04fe099405344d183c602fc23bceff01363dba1f5c6850c4e069c44d91a7237a1ba435a90a9099e427a1adc79503c6189c0d3868507d61a3c31b87cf09a2085c03586d70db211dc910835b0a92427c09b895721511526342809f08163bfc5ad8009117913463428627034e469c37690a9092a127409b854887d742ac37888e1237a273a152c7952145013e0c1802900b600e487983eb21f615dc4a382a5009e429a152c4ab0442157415288a522d6437426784d11061103e8528169213e155485043eb83064b1219fc0a31f450b5604d8f12830700a402d80390c621a3c16a82dd03d2060c10b81f1067e103c1f58ea510ce2bbc18f86b31d3d219e342862d1d56109448691bd06f639fa1f5c62d03e21a3c21c83eb10ce43fc342886f1bb224dc98890db0816325c8be88c10e66456a49bc977000e436a433c62d01461a143ba8f8687d71f3c1f5831e881f0cfc0f4821703060b74317840f21ce1a1443390ff0cd618ac87e86e92602376400381c321b50cfe16e85770cd60cfc1878116881f060c0f881e9042e0b74433840f0c5619ac8848937264a438249bc09f095e3c6c8b58003114e377c8d9933690cf07c43478aef063e20fc35990d6881f1a14335897f234e103c051859b834a4db2207c685234e027c0d2840f0af7374c249c0031e1d103e34289f0863f1a3c3e78bc70b350b5634786310052016c01c8773081e0b5460f8c231d3a290418f8ea5128e19ac98884ab1d5224dc74f431f9846307c3168773020e3aac57784931d3d0b56316877308720b542bd8221063d15ee342868f214a24ec98884e7213e102c8be42d5887218b434786850eea15ec16a90ab15de427a2bdc685087218b42058977093645f2207c68f0c6200a402d80390ee6103c60f8c231d423a74520866b1d520af4755816915de3a9449e8e9e881f18c4014805b0072103c2bd866b10ce1fbc0fd89db10da21948ca93371bb2377449d80850a0e02f44dcc2bd21c1219e34290a9214a24ec4a380850a0e12ac84f90ab081618ac3748b208af71a3c85090e70fde21b498880bd21ad103e3478631081e25943f781fb10ca4654051933713b63642207d0a113a21a143f78aef10da435c45288c725fd0c7e3f781fb1372219c505857b081e22ac409894f00ca036418f49dd9a7a439a4edc0070fde21b43198213000210bc5fa8ac31ca12746850810721d927064d48ea48f3745d43d4473f916202ea249c73f09251dd63ba86f125011d6604f8f02854b46c41524731813e3c32318c02900b600e431885771276139c39880f921451cc6751875921ca18b43f781fb0d0e23544338731115609ec1cb842f1a1e19ac87a86e9138243da3acc1b91efe43dc0c6c18d175918c601483ed82d643c21f5c6310f350b56110862d11aa173424d8b9a831b45443f7416b81463dfa0abc09f1e2504b62738759147d042627a8a3a8203222451a405b8afe1a9c3f980f300520624325810913a206944ed8439020204b40ea8011087218b41c483dd085629f415688a911661ffc8de8021031a016c0ab8a1a825b069421c862d0ac600444ee816b0cd6343c31790df0d0a317c37490e1025a1f3c460930505a905ae31683af0d7230ac0b588ad07d6230c1f649dda13e0ebc07749db805222e24e8c62d002227444df8dd28213028432586a70fe600a408488591efe17ac008863923be3e0c7bd83b90c3e06142a1823893a71ba487649d181423652084c0a1002222e43358f7d1ef63e14342840b02123e1c3158446939f42ac2788f6e937f1a144df49cb8dd2437a2bec68f0f9e18dc2be806a8d4f000c3254555834e10e431683ad0d4e155415649bf881645f44ddc4e702b5268e2068a709343429c7c18bad220926462b191f5020a031428183ca8f7f0274788479b8ec60afc5ec874c84ab1a3c471813719420ca412a459b8f9e1a3c148879b0b361efa4bfc6f10dda44224b4c6ed21d5255e37689fd1345041e37881aa82071a1429941018442041c40980650202040c8e141078d1a219c460810723912386342890c906f1a144c847dd8c622a3a352c615070d1576110886d0b99041e0838a388a4310bc68444d78dda396a212c6f11d55070e34281c2883f27144d089c6805317d4014430d81423d32014c30d005240ba186c30d0aba135a186c5f5061a20dc0148ea5084a14845f1841f21b514860068fe8884b109411087731fba2f8c201868703f617344368865114a465448b837506e205e435880b30a420bdc3818318884b3f7445190a4861b00a43ee84d7061a109234ac20502da164a212c57917062f8c2128695214a436c3528ea51cae185457081f921fe1a1c3158731050a3e023eec02909ae0c341b48be30af22e0c21290a5085e3e0475282210896439c47090ff09ea0a1459a44d7906e00a42fa8fdc805345a426b895712d215743168be3083e100c5c1842f0312228c01483411ef61f744bf8b3c805325944d4862d0d0e07ec981849b092a00a22a0c37106ea0e9c2558540936b112c7ec44d7a2d2135c2ae8956933f1a1c4864999813e261e0518ec6930b028c7b94823a3662de226bc4d7014625a434a882312ae2e0c186842f130a2bbc7b78e7f07a23e0a4c2cf6f1cfe18b41108f8719f225fe45691610b991f860fc81a50fc2335a411c83712fe0c34411497f8146) (q (ReplayFast.packedGroup 6 0x1c9c21f804f0052238404d8eff060624ec0b480bf09ce42ac51d90a891c300a42ad481f8e4e013c014855b21411c9e21f804f020e029e01490f103c6429405386519cae12ce004809b1e29029e34681a7173a07e44298c8715ae39e44638285042e0b1405390fe83c700a40f18302887f013c083802b005243ec87490f309663c5c0048e590ca2429c34680a1007205a406180bf220a4374881862b087d1946014802b020e43ec027855b81f20c0a259c09b009d0c0e0508038809f013c01580290ca23e0c18180390aee24ec4a384e7095612cc00180c31b2228347bd44b3877e3dec003815f1b22156c2ee430380563e0c01483031ede12cc70e85818012192a259cf7f034e2202181c02b1f061944027862d0d2e12cc70e80011b2204b435e8f7b11620c0c32544b38d2e00ac7c180291efe1944027864f0c9622cc45380030b0236447bd830386062d2a196c09d1e1d04060d383ad020220ba180d0a31caa1a5c09680011bad013e259802b009e19447be8f83034e18e42db914908ae14bc28183011ef60cb47b786451c3a0004636807303f6314a196c0f9046a2c3419680768d6f1a3401590e90c4e069c0148b9d03f237cc429884f236639e44639161058a094410b80a721da1ba487586b521ae057c2bb8881007119460838f808aab394c0008dd48a13027478b43bb9cb200046ed41fd8de20eea0b6c26b187230d49004107814607f4083862d0aaa12cc2848f6f000e364434f86ed0de23e140b68f868aab3dec28481a70966041c31683ad1ede1a3450e855510563e1a2aac89f12d62caa284c02b1f05041e08381fd80563e0c01481e303f9140611a81e903f9041e015804f0052041c2aa86511efe1a347be863d001a07ec2808f831c3a069c4408e7900720b1428446518aaa00ac02786511ee51556083802b00523dbc7bf868d001a3e0c70e881f1f0d041e04f81070aaa00ac02786511f15155608384b30056437484f8f0f21c2069c313868d00121bc46f98e50820f12cc0838ec71ede00ac7be80090c7a3e0c0d384258c8a3872083c4b30056155435b8f6f084a00240838e5c884b1a340d2840d16661c9c21288530c422fa235bceff020e3c6a2aac4b30aaa1adc45ec0090006357a35bc02b0d6e1a347c38f83103f18ac37887b68e4f43a439381490f6f069c6f946b78006370a331c68512bd1556259802b1e2e3bfc78d8d7b034e189c34686f11be60992259c0291efd060e2078dd68057060c01580f5009d118e23184b3096243f2015c029009e15540c1893b128e12ac296802b0006030c05f86b70ac6176c273857701e61edc331881f141a437c687867f0f9e26e240fc4890ee6374c5e98bd108c23772331c663213d1ede24487732142435c8758ce319ca118235bc5630bb6139c86c86b71bad176e31985030bb500ae99284770052060c2aa86a7128e12ac49d84e70f6e00ac40f88291276139c4a384ab103e2834433c09b1b21207e7878a0d1af500ae014804f03061a9c40f8829009e060c01486a7103e122407987730d7600ac04d8c51189a11847c2481f9e2205a40158f1b057a3c623dbc9470956122407980010f6e207c414c09b1ef5207e04d8e1d03f2103492d866b0ab51ede3b98f0f187230d433584611e311be678886bb81363df235bca0d21c91a9e16a8f7e8bc3067c2f04663941a370a2aad3250aa9191634686ba8aab157426e8555005219143318dd9214a0d6c87846639bb2069487890a50d1a439c31980090d76395a322c7cd0c8a1a9c316866312c91a9e0d289650d1a198c31081fb266e39e4429884f058a231c8b081df042e2fd434680a713a1198e346840b08491916014816a8c63360c04d8d968b77027c6bc455da6a6436a2aac00309b915264b290a489bb2664268cf1501363e02212d35b092a12748bb4265800238220abc15704c9103e0008e54854b0a947834291813e0a42152c09b1eed0a460518ec484cb3e7404d8f2c843b453c8ca8a0083074c940c1802911ca00e20c1c21d04ca00a401c82910d2e04b405086a71b2104b631686bd030622940964291843a0994316802900720a44466868d081e19ac35a840b03f627d405e91b315aa24740bc82a51bb9103e34680a10c86013c02c80170002387420681f90d6a1edc40881e1081303ec02143eb9caa3e4487a43d991622294096850a872b1b8c10a421d843a00a440f803886b70ebc35b42a58df21dea132c04f054a099402782a506b600ac319813b0a0e00a401c8291014223347c282bd1f0d00ae319855300560e8a132c69704c90d6e1528633009e452422b85b723ea198c2dd882908110a9601485eb0071099611a845704c90a4601488b90071048e091831884cb07ac494870500e5073e0e784dc844b427c0068e44843b00a40fec0a50071060e316894d0a1505b63478136825f04bc2bb893b03fa0e548db405b881a05b40ba404f8052016c01c8183009e3a9c10e81e31d3908760148183009e3a8c3428ea70c4e069c02d803903f605d473c8853109e465416288a5118e458463e8645042e029c7558425057a3a9475489470d3a133c74f40a78d1e18dc3e7895b0521013e0c1802900b600e402781e3054a0d6c3ca81e3214a15dc49d894709ce134485480a72156103c3e788e3099219fa053c4ab0d0a332466690a50c4e0fac112821d0baa) (ReplayFast.packedGroup 6 0xdde8ef85bd018a0f9c1bb4133928e002409988628d9b070c7bd46c58d1a1a2485646498d1a3742323c6470dd61ba48864647a2121bbc88544fb8c8e192401042b1856213ec76142b181360284768405780ae0ac41a9c00f06050cc6008906c85630c6c0058a690c6607040cc833105260d4c158855f0466489202bc64300ae1b14366873b0e223d3239dc0851ef51c46366814d07ca190c35a866510221c4440e809d0e4f39fc6c88ec7064e002470e471181f23dba366c7e5029a0f9404286330136028401680f90d9a1c4481a8ee1202e0af405f90328d9b1b348708f0f057a02fc86f471181f2199435a8eff1d3a370c408812f064e3912366c0f9213d074e0fd885310da074a362c64300ae021431985830ee60f94244802d01f24194806830320da32a46558461017e41da1b0c6f106c10dae379836a8cef001433b46b78c5a30ba0fec62b03f9118e1b484628d3f18a43ba43e989860fa2332c6411805176e312869e8b5318b441543818c320e020a1c1430fb5012630580488b2f133c422455b8c5233e202ac63300a911d620c847487cf130c1f3428f8aea0a3a05bc641016d143604e8982829318b40a4414d8c6a0532250c59711b9121630d8faa88bb1c943b8442389421172015c17100550906343824080fb18e403e43cf8bee12121d2c68911f109e60c1813b03cb13f42ed40278d26009a0adc6410fca0f3a06dc05701b641d42ff90a680af036c0f2826500ad04c63d2827880af036c0f280570a0e108a02bc0db03ca0f947af90650ab61a4c41f906d026215942b7815b107e18cc27e835f05d232d42d4805682630c0c31981310a1a128c263835f074904c631984fd0a060544098835f05d20f2402bc6e100ad108e25484a50a8612ac606906c83cb0f9453b81e526720d7c229842283cb0f940f284238cca233431987e5084507962ff86b6802b005428181e4802b0f14174813300291ade53b8633029a1de427185e5078a11da352cf4b01363b7a34bc09b1dfd19ee102807e8ba302847ae455b8142199229ec0a11eb514a6374906087ef16f4294856507ed0f1600482e90aca0f12271c641029a289a229c56526dd0f169838150830715944b04057944a1b4402b86cc81b7036c8188f4d201a02847d58f4d14ee18cc0a683c50136060c77040db87ca036c332858108a6124e008864a88a7222c2ab82d10142387454d8f7a864b39fc180c09b1ced0be67c382e581363c6a0f1cf8901363c7206dc0db0d1a1f9483a82f911ce41b206dc63903c6001c000868d05ca181406d814d1cb24374206864510d21b1206dd0750426138c3bc845309fa0ba406d830285cb1a34180814d1cb2441488387b505c90c0683a8e3920da304c4c6821283c718e40f1800d09260c041928a770789124e132868d07860f1472c9105220e1984377821722ae09421e2c5bd0c2a0f1498793390a060f9c1af83870aca14f2132c0110605078e0f183010c7209946018dd284cb09940f1432584ca376a180c2651b6d078e31c81e309260c946ed830121b90c966018324892741e474a8db71c7241b483d81f9081a4b7c408875e86b71a344b1426584ca00341ad84819f06026c0088f1686b70f140088303097a4c3c53b878103f21de41f3842f130219ec352426584ca41b486e83259ef6026c0c18f0e84cb078c13243039ebe026c77842658c42300c0fd868d1d2a38e483d8265064e103400e880f123a23e2180ce5920ea1c443c74183944e1794098818284cb3a5471c807b03f210341708c0b0081078e0998265013600240f142659f06289c7af41e39de2289c78b41338bca04cc0c1c56502a1041e376905e820346143d440a7864a1cea023c02b205d009e31c84570b6e08d4592807303d6120401380471625013e37490568057060c027810703c600ac1d08853257d00ae0158101014e013c0148225060608941328001013635ea132c0071abd089672880011ba5078e015855a825b026c78b4107820e00ac080804f03c60892015c101014e060c1c4804f005600a40c48369025a09940d383ad060200040ea83dd06b629ec00489431e250d6e1d681a714f6375a180c3ad034e29ec72a426587760d6c879412d8202029c0c1862d009e00ac0148301025a069c1d681e3070642ac20585d0825b429c1dd8697025904060538183009e00a408082650d6e2e7442980a101360e8401c84931ba6030c6bd4493800e124a35bc1010ab7029c027802b0052437404d83031e2d09960538183009e041c47082651b860e84429859284cb013c05388e10202001c84f4101814e060c13281f90ab62e7466781008ab709940fc8183009e00ac01490f3081a2b5421fcddb0136000c78b4265814e060c316804f0052041c0d388e1075a428c1c1840d0ba242aa083c0a7009e00ac014855b214d029e083804f0056029c87d4183903e1c9c21f804f00521adc472818304ca002449b8d5f0fd6004472847eb834e1faa49bc8e5009e10fc393881f0d6e00a40c1800304cb099404d8e09001a3c3a132c09b034e09946bd87eb877229ea0c1c1831caa00240068f13063643643f590f691cb1adc0278e5300122392181c0c30605239604d8f108d6f207c393843f034e013c01481f90142026c6438039050a1adc0b485cf21ee030c31c864521c11ade40f872700521adc872481f903e)))) (q (q (ReplayFast.packedGroup 6 0x1f62097c055025e004c00787ea84a7085c4fd412f8636012c02a812f04a642ac17c82210d6a1fc43fc80091cb9094e16686ef04a50b3631589f483d718ac48691bd0e8a07aa097c055009604bc04d800f1e3504be315812f237a1d7c129c00f03c504be04d862b0c721a4c8e8837b042e04ba0f5cc7d122e1a4c31c81eb03e2102c9668976825f002c34981eb03e2003c25e8f1d00fe3c62042c6e92065015602a804b0056021474740c78c72477c28382cd09190216025805500563d34025805507ca10fc0258055005610ec02a8947010a18e434d91de810b0154042804b005640a402a804b00563d34025863900aa477c06383e50056114c27e850301420e6407c80930d6a46f417c8bad202d024e042868f0c72158c097835f05d20f2c21383c90dc2121c36882530125114e1f2893b087f02841cc44338dd63cea0c6c6c50dd2178a02ac055031a1a14219443b81363b82219c50726ca006c47387ea878704b47c1418d831a3aac75686ef0d12012c3158e8f0ebe39fc8de8285126224846b684531d4d0a0e1e183f6831b015431c86850096063481a90371e9a18ac377828522ba31f435188c322e2405c34e8693205220fc1e0418d80aa18e4342804b0876063432181a707820a0c21990e10f2a30f413f86b488671bbc7c490e3125613c2141c1a718fa2cac3a79195229e273c3498b70831b015431c804b05060634882883f0d2610cc61e418d8dde3e24883883f031a1a4c61e42838096015421d86390d0a0a0c41f86930b0a10fc85589db0f45161646a8f6e887f2cac8a7804b050a2eb440f80070386427a21dc6390c56189c882883f0d2642ac219c7a30fde001c4368bf521c1015631c805485073e0c88291070c560a143448931087d09fe349864e840318ac3138fa280ab0c6c02a804b1cfe191c34286bf0c8e1a146288f4d1f1231347c38f850f4a18ac141827f22ba31f459588d5120246548a78f6f0d2608047bd800714023642100c9ed0ef625dc5c88585096a080c10084330876226235fcf4d1f0e18ac4988d91000e1b322f4d1070dd6440a240d0a90dd642b2233d0330dd640da02ac31b0c8e012c2338055050a441431381c305f20044870405588ce0154323804b0bd2191c28b84808bd3012c31584818d0a120404d80031dc112065b78609034e231c24085e921b9119e02a86470096114c00182e488a7084c21780070c5600043428d3722a50156025805508a6191c1f288f308ce0a1481a91051d561d3c85544678c8e20a41f288f30c562dbc40f8afd1d1d114e02a864700961a4c2298285206a4414313889c88a7012c02a864708ce114c28bc6272209119e315845383121c9c3448b6f13c227646ed405580961de41e68055050a114c00882f888a70054465405588a61a4c02a83cd0ef20f9400a8516879b17bc2f384fd0799114e02583e508ce0f0c99c835f08a6145a02ac05526721b8c00686bf1252340228bc0a10a2d119e323846710533aac3d1d0351bbe1e8c85544678c560f944798b6f103e119c7568e9d06b63a3a40fc62b121a46f40c88189175a1f6449890168ee31e943bd4727a06e1a144988de08d8b3ea43758fa48bc71bbc7d343398dde3ce20b4cf6701423efa06dc0a11ed5015e02b90990dde426a02bc6eb0dd24272025c05702d2036c025850d0c961904025850d07ca00441a9800f066a312c05088111e9a000c393415b91961ba419c813381423e12025c6410fca056c02586c502660ddc3f5413381f211dc4a384ab0bc61f940998771097a002c33283e68ee31a34320840d06ea229c3da921f07cf3b8404d8f4c82670da44a384ab01f204cc1f346c581f211dc3f282f90d8a1fac00981aa8d8b1f943b882f88097251c25580f90fca030c00480bf00961c441f3c6c50dd23aac85583e71cb91b167548e5b21520f9e20683751142202c8b088c307cd012e05f80c301f219043f2815b0bc6139c3628f7b1d3e438486f909f0c46012a362c009128e12ac07c86410fca056c3b890ab1cba1a342068375114e1ed4007903482b73e0c882809b01423c5c7ef80f9017e429c030910281b705a402b815b01b5192e3258ed286a73dec0508fd685bf02847f2415b8fca1b140ad800b05be0be40f184bd0c461bbc1a980130fd51e2e7c2809b1e310b7e007815b8d8a1f94320878b05f2188c0f186ef0ee21fac1e0800d097a31f48ca815b01363d347c28f910bfe3dba0adc6ef0c4619041e0915d22c23b8478c82df042e09440ad8efe8fd720a478747a983660ee448d478b80221f943d4878b0fb743843e5c6ef21c51e2e00487cb0dde1e2a3e5c0091d5a40dc72f840d083e000c6f047a980121b143f287a921c240a4728862322ba45843e590df030a150c69b918e8f970b7c10b82510bfe427a3d4c0090fca1dc43c5d0351d563974206841f0f03000c6ef46c58bfe1b123b8c6410c46070a06dc05701b63e0c04d800f1e2d0d4e2068c7d22e2454c58c837085bf19040ce819904f6067c3c5416986a60b7c83c81690f950b7e02b907506a60c0c7af80a11f72251c07c80bf018604bc255906520ee41b471c868d0dd20b7a1a9c35306363a5413280db20f6304c83c906d0d12188c31c900d18fa1ffc30483030ee236dc4e28775801238e23b8c00117d21cee2068e388e23272c87043e79a1210443fc805f1125) (q (ReplayFast.packedGroup 6 0x395c20681a70c722fa44298ae4852b001c14a41e5881a190434681e4852b0a54161c00313310a5600a907321b6001400a902f0bfe19948524279834e18e4322422f8c56290a116c40d028107860fc81e0839b24346f987f1033e0732100c8c71a1107963618644839b1b0426f41c9844207320e1c97f1831056e81a86232061005618d8014829b10cc79b413b8732026c0508ed481cb1bbc88f40c18dde14a203ec7fb164501865b789311379005600a802700c101a6504806e80c30054034807d00c242ac87b80c1221a16dc3c883a721c2102c4ce88a105f2458446189010012452c1d28e5c818301840348633002a04ec0f2856305f10186034807d0c660f1400a80c11ebe3dbc7bf862b0b6e1e4403083a71ef63e243778afa818301a403e83c5002a0304072862b050a16dc3c88c3f074e23cc0a6815b0096375c3048931114a40b41b8800b1315056e03483c50182039400a8791187e01f4479814d0c66070c377864704f222320a6c62b21c6374c377809b1e1e0024728890f001e40a2072c3c500d2030403e801520ca41c4609907b0d0e16dc3c883a720da267420588a110d2230c480830322960e943ba40c180fa18cc060802b01ca0534488902c829b00ac31991df0cd6185c15e903281cb18cc00a813b03ca158c34b40c18c66005409d81e50ac60c0a03ec015079a18cc22681c9045a140c1ea4069878a00542db863908960e9c0348f5f1efe3e1c7b78f8304021a340308f890dde01f47c28273034e06a421d8f4c80fb112c7bf863907821b32030d1df00563d3430d80611f0901a600a85b7074e0f140a680e500d201f434380c1220a4434313815b0c8e4424386919511ee0be40088003001e43846ef90350d4239a20adc44b21ee441431c83c10306438435a82f9074646cc0078ddf257e40d2060c0e5078a0534034807d002a452427e80c10c8e0fdc3158285002a4524273844b02b643cc87c90f50d1648b20adc285002a4524273868d02b6070e3158e3682b743742ea90de81830f140a680e500d201f431580152292140c2db83a7089618e422b83c1030623cc2418073042e0dec1f5885d229e229459583710816012a03ec015229213f4225863920f241d48388c130c460fdc0e1906c80d300548a484fd09ce16dc1d3863908ae0a543478377128e01a425580c100561a1c03e9035001e001454b83e280fb18ac142801508ae01f437491032066437c005800f000a17ec18040c1a0f241b483a907706e6030444f40e5802a05348a484e70b6e0e9c31c83c5052a419485390ab0796189c4e7885b21520f04034909f187a03920a6c8cb089605341e2844b119e056c11782c30d1a0b5c377888c85af08bc3158609114a231c34e8352858741e483690751f7241c4609907b0c46155c5c8415b9196112c3e4814d0586005434784570d1a056c03ec62b050a2424486893f237a1d1403e42c3805618e48ef80a1090908be00a91490a0616dc22b85bd078e003432c40698c72477c00a85b7128e01a434789470aee18e48ef80152292140c2db8457243e060c05f89450e320e8c2418b450f3e075403982c3045e0b5a21dc0051b210fae86c90e106f646f43f580bf0ebe438a1e5c1a9034e370c00290168793150c64c43c5816e00521e1c09b1e1d09e613c8014874704ec28184fd002a21841d143019bba357c6bd86e9097605ea172c6e921510b5604e8e7a859b1ba475442838976125a00ac44b002907ae04e8fda80971bbc87c401580963dfc00a804b001e0b520a6c0a11fb504be7a9809b1dcd0056225801480ab1ba487a401580aa005431c8282820b027479a408990a22b6200ac04b0896005418d90f6802b112c025902d011241c47bf812f020a43cc1e68779002a000c16a4105850a00ac87c86ef0c56069c3418b6e8113012c225812f0bfe428c86c87e521ee40b431c8f7f011243e4377868b020a188c879814d14ee138c3bc85e5078a0b52082c90d0f6a0b54049c0091ca90226025844b0c72477c49d81050a060224879809305a902264a384ab08961f9487b82d5132202fc0448dd683730fac789412f8096112c19a844b1171034e041856700a1031e27384a2818b02847e340898eba43d202ac3351172012e02580891cfd012e044804b0a0e026c0dc84a51cee150c25580d3181a3a7a025c0c50112015402581890c72477c90f86170c3a2c247558ea9088e3a7a062c089018a1a2475640c5811203140088300818b03140448ead1d5625bc74f40c5809602243158eaa8113015409780890d1e23f406340898d0a0154097863923be187430b921f009602241008f871ef6111c7c2408980aa04bc31c91df0c3a185c02580c50112264417240898a2e232c88290e11bbe251c07c840b03521ad41dc84ab21561e6c40291bd0111031602a812f0c72477c30e8617243e012c315828507922eb40f58991018a0f0c27380a10baa3f8407c90a883d704bc02a921f0c72477c30e804b0c560f2430b81eb05990f268a791bd16561ba435a90de83d703e41a9815b03d50e6629d8ec886bf4474375912086731ba419c412f863604bc02a804b06be186c68686851f123e1c7b786ef0c564c0c00581ff1c390d7e09780550096191c7c48f851f0e18ac1af868918fa45c4007800b1d8e387425d8b1c86bf004c7bd42cd850a06241bd89a11646) (ReplayFast.packedGroup 6 0x14b428984850b96171c038804502a901be15c8113041230f41f288f300de306c10483e500d629cc397819f023d01be0898c1b041230f41f288f300d629cc0cf806f023f0cd408f82d10cbd047e4408e5f013a002478e411384120f94479806b002a044c08f902b214243b4874862302b6155459c8df282b701ac00a86712055047e089820907ca23cc035811f14e61cbc0cf833502b6000435f890d2366058c5728e4482c7058c16885e482c744343518e5e82b7044c31941539cb2176c6af411f822608241f288f3206e405c0ad872f198e0664000811f1c5d044e10483e511e601ac00a81132056428411d8a730b6a067c0fd8e79058a1ef40a98e6b0339044e31a820907ca23cc035823b138629cc2da819f0332044c19a81630aae1d14217807706660b6a0b1d10d0dca42b2089c9c3047616d40cc85c102c618d410483e511e6054c08980770a8610bc3a2d18b07e618a446381d32155066610490351b5a18a4560819920511cfe8ca8f9081330264308472f94e608ec319815318b101be31a823b0b8216d44e1806f02a625e473547299caa07e49198df28e3318ec8ef42098412009437a806b002a0ae4539819f21ee40b402a87188413082401290f48e4f0ebc49d89470b0b139c25583d28413161411d863b0d1e19ac10482da8b0b01ac00a82b914e6067c012858500961c6687290f70dca428a2cbc597224a188c89145978c52189489c4585804a40b2025c04b21ed026626784a5099e182c2cb8585013119463288f808dc7492c4e346d7836638ea05bc0df041e26da035c0b7057201aa36ac4af16591b361d6872e856f07ec35841078de2041a035c2b7004a01ac11d8a730d1e067c852902f21ce43c4366822b0da91b3685290f10d1a40bc539819f056e1a3c11d90ff0c521b3436ac6c521b51b36539819f0c7600347118e57038637ca362c68d0c7607ec34d840b120a2d6a361c7b513451b0631a90fa8d7f1894314910483330034003819c80d7009415b816b00d62592036ca73033e08ec006822b1c8a42ac57286290da901ae11d806b033201b2351c6291be50666539819f0d1e08ec3518199028b1f3c0a287348d4718ec11d800d0456001c037422b8d1e1f3c577873480db1a3c31d806d20661f3c39a86d7264a10bc81484af0d8d01ae539819f0c76388c035806d03332f040fd90e102ea46cc115406d978240d2035c68f14e6270c11d823700d61f3c036873503321ecc3cc469b8e52231c2d541538c7608ec0a941458d1e0514537466190464b2a2f2c1fb06570cac4cf4423a2c22e22016c63b00590ade15c82b683cb079472b42b7816e137400182b7004a318c26e801121ce44048788dd921b640bc1d78f8108d643fc31f800921b6395c2ef88a714250ade05b84dd00060ada0cac0a31f1238747bf839b084615440ca44239ede1ed470e42b785720ada15fce6913ca26ca15bc4dd00120afc26e8011269245a49a985e5056e028c1cdcf6f0d163e2215bca73033e028c7b78d911c3a0ebc0fc8df3105e2d4c31284ab1f0a0adc7c142bf89ba00240cec23b0c7601be0ce82db066601ba0ccc2b708460afa037c07700de28240cc42b7846e058c1cd85a5056d19660518f9a8c6718ec11d86608bf7177c4534089811248f222ec45d068e1bac8a141638c6a058a012c63b0049135630c84d4804b114411d802514d5179637985e381463e222b4c5691e3d177e72b87b52149100688086eb21f90ff6200842d07f9135626a83868b7b43ec86d8b8f1cad16de87d8b8521b50d961d683af1bd9009603980250331044e08c8365022514de645840b1142230c8a543a38a6e1d2a095c3ad02563252028c0510d320e8a028c3890c32133c0af9365061201442b585130b0b14c402443cb875e0f2a1a6c4af02f5093e12782150b420d3417142ab85562934090413f827e018a137c39b04dd158e37490228a8f0ebc0a7453b881a2e12294c73f16c1145e00183e68a0f02847d5450389ce12ac20b43618aa20d8227ec0011c69138e37986f120c5131e3799036890f4a045b044858846144c2e58112825f004409744578aea057a063c0c72059114e0d48782888f130c2a340c7a01a111c063444da2d240ba223c029087f1a0c81b443d940a3eaa219c43d014613b47ac441f94223bba063d02b018e40b21fdc0a31ea5031e8b480c683cf0ed40f343f781463d62063cb43201a40bc063903100520fdc3049029075a1a4407440c7a06200a41fb860911621a440638fab013a004477040c78aea2e941fa842f0542031c1cb43f7a06e1a4423386ef206a04dc8f39029010612141f78e2f012e139c00d8a0487df1a443f3808711e217ca1f5c5f307c7131c1544377875a0dda1eac609116222942ef437786ee25f20f3c1e710350f361d683cb81d218221e3c09f11750f162588e68878310bc1fd43a3899e186423a82a8861b0c347d5439980f224621bbc8891cd10c6e2f68b2a8603103420f42018402074a16bc213002a0fb2109c007000a084a14ac42f020109e6206935a84270a541618212845f027c78e42138002005486d902f1cae00ac20691010d12084c85281f904f243ec3198be910da4bac61f8ea484270054817802b22021a240008e57081a000c16b90fb042610bc1f788bf22e20dd42318b4921fe340c11742d7802a40bc01591010d12))) (q (ReplayFast.packedGroup 6 0x28c458855b085e2e0c7bf43278ec61c6c2d28a668603020c03c42b78d0e0ada164c62907950a9e3e7825f9522167c33f4257a316354454c422395ba2d3a0e9c691073905be0fc816e803300643d28aba823315d43bb85af051d01ee1688490805b007408c807b1d0e367c01681d30d22051406e8fde83a7007403d802d1b3e04647f081d31fae14e47ee85f512ea3a1c29c8fdd0d2217d47f2868b18ce31ac0fd87a504463f8c2868ed30492389c125c7e707d6021a124c27713260ad2111c3af0c5214ac235822304e20484734851909e6209c21a84131129074e03d802d023209240e98fe51fc207740fd87a50022003413a8ed3041e099c00c8aba849301ec45a422988720ebc93a42238c5214a210dd0f521e21b2c86c407b8afe1604249801d10b2028438b807b1ef609dc9a181628367203c20440dd83664afc3b780dd1099046608c8fc7032a00b20f2d0e30cd643720e6c3b50dad06be26c8503126904fe3408546823300cc46640518bea0142089c6eb111901e631d82a680b733448f7401d80b60074815405b802a113400ec1e50012079403c811321de08a48508ea11ca60464872824903f21a2c671807b0022435c2068a850f1e0c0402d801d25be0edc10d8223035e078440782c9123a47643574119822607941248691022608a48508e5303f2079403c90ef0d163a840e6807b049615d400883f5174a435c201842f003a4b7c0f08809058a204c09f81188497044c296424980063752114c1131d42092c35d8f11001243940018dd51a261ff431d8e53042a067411482488497073408980d30a59079608986f8839b044c28b419d9a12302c19340338d2608cc6448a2b1a2600cc0f741958466344c5158c89006616820b1c205082a0102089c163002a044c24283c90227112c0ce801500f2044c0ca81e521e1044e225819d00f2044c00a81cd21b6076e00884d0839b076c34380a3013e3dec379801126723c4c704842f0aa207e40e689811471076e2aa90e28227005408984850792044e0ce8113096506560ee86410329044e320801508960b5c0ed90fb21e2395c6ec81b30225076e0518e1d0d161bcc2c280a305ae01ec7c181f90c8206cc9658df3109a213c400916109f6077c10b84df03b6092c12f8257131d161616b87cc8aaf028c7c344b380f212ca2aac011045d12ce00a82958bc6440203cc079035640aa104c8a5048101e610484b321ae01e414a90e52692439c35a863b0e150a561048295045514b62f58fd88a2f4d2487344b384120fa67be809b00223c4214ac209269108ae2fa90e68413082403c801507d2436c332832c8413082414a8079002a0fa4115866521b512162598f8084570054115932521f508ae1f282d7002a37640d984850ede085c11544858d1a43fc0e186231be6351a1f4c29500f2054c05186651ef50f260048998852b005414a832d889643c214ac44b02d5082631d8e2283a71c642b983e909b106ae00a844c80f3067485081ab21ce17ac03c41aba69206762ff8199802a15220b1c0151381056e0088efe82a700444cc41458c6a4d2a07fc44b05ad01e607c85f5007101c6346863f02a501be022806f00f20ae47b780711c8a002434b4071857200948518a73033e03fc0a2909f081a11dc0018dc3075e01c20a2c2b9002211da08fd0a308ae3f1a07fc2b9202d01e603580450c7e03fc08f807914e6067c0ad8009028a252c7bd415b82b6252c728415b8d1a18fc0a9863f0226438a0a9c6c30f6a12ac46483c9094d05160e988a5118e026c34e8f0e80f3047c07f806b205208ec1f380091c5e103435a81ff1022145c0208dad00f20ebc14a8072823f03fc022863f001a29cc0cf801107ce078c25e81138d1a074c32f8411118e16b43bf914a81ff011431f80250d0e40b407f90d90226002472a87b5114e000c13b8dd68227009435340ff804a3dfc04d80111e2501be11d8a730d1e0512036c4a90b0a129a022c2b904120f940358015008a40ac850823b14e6067c03680170b6a15543978881066901b6035806f14e6067c347823b002a0114850902b0412054c36290d6808b01bc104806d008a000407f9017215639143748007213e10345398719033e044c5db40ff80d60114000806d00de08241f2823b0c7629cc34785b5033e1cbc19a80ff023e1b144408e50823f388c440808c81ff181c7179031000e40a420586b5075a07fc3f891870cae03fc5d4408d9cba1ba472d404580da01ac0378209008a405c8558dc305ca1ba431d87191c462edc84f89bb01190116036806f04120f94035823b14e61a3c0228335023e054c539819f04761b144408e5100120cb20a9c06f14e6067c347863b047601ac104932503f6076c39a817504be1f4442986d1118e10bc2248a390a8612a41ef84a6823f1a3c31d8605206a36b437490330cd6388c0ed902904be102c4818b6680db01bc104811f0002054c80b90ab1c8a18a411d806d0b6a427c33190a682a7047c000806f04121a3411d8a730b6a067c35f81531be606ac72e4153835640d208fc06f0412047c0a990ab1b8618a403681559582427a036c68500d9054e104806f023e08ec539868f033e054c0aa86c521c1055610481ab00dd054e539819f0d1a003499286bf1be6054a08fd0350356405a089c3ad00e3081493f404580de01ac00a893b128e) (q (ReplayFast.packedGroup 6 0x18449a5808308ce25b2151c40f201a10e48148413081203bc2058467074e0d64151440f802a103c815441d802a40aa207c3eb081e4034014902d0d0e1a3c209862f2696105e0a58085810a40d2209d02911da40c2207cc1b201a40d48bf8874881325dc8144401802a031a1f5c62d0c5240521c2c0bb09ea0ed493140c18182418c375905e86531ba40a542c98bee0ca450a415d82ba1a24324415d9bde1a2c6e4401d8b8a057200cc019080240b41f58e8f003a0b2481b88ef20621a242049017087208a46d685b5042e102c1c28001258d102611985b5045236b2164c01d00323a3c200902d08720fac16486c70956251c186440180320b24180830c87db151c6d643eb80320c3c81443b78e020e86233814a871f03e4186425f8f9e097c253412b914e22cc09543378d0e1a1480e430f80220f9a147c43909ed0546342868320a504f6348857500222e941fa844f051e10740a8815d069204f2166c6870d06409a164c0190899067631486251ce900660ce801900060c92161c4ab08062c54217838e856f3c743458efe854f14247ef4201914e22cc1d689ef1929072e7c383511f050676019819d003200740e5863b04020a9c2d5880f114a231c41b840f082a2e841ba80b100063c4a153d0a3106e22fc8c9917122d6000c0008eff056e3912100d09f21b210e410080011ca1072e0e5801906020a9a15bc0b117410a9e001825c8397067400c801d054e00cc0e582b721b64294878843911de1b0434d42b78066007400c819d054e072c30286070146127424d87a11efd072e30382b721b642940fd80011cae10541618635039616d42ef8217114e247c3ef85d906ea0ad41d386d90dee1b9c33c42c38b7a18ec2fd42b7a6a61bcc37680a3093612541e983ad1f0a3e245948f82854f067400c801d00660b0c86d821b214a000472b84150b6e18d42ef85ab114e203c1ba8ba10162000c78a4295859a3aaa099ce5b0dd6397a089c975022604ca12ec50d0c95090687a86892215088e3428bc284371a1c852419d800e0062073c9e302f100b63438b7c803300b400e80191ada0674073821b080e3a7c1118ead0d12102c4ce88a1114e22948b088c3120246cc1238eab04823a740fd914b14460ada120cead0d121ff46898a6703e205e43b892cb04c63aa438e8ea6844718ec38c80f9127615dc4a3868f0e4e3a7427384ab0bb6105c7538eab26960a9a10dc01903cb0044192419d803200b475181d301cf00644e040dd8c52155c87f4019805a006400e80dd0d0a039c0f282290872067472882099ef6026c0048f0e83cb374c477840b0d0a376c64b88bf118e45c448b916b0956251c6f082471bbe14cc6c88ddd01361dc46bd8205028b00246af40e781ce1a14114855c81cf374c6ec88ef08161a1434f8ddb192e377c45f9171122e45ac29984af1bb9037600c801d005a0e2410480e70602375c86c83af03ca43e43418145214607ec06e90f30c26086c19384ab098a1784417421b809643dc314814e828b0c043498d13028a07c48798f7f25960e8442941e581f219ac85180dd21e5039e1f682090032007401681e50aba1f5c11183c9075e1a4412080e7214a037487d8af71a060b2487f40e78d221bcc073821a848344048568a1d01ba443457b91068447007400c8209005a07942ae87d70d22007468981f10cc20ebc14a8683044643ec7c08af708d643fa111c6830d22007468981f10cc2086e1d78a1d01463e1c57b8f8283cb1dcc46d866b17062f8c217840303ca31ec3e341e59ba6079406e909e84130064016801d07d6086c18090f521b2082487c825d04463c4c01990a30492024a104cced19d203cc3b980f9128e428c2558209147d086e00e802d00320fac10d863b0aba00cc12090fd2202429411187a51e2a09240048e5684830ebc05189651f0a2f9445285aa843703cc00e877311b6090487a8ce919da086c10490a28483236c3b9801d01e62e0c5f1842f08060c3c1d78371113e229445583930722180c314833709de33c467a90fd0482429219bcf6f06e22284480916103f617343578217066e3e1a187cb83089e15e446d909f21b60edc8708a91061e05421f5cdd706021f5a1e5d0f10de643e2137d0e30de6436a0edd0f50dd643e208fc6670801006600e811f0872006430c802d02a64d94267800d02be139c4a385430d0a1e8431086050c4a00cc3a2832703b6376a08fc0190c32007401680f302a64d942678011001a115c27389471bae1c848798635028a09bc340804b21ee18a48ae916100661ca408f43c98d0e1a0c85641199bb21bcc6f040198022007400c8439023200cc1e48439033a003425e43c99b8607ec3428ddd1bc236443d2809b1af600246af841115fe3422150c1e302df1bac3c5411982a600b400e89470986132449d857707121c6433f87d10f9e144a061c8671af500660168153003a030c0198019023205bc00681fb041e004413a86a70aea1a4457883ff089e0a8420e845509461ee4298866882df43d42ba8011001a1a441ff8f191cb6100c0b7809b08d9046685690a921461e942ba8011001a1a4434183ff1dfe39142018842803300b46ee8dd71bc20044006811904ea25ec1078d5f040a0062061c5f51276030c87a8dd709ce3c4c13385dd264a43ca0edc19d1cb1054e0a981da876f1a1c31486f10c12) (ReplayFast.packedGroup 6 0x7c3f540558ff210446848217106a224a00fc00f02ba186c30b807d00aa040400f801508e9007e00f8dc31abe35ec6ee8ddb1baa376425d81ff082a140c5ef84e71276367a080c0551abe003c0ae861b0c2e0154080801508ca370a080c1011b8635ec1418ddc820335746b18d571ad2359c34384bb13ad015603e815d0c2e186c007810100aa0e2400a844b0925015602a8e091ca6135c39384c080ab0da421586070386045403685c70e4e150c8c382a700aa14aa08ac5f50229070e2648491038504060ae86170c36003c10d801509be040210dc07d02ba185c30d800f06d210ac24b8eff2142167c1cf85f5013e086a24bc61b001e125c7048e531cb61a1c47a449786d2185c215861b001e119434386090a8e229487588151e2111962318496873f0e7c232407d82ba186c007807d1bc2156c6af8d7b1bba105e25d833680fb057430b861b0c1a182c00783c900fa005408f810188c62b7c59084151cb101f61e4807d09023bfc2da90a080fb0da421583c90bb2191c2f4813303fe20640d48415100e13a410b89c700fa1b6461d889f04f61b4445588fb082e10bc228810121c917661b4842b1cd2118c2a386f88b9b003c37c45c39cbe1bcc72b422b813e08aa0aec15d001e1be42cec01509b905762ce815d0b82003c2e185cd0c0e169472a45cd875e382415b84c08b97003c12e45c7875e15cc03645c3875e057430385c1001e170c0368543230e1a9a2e1c3af001e01b42ba825c856f15d4036415d856e357c15b815d0b82170c2fa8dd70d1a10345c28d0f1bb5170e6e182b782ba17042fa82230a8d057600782b70b86357c0ae8dc31af6375c206817b133e07fc05885c59022010a2e1c2b711e6151c2e042b7856e167600780c2856f170c2e0800f0b8a167434582b7013a3f922e2c5630b81170e7228dc30b82003c2de859d112d158e2b186088b83003c26e45bda49609da2dbc09f001e261a232c36908ca39a22dac8f5215116be85b86eb216516ae87186eb21bd072672f8dfb0392389a0f3cb2b11ee46f445581e68b4b102c4cd889f114222ac461850b1aa20fc22cfd0a31582370a2cec681174a0fd4217840318550e7e30488a5165622ac2a3839f1b9916162ba817e8b0300548f490ec8aff1a0c7f74579962a329423e86d28ac704fc4a9455b9bba1bac6f045578d06438a2aac6832201072e45581ca8a971a1434190f88a7b1a0c87745398bce16fc2e140d7a176432c7bb80d7219114ce34586588a6300449a944d18d1a10343f48c98892313442484115802a394c85090eb21ca0454374821721da097c246857d09fe0dba249c6070992124424984d705ae102c23a89c703520ee403e889f230e12744008023019a3e02268c1a909a114ae87b8e55012e139c2464529881a0eb404a8d51230d143645288c709dd142625589471f8d135e26b8e568a072f2451a44fb8a963e1227bc54707aa00146ed4115822a1fe2279c40d18f62d9c6ed44ef881a212c17040d781ae433226fc44b044513461d6862d0c6e1f3c268827b23c21d342738755131228d2268c62d1676217c42b84e711ee2522264c96921cd130e014802b205912ce21786d91649128e34386852171124e87a86ed21e112465b590fa88eb007c6ec439b81420e6a236c5130b39117687e82ab2201115e94087a688ab18b4873443fa25a3e7c1c19142886b18b49a444198c4e18b489344178c6e06a41da8b4b0cba139c4d744138d224c42207c6270c5a43a21c5c68907150d36376834c827b003409e4401802a436a1f5c6830ee10ce630b8676829b0ce40a643e18d0a1dea1a2c34508b90f3e035901080df01bc00c4045808a0062035c06b00310ede2f883ce8743059c587438f8c561d7a04cc6930c3222bc09b809881830304747438b8de60e2a1bfc7f9239e0ad219bc68302f50c2601483fa859b1a3480b42a3a6864b7a060c0c10899095e21c918a8183030420e42558d2218dc3088255055217dc20c82ba84ab130c1bf82ba825f1864267815f0c2211d418480490b464d92077c44f23c50306060869107ca03bc00a801905450306097869301de005400c82cd01824c945a1825723d204dc12a82bd84be139c2a1837884af1a1400c80ef264a2d0c380801901de4c945a1841681830064077812f0d260b340a880c115de2d0c1db40c187d610e438080c104ad04be077801500320af431b8337081e18b40978255264a1a3c47187f509ce031c37e825e825f103c077812f0c5a0cdc1db42bd802a0fac19b838f264a031c15e902502961c042b142bda06a0af43809032871f0cdc1f5845520590b3600a82a3a622031a077c41d0546405c1c780ef059a05440698c8d0d0614f2077d029080203bc31b869108ae1842077c40105460064077869307c22bdc816840f0c5a0e821f0c0151686104c06340efa016409c80e862d086a23bc077840b0dd640841d7917d20460f846d54401887e006415190170d260fac22a84010c5e1844816845781060c32200c3eb0802115660d814a886b10e44bb440f803240321acc68902950a8e00a902b00320d6400c840f05461024816840f201a40a41108687081620dc8be88c109ce453c44291e08813238c34786370ae6136412f894515210a8e00c82a306b318b480642a383ba0064166840f0c6e0a8c8068221002a031c81b902d0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x435c86c862d005623543f780cb04dd03961f480e5003e00dc060862d11aa039400880370306137400f80c1005604bc0158795082617a20c1c01109ba039400f8037018218b400881830e021a9a0c1c221005607ec43780070ab503960f28037806e01560a9855c806f00dc072813b00aa060c00f902900561f6c066804921ba1edc7284183803e40a401587db21b2007c8148183044a070e0d2870e8307007c814802b074a438a02ac01f00aa00a409740558022007c9b284e7001a060c19a81c300560e041d387bf0f4e22a4456809d232645844618f1300aa38220e1c01f1409060e0af93650b7e060c28985f70a5e1aac26a40498d2205fc2288a6b019a1f9c2b5856108361fb426284a50b460122097c691025d039601b801f0276039487087112052437c48691b3237a070c11281a509e23dea0e1c01f205207e47c893370af506de48691b3036e07e499b897b02f106de00f8d5f0ab22242072c007006e003400880e50056191c09d80c3034a37cc25e40e5803e0c3a03ec35f0386039201bc07d006e095400f802903ba40a43f58185000615d46e987f7034a1d82075c0c7019b184c10d407d806e095400f8029019a0004001807d21ae438c86f8f0f1ca218b439f870c819b00dc06680eb026f1a4412540eb806e095400f802921ae438c81490df1ba63c3c316870d034a2912066c03704aa007c014807d21ae16ac6e98e510c5a127a03ec01f0052410c81c903f0c5a29ac20187c3024100de00f8037005640a4033c68f11c618dc99287cf026e097c24b848d0aee13fc1b784490afa0edc0338478806f00dc03e80030fd501f601b80cd0412436486b90e31ca2374c0fd8d370c5a0694487807d1cf1033600f9028806f00440068007006e4d9426786190312007c19381d509ce03ac0ee820f081e06dc0fd80c3034a388453089b1019a02b476341b7803e3b848158dad1e9a06dc81840378022003401b41e7803e0f9a03ec77d0b5900de25e803700fa07e435386f903c61e2c316807e80fb007c81b902b205a18b41d24037897a007c302846703b607e420881e302421e2a00fc00b0b8201f400f8699006e47442b385ca82df3104882413b8c5618b48764115817a247203ec00f0b3a01f2080c0a11fb1032e3f8843911662324167894e80fb002c2e68539002601f42748d37001e137434280370c36003c1ed8005020203e4065813a820300dc30d83db0d26479c342862d02021ad427b84f3102210bc21c8c17067a08d40f88d1900e5040631690dd21c2374c3e5831a819714a4153407d8c5a045201bc00f0b3a002c03e8037001e3c4203ec07d006e003c78c407d8202001403e80130c5a16d401b800f0d323c547048d7b1e1e254c20a80cb16ce3c74217857323c501f6007807d006e3c6203ec00500f904060078037130d01f601b800f00fa187430b842307ba05bc788800f09121384213803702023c847078365095e10545aa4101801e00dc08085b482df003c01b8f11001e00dc03e8f13001e00dc30b861d1e2a38247878f17026b1a1429441019e1e0404052838b161a3b4c16e8f1c80fb003c01b807d1e210476129819080fb01f40078013006e3c4c31685b5067a003c01b81019c1235ec7878e77081a10e45b3407d8b6a00dc0f88693001e3c4c7888e091af61a1431691e700fe3c6c78e81011a1e3c5a01bc00b00fa112c04f807d006e137c08e8418806f00dc08e807c806f00dc87e807d0b6a1a6409a90eb2206122c8858683079a02742ed41358026437a01bc07d006e047630b821a806f00dc87d807d023a17d425d8e590bd20cdc883411d8026437201bc1e7006e439c25d807d075a1adc21785b523c6150c58a8403001e0cbc5c1845c806f01f401b84bb1ca610541ba822b02dd00de25d85b500fa1a64007848b088a0eb445286b7085e2e9458a91e3026a158420184bb06d210b454b847b08fe27fc4ca8417023a00dc0908fe4882f032c72f41e783ce004c86d40ef8ad603ba0f3c1e70026435a0f3c5b500fa1a6404e85f50bb600142fa8699001e004c6e9813b0aae159c0f34241a1ae084c6e941eba1ce084c6ec407d8b8216d403e862b0c4e18b400a852b0b0105be87788a5019501f600585b5001e004c0f5807d01f2090488590f521be0054875816f0a8e001423a41eb8b3e004c2da800f082e03e40f5459f8b96003c2da80f90a96004c2cf8609114a2f5c3f545db873a25d22ecc01518fe43b2203cd9f0b0a101a29bc5370b8f150c03644759bc237746e9840b08e916d6005801e8b3f1bac0f14539801e1a9a295c61721d1140e4e990ea89d3003c25e401f800a007a20bce5521f23c4c0ed90d9082e43d2272ce091cbe396c7288d3708e9007e2e0801f09bf18b400a85cc89af1a0c76e41e7921a079c63e44c98f762c82211c6270c5a3ca2124c1ff04ee0924450877d084513064c983ea89433c2404d8f78874b104463e915d231e245c8b083a483871bd40e144978a7228ca249c8110fe2124602180fb174d0b2e37587a50d060b2a23ac4bb0dd62c82232c6eb06b10f6e3498cae87471a2c16886eb24bd0e7e72786eb1c990a0e31783db24b1086e3488cae83871ba41af418d89420e8c272414d829a026c0c6415d8c5a189c00a8f29002a18b4313809b1f2d0456002801e820306a44b9407d813a3f8200fc013001e) (q (ReplayFast.packedGroup 6 0x1b4201dc037002a032c01d8115034a050405180370082188431381451c3a00ec4688084828b028c2258015258a13747bf8791001210947bd4141807604540d280370082189c310801521f605047528221010a19420a0c44b002a43c43c884dd21b600243228e56822b00dc045c44b05ae00543eb4041806e112c01d8041022a022c015803703860b5c6f08dd7013e05046bd840d0289045604586f3007600ac2f1408b806e0054196803b0082022c0158037002a0d6c880408b806e00ec020844b00560054681863d071243c40f581a50c8a1942029c09f1b11010601b80150aba00dc00a81528077007c0d58037806e00ec9a44037806e00ec87380410c561764041852c808300ec873808b0082014c48687f1006e00ec01590ef03f24c0c2eb89b50b0a3a8201bc03b269200ec8728053006e04540a7813b11d6103a0a7c03b21ce00dc0208545011700ec04541158076439c8728053005643bc01b90eb03f604541f5412f882a06f40b14107945a0faa042c1f9252d010601d8085008200ac5ee90e681f7002472940858076014c01590ef0dd643ac0428f7d0df202840c285751fb1021601d90e5010a022e72980090df1021601b803b00a600ac87786eb21d607e437c81850006150c6ea82e114ca4cda029c03b0083007c815403b810a00c401d84dd000607ec3168c7d232a060a01dc62d006e021401880410076014c07d808b00120972045c609116215d425384a90956139c590808b072d03ee316915d22c200ac0a783ad03a607240fc9303019a3a9a029c037007600c409780410c5a053c1d68585019a24cc153403b8c5a00dc0428031007607ec30488c7114a4c0c34e8ea28077010401b80850c5a00c430488c7114a151c01d80010d3a375a01dc1fb0076000c3168c7d232a45748b086f524be077c0ba817905da087c10c81a302da026c25e85451efd00ee316854700b2030c6af8dd70152014a018c03b0062032e00484dc8117100c1e0403b806200dc0428009007607ec083403b8002030a018c041010a00ac01b803b0196170c01880fb07a2033404540fb96ae3a92018c02b00760da426e80fb0fe600c207dc02b0b8607e407d800310de046207dcd03042e1a442288a6b0c6e1b4423e83fc819700dc04280410076032c0c285750056000c38b81f901f6041c6f040fb8006092403240cb84ba021401b804103a600ea032cd910142367a01dc065007606142a180a90dea032c0fc80fb0006375c083c3d91a1503ee0fc8489230e134454d8cd30756163c17780fb01cf20f425f40cb80ca00ac72a8e5f0dde39740fd840b0b4a23ac09283ba807700ec032c02b0796170c20681f9024a0194045d0fb0de6441a032c8eb1a0500ee032802b0076030c0d289ad097a0d3c45f86a703c61e1c170406580563c4c78e8e09081a1bbc0fc81251e361acc78b403b897a00ec42988a5118e026c2778f7e807707e40158b33173a05e40cf82630076103408380b306f900ee02590f30fba19d438e85b907ae141401d4041806e0214032808b00820024042862d006e022c03280cb0c5a039c23184c881cf0104316802b01cd04be316856281cf00042b18de11bba1aa46bd40418c5a0104073812f09b607e498189c0825f18b42b1812f03f24c0c0018d6c825f18b46fd81fb2605039e316804118fa465430488a501ce000c09781f903074cdc3eb412f9cb6395c3658d5e81cf0164020862d0c1200ac1b480030ac637846ee8d5f03f20e8c348840701d101063168041019707ec63e91952606039a020c62d036e005c01580cb0b0a0102065cc7d232a45748b080cb03f207840bc82e7111d032e704809d1281022e0328037010a022c0158113023e0adc00083af0ab5022e042802b00ca00dc09980cb011630ec3f080ea811700ac001808b0ab5019601b8085025e060c0048064837318b463e88f7232a0da41dd873d057d01963168c7d232a019472a81f9266e000c6eb4065815218b4015806500a60d6c72f4183806e0214316812f03063c4c13890f48307137401b812f010a060c01b862d0002151c01b80850c5a00ac1b484751af5060e3168c7d232a06e40c180658c5a2cac8a7915d22c21824463881711620884981843904ae0ab464b91c92586335c12881f703e601942c385b107560ea418a829d17fa2fe444c41838c5a31f48ca8609101e060c0838052830718b4015836909c904be01b80850056076c065802b025e0024099412f805607e42068ad501d7000c2ad40cb810a00ac1504085810a18b400f803703ce113400183ec810b021400481e6810b007c0c4808501960f9407540cb806e007c7178085205a10340f3830d003e032c05f902f0de20db481a83a7075a40c43ee819f0b521e12065c01f098e40bc00d800309ce032c6d64085803e2d442338085205e1a3c8f38f4d0a0e15dc12f4041a2ba4584304880f08a229ac2018b21025e07e4020839903bd04be5c981c680930fbc0244105820a4012045ca6b080607ec56a40538c5a31f48ca915d22c21824463880f03f237cc521840d0082010c64c81e1266e05e40d08431011603ec2c482f500a604a2083c1f9081a010c0578178809f041c027905881cb138c61240cb9336499c2854037803e00dc06080e51d3e435c065862d0056235439b85ab034e033486e40cb806e039474f801f0182) (ReplayFast.packedGroup 6 0x5b400c402d837a00b20d5ca59029d03e61028e38805b03e40e3802d0bea06aa0e3c01f005103e607c8005037a03e40e1c01f1b6d06f6019802c82db08c402240f9805a03e40158dad0056030411a81e9000610f207cc02d01ca03e42c1803881f303e41a180e585720062016c0e5003e00b401582cd01ca007c261802d91e61a040b6839b073a00b20b6c16d214a05b44b241b9802216ea0b6c68b1bc223cc340868b000608bc0b68f311d9a0e740508edc82db08bc04e809b1e920e747cf40e581ca1a1c6e140e581ca05b4002801882db05b401280e4835301bc850416d81ca0d5416b84a3000a01ba0a9c00500d505460028044821b111c25240e58d0e4192070c5d1073a3eda06bc44f0ae22bc2027c09f1df9011e0a98047009e436a064c01f208242d401581e12241013e9a980478c5e032487d804f0c6e035c023802b1a05013e02380d70c6e18e4064804f0056188430780e1225a078485d864f0d062432070c1a70c42182c1d6891b005603840dc86da81c30eb40d3802b0c42183c6318c810c9e12ac45988a7122a2bd432e81c7226a1b7442640478192035c00f863701c2011c072810d09f9011e00f8046821b035c00f862f019241540608639208e1884307905b021a03441e6868b203d04368278c650a75038631b80c901ae007c82c862f20aa030431c90470c4236cc2f6889f01c2100c535804701ca319459540c98192035c00f863707ee032406b8637021a42ac01581e1221900c630380311839043606b810d019218dc317860f067e193c100410d819218e431b90ec8193035c00f863902a205b4064802b018208d40e140c98c72035c00f81510c5e05b43788621019234f40869049018241348228b0d000615441c78689058a36c48de8b2b0f1a06a41dc8b2311f61cb432e410d8c7218bc08690e90c1e43bc327838e821b18e487240c98c72013c06b815102da034469e801f018218e431790e901920a147be40c98c1e193c45386370c5e182c2208c8704c607c40f68cb10d922c548f1840306ea12ac1de87230582002408680c882db26140b6802b0a6600da0b6c01f203600dc00f868d0d164114014904c82a3035c00f804f0c7218bc31d84ed037a05b41d6835124da22a4255919511ee071c0a882cd018d071e31091a5034e098c32e8755077905460de80d7003e0304068823502a2007c0e1c1e90f8906f631784ed0de225f496241b79df2000c6df40d781ae028c31d8f5e8357228c45b41098d06424a068c235161a11445dd817e809f013c06880d78c7641ca068c04f01a2035c31d906c81af18ec31780d7021218dc317863b212e1b547b541098d9a254206bc63b1ed1034631d804f0c7241ba027c63901a2435c06890df01a2013c31790dc809f18bc31b8639009e034406b801f0212410422980031b5d042606881090c6e4382084c10901a23dea06bc01f222240ec88b911b223204247c640d18c5e007c31c86370c42034406b9129227e44f482b83ad0056069c1a3914103c2432c0dc91330d1231f459588f70c99035e068863901ae028c7cc40d7803e18dc31780d703560eb40db80c120be418450e80290a0226920dbc1ab075a00ac0d3914707063e9a0d5c01f20ba00ac8a240d781ae028c7d040d7875a035c3418a1c81af1bcc00f86210c1e417c0f090d3037244ec344886a81a318bc02786370356034406b81b70daa30540e5889e836f069c31c863721da31bc31c8f7c81af12bc00f80a90c7218dc06b904b104222ea06bc01f0c6e0eb421940d18c5e007c0d586390c6e18ec310860f01a206dc063802b034e0eb421f81e101ae06e489a81091f3906e61d686210c1e2dda0dbc63921cd034600f8047068a0344823912b225a069c3af91bd07f1034600f8047075a06dc0dc84b7096a06f445888a5142613f41d6881b086228d42d981a7192209cc5b78d431a8a036406841bd87ca007c48986090d1231940fa914283730f9400f8c2d114a18246318c8118c906de1d6801f008e06f44528373003e011c0de88b1075a229457a8c7d11ee46545958a13036e06e46d941bd87ca244c304868918ca37dc0e69142836f007c2f686a120b106ae0ee816d8c5e4b12027c6390c6e18bc31d804f003e143c0b681ab1dee3bd477c8a111df906ae31d804f003e06f431d862f0c6e18e4027816d003e027c8439091211a0eb4222889f115617e47b2416d803e06aa027c639009e06dc3b6404f82da070c04f81c7097618e431b862f0c7618840e4804f20aa411c1d680c71cd20f940238c64839318e431b81c903b90786345803a83bb18bc87d41c984ce12ec22d82692255071e04f90fc838718e431b862f0c1e070c7998f2b1e6e3cbc77683ad09da0d440158a1d077e22c479c868b18f22e2a0e1cf150c7218dc31784af03863b9420f8eea838718bc78b86371e36069c31c88ff075a3c420dbc16d0c5e18dc0db8ee31e463c9c79281091d9106de04f90da82db18ec0b681ab9de6027c83f416d8c7618bc31b8639035605b431d86390356143c0db81bd813e423a0dbc6370c5e18ec04f9091079e4234374875704ce1c2422241ab8fa6421a0c1d213210d05b677d8ef71df21b3477e4163813a3f0a0a7ccb10da6096c2bc414591c6186c12f414189a6184c3c98326822b0aa41f184cd05d217cc5194085855213144244041872a))) (q (ReplayFast.packedGroup 6 0x81a028c19506fa17d483d80150012004400180510706036c83b801b019a139c8368e39012e41d206dc6eb063641b2028c051032a0cc2028c19506fa04542ba8fb9070606540048003009a0df408a85751d2a1a6406d91e700a203046db83af05450e0e1be81950209036e31480da822b1a641ff837d00120044581842d01de17bc08a431b9c7241bc18d8db6822b005408a846d05d10e06077841b05750df61be819520e50d362b0860b0bee0f8c1a6437da41612242db806a86db003c6bb42a39c7203e46db8415054631721a2c79d068a422a1a5c36d07c100c62448030829f1a4c0a740b58c4a02d21a2c62d0689066e1a5819a86ef007c838436f80b20302098c6eb02610db6359837502f21c0c83b43338666419a1b2ca4504910d8e52d824886bf009c060435b803e405a1a7cf5f00523dba199c09920ed0b0e7c08183802a3df20b4c0d10181035e6db92bf20e901460b4869901ae17d40284169803e112c0b48183058605a41a78333003e186c83b8625075a07ac45289df095e002c5c78e3e858705a400f861712ce42320b4c01f0c2e05a4225834f0666007c8378625075a07ac16a88b10586277a199c01f0c3641dc375833306ab17d483d434f8c3a007c836434d831a0aa2109d02d1b5a084c8154037803e00dc80b4347a1d243ac72990ed21ae43942e986e90c4610340f4434587121e743129096867f007c18143338dda41ca0cdc3490666066a17acef701463b0a15ec09920ee3a5415e82f5015241e401d82b0857b004404c90771d2a0bd477e93251df2189447182bd09190bd631482f48133004c19f8099002211dc1a1c02906050cfe0088015031201bc35d81e39de201bc788415f8052428a04cc15f0ee602620eec09b1ec5057e00881e303ba133c4a3801102be004c00c82b0843f45ec10f4337802600620afc00d099e251c0af84a50aa615b419b8363090611e219bc6190bea133c1c385530852057c2cc89470ada11e20eec4cf0022007c0ee8947005610f2033c06702d90cd6014906e865b46cc1284329895e1bb412e42cf895e0b3a0dec3ad04e500ee2bb81bc805300a401d4037805200da05ac02901690c6e01485bc862b00a4371430f8052158a186c02906990bd6014832885db00a454c414b8052052a114c02904510b9e0148ade85c300a43a042df80521ea216ec02908d50b5601483d484f300a413c42cf8052334a166c029230d0186014806083fb00a40fe42c18052488a0bdc02902f50afe0148e68857300a42a242b7805224c2156c029121d0a9e0148806854300a432d429d8052325a14cc02908410a560148c9884fb00a452142478052091a05dc0290175076601481d884e700a450e426f80522f3a136c02922ed09a60148b8484cf00a44be425f80522a7a12ec0291641096e014915284af00a48eb425180522432125c029121109260148c7c846700a48ae42318052469a115c029170d088e01486ae844300a41f8421f80520fca10cc0290d59083e01486b0841300a43c44207873a0ac2100c029090d077e01483c4822300a42a34081805207fc5e783751142202c8b0889325be077c5d380810a2a0c5c673401d822e007408841f9805218b422b41f780522dba0fac0290c5a469a0f9c0290c5a1d920f6c0290c4a0e120f5c0290c1107a6014924c83cb00a4595412f8052081409741c98c260f6a0b2c1a304fa05920d5c0151d4217d40d580190d1e18ec17591d10392079475383ad052a12342738c95115245c44ea8a7883cb07940d580190d1e0bac75341e5839207863128196839306ac00c87190c3a07242bb8298839300a400c87190c3a1a3c1758eb30c4a18ec8e88eb504be12a475b84e70dd2175405a827b04da35ba0dec68f04be479a0d5c16d1d29065e014837682db007c01580c0827b00548504109801e01aa082c01520dd03ce00f902c81cb004c035402d813e3bca014c1e103ca00b4451868103ca00a40b6802d03c217d406bc00f065d00a6016802903c2079445188b703c217d4016c02903c21a040f280d7005a065c1ce8109014606aa06bc05101ae0392028c2330ffa06f42d08a3105c500b634081e5005a0784052855501de0392016c029014206aa014c13d0022014434181ed005a07a40d281e50c06078434086bd003e00a40798803002e013400688af05aa027408289071c2d04f60288683005a180c0f281e10d0207a435e81ed12a6007c014882c80a300b430181e503c21a040f486bd03da254c0f5801f005201441ce857e80a307ac00f81e10052079401680170022014426b804d027901460f081ed03d60794028868303d2095401681a5003e00a4340839d0392401c80490050bda21347d741eb83d607b60f0844b003e00a429e41eb805a180c0f081e50d0207a435e8953003e07840148555003e0784014809f0aae00443418f1c83d3007c0f081e5005a005c02680c083cb1a1c1e485490bea0786111803303c21a1483841e18a96007c01586852059077600881e28257193c09541bd82da344c11981ef12ba18ec52c87aa805b00b40de854a83571a0c7b641978d063f12072c0e50c76344c11985a112ba06ac5188207032e1f520dec6830379072e6f180111afd072634086070c0618bc209934b1fde09c480341bd805a178c01681bd22021a041ce802d05bd06f60168f8882db) (q (ReplayFast.packedGroup 6 0x10ac1ee81d511ad020e032803300ba00ac3ed807d02821faa03ec69300660174015807d00ca16ac025804d013602f478c86bd01d501f6019805d00561bac03285ab0096026c35a8f1d2366000c0048de10b26397a032c09b0066004402e802b00ca1bac78e40658022026478c405d80ba00cc00f90290022079c019405d8066007c02e80011b5a023c025804d1582012c205808f075e01b42a180f900950176019801f01820cf434982351252085412c804b08160134039842f04b600cc00f80c100ba012c205833d0d2608d4494821504b201cc21781f11c5e3b8410680b10b8a1ad202ec033003e000c004808f009601346d68e2f075e103408a81e8809700cc00f804b02d2012c34c804d00ba01940088099001a001c1288107236637746bd8b991abd019602e804b0d3200cc026825100ca01f432790dc80fb0194026804b0d320174019808301262104237406580ba01340f588a50496255402580ef0d3200cc0e38083003e18bc9a5806501a6021c2b0807d01d20e9c042884907020aec33686e10bfa100c9228b2506ea085c25581f5094a067c3a1867c810b017402681eb0106012c34c824b12aa18bc9a5806500fa00cc07483a723ce021c45284ff0ece0d3466887510a8209ec20181f7162a067c4d5407d8d32021c2a191e70066071c02690e321be1e94155820908061f041a682ba80cb017402681e5229e00cc03e806521c20dec7bd406580961a64026805d020e020c049806500660134025805d0d32020c03e81f30c5e4d2c27d82710006173a03ec0330106012c02e80ef009a09448d98249122e18bc34c934b010a068c0d081e51156071c10b818b1962168449481f1142e053c367842f0db20e5c1c9851b00fa024c1d4817905c60c4c124891703ca24e412b821904460bdc2c880a719fe1cac88440a785ee1e9437f8d05014e443203ed0e300fa437a042c03303ea085c7498cb080fb1e9410c405d80ba00cc02581c701a6044a02ec04b0d3201f4043856b010a17dc57b809901a600cc0e38083003e0fbc22182bb00ba17f423e860106920c144949245042e03cc0958fdf013a3c5c00d84d30ce61c7a079d0dd08e6394203ec04b0d3200cc0e3808300fa04ac07980cd02dd03ce0258033038e191a03ec04b0066071c079807d00220532079c04b0066071c04c87da812707944558ba507ea15d42178403072e302412e404b8d2600cc079802b0106024c0ed804b01322bdc86c812b21e5024e02680f304a200cc049864f21e5024e0798033005643e4026809321b2004404c8f1321ea082c0d280071bad024e079804d039243d4138810d01263c4a079c0f30065020e00a808321c9041e10e8032811f00cc00f841c8107034c00a85eb13690136019801f002a18b40418261067a2c3411a82ff020e057401590e5172a1144026808f049d0576019801f01a24112083c0330c5a007c00a902b020e0da4008815c820f00cc015862d0106098419e81f10c421a4c3088627002a435c08380030441041e019802b0c5a020c130833d03e2188434986110c4e00548778bf121ae3754083933684c30054750415d806618b400a815d115e15a20aec15d006508868778bf101123c42041c083006601640b6801f06de189c316862b002a1604877840f17e2185486b87a5017a1be448e800907c208147294083810600cc31681828107028404180330c5a00548724083806618b431589b5010616020ecc1d91bb904ae0958032843f0cb491e421d849208740f2420b8dd60d9202ec6990066071c00f824f00b9081e72886a91cbd07660008e5a832b081405980b102f22eac5d0410d84924654102841502f605e4381825e81b718940a540b585f2137431480150df100f60a58324806700cc01e40979efe375c87990f721ea07b4872403da41600f483940759c7200240f140519b6e2d7c83a403d802a41bc06d8195002e025c028907103b200f403a84a7095202d4224845907bd02d611a833d161a0bfc03980130e0901d611a8b0d0a861e5c05a84e7021a10bc03a410d843e0e5a03ac235161a003403a40b58f2e0434006844900e900f60088097013241dc83d86eb04a246cc11991d500a241c40ca81d9067a2c3416288af040e02d427384a90a8600f203ac6d304c2043c03a420783e201448388ef9247a404c105807f1c81076604c81d920ed036e06d906c83b33a5415e846520f506566db80db000e000c65b40db812e036c08880db00a241c420583af00da150c07cc19506e1036e06d80031b6d036e06d8e9501f21a4c317934b20ee0cf40f8801500a241c41ed840b0c2e078c42a900c81f3025c07c811101f2014483881d9000203c46df41d9812e03e40f588a500a241c483a83ad14261c5207cd07500a241c41d6806d0a8603e453c81959142230c11041158b8e0b3207cc051081641c206dc09700a226fc83840978c4a41d404b86930c5218840289071269641dc07c80db0c2e23f48fc907b022a3a5411480051b8104560289071000a0cf46e081f1098209da07cd00d01f2002418140f98c5241e43498621269641dc04b805120e21cec07c8b0d067a08d40f882ff10aa01042178ef11c72000c52481d881f31cec74a829d01ee22fc07c8853123a45c41a54097812e41b206dc693002a002c47e876a812f1894457907480a301440ca837d0d32) (ReplayFast.packedGroup 6 0x1942538543059a240403080630c260814076820f04c63112031c643009617247e384a70096251c0318575064e091c862406580c2012c7e884a70096150c2ba829521850176017804b21520eb41d780610096129c02e8d9d1f9e0014066803880c7012c2bb80a6807f012c86085751f9d00be20a848903fe00bc01f865700860ebc1d583a9075a2024406880b101e204c436891d0ff22e9c15a822304ae0bc418b858d048a1b7c491892d125e2494493927910e221ec46f8abf24c2483c25f87af0efa091c01482330eb6089c1c680b3032a026c05681b505120abc43f816102ce018a01fc02f082a0184244803f056a247448f88a50fe20dc45d383ab05de019201fc03f0162153201fc2fb03fe10540558893007e020415340ab85f6105440588a1015500fe17d8415007e02ae1b8808187560196058858f01cd00fe17d858f082a22848b08ba70efa09a428a892d107602c4094402f83fe1054030837504de227c45088a7114a22ac4059161120246cc449803f00861fe45d382b5049a11c417d8595062e044c032877d005209a428a808123b2248c496892f124e00bc43d883b157e483c02f8129013602bc0558289134e06d4412875b0a3a149c1c8406585f60192091c88305a5044e17d824700cb08f40eb406180c207fc20a806506ea22844059161092101960308065082a18a4089848909561294273812318b60dc2091c12d082a07fc1d58135123e0ad4091880f10da2e9c163809d0631048e8b68123008504d60ff8492825b10540ff86290dd202ec0d9832a80cb0194089888a80cb0194462812b814204ac2048f7e825701bc09a8f830d1e0baa08ec04b1edd045613584bf11be21e2089c04b119a012c16880a1069e2e9c037886d114a09dc21d410d802a077207dc2db033601a207cc1ed1ef503ce0028dc281e305c4037801500e903be025906481d700443168029215a3bfc6e190a9034a082a074c01300dd025e00a809681bf0f9400d40c38dd241e205fc1490689029e2ba90c680ef0fbc00d406980d201da03cc61b00f101f61aa907080bb15d400d404d802a1ec200dc05d00fa013400a801b014e003c815806f017b00a480640a78036026400a83e70df2007c30d83030e32029c00280bf01361fac06180bd1e2d02fe04c8f7b002a1be47c180c3017b03c41da8536803700540b8801b0df201bc1a1401b82e2026400a8029003641b403790d6803700a400d84e7001202fc0548171002a02f4037807520f614342068247012a41e40a09074817b05c400a80851ca601c4022404d80fa017404c804b017a11dc05f8009009a006c273804b002a42848328e450c5a0ae42068c3d012a050485340d380960054850840b0002370c1ab8996817b02f40258015035102f6025800f08ed029e04c8015014e02f425384a50ade0ce43b48512817b07140e0861b000a02640258015098a0a0c52f871314d2061c149800b06920842053c1c10c36029a03ec07d011d029e0a183270a6a1f72047c04b214501f603e802920e101f629c801500de439202ec5cb00ba006403e408580960054041c33521410176025801500fa29cc11d806f008a067c02e87bd083a01bc02580150ec2428203ec03900cb012c050834e80c3012c466405d8c6e154c8ef857d0f9e2d044ac82e909fe2e02026d09f0097012c032806100ba1a4c7c2809903923dec0958f828097020c004805d00fa0184019802b009601347c48e1d0dd60ae2041c07d00ba0184026808304e23b1a041c05d00c200cc015808280fb01740308033005601f4041c6eb1f1101f603e805d00c200cc0268249232a3dec763859b1f5d01f600880611ef501960c1806180c200cc00f804b009a0194124919500fa0174015801521de020c0ba81a721d2072487584b900fe03ea041c03300c20134032805d03e205cc129823080c300cc026806504924654125890b00fa0184392805d005600540b2817702f2069c0d08083050243bc6728ce321d2072487582030f4a0b2c95287070a46169a041c04d00ca09248ca805d02f207c401981e5229e047203ec07d00ca00cc02e802b00960134041836902220ae445e808503b209c40008d7a810b396c1038e088107020c026806500ba1a4c0838085002222bc09640859ba6000c1e1408380660134032825104fe017203ec06500660174025804d00fa0ae4128827f0132072486e407d81320194019805d039201f40d381e11ca20024042407d80ba01341dd90dd027e041a030c03300ca018402e804b009a005411581e503e2453c19e89fb042e06441bd80d921da0bb4755406180ca00cc02e804d0136094403e869300c207243278f1680fb0194026805d00660794455825101360054349864f00c21be417c85cf106207cc27a82970c5e085c99682e080c300cc02e804d00ca1a4c083800900c20a143c040618d2607948a780330056007c0c8821703de27ec49480610c5e01f450c804080c3000c030407d8c5e0e54367406580fa0724041801500ca023c37c805d0d2604aa047c12d00cb020c03e804b002a0614001854300ca43a46ed83af059a002472c406580fa06142a180030106019402580150ba608e2041c01500ca435c03e803300ba020c86e808f0036134c00184e71ba62d2c39088b116e5023e03283c2810b3c3c00f8189002a3944112800101be)))) (q (q (ReplayFast.packedGroup 6 0x12c00a8647069e021401780290276427c1878dc2805f002c04290791b6e41b427a81928033002c31b801907ca05fc53582550fce04dc1f785430ac2100c15484ab031a1f04017907700fa002c01c837520d900be00c83ef026e0954000802e80731bac45091d50f4a082200cc0090032002c19f40198032000401c803b8016099201cc0990016012c00a8067010a03ac01b402f8052002c0258015010a00dc8548eff09d6427a00cc009006a0064005804b002a01d404d834e8033002c025801500520d3c01b815f213e034c77f400b891200f40178019004a002c037803901420b0a017c02f00761292017c02f06ce00f427f80450aca0ba400c823b089202440394019807a002c00c4045894e00ee255802f060200f403b803b00120054005800d00de12e486b90eb21ca04c4877403d805e18ec00a803d004a29cc4e1823b046e006c022806f012a32e40e081bb00ca016c4e68071001e06040be806900f2129c25484ab152e139c3a492210da610bc58287ea80f3294c087810b062101c601e823b0c76011404a8a73005e009400d806f0382125c11b815900d1016e0748045807a29cc4e182b3002a011402d90d680cb00bc34787cf172d011600a802f1ca600f401290e5082201840ff801b21d629cc1b480710a1a109c815886d123a06fc0e08ba707d60f744e682c521de0c7c564403d805e0054244801900ca00f401d804502020b0a022c019007a1a3c175804500f2010c72c4079808a006431d803d005e1024032803b0d1e0bac3e780790ea6139c0a28543035618941bc871702563f6a022c63b005e0064032803d0076477c30e8352807b0064032804b008a0cdc031803d0b563a7c728807f21ba189406d812721b20c043fb407f9ca2018c30b80050436374c14790d8807b011400c8065008637ec09981e11cb2185c002821b007a08a472a4045802a0fa400a90ef0032019487587a51ca6018431d808d21ae381410b837e805f0114032802f0c2e07040028d0f14e601fc040808f011b012c00a90ef1ca642846ea90eb04c2435c20a87a50932272415a407f808a002c022802f00ca185c687808d011e012c32390e3213e437c72890e103fe18a4195812100fe1fdc201854f21b1023e0098044811b011401786171a1e02341d780431cbe397416e8e1c811b0114002803d8086357a017c04500ca18ec00a803d23be18740408151011e00bc4e686bf012e02340f481af0222102c6eb40978c7600f48ef804500ca187404781511ba6437c86e80f921c102360218e75033a065a017c04b00be023404b86e9005e437a04bc04321c1023e0a8804500ca0054281803d0c76477c040808f012e011430e80a700ca00541a381eb114a005426c84ab139a0dca053c0150bea443a04bc03d002a17d42cb408f8102011431d803d23be1874032801507ca0d1a040c00b008900f60228005007a02040228005007a002c009869107fe2c0c21685ef002a2bc4227846c810315d42e58044807b0114005863b007a29cc11d80fa807b0114007804500ca191c01e809680f30054164403d816a005401e86f880cb01e400d4063809600fe84f803f1c89016e24482c30096005404c80070022004c006805b1baa09d425c8f11146e02da030c04b0279017e17290aa80bb012c1994043807e0174030805f0c4a019425b84bb00861fe40318ba6808707fc20a886d10ca203c48b889300860ad411185150f5a03f2031c05f0c4a00fc0ff805d082a018418b80811016203c450891d06e20ad411183a90f4a1eb412280630dbd020618b821700ba017c03284bb096e18943168621007e07fc20a80611126010c12182ef025220cc41c887124f2089c28a84990446247407b808f012a41c40e98080812b3814037408f9bae074c6cf40658c4a00fc0ff805d082a01841ba826f1142202c8b089011126010c3fc8ba7056a145417d83170f4a018e091892280bf00fc0ff805d082a018409080630312023c032837504de228440591611202224c02187f9174e0ad412182fb062e0b4c443887324f2089c238805f18f61442032c1ff082a1bdc25b84bb06fe0ad448e891f101e1fc40218ba705de0192047c03f03fe105402e812100c2267c195817b04be20443f884b709761eb402187f900cb04a418b921a80c700fc0ff841500ba0484030802920f602042bb803f00ca017403081ff082a04842448029195232ac23080bd20f6020403181450185019601f806500b902060148fb880cb07fc20a8121005201f2031c1ff082a267c1958811058a010c08d8116807f017437a806100ca150c01f8063082a012c8c88c0d0a121202031c06500c2020201fc54300c218a4312809500de029c01f8617011e31fc03140a780de012c16683af01e5025631680ee80cb02540308064812b129c20a84ab06ea017445280bb0dea012c04a803b215a11dc3d28299001e405a04ac04b21550176017805d009642a202ec05d019a006a02ec05d099613140178061009602541d680df007e430425486910e8d025606f805d095600bc053862d012a05ea053c02f00c2012c05390c120d20c047e740a7882a00bc31282d5012b01840368081809601942ba90a280cb012c7e3406380963f4c2ba90c480bb00bc20a806100ba129c252854309ce0b340318095007d018e20a805d06e200bc45288a11186) (q (ReplayFast.packedGroup 6 0xd60058035210e054c6f54035801600d46dd806b001e277201ac00b0006001403587d28063002c014803101a2372c00182a480630344014802d00060a42016c0291b850046005802d005200c4008800701a200e2018c02d005200c400580d1216100c606880291b8a000c3f1402d801600b4003800500d641b2016c00b005a36e46f2806b001e4cd2016c00b08d2002c0724013806a004c01d802d0062370401480d11b9d00c61f280c7006200a40d3803f001600f40688dca807f03446e3403d8de209448d981fd03ea085c0ba81f11962363a018cdbb001636f4378824b127e07ac4588233120213b40198db517962f34139839707620ecc0fd870f045606b40d886530caa088c10c82c10e720bdc2c88320805b002c01a801307ca00ec063800700060344016803d0062424401490cc806300d400983e50076031c0038003005a034401e803f075a41e401481c70062077c786403fa11600a485e403d807a00a401f81bd0eb100fe0058029214900f60059073037a1f4a016c0d1007a002c01f8029005a41fa01fc00b01a200b4858403d81924212016c6f104a246cc8de802d0052069c44d8cbb02ea085c0f88cb11ee100ee00281c28027002c0358013000a3764005806b000a003c0b883c7004e1bc40f588b106a24cd201ccd79013e372a01ac0351bb6000c06884a0806b00a401a8039013606da01cc00b00d6003c002809b1b0900d60058f6702a6366200ec00b003a18b400d82f500160074316809b013e3d9200ec00b006a01ac0e08a73001601ac01a81c10072006c53492e5051a0a2c01d855f05fe0c2c00e403b8016006c17e8307003b007419740398016037201ac62500363c5c04f800b0c4a43ea013c09f1b0d006e0058109003200a401381990035009e00d8011004e14c420040278012002c01a8e57003600d4013844b006f002c87840278016009c225802f0066103416b8ea50d2a376201ac01b005e1a4c22580a3006600ac313862b258a3dfc70e8f891f0e154457b82cf1f0900be019801f06bd006e00c84350016115400cd20b001641ca00ac00b0a2d003613c8e4e801700bc0058019002a05b4025801b001a30f4240809907de00fa006c015006e0034005862d04a246cc99b804b005e370c00d8691000e427c08e80930189006e01a802f002a002c316801902da012c00d90ad06b2057a00dc02f003200540b6804b0902026401a800b0c5a057c4df909e801b00bc08e804b001a00bc062400d806e081401a802f002a002c316801902da012c0e9801b0076052c01c800d073d00ee0e9802f00963dd404d8e4b00123c1201cc035005e0054005862d003205b4025814b137e16ba01ac04b003200bc74e400b80160212017c029002b002c01a9077005e41c401c8037007605c400a81fb009a102c42a804903c500d600d802f8076002c8368039006e002c017840920f6010c3178691269641dc0fd803b011200d401c803703f6002c017840920f61a441ce80430c5e4d2c83b8137010e3b442a1807a805f0134017800b008618bc348934b20ee17d483d8057007a0024022404d801600ec836403d807200dc0fd803b011200f410f4045806e05c400a81e28087002c00a906f0016010c00c8e950096011483480db20e21a440704045806e002c00c8e950086013483a862501b617948388691073a1024022907a8087010c005906d009a002c00c8015013241dc375907b081241c415e906e809b0054005906f002a002c05f8043006e012c026906920d6419c02e86e9049223dc0e680071b6901360058015017e010c01b804d04a246cc836800701ad013600580c320ee026483640438016006474a804d00a2016c302805f075a01b402189bf20e215d42b9907b0dde058a021c051006e016c00580191d2a017c1d6806d0c0a0134054836902e2010c4df90710aea31fc30f83ef0a7d017e02d860500a2002c00c8e95008626fc72090710bea41ec37586ef20ee0fbc84b405b80a2002c0f0907480a30134005810c809b002c00a906f008603c401bc05b00320304005801f20da0064060801f0016017c00d907720e201340288e95006e3bc202fc691073a002c00c80c1003e0144158404d80a2002c00c80c1003e013202dc0190182007c01d40518032003c0604049801200d2022c2d11f7100e6025800b20c900de41b917317ad00660228039006e007c00c804b1c5a005480d804320320044352404580a2011401c804b1f8e012404e815a80a3014401b80450056012c02d800701d5016e2c28051006e0114316802b00720064025805b1c8e42cc85b867b215d016e0288037008a18b401580390032012c0218e4b073e27d2028c0450132012601c801900c501160308039805200da01ac00b006900de01d800b003200d6836802f801638e402180848033002c0258001003200e401a801f06ee0d3c1329319005d00d601c8019000200d4005804b002a00dc838804520f24194806862903f60124836809920ee030c10f80748093002c025906503f641e43148db708162b040288c13018619ac83b40458016041401bc0390032000402286f5006e002c025801502be0214014813b1b86017c0aa40378002002c0258015010a00dc01580ea808b00e4025801b005242a201ec00b002a4214314907c807317d40248a6b080619bc00c80010016) (ReplayFast.packedGroup 5 0x9240838285122e183487890ff05be040c87d4023801600cc009802b023e008634981068027004401780148023002c019801f075e004400981690182413c11a8047067a00842178b2508161b640f882a08043002c019801f002600440b4904f075e1ae468888a88027004c00883af003a00cc0d28021095a1ae41008c2b115222cc2c587ff232a46f4011889102ea2cec292829f0df60bcc08a4021801600cc0d2802b002600441d7801d085e009c1b88403162a008442681e5112205d437d82f3004a142c09c88a905361ffc4d6826b00460f2c67a8cf110ee149421b8404804b0ebc01383710b1600740f2884d112200940d280d9031e217440180ce804b1bec0d2801d01c6008c40187ff10ba22a467e8b3b0f4e0c7414d87330a3216cc0124021885e0ebc01980110026009c1b88403162a162c22f81a5003a22ac400914f0f4e211c011802119fa2cec28c85b301aa090c01683a1081a00da016c00b18ad009e0d283af003a227c45388a5115620048a791b303d61e9c0118b3b112205d437d85190b6602e406a829f0e660bcc27c88d304d5004e00883af003a00cc0098a0d034a0afc51f86b7113e16cc400914f004633f459d851f01aa0a7c18e8733004b13e4143887d11d1004e0058011075e0074019801f02d203048278235008e0cf40f8840b054212cc5b34011875e007400882bf00220ebc24d83d28023125401983af091e07e2006c00b0a91001e005806b0fba07440a34005893a125413640038016001400f800300b23764873902f21e20004003802b1cae436c68181eb114a08cc480880b12e204ba002c003002200146eb800721b100160088003000a003400f8013004a009c00390290056438a013c01f1b5a00ac6f040258ee6349c217800b008e1a4c11a833a8027004400980070481004e008809f039500460018005002200040098025013e00246bf40258002007c0048dad00560d840294013813e00246c040118006001400686f1003e05ac00884ed014a099c40e80f50de20d8413c8e5e8023004400f802b04250046877822d1ca500360148011005a000485180290312020c1ad86f100560d840064011805200440dc8dc4802300a40038340800b000c6ef800721c2000400f80050de644340159034800b43dc13c8e5c8007004400280290026377c014800301a21cc2009c00b01a24332002c00b000a42440a98df4800b004c002800f004d004e005806b1b82000c02740118022004c018803500720094005806b09da033483b80bb065222c446c8403072e3a0c2178c46804b009404f800506d900e600580391b7a01ac00786308073002c002806b20e5))) (q (ReplayFast.packedGroup 4 0x6c00881c90146007470e830d1f09007600580ca8037002c00980330116005401580110d2643c4880884121f6006c72b8205082a04840e490fc8037002c24240138016022c00a8033005600440098ea50ca2002c21c8033005609f42068c7b023e07243e3401393520d742f140118016007400a80ff00263762003c00d0022001c009c01b1331004600680070022004c0028023004200cc01580070de60024117400584f2103400240238066004c0158007002f0dac72f4011801a001c019801f002e004426381c720590046006800700220054019801f002e0304011869914fe0b642018315256d008e00680070066007c1fd8017801a00cc0158011002a001c01181a50462085c124919502ea07c46588363056e005c25884af05360c74179823f19d233b419140238016009200bc00b001a004400a8033002e00ac011802588960f2a011c00b006606941248231232a085c0ba81f11962055c00482ad1ca9005e00680070066007c184800d00220054019801f0182001c26382e7002e1a6416c92b6802f0034019801f07f6001e00880150896002c008800700363c5404d82c2800f004416180330026001c45286930d79001e0058033002600ac00b801f004600941e58d03191626748b590fb074e12ac00385b8804b002c0098033056e) (q (ReplayFast.packedGroup 3 0x64001800b00d5000e00780028003002c00080548007002c26e4001801a001c0058033003e004400180c1205e36b40688001205a0014717400380160044019802b011600540098003067a03440f880090232047c1e580010b86103400281250d6643ea004c00b00260cf458682ff046a00cc0088693008e007c0f58251118e193c00d80091bb243ec0008e570a420102004c0330d260044128864f0036001404f80171abe00246bd4017806600140158001002d006e0058013067a2c3417f80d10022022c0198003003e375c87890f30002395410a81cf061a43d2009c01b002605ac00d8033011600543498841258a) (ReplayFast.packedGroup 0 0xc01480008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40867 : (runProg 6 (evenMask 217) (s40867,get4 s40867 0) p40867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h54 h66 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s40867 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3352,Z7473,(R u66 (R u65 Z62 65) 66)⟩,⟨(R u54 Z1108 54),Z5154,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6063,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2487 112),Z6898,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z365,Z3586,Z7591,Z365⟩,⟨Z1377,Z5380,Z1377,Z1377⟩,⟨(R u112 Z2073 112),Z6352,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2681,(R Z7058 u75 75),Z2681,Z2681⟩⟩,⟨⟨(R u9 Z630 9),Z3764,(R (R Z7717 u25 25) u89 89),(R u9 Z630 9)⟩,⟨(R u96 Z1548 96),Z5558,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2223,(R (R Z6524 u25 25) u89 89),Z2223,Z2223⟩,⟨Z2962,Z7228,Z2962,Z2962⟩⟩,⟨⟨(R u66 Z923 66),Z4779,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u66 Z1756 66),Z5813,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2345,Z6756,Z2345,Z2345⟩,⟨Z3117,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3397,Z7506,(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z5211,Z1160,Z1160⟩,⟨Z1959,(R (R Z6126 u25 25) u89 89),Z1959,Z1959⟩,⟨Z2575,(R Z6923 u75 75),Z2575,Z2575⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3635,(R (R Z7634 u25 25) u89 89),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1420 32),Z5423,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2110,Z6398,Z2110,Z2110⟩,⟨(R u54 Z2744 54),(R (R Z7119 u25 25) u89 89),(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z678,Z3823,Z7768,Z678⟩,⟨(R u32 Z1579 32),Z5679,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2253 48),Z6572,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z2996 u121 121),Z7249,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z990,Z4900,Z990,Z990⟩,⟨(R (R Z1814 u67 67) u97 97),Z5863,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2387 112),Z6783,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3157 u121 121),(R Z7385 u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3462,Z7529,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5266,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6224,Z2004,Z2004⟩,⟨(R u113 Z2617 113),Z6965,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3663,Z7661,Z501⟩,⟨(R u96 Z1458 96),Z5454,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,Z6438,Z2162,Z2162⟩,⟨(R u119 Z2827 119),(R Z7173 u75 75),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z735,Z3858,Z7831,Z735⟩,⟨(R u32 Z1636 32),Z5743,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2292,Z6644,Z2292,Z2292⟩,⟨Z3025,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3025,Z3025⟩⟩,⟨⟨Z1019,Z5007,Z1019,Z1019⟩,⟨Z1845,Z5956,Z1845,Z1845⟩,⟨(R u112 Z2429 112),Z6816,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3211,Z7420,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3510,Z7565,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5320,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),(R Z6292 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2665,Z6992,Z2665,Z2665⟩⟩,⟨⟨Z581,Z3715,(R (R Z7695 u25 25) u89 89),Z581⟩,⟨(R Z1514 u89 89),Z5480,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2186,(R (R Z6496 u25 25) u89 89),Z2186,Z2186⟩,⟨(R u119 Z2872 119),(R (R Z7204 u25 25) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3878,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5779,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2326,Z6721,Z2326,Z2326⟩,⟨Z3078,(R Z7322 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5093,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1869,Z6020,Z1869,Z1869⟩,⟨(R u48 Z2466 48),(R (R Z6838 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7441 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3373,Z7488,(R u66 (R u65 Z66 65) 66)⟩,⟨Z1126,Z5178,Z1126,Z1126⟩,⟨Z1929,Z6074,Z1929,Z1929⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z6906 u25 25) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩⟩,⟨⟨Z377,Z3595,Z7599,Z377⟩,⟨(R Z1386 u25 25),Z5389,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2083,(R (R Z6360 u25 25) u89 89),Z2083,Z2083⟩,⟨(R u49 Z2698 49),Z7072,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z647,Z3771,(R (R Z7730 u25 25) u89 89),Z647⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨(R Z2970 u50 50),Z7232,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z936,Z4804,Z936,Z936⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u48 Z2352 48),Z6763,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3126,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3126,Z3126⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3433,(R (R Z7512 u25 25) u89 89),(R u66 Z182 66)⟩,⟨Z1175,Z5226,Z1175,Z1175⟩,⟨(R Z1974 u118 118),Z6148,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2589 49),Z6936,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3642,(R (R Z7640 u25 25) u89 89),Z459⟩,⟨(R u32 Z1430 32),Z5432,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6405 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u54 Z2754 54),(R (R Z7125 u25 25) u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z694,Z3829,Z7779,Z694⟩,⟨(R u96 Z1599 96),Z5704,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2260 48),Z6580,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3004,Z7259,Z3004,Z3004⟩⟩,⟨⟨Z999,Z4916,Z999,Z999⟩,⟨Z1819,Z5867,Z1819,Z1819⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨(R u54 Z3166 54),(R Z7397 u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3467,Z7533,(R u66 Z286 66)⟩,⟨(R u32 Z1218 32),Z5283,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),(R Z6240 u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2635,Z6973,Z2635,Z2635⟩⟩,⟨⟨(R Z508 u73 73),Z3670,Z7667,(R Z508 u73 73)⟩,⟨Z1475,Z5464,Z1475,Z1475⟩,⟨Z2167,(R (R Z6449 u25 25) u89 89),Z2167,Z2167⟩,⟨(R u119 Z2832 119),(R Z7178 u75 75),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5747,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2306,Z6652,Z2306,Z2306⟩,⟨Z3044,(R Z7306 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z1024,Z5053,Z1024,Z1024⟩,⟨Z1850,(R Z5968 u75 75),Z1850,Z1850⟩,⟨(R u112 Z2433 112),Z6821,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3234,Z7424,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z335,Z3521,Z7572,Z335⟩,⟨(R Z1329 u25 25),Z5353,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2044 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2669,Z7003,Z2669,Z2669⟩⟩,⟨⟨(R Z612 u75 75),Z3724,(R (R Z7699 u25 25) u89 89),(R Z612 u75 75)⟩,⟨(R Z1518 u89 89),Z5491,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2192,(R (R Z6501 u25 25) u89 89),Z2192,Z2192⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3882,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨Z2331,Z6728,Z2331,Z2331⟩,⟨Z3092,(R Z7329 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z1077,Z5116,Z1077,Z1077⟩,⟨Z1874,Z6036,Z1874,Z1874⟩,⟨(R u112 Z2474 112),Z6845,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3318,Z7446,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3380,Z7494,(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1145 u118 118),Z5185,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u54 Z1934 54),Z6096,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6910,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z383,Z3615,Z7616,Z383⟩,⟨(R Z1408 u89 89),Z5411,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2089,Z6372,Z2089,Z2089⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7085,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3794,Z7734,(R (R Z665 u69 69) u73 73)⟩,⟨Z1570,Z5645,Z1570,Z1570⟩,⟨(R Z2239 u75 75),Z6542,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z2986,(R (R Z7239 u25 25) u89 89),Z2986,Z2986⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4810,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5849,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2362 48),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3134,(R Z7359 u75 75),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z186,Z3439,(R (R Z7516 u25 25) u89 89),Z186⟩,⟨Z1186,Z5247,Z1186,Z1186⟩,⟨Z1978,Z6175,Z1978,Z1978⟩,⟨(R u113 Z2603 113),Z6949,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u9 Z466 9),Z3649,Z7645,(R u9 Z466 9)⟩,⟨(R u96 Z1440 96),Z5436,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7130,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z704,Z3842,Z7785,Z704⟩,⟨(R u96 Z1603 96),Z5722,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2274 112),Z6604,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3011,Z7277,Z3011,Z3011⟩⟩,⟨⟨Z1004,Z4937,Z1004,Z1004⟩,⟨Z1824,Z5872,Z1824,Z1824⟩,⟨(R u48 Z2405 48),Z6797,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3190,Z7404,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3493,Z7543,(R u66 Z291 66)⟩,⟨(R u96 Z1232 96),Z5304,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2019 119),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2646,(R (R Z6982 u25 25) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z518,Z3684,Z7675,Z518⟩,⟨Z1486,Z5470,Z1486,Z1486⟩,⟨Z2171,Z6456,Z2171,Z2171⟩,⟨(R u119 Z2836 119),Z7189,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z748,Z3868,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5751,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2312,Z6704,Z2312,Z2312⟩,⟨(R Z3049 u121 121),(R Z7311 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z1036,Z5062,Z1036,Z1036⟩,⟨Z1856,(R (R Z5985 u25 25) u89 89),Z1856,Z1856⟩,⟨(R u112 Z2437 112),Z6828,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u119 Z3251 119),Z7431,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3536,(R (R Z7580 u25 25) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1355 u89 89),Z5368,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2050 48),Z6313,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2673,Z7019,Z2673,Z2673⟩⟩,⟨⟨Z617,Z3741,(R (R Z7705 u25 25) u89 89),Z617⟩,⟨(R u32 Z1523 32),Z5501,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2205,(R (R Z6505 u25 25) u89 89),Z2205,Z2205⟩,⟨(R u49 Z2907 49),(R (R Z7216 u25 25) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z883,Z3886,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5801,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,⟨Z3104,(R Z7333 u75 75),Z3104,Z3104⟩⟩,⟨⟨Z1095,Z5140,Z1095,Z1095⟩,⟨(R (R Z1896 u5 5) u33 33),Z6046,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2478 112),Z6863,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3328,Z7454,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3390,Z7502,Z158⟩,⟨Z1149,Z5192,Z1149,Z1149⟩,⟨Z1951,Z6112,Z1951,Z1951⟩,⟨(R u113 Z2556 113),(R Z6918 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z405,Z3619,Z7630,Z405⟩,⟨(R (R Z1412 u75 75) u89 89),Z5416,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u9 Z2096 9),Z6380,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u113 Z2726 113),Z7101,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3811,Z7751,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5658,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),Z6558,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2992,(R (R Z7245 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4872,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1796,Z5858,Z1796,Z1796⟩,⟨(R u112 Z2376 112),(R Z6773 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3152 u121 121),(R Z7367 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z262,Z3455,Z7522,Z262⟩,⟨(R u119 Z1192 119),Z5262,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1990,(R (R Z6191 u25 25) u89 89),Z1990,Z1990⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6960 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z475,Z3656,Z7652,Z475⟩,⟨(R u96 Z1450 96),Z5440,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2155,Z6425,Z2155,Z2155⟩,⟨(R u119 Z2818 119),Z7138,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z720,Z3852,Z7806,Z720⟩,⟨(R u96 Z1607 96),Z5733,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2281 112),Z6628,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3020,Z7291,Z3020,Z3020⟩⟩,⟨⟨Z1015,Z4957,Z1015,Z1015⟩,⟨Z1834,Z5922,Z1834,Z1834⟩,⟨(R u48 Z2409 48),Z6808,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3205 u118 118),(R (R Z7412 u25 25) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z300,Z3500,Z7550,Z300⟩,⟨(R u96 Z1241 96),Z5309,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2023 119),(R Z6268 u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2650 u50 50),(R (R Z6986 u25 25) u89 89),(R Z2650 u50 50),(R Z2650 u50 50)⟩⟩,⟨⟨(R u9 Z528 9),Z3704,(R (R Z7689 u25 25) u89 89),(R u9 Z528 9)⟩,⟨Z1507,Z5476,Z1507,Z1507⟩,⟨Z2182,Z6484,Z2182,Z2182⟩,⟨Z2840,Z7194,Z2840,Z2840⟩⟩,⟨⟨(R Z773 u75 75),Z3874,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1651 96),Z5758,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2317,Z6717,Z2317,Z2317⟩,⟨Z3056,(R Z7318 u75 75),Z3056,Z3056⟩⟩,⟨⟨Z1040,Z5072,Z1040,Z1040⟩,⟨Z1865,Z5996,Z1865,Z1865⟩,⟨(R u48 Z2459 48),(R (R Z6832 u25 25) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7435 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z353,Z3569,(R (R Z7586 u25 25) u89 89),Z353⟩,⟨Z1359,Z5372,Z1359,Z1359⟩,⟨(R u112 Z2065 112),Z6324,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2677,Z7050,Z2677,Z2677⟩⟩,⟨⟨Z622,Z3760,(R (R Z7711 u25 25) u89 89),Z622⟩,⟨(R u32 Z1533 32),Z5506,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2212,(R (R Z6509 u25 25) u89 89),Z2212,Z2212⟩,⟨Z2953,Z7221,Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4763,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u66 Z1751 66),Z5808,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2341,Z6752,Z2341,Z2341⟩,⟨Z3109,(R Z7337 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z1101,Z5145,Z1101,Z1101⟩,⟨(R Z1918 u97 97),(R (R Z6057 u25 25) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2482 112),Z6887,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3357,Z7477,(R u66 (R u65 Z63 65) 66)⟩,⟨(R u54 Z1113 54),Z5164,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨(R u49 Z2495 49),Z6902,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3589,Z7594,Z366⟩,⟨Z1378,Z5381,Z1378,Z1378⟩,⟨(R u112 Z2074 112),Z6356,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7068,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨(R u9 Z631 9),Z3765,(R (R Z7720 u25 25) u89 89),(R u9 Z631 9)⟩,⟨(R u96 Z1549 96),Z5582,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2226,(R (R Z6528 u25 25) u89 89),Z2226,Z2226⟩,⟨Z2965,Z7229,Z2965,Z2965⟩⟩,⟨⟨(R u66 Z925 66),Z4800,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R u66 Z1757 66),Z5814,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2348,Z6757,Z2348,Z2348⟩,⟨Z3118,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3399,Z7509,(R (R Z165 u2 2) u3 3)⟩,⟨Z1162,Z5213,Z1162,Z1162⟩,⟨(R Z1971 u118 118),(R (R Z6127 u25 25) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u49 Z2577 49),(R Z6926 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3637,(R (R Z7635 u25 25) u89 89),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1424 32),Z5427,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6400,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u54 Z2748 54),(R (R Z7120 u25 25) u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z679,Z3826,Z7770,Z679⟩,⟨(R u32 Z1580 32),Z5698,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2254 48),Z6573,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z2997 u121 121),Z7251,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z991,Z4903,Z991,Z991⟩,⟨(R (R Z1815 u67 67) u97 97),Z5864,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2388 112),Z6784,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3158,(R Z7386 u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3463,Z7530,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5267,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2006 119),Z6228,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2628,Z6969,Z2628,Z2628⟩⟩,⟨⟨(R u66 Z503 66),Z3665,Z7664,(R u66 Z503 66)⟩,⟨Z1463,Z5455,Z1463,Z1463⟩,⟨Z2164,Z6440,Z2164,Z2164⟩,⟨(R u119 Z2828 119),(R Z7175 u75 75),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z736,Z3859,Z7832,Z736⟩,⟨(R u32 Z1638 32),Z5744,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2295,Z6645,Z2295,Z2295⟩,⟨Z3031,(R Z7297 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z1021,Z5025,Z1021,Z1021⟩,⟨Z1846,Z5960,Z1846,Z1846⟩,⟨(R u112 Z2430 112),(R (R Z6818 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3223,Z7421,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3515,Z7566,(R (R Z322 u3 3) u5 5)⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6296,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2666,Z6994,Z2666,Z2666⟩⟩,⟨⟨Z588,Z3716,(R (R Z7696 u25 25) u89 89),Z588⟩,⟨(R Z1515 u89 89),Z5483,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2187,(R (R Z6497 u25 25) u89 89),Z2187,Z2187⟩,⟨(R u119 Z2873 119),Z7205,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3879,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5780,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨Z3080,(R Z7323 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5100,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1870,Z6024,Z1870,Z1870⟩,⟨(R u48 Z2471 48),Z6839,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7442 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3375,Z7489,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1127,Z5179,Z1127,Z1127⟩,⟨(R u54 Z1930 54),Z6076,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2506 113),Z6907,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z378,Z3596,Z7603,Z378⟩,⟨Z1395,Z5408,Z1395,Z1395⟩,⟨Z2084,Z6362,Z2084,Z2084⟩,⟨(R u49 Z2699 49),Z7075,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z648,Z3773,(R (R Z7731 u25 25) u89 89),Z648⟩,⟨(R u96 Z1559 96),Z5608,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,Z6536,Z2236,Z2236⟩,⟨(R Z2971 u50 50),Z7235,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z941,Z4807,Z941,Z941⟩,⟨Z1770,Z5835,Z1770,Z1770⟩,⟨(R u48 Z2359 48),(R Z6765 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3130,(R Z7353 u75 75),Z3130,Z3130⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3434,(R (R Z7513 u25 25) u89 89),(R u66 Z183 66)⟩,⟨Z1180,Z5230,Z1180,Z1180⟩,⟨(R Z1975 u118 118),Z6160,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2590 49),Z6940,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u9 Z460 9),Z3644,(R (R Z7641 u25 25) u89 89),(R u9 Z460 9)⟩,⟨(R u32 Z1431 32),Z5433,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2136,(R (R Z6407 u25 25) u89 89),Z2136,Z2136⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7126 u25 25) u89 89),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z695,Z3830,Z7780,Z695⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2261 48),Z6592,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3005,Z7262,Z3005,Z3005⟩⟩,⟨⟨Z1001,Z4926,Z1001,Z1001⟩,⟨Z1820,Z5869,Z1820,Z1820⟩,⟨(R u48 Z2402 48),Z6794,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u54 Z3167 54),(R (R Z7400 u25 25) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨Z288,Z3488,Z7537,Z288⟩,⟨(R u32 Z1219 32),Z5287,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2015 119),(R Z6248 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2636,Z6974,Z2636,Z2636⟩⟩,⟨⟨(R u9 Z513 9),Z3675,Z7670,(R u9 Z513 9)⟩,⟨Z1476,Z5467,Z1476,Z1476⟩,⟨Z2168,(R (R Z6450 u25 25) u89 89),Z2168,Z2168⟩,⟨(R u119 Z2833 119),(R Z7181 u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z740,Z3863,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2307,Z6664,Z2307,Z2307⟩,⟨(R Z3046 u121 121),(R Z7308 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z1025,Z5056,Z1025,Z1025⟩,⟨Z1851,Z5977,Z1851,Z1851⟩,⟨(R u112 Z2434 112),Z6822,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3235 u55 55),Z7425,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z336,Z3522,Z7576,Z336⟩,⟨(R Z1330 u25 25),Z5359,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2045 48),(R (R Z6307 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨(R Z613 u75 75),Z3733,(R (R Z7702 u25 25) u89 89),(R Z613 u75 75)⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨Z2199,(R (R Z6502 u25 25) u89 89),Z2199,Z2199⟩,⟨(R u49 Z2898 49),Z7209,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3883,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5786,Z1723,Z1723⟩,⟨Z2332,Z6733,Z2332,Z2332⟩,⟨Z3099,(R Z7330 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5122,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1879,(R Z6040 u75 75),Z1879,Z1879⟩,⟨(R u112 Z2475 112),Z6849,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3320,Z7447,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3384,Z7495,(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1146 u118 118),Z5186,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u54 Z1941 54),Z6100,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2550 113),Z6911,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z400,Z3616,Z7617,Z400⟩,⟨(R (R Z1409 u75 75) u89 89),Z5413,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u9 Z2090 9),Z6374,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7088,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3799,Z7735,(R (R Z666 u69 69) u73 73)⟩,⟨Z1572,Z5648,Z1572,Z1572⟩,⟨(R Z2240 u75 75),Z6544,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z2988,(R (R Z7240 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z967,Z4854,Z967,Z967⟩,⟨(R (R Z1788 u3 3) u33 33),Z5850,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2363 48),(R Z6770 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3139,(R Z7361 u75 75),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z187,Z3451,(R (R Z7519 u25 25) u89 89),Z187⟩,⟨(R u119 Z1187 119),Z5249,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1981,Z6188,Z1981,Z1981⟩,⟨(R u113 Z2604 113),Z6950,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u9 Z469 9),Z3651,Z7649,(R u9 Z469 9)⟩,⟨(R u96 Z1444 96),Z5437,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2146,Z6413,Z2146,Z2146⟩,⟨(R u119 Z2815 119),Z7131,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z706,Z3847,Z7800,Z706⟩,⟨(R u96 Z1604 96),Z5723,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2275 112),Z6608,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3015,Z7280,Z3015,Z3015⟩⟩,⟨⟨Z1005,Z4939,Z1005,Z1005⟩,⟨Z1826,Z5874,Z1826,Z1826⟩,⟨(R u48 Z2406 48),Z6799,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3191,Z7405,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3495,Z7545,(R u66 Z292 66)⟩,⟨(R u96 Z1235 96),Z5305,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2020 119),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2647,(R (R Z6983 u25 25) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z519,Z3686,Z7685,Z519⟩,⟨(R Z1489 u25 25),Z5471,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2172,Z6460,Z2172,Z2172⟩,⟨(R u119 Z2837 119),(R (R Z7191 u25 25) u89 89),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z764,Z3869,Z764,Z764⟩,⟨(R u96 Z1648 96),Z5753,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2313,Z6708,Z2313,Z2313⟩,⟨(R Z3051 u121 121),(R Z7312 u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z1037,Z5064,Z1037,Z1037⟩,⟨Z1858,(R (R Z5987 u25 25) u89 89),Z1858,Z1858⟩,⟨(R u48 Z2456 48),(R (R Z6829 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u119 Z3252 119),Z7432,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3540,(R (R Z7581 u25 25) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1356 u89 89),Z5369,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2058 112),Z6315,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2674,Z7024,Z2674,Z2674⟩⟩,⟨⟨Z618,Z3756,(R (R Z7706 u25 25) u89 89),Z618⟩,⟨(R u32 Z1530 32),Z5503,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2206,(R (R Z6506 u25 25) u89 89),Z2206,Z2206⟩,⟨(R u49 Z2910 49),Z7217,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z894,Z4742,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5803,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2338,Z6745,Z2338,Z2338⟩,⟨Z3105,(R Z7334 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z1096,Z5142,Z1096,Z1096⟩,⟨(R (R Z1897 u5 5) u33 33),Z6048,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2479 112),Z6866,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3392,Z7503,Z159⟩,⟨Z1151,Z5198,Z1151,Z1151⟩,⟨Z1954,Z6116,Z1954,Z1954⟩,⟨(R u113 Z2557 113),(R Z6919 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3620,Z7631,(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1414 32),Z5417,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2099 9),Z6390,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u54 Z2737 54),Z7105,(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z671,Z3813,Z7752,Z671⟩,⟨(R u32 Z1576 32),Z5668,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2247 48),Z6560,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z2993 u121 121),(R (R Z7246 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4874,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨(R u112 Z2377 112),Z6780,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3153 u121 121),(R Z7369 u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z263,Z3456,Z7524,Z263⟩,⟨(R u119 Z1193 119),Z5263,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1992,(R (R Z6192 u25 25) u89 89),Z1992,Z1992⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6961,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z478,Z3658,Z7653,Z478⟩,⟨(R u96 Z1452 96),Z5441,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u119 Z2821 119),Z7152,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z721,Z3853,Z7815,Z721⟩,⟨(R u96 Z1608 96),Z5734,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2285 112),Z6629,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3021,Z7292,Z3021,Z3021⟩⟩,⟨⟨Z1016,Z4959,Z1016,Z1016⟩,⟨Z1840,Z5930,Z1840,Z1840⟩,⟨(R u48 Z2410 48),Z6809,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3206 u118 118),Z7413,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z308,Z3503,Z7551,Z308⟩,⟨(R u96 Z1242 96),Z5312,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,(R Z6272 u75 75),Z2025,Z2025⟩,⟨(R Z2651 u50 50),(R (R Z6989 u25 25) u89 89),(R Z2651 u50 50),(R Z2651 u50 50)⟩⟩,⟨⟨Z531,Z3708,(R (R Z7690 u25 25) u89 89),Z531⟩,⟨Z1508,Z5477,Z1508,Z1508⟩,⟨Z2183,Z6488,Z2183,Z2183⟩,⟨(R u54 Z2852 54),Z7196,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z774,Z3875,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5759,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2318,Z6718,Z2318,Z2318⟩,⟨Z3073,(R Z7319 u75 75),Z3073,Z3073⟩⟩,⟨⟨Z1041,Z5075,Z1041,Z1041⟩,⟨Z1866,Z6000,Z1866,Z1866⟩,⟨(R u48 Z2461 48),(R (R Z6833 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7436 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z354,Z3572,(R (R Z7587 u25 25) u89 89),Z354⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6328,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2678,Z7052,Z2678,Z2678⟩⟩,⟨⟨(R u9 Z624 9),Z3761,(R (R Z7712 u25 25) u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2214,(R (R Z6511 u25 25) u89 89),Z2214,Z2214⟩,⟨Z2956,Z7224,Z2956,Z2956⟩⟩,⟨⟨Z920,Z4769,Z920,Z920⟩,⟨(R u66 Z1753 66),Z5809,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2342,(R (R Z6753 u25 25) u89 89),Z2342,Z2342⟩,⟨Z3111,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3111,Z3111⟩⟩,⟨⟨(R u54 Z1102 54),Z5146,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6058 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z6890 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3339,Z7468,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3359,Z7478,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u54 Z1114 54),Z5167,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨(R u49 Z2496 49),Z6903,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z372,Z3591,Z7595,Z372⟩,⟨Z1380,Z5386,Z1380,Z1380⟩,⟨(R u112 Z2076 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7070,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z634,Z3767,(R (R Z7721 u25 25) u89 89),Z634⟩,⟨(R u96 Z1556 96),Z5583,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2227,(R (R Z6529 u25 25) u89 89),Z2227,Z2227⟩,⟨(R Z2967 u50 50),Z7230,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u66 Z926 66),Z4802,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1758 66),Z5815,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u48 Z2349 48),Z6758,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3121,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3401,Z7510,(R u66 Z179 66)⟩,⟨Z1165,Z5214,Z1165,Z1165⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u49 Z2578 49),Z6933,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3639,(R (R Z7636 u25 25) u89 89),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1425 32),Z5429,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6402,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u54 Z2749 54),(R (R Z7121 u25 25) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z680,Z3827,Z7774,Z680⟩,⟨(R u32 Z1581 32),Z5700,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2255 48),Z6575,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2999,Z7254,Z2999,Z2999⟩⟩,⟨⟨Z992,Z4910,Z992,Z992⟩,⟨(R (R Z1817 u67 67) u97 97),Z5865,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2389 112),Z6786,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u54 Z3163 54),(R Z7395 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3464,Z7531,(R u66 Z284 66)⟩,⟨(R u32 Z1210 32),Z5277,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2009 119),Z6232,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2633,(R (R Z6971 u25 25) u89 89),Z2633,Z2633⟩⟩,⟨⟨Z504,Z3666,Z7665,Z504⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨Z2165,Z6444,Z2165,Z2165⟩,⟨(R u119 Z2829 119),(R Z7176 u75 75),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z737,Z3860,Z7841,Z737⟩,⟨(R u32 Z1640 32),Z5745,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2300,Z6647,Z2300,Z2300⟩,⟨Z3032,(R Z7298 u75 75),Z3032,Z3032⟩⟩,⟨⟨Z1022,Z5027,Z1022,Z1022⟩,⟨Z1847,Z5963,Z1847,Z1847⟩,⟨(R u112 Z2431 112),Z6819,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R Z3232 u55 55),Z7422,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3517,(R (R Z7567 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z1325,Z5323,Z1325,Z1325⟩,⟨(R u48 Z2039 48),Z6304,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2667,Z6995,Z2667,Z2667⟩⟩,⟨⟨Z590,Z3719,(R (R Z7697 u25 25) u89 89),Z590⟩,⟨Z1516,Z5484,Z1516,Z1516⟩,⟨Z2188,(R (R Z6499 u25 25) u89 89),Z2188,Z2188⟩,⟨(R u119 Z2876 119),Z7206,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3880,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5783,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2328,Z6724,Z2328,Z2328⟩,⟨Z3081,(R Z7325 u75 75),Z3081,Z3081⟩⟩,⟨⟨Z1070,Z5103,Z1070,Z1070⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z6841,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7443 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3376,(R (R Z7490 u25 25) u89 89),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1143 u118 118),Z5183,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨(R u113 Z2507 113),Z6908,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z379,Z3613,Z7612,Z379⟩,⟨Z1404,Z5409,Z1404,Z1404⟩,⟨Z2086,Z6364,Z2086,Z2086⟩,⟨(R u49 Z2700 49),Z7081,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z654,Z3774,(R (R Z7732 u25 25) u89 89),Z654⟩,⟨(R u96 Z1560 96),Z5623,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2237 u75 75),Z6540,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z2984,Z7236,Z2984,Z2984⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4808,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1771,Z5837,Z1771,Z1771⟩,⟨(R u48 Z2360 48),(R Z6766 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3131,(R Z7355 u75 75),Z3131,Z3131⟩⟩⟩,⟨⟨⟨Z184,Z3436,(R (R Z7514 u25 25) u89 89),Z184⟩,⟨(R u119 Z1181 119),Z5236,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1976 u118 118),Z6164,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2591 49),Z6947,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u9 Z463 9),Z3645,(R (R Z7642 u25 25) u89 89),(R u9 Z463 9)⟩,⟨(R u32 Z1432 32),Z5434,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2141,(R (R Z6408 u25 25) u89 89),Z2141,Z2141⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7127 u25 25) u89 89),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z697,Z3831,Z7781,Z697⟩,⟨(R u96 Z1601 96),Z5712,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2269 112),Z6596,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3006,Z7265,Z3006,Z3006⟩⟩,⟨⟨Z1002,Z4928,Z1002,Z1002⟩,⟨Z1821,Z5870,Z1821,Z1821⟩,⟨(R u48 Z2403 48),(R (R Z6795 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u54 Z3176 54),Z7401,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨Z289,Z3489,Z7538,Z289⟩,⟨(R u32 Z1221 32),Z5298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2016,Z2016⟩,⟨Z2637,Z6979,Z2637,Z2637⟩⟩,⟨⟨(R u9 Z515 9),Z3679,Z7671,(R u9 Z515 9)⟩,⟨Z1481,Z5468,Z1481,Z1481⟩,⟨Z2169,(R (R Z6451 u25 25) u89 89),Z2169,Z2169⟩,⟨(R u119 Z2834 119),(R Z7187 u75 75),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z742,Z3864,Z742,Z742⟩,⟨(R u96 Z1645 96),Z5749,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2309,Z6668,Z2309,Z2309⟩,⟨(R Z3047 u121 121),(R (R (R Z7309 u25 25) u75 75) u89 89),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z1031,Z5058,Z1031,Z1031⟩,⟨Z1852,Z5979,Z1852,Z1852⟩,⟨(R u112 Z2435 112),Z6823,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R Z3236 u55 55),Z7427,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z346,Z3524,(R (R Z7578 u25 25) u89 89),Z346⟩,⟨Z1333,Z5360,Z1333,Z1333⟩,⟨(R u48 Z2047 48),(R (R Z6308 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2671,Z7007,Z2671,Z2671⟩⟩,⟨⟨(R Z614 u75 75),Z3735,(R (R Z7703 u25 25) u89 89),(R Z614 u75 75)⟩,⟨(R u32 Z1520 32),Z5499,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2203,(R (R Z6503 u25 25) u89 89),Z2203,Z2203⟩,⟨(R u49 Z2901 49),Z7212,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3884,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5787,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2333,(R (R Z6737 u25 25) u89 89),Z2333,Z2333⟩,⟨Z3101,(R Z7331 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5127,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1892 u33 33),Z6042,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2476 112),Z6857,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3322,Z7451,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3385,Z7499,(R u66 Z87 66)⟩,⟨(R Z1147 u118 118),Z5188,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u54 Z1943 54),Z6104,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2551 113),Z6914,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z403,Z3617,Z7620,Z403⟩,⟨(R (R Z1410 u75 75) u89 89),Z5414,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u9 Z2093 9),Z6376,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u113 Z2724 113),(R (R Z7096 u25 25) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3800,Z7738,(R Z667 u73 73)⟩,⟨(R u32 Z1573 32),Z5649,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2241 u75 75),Z6546,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2989,(R (R Z7241 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨Z971,Z4861,Z971,Z971⟩,⟨(R (R Z1789 u3 3) u33 33),Z5852,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2364 48),(R Z6771 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3141,(R Z7363 u75 75),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z247,Z3452,(R (R Z7520 u25 25) u89 89),Z247⟩,⟨(R u119 Z1190 119),Z5253,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1984,(R (R Z6189 u25 25) u89 89),Z1984,Z1984⟩,⟨(R u113 Z2605 113),Z6952,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z3653,Z7650,Z471⟩,⟨(R u96 Z1445 96),Z5438,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2150,Z6415,Z2150,Z2150⟩,⟨(R u119 Z2816 119),Z7134,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z718,Z3848,Z7801,Z718⟩,⟨(R u96 Z1605 96),Z5724,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2279 112),Z6620,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3016,Z7282,Z3016,Z3016⟩⟩,⟨⟨Z1012,Z4942,Z1012,Z1012⟩,⟨Z1828,Z5902,Z1828,Z1828⟩,⟨(R u48 Z2407 48),Z6806,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3194,Z7410,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z293,Z3496,Z7546,Z293⟩,⟨(R u96 Z1236 96),Z5306,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R Z6260 u75 75),Z2021,Z2021⟩,⟨Z2648,(R (R Z6984 u25 25) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z522,Z3701,Z7687,Z522⟩,⟨Z1501,Z5472,Z1501,Z1501⟩,⟨Z2176,Z6468,Z2176,Z2176⟩,⟨(R u119 Z2838 119),Z7192,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z765,Z3870,Z765,Z765⟩,⟨(R u96 Z1649 96),Z5754,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2314,Z6712,Z2314,Z2314⟩,⟨Z3052,(R Z7313 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z1038,Z5068,Z1038,Z1038⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R u48 Z2457 48),(R (R Z6830 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,Z7433,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3564,(R (R Z7582 u25 25) u89 89),(R Z350 u69 69)⟩,⟨(R Z1357 u89 89),Z5370,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2061 112),Z6320,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2675,Z7025,Z2675,Z2675⟩⟩,⟨⟨(R u9 Z619 9),Z3758,(R (R Z7709 u25 25) u89 89),(R u9 Z619 9)⟩,⟨(R u32 Z1531 32),Z5504,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2209,(R (R Z6507 u25 25) u89 89),Z2209,Z2209⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4751,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5805,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2339,Z6749,Z2339,Z2339⟩,⟨Z3106,(R Z7335 u75 75),Z3106,Z3106⟩⟩,⟨⟨(R u54 Z1099 54),Z5143,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1899,Z6052,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6867,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3333,Z7458,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3394,Z7504,Z160⟩,⟨Z1154,Z5208,Z1154,Z1154⟩,⟨Z1955,Z6124,Z1955,Z1955⟩,⟨(R u113 Z2558 113),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3632,Z7632,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1418 32),Z5418,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2102 9),Z6392,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u54 Z2742 54),(R (R Z7107 u25 25) u89 89),(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z676,Z3816,Z7766,Z676⟩,⟨(R u32 Z1577 32),Z5669,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2248 48),Z6564,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z2994 u121 121),(R (R Z7247 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4875,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1812 u97 97),Z5860,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2385 112),Z6781,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3154 u121 121),(R Z7370 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z267,Z3458,Z7525,Z267⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨(R Z1998 u55 55),Z6196,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2615 113),Z6962,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u66 Z499 66),Z3660,Z7658,(R u66 Z499 66)⟩,⟨(R u96 Z1456 96),Z5442,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2158,Z6427,Z2158,Z2158⟩,⟨(R u119 Z2822 119),Z7155,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z723,Z3854,Z7820,Z723⟩,⟨(R u32 Z1628 32),Z5738,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),Z6630,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3022,(R Z7293 u75 75),Z3022,Z3022⟩⟩,⟨⟨Z1017,Z4970,Z1017,Z1017⟩,⟨Z1843,Z5951,Z1843,Z1843⟩,⟨(R u48 Z2411 48),Z6811,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R Z3208 u118 118),Z7414,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z309,Z3505,Z7554,Z309⟩,⟨(R u96 Z1244 96),Z5314,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z6282 u75 75),Z2030,Z2030⟩,⟨(R Z2652 u50 50),(R (R Z6990 u25 25) u89 89),(R Z2652 u50 50),(R Z2652 u50 50)⟩⟩,⟨⟨Z565,Z3710,(R (R Z7691 u25 25) u89 89),Z565⟩,⟨Z1512,Z5478,Z1512,Z1512⟩,⟨Z2184,Z6492,Z2184,Z2184⟩,⟨(R u54 Z2853 54),Z7201,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z775 u75 75),Z3876,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1653 96),Z5760,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2319,Z6719,Z2319,Z2319⟩,⟨Z3075,(R Z7320 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z1042,Z5089,Z1042,Z1042⟩,⟨Z1867,Z6004,Z1867,Z1867⟩,⟨(R u48 Z2462 48),(R (R Z6836 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7437 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z356,Z3579,Z7588,Z356⟩,⟨Z1368,Z5374,Z1368,Z1368⟩,⟨(R u112 Z2070 112),Z6340,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2679,(R Z7054 u75 75),Z2679,Z2679⟩⟩,⟨⟨(R u9 Z625 9),Z3762,(R (R Z7715 u25 25) u89 89),(R u9 Z625 9)⟩,⟨(R u96 Z1546 96),Z5537,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2217,(R (R Z6512 u25 25) u89 89),Z2217,Z2217⟩,⟨Z2958,Z7225,Z2958,Z2958⟩⟩,⟨⟨(R u66 Z921 66),Z4773,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u66 Z1754 66),Z5811,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2343,Z6754,Z2343,Z2343⟩,⟨Z3112,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3112,Z3112⟩⟩,⟨⟨(R u54 Z1104 54),Z5147,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6059 u25 25) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2484 112),Z6891,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3341,Z7471,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3372,Z7487,(R u66 (R u65 Z65 65) 66)⟩,⟨Z1122,Z5170,Z1122,Z1122⟩,⟨(R u54 Z1927 54),Z6072,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u49 Z2499 49),Z6904,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z375,Z3594,Z7598,Z375⟩,⟨(R Z1383 u25 25),Z5388,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2079,(R (R Z6359 u25 25) u89 89),Z2079,Z2079⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R Z7071 u25 25) u89 89),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨(R u9 Z637 9),Z3769,(R (R Z7722 u25 25) u89 89),(R u9 Z637 9)⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2229,(R (R Z6532 u25 25) u89 89),Z2229,Z2229⟩,⟨(R Z2968 u50 50),Z7231,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z931 u81 81),Z4803,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1759 u97 97),Z5816,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2350 48),Z6762,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3124,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3403,Z7511,(R u66 Z180 66)⟩,⟨(R Z1173 u55 55),Z5217,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1973 u118 118),Z6144,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2579 49),(R (R Z6935 u25 25) u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z3641,(R (R Z7637 u25 25) u89 89),(R (R u9 Z429 9) u25 25)⟩,⟨(R u32 Z1426 32),Z5431,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6404,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u54 Z2750 54),(R (R Z7122 u25 25) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z692,Z3828,Z7776,Z692⟩,⟨(R u32 Z1582 32),Z5702,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2259 48),Z6576,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3000,Z7255,Z3000,Z3000⟩⟩,⟨⟨Z993,Z4912,Z993,Z993⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨(R u112 Z2390 112),Z6787,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3165,(R Z7396 u75 75),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3465,Z7532,(R u66 Z285 66)⟩,⟨(R u32 Z1216 32),Z5279,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,(R Z6238 u75 75),Z2010,Z2010⟩,⟨Z2634,Z6972,Z2634,Z2634⟩⟩,⟨⟨(R u66 Z505 66),Z3668,Z7666,(R u66 Z505 66)⟩,⟨Z1474,Z5460,Z1474,Z1474⟩,⟨Z2166,Z6448,Z2166,Z2166⟩,⟨(R u119 Z2830 119),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z738,Z3861,Z7852,Z738⟩,⟨(R u32 Z1642 32),Z5746,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2305,Z6648,Z2305,Z2305⟩,⟨Z3035,(R Z7301 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z1023,Z5028,Z1023,Z1023⟩,⟨Z1848,Z5964,Z1848,Z1848⟩,⟨(R u112 Z2432 112),Z6820,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R Z3233 u55 55),(R (R Z7423 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z334,Z3519,Z7568,Z334⟩,⟨Z1327,Z5345,Z1327,Z1327⟩,⟨(R u48 Z2041 48),(R (R Z6305 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2668,Z7002,Z2668,Z2668⟩⟩,⟨⟨Z591,Z3722,(R (R Z7698 u25 25) u89 89),Z591⟩,⟨(R Z1517 u89 89),Z5486,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2189,(R (R Z6500 u25 25) u89 89),Z2189,Z2189⟩,⟨(R Z2892 u118 118),Z7207,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3881,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5784,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2330,Z6725,Z2330,Z2330⟩,⟨Z3086,(R Z7326 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z1072,Z5104,Z1072,Z1072⟩,⟨Z1873,Z6035,Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z6842,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7444,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3378,Z7491,(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1144 u118 118),Z5184,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u54 Z1932 54),Z6092,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2511 113),Z6909,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3614,Z7615,Z380⟩,⟨(R (R Z1407 u75 75) u89 89),Z5410,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u9 Z2087 9),Z6368,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7084 u25 25) u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z660,Z3793,Z7733,Z660⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2238 u75 75),Z6541,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z2985,(R (R Z7238 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4809,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R Z1786 u33 33),Z5845,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2361 48),(R Z6767 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3133,(R Z7356 u75 75),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z185,Z3437,(R (R Z7515 u25 25) u89 89),Z185⟩,⟨(R u119 Z1184 119),Z5242,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1977,(R Z6172 u75 75),Z1977,Z1977⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6948 u25 25) u89 89),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u9 Z465 9),Z3647,Z7644,(R u9 Z465 9)⟩,⟨Z1437,Z5435,Z1437,Z1437⟩,⟨Z2144,Z6410,Z2144,Z2144⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7128,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z702,Z3832,Z7784,Z702⟩,⟨(R u96 Z1602 96),Z5720,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2273 112),Z6600,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3009,Z7275,Z3009,Z3009⟩⟩,⟨⟨Z1003,Z4932,Z1003,Z1003⟩,⟨Z1822,Z5871,Z1822,Z1822⟩,⟨(R u48 Z2404 48),Z6796,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3181,Z7402,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3491,Z7539,(R u66 Z290 66)⟩,⟨(R u96 Z1229 96),Z5303,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2645,Z6981,Z2645,Z2645⟩⟩,⟨⟨(R u9 Z516 9),Z3680,Z7672,(R u9 Z516 9)⟩,⟨Z1482,Z5469,Z1482,Z1482⟩,⟨Z2170,(R (R Z6452 u25 25) u89 89),Z2170,Z2170⟩,⟨(R u119 Z2835 119),Z7188,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨Z747,Z3866,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5750,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2311,Z6672,Z2311,Z2311⟩,⟨(R Z3048 u121 121),(R Z7310 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z1034,Z5060,Z1034,Z1034⟩,⟨Z1854,Z5984,Z1854,Z1854⟩,⟨(R u112 Z2436 112),Z6827,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u119 Z3248 119),Z7428,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3525,(R (R Z7579 u25 25) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1354 u89 89),Z5363,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2048 48),Z6312,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2672,Z7016,Z2672,Z2672⟩⟩,⟨⟨(R Z616 u75 75),Z3739,(R (R Z7704 u25 25) u89 89),(R Z616 u75 75)⟩,⟨(R u32 Z1522 32),Z5500,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2204,(R (R Z6504 u25 25) u89 89),Z2204,Z2204⟩,⟨(R u49 Z2904 49),Z7213,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3885,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5788,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2334,Z6738,Z2334,Z2334⟩,⟨Z3103,(R (R (R Z7332 u25 25) u75 75) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5133,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6044,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2477 112),Z6862,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,Z7452,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,(R (R Z7501 u25 25) u89 89),Z141⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z1946,(R Z6108 u75 75),Z1946,Z1946⟩,⟨(R u113 Z2552 113),Z6916,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z404,Z3618,Z7621,Z404⟩,⟨(R Z1411 u75 75),Z5415,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2095,Z6378,Z2095,Z2095⟩,⟨(R u113 Z2725 113),Z7097,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3810,Z7748,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5652,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2242,Z6548,Z2242,Z2242⟩,⟨Z2990,(R (R Z7242 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨(R Z984 u81 81),Z4865,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1791 u3 3) u33 33),Z5853,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2375 112),(R Z6772 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3147,(R Z7364 u75 75),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z261,Z3454,(R (R Z7521 u25 25) u89 89),Z261⟩,⟨Z1191,Z5260,Z1191,Z1191⟩,⟨Z1988,(R (R Z6190 u25 25) u89 89),Z1988,Z1988⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6953,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z472,Z3654,Z7651,Z472⟩,⟨(R u96 Z1446 96),Z5439,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z6421,Z2153,Z2153⟩,⟨(R u119 Z2817 119),Z7135,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z719,Z3849,Z7802,Z719⟩,⟨(R u96 Z1606 96),Z5727,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2280 112),Z6624,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3018,Z7290,Z3018,Z3018⟩⟩,⟨⟨Z1014,Z4953,Z1014,Z1014⟩,⟨Z1831,Z5914,Z1831,Z1831⟩,⟨(R u48 Z2408 48),(R (R Z6807 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3203,Z7411,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3498,Z7549,(R Z297 u69 69)⟩,⟨(R u96 Z1238 96),Z5308,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2022 119),(R Z6267 u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2649 u50 50),(R (R Z6985 u25 25) u89 89),(R Z2649 u50 50),(R Z2649 u50 50)⟩⟩,⟨⟨(R u9 Z524 9),Z3703,(R (R Z7688 u25 25) u89 89),(R u9 Z524 9)⟩,⟨Z1502,Z5473,Z1502,Z1502⟩,⟨Z2179,Z6472,Z2179,Z2179⟩,⟨(R u119 Z2839 119),Z7193,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R Z772 u75 75),Z3873,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1650 96),Z5757,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2315,Z6714,Z2315,Z2315⟩,⟨Z3054,(R Z7314 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z1039,Z5071,Z1039,Z1039⟩,⟨Z1863,Z5992,Z1863,Z1863⟩,⟨(R u48 Z2458 48),(R (R Z6831 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3264,(R (R Z7434 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3566,(R (R Z7585 u25 25) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1358 u89 89),Z5371,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2064 112),Z6322,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2676,(R (R Z7042 u25 25) u89 89),Z2676,Z2676⟩⟩,⟨⟨Z621,Z3759,(R (R Z7710 u25 25) u89 89),Z621⟩,⟨(R u32 Z1532 32),Z5505,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2210,(R (R Z6508 u25 25) u89 89),Z2210,Z2210⟩,⟨Z2952,Z7220,Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4757,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5807,Z1749,Z1749⟩,⟨Z2340,Z6751,Z2340,Z2340⟩,⟨Z3108,(R Z7336 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z1100,Z5144,Z1100,Z1100⟩,⟨Z1905,Z6056,Z1905,Z1905⟩,⟨(R u112 Z2481 112),Z6868,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3335,Z7460,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3395,Z7505,Z161⟩,⟨Z1159,Z5209,Z1159,Z1159⟩,⟨Z1957,(R (R Z6125 u25 25) u89 89),Z1957,Z1957⟩,⟨(R Z2574 u118 118),(R Z6922 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3633,(R (R Z7633 u25 25) u89 89),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1419 32),Z5422,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2104 u33 33),Z6396,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u54 Z2743 54),(R (R Z7118 u25 25) u89 89),(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z677,Z3817,Z7767,Z677⟩,⟨(R u32 Z1578 32),Z5675,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2249 48),Z6568,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z2995 u121 121),Z7248,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z989,Z4899,Z989,Z989⟩,⟨(R (R Z1813 u67 67) u97 97),Z5862,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2386 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3156 u121 121),(R Z7382 u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3460,Z7528,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5265,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),Z6212,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2616 113),Z6964,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u66 Z500 66),Z3661,Z7660,(R u66 Z500 66)⟩,⟨(R u96 Z1457 96),Z5453,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨(R u119 Z2823 119),Z7161,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z724,Z3855,Z7830,Z724⟩,⟨(R u32 Z1631 32),Z5739,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2287 112),Z6632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3023,(R Z7294 u75 75),Z3023,Z3023⟩⟩,⟨⟨Z1018,Z4993,Z1018,Z1018⟩,⟨Z1844,Z5955,Z1844,Z1844⟩,⟨(R u112 Z2428 112),Z6812,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3210 u118 118),Z7417,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z310,Z3506,Z7564,Z310⟩,⟨(R u96 Z1245 96),Z5318,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),(R Z6288 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2659,(R (R Z6991 u25 25) u89 89),Z2659,Z2659⟩⟩,⟨⟨Z567,Z3713,(R (R Z7694 u25 25) u89 89),Z567⟩,⟨(R Z1513 u89 89),Z5479,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2185,(R (R Z6494 u25 25) u89 89),Z2185,Z2185⟩,⟨(R Z2865 u55 55),Z7203,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z777,Z3877,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5776,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2320,(R (R Z6720 u25 25) u89 89),Z2320,Z2320⟩,⟨Z3077,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5091,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1868,Z6008,Z1868,Z1868⟩,⟨(R u48 Z2465 48),(R (R Z6837 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7438 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z357,Z3585,Z7590,Z357⟩,⟨Z1369,Z5377,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z6348,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2680,(R (R (R Z7057 u25 25) u75 75) u89 89),Z2680,Z2680⟩⟩,⟨⟨Z628,Z3763,(R (R Z7716 u25 25) u89 89),Z628⟩,⟨(R u96 Z1547 96),Z5557,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2218,(R (R Z6521 u25 25) u89 89),Z2218,Z2218⟩,⟨Z2959,(R (R Z7227 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z922,Z4775,Z922,Z922⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨Z2344,Z6755,Z2344,Z2344⟩,⟨Z3115,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u54 Z1105 54),Z5150,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6062,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2485 112),Z6895,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3351,Z7472,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40867 ok40867)
